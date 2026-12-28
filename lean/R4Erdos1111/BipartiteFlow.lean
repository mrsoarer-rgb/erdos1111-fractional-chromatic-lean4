module
public import R4Erdos1111.Theorem10Fractional

/-
  R4Erdos1111.BipartiteFlow — zero-Mathlib, Lean 4.35.0 core only.

  Pure-`Int` constructive/classical proof of Lemma 4 (Weighted König Fractional
  Matching / Bipartite Max-Flow Min-Vertex-Cover) over finite graphs `Graph (Fin n)`.

  For any nonnegative integer vertex weights `wI : Fin n → Int` and any disjoint
  subsets `A B : Fin n → Prop`, there exists an exact integer flow `m : Fin n → Fin n → Int`
  supported on `E_G(A, B)` with row sums `≤ wI u` (`u ∈ A`) and column sums `≤ wI v` (`v ∈ B`)
  whose total mass `∑_{u,v} m u v` equals the weight `wtSet wI S` of some vertex cover
  `S ⊆ A ∪ B` of `G[A, B]` (and hence `≥ M_lb` whenever every vertex cover has weight `≥ M_lb`).

  Zero Real, zero Rat, zero LP library, zero sorry, zero native_decide.
-/

@[expose] public section


namespace R4Erdos1111

open Classical

/-- Row sum (outgoing flow from `u`). -/
def rowSum {n : Nat} (m : Fin n → Fin n → Int) (u : Fin n) : Int :=
  sumFinInt (fun v => m u v)

/-- Column sum (incoming flow into `v`). -/
def colSum {n : Nat} (m : Fin n → Fin n → Int) (v : Fin n) : Int :=
  sumFinInt (fun u => m u v)

/-- Total flow value `∑_u ∑_v m u v`. -/
def flowVal {n : Nat} (m : Fin n → Fin n → Int) : Int :=
  sumFinInt (fun u => rowSum m u)

/-- Valid integer bipartite flow on `G[A, B]` bounded by vertex capacities `wI`. -/
structure IsValidFlow {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int)
    (A B : Fin n → Prop) (m : Fin n → Fin n → Int) : Prop where
  nonneg : ∀ u v, 0 ≤ m u v
  supp   : ∀ u v, 0 < m u v → A u ∧ B v ∧ G.Adj u v
  row_le : ∀ u, rowSum m u ≤ if A u then wI u else 0
  col_le : ∀ v, colSum m v ≤ if B v then wI v else 0

/-- Alternating-path reachability of length `k` from unsaturated vertices in `A`. -/
inductive ReachN {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int)
    (A B : Fin n → Prop) (m : Fin n → Fin n → Int) : Nat → Bool → Fin n → Prop
  | start (u : Fin n) :
      A u → rowSum m u < wI u → ReachN G wI A B m 0 false u
  | fwd {k : Nat} (u v : Fin n) :
      ReachN G wI A B m k false u → A u → B v → G.Adj u v →
      ReachN G wI A B m (k + 1) true v
  | bwd {k : Nat} (v u : Fin n) :
      ReachN G wI A B m k true v → A u → B v → 0 < m u v →
      ReachN G wI A B m (k + 1) false u

private theorem exists_min_nat {P : Nat → Prop} (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j < k, ¬ P j := by
  obtain ⟨k0, hk0⟩ := h
  induction k0 using Nat.strongRecOn with
  | ind k ih =>
    by_cases hsm : ∃ j, j < k ∧ P j
    · obtain ⟨j, hjk, hj⟩ := hsm
      exact ih j hjk hj
    · exact ⟨k, hk0, fun j hjk hj => hsm ⟨j, hjk, hj⟩⟩

private theorem sumFinInt_add_indicator {n : Nat} (f : Fin n → Int) (j : Fin n) (δ : Int) :
    sumFinInt (fun i => f i + if i = j then δ else 0) = sumFinInt f + δ := by
  rw [sumFinInt_add]
  have hind : ∀ {m : Nat} (k : Fin m), sumFinInt (fun i : Fin m => if i = k then δ else 0) = δ := by
    intro m k
    induction m with
    | zero => exact Fin.elim0 k
    | succ m ih =>
      cases k using Fin.cases with
      | zero =>
        simp only [sumFinInt]
        have hz : sumFinInt (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then δ else 0) = 0 := by
          refine (sumFinInt_congr fun i => ?_).trans sumFinInt_zero
          simp [Fin.succ_ne_zero i]
        have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
        rw [hz, h0]; simp
      | succ k' =>
        simp only [sumFinInt]
        have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
        simp only [h0, ↓reduceIte]
        have htail : sumFinInt (fun i : Fin m => if i.succ = k'.succ then δ else 0) =
            sumFinInt (fun i : Fin m => if i = k' then δ else 0) := by
          apply sumFinInt_congr; intro i
          by_cases h : i = k'
          · subst h; simp
          · have hne : i.succ ≠ k'.succ := fun hs => h (Fin.succ_inj.mp hs)
            simp [h, hne]
        rw [htail, ih k']; omega
  rw [hind j]

/-- Key residual-graph preservation lemma: if `m1` agrees with `m` on all row sums and only
    decreases flow on edges entering `v'`, then any `ReachN` derivation in `m` that never hits
    `(true, v')` at any strictly smaller step remains a valid `ReachN` derivation in `m1`. -/
private theorem reachN_preserved {n : Nat} {G : Graph (Fin n)} {wI : Fin n → Int}
    {A B : Fin n → Prop} {m m1 : Fin n → Fin n → Int} {v' : Fin n} {j : Nat}
    (hmin : ∀ d < j, ¬ ReachN G wI A B m d true v')
    (hrow : ∀ u, rowSum m1 u = rowSum m u)
    (hge  : ∀ u y, y ≠ v' → m u y ≤ m1 u y) :
    ∀ {d : Nat} {b : Bool} {x : Fin n}, d ≤ j → ReachN G wI A B m d b x → ReachN G wI A B m1 d b x := by
  intro d b x hd hr
  induction hr with
  | start u hAu hlt =>
    exact ReachN.start u hAu (by rw [hrow u]; exact hlt)
  | @fwd k u v hr_u hAu hBv huv ih =>
    exact ReachN.fwd u v (ih (by omega)) hAu hBv huv
  | @bwd k y u hr_y hAu hBy hpos ih =>
    have hy_ne : y ≠ v' := by
      intro heq; subst heq
      exact hmin k (by omega) hr_y
    have hpos1 : 0 < m1 u y := by have := hge u y hy_ne; omega
    exact ReachN.bwd y u (ih (by omega)) hAu hBy hpos1

/-- Core augmenting-path induction: if an unsaturated vertex `v ∈ B` is reachable in `k` steps
    from an unsaturated vertex in `A`, then there exists a valid flow `m'` with `flowVal m' = flowVal m + 1`. -/
private theorem augment_of_reachN {n : Nat} {G : Graph (Fin n)} {wI : Fin n → Int}
    {A B : Fin n → Prop} :
    ∀ (k : Nat) (m : Fin n → Fin n → Int), IsValidFlow G wI A B m →
      ∀ (v : Fin n), ReachN G wI A B m k true v → B v → colSum m v < wI v →
      ∃ m', IsValidFlow G wI A B m' ∧ flowVal m' = flowVal m + 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro m hm v hrv hBv hcolv
    cases hrv with
    | @fwd k1 u _ hru hAu _ huv =>
      cases hru with
      | start _ _ hrowu =>
        -- Base case (k = 1): push +1 directly along edge (u, v)
        let m' : Fin n → Fin n → Int := fun x y => m x y + if x = u ∧ y = v then 1 else 0
        have hrow' : ∀ x, rowSum m' x = rowSum m x + if x = u then 1 else 0 := by
          intro x; unfold rowSum; dsimp only [m']
          by_cases hxu : x = u
          · subst hxu
            have hc : sumFinInt (fun y => m x y + if x = x ∧ y = v then (1 : Int) else 0) =
                sumFinInt (fun y => m x y + if y = v then (1 : Int) else 0) :=
              sumFinInt_congr fun y => by by_cases hy : y = v <;> simp [hy]
            rw [hc, sumFinInt_add_indicator]; simp
          · simp only [hxu, false_and, ↓reduceIte, Int.add_zero]
        have hcol' : ∀ y, colSum m' y = colSum m y + if y = v then 1 else 0 := by
          intro y; unfold colSum; dsimp only [m']
          by_cases hyv : y = v
          · subst hyv
            have hc : sumFinInt (fun x => m x y + if x = u ∧ y = y then (1 : Int) else 0) =
                sumFinInt (fun x => m x y + if x = u then (1 : Int) else 0) :=
              sumFinInt_congr fun x => by by_cases hx : x = u <;> simp [hx]
            rw [hc, sumFinInt_add_indicator]; simp
          · simp only [hyv, and_false, ↓reduceIte, Int.add_zero]
        refine ⟨m', ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro x y; dsimp only [m']; have hnn := hm.nonneg x y
            by_cases h : x = u ∧ y = v
            · rcases h with ⟨rfl, rfl⟩; simp; omega
            · simp [h]; omega
          · intro x y hpos; dsimp only [m'] at hpos
            by_cases h : x = u ∧ y = v
            · rcases h with ⟨rfl, rfl⟩; exact ⟨hAu, hBv, huv⟩
            · simp only [h, ↓reduceIte, Int.add_zero] at hpos; exact hm.supp x y hpos
          · intro x; rw [hrow' x]; have hr := hm.row_le x
            by_cases hxu : x = u
            · subst hxu; simp only [hAu, ↓reduceIte] at hr ⊢; omega
            · simp only [hxu, ↓reduceIte, Int.add_zero]; exact hr
          · intro y; rw [hcol' y]; have hc := hm.col_le y
            by_cases hyv : y = v
            · subst hyv; simp only [hBv, ↓reduceIte] at hc ⊢; omega
            · simp only [hyv, ↓reduceIte, Int.add_zero]; exact hc
        · unfold flowVal
          have heq : sumFinInt (fun x => rowSum m' x) =
              sumFinInt (fun x => rowSum m x + if x = u then 1 else 0) :=
            sumFinInt_congr hrow'
          rw [heq, sumFinInt_add_indicator]
      | @bwd k2 v' _ hrv' _ hBv' hpos_uv' =>
        -- Inductive case: tail is v' <--(m>0)-- u --> v
        by_cases hvv' : v' = v
        · subst hvv'
          exact ih k2 (by omega) m hm v' hrv' hBv hcolv
        · -- Pick minimum j ≤ k2 such that ReachN m j true v'
          obtain ⟨j, hrj, hjmin⟩ := exists_min_nat (P := fun d => ReachN G wI A B m d true v') ⟨k2, hrv'⟩
          have hj_le : j ≤ k2 := by
            by_cases hlt : k2 < j
            · exact (hjmin k2 hlt hrv').elim
            · omega
          -- Shift 1 unit of flow at u from (u, v') to (u, v): preserves flowVal and all row sums!
          let m1 : Fin n → Fin n → Int := fun x y =>
            m x y + (if x = u ∧ y = v then 1 else 0) + (if x = u ∧ y = v' then (-1) else 0)
          have hrow1 : ∀ x, rowSum m1 x = rowSum m x := by
            intro x; unfold rowSum; dsimp only [m1]
            by_cases hxu : x = u
            · subst hxu
              have hc : sumFinInt (fun y => m x y + (if x = x ∧ y = v then (1 : Int) else 0) +
                  (if x = x ∧ y = v' then (-1) else 0)) =
                  sumFinInt (fun y => (m x y + if y = v then (1 : Int) else 0) +
                    if y = v' then (-1) else 0) :=
                sumFinInt_congr fun y => by by_cases h1 : y = v <;> by_cases h2 : y = v' <;> simp [h1, h2]
              rw [hc, sumFinInt_add_indicator (fun y => m x y + if y = v then (1 : Int) else 0) v' (-1),
                  sumFinInt_add_indicator (fun y => m x y) v 1]
              omega
            · simp only [hxu, false_and, ↓reduceIte, Int.add_zero]
          have hcol1 : ∀ y, colSum m1 y = colSum m y + (if y = v then 1 else 0) + (if y = v' then (-1) else 0) := by
            intro y; unfold colSum; dsimp only [m1]
            by_cases hyv : y = v
            · subst hyv
              have hne : y ≠ v' := Ne.symm hvv'
              have hc : sumFinInt (fun x => m x y + (if x = u ∧ y = y then (1 : Int) else 0) +
                  (if x = u ∧ y = v' then (-1) else 0)) =
                  sumFinInt (fun x => m x y + if x = u then (1 : Int) else 0) :=
                sumFinInt_congr fun x => by by_cases hx : x = u <;> simp [hx, hne]
              rw [hc, sumFinInt_add_indicator]; simp [hne]
            · by_cases hyv' : y = v'
              · subst hyv'
                have hc : sumFinInt (fun x => m x y + (if x = u ∧ y = v then (1 : Int) else 0) +
                    (if x = u ∧ y = y then (-1) else 0)) =
                    sumFinInt (fun x => m x y + if x = u then (-1 : Int) else 0) :=
                  sumFinInt_congr fun x => by by_cases hx : x = u <;> simp [hx, hyv]
                rw [hc, sumFinInt_add_indicator]; simp [hyv]
              · simp only [hyv, hyv', and_false, ↓reduceIte, Int.add_zero]
          have hm1_valid : IsValidFlow G wI A B m1 := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro x y; dsimp only [m1]
              split
              · rename_i h1
                split
                · rename_i h2; exact (hvv' (h2.2.symm.trans h1.2)).elim
                · have := hm.nonneg x y; omega
              · split
                · rename_i h2; rcases h2 with ⟨rfl, rfl⟩; omega
                · have := hm.nonneg x y; omega
            · intro x y hpos; dsimp only [m1] at hpos
              by_cases h1 : x = u ∧ y = v
              · rcases h1 with ⟨rfl, rfl⟩; exact ⟨hAu, hBv, huv⟩
              · by_cases h2 : x = u ∧ y = v'
                · rcases h2 with ⟨rfl, rfl⟩; exact hm.supp x y hpos_uv'
                · simp only [h1, h2, ↓reduceIte, Int.add_zero] at hpos; exact hm.supp x y hpos
            · intro x; rw [hrow1 x]; exact hm.row_le x
            · intro y; rw [hcol1 y]; have hc := hm.col_le y
              by_cases hyv : y = v
              · subst hyv; simp only [hBv, Ne.symm hvv', ↓reduceIte] at hc ⊢; omega
              · by_cases hyv' : y = v'
                · subst hyv'; simp only [hBv', hyv, ↓reduceIte] at hc ⊢; omega
                · simp only [hyv, hyv', ↓reduceIte, Int.add_zero]; exact hc
          have hfv1 : flowVal m1 = flowVal m := sumFinInt_congr hrow1
          have hge1 : ∀ x y, y ≠ v' → m x y ≤ m1 x y := by
            intro x y hne; dsimp only [m1]
            split <;> split
            · rename_i _ h2; exact (hne h2.2).elim
            · omega
            · rename_i _ h2; exact (hne h2.2).elim
            · omega
          have hrv'_m1 : ReachN G wI A B m1 j true v' :=
            reachN_preserved hjmin hrow1 hge1 (Nat.le_refl j) hrj
          have hcolv' : colSum m1 v' < wI v' := by
            rw [hcol1 v']; have hc := hm.col_le v'
            simp only [hBv', hvv', ↓reduceIte] at hc ⊢; omega
          obtain ⟨m2, hm2_valid, hm2_val⟩ := ih j (by omega) m1 hm1_valid v' hrv'_m1 hBv' hcolv'
          exact ⟨m2, hm2_valid, by omega⟩

/-- Existence of a maximum valid integer flow on finite bipartite `G[A, B]`. -/
private theorem exists_max_valid_flow {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int)
    (hw_nn : ∀ v, 0 ≤ wI v) (A B : Fin n → Prop) :
    ∃ m : Fin n → Fin n → Int, IsValidFlow G wI A B m ∧
      ∀ m', IsValidFlow G wI A B m' → flowVal m' ≤ flowVal m := by
  have hval_nn : ∀ m, IsValidFlow G wI A B m → 0 ≤ flowVal m := fun m hm =>
    sumFinInt_nonneg fun u => sumFinInt_nonneg fun v => hm.nonneg u v
  have hval_le : ∀ m, IsValidFlow G wI A B m → flowVal m ≤ wtSet wI A := fun m hm =>
    sumFinInt_le hm.row_le
  let cap : Int := wtSet wI A
  have hcap_nn : 0 ≤ cap := wtSet_nonneg hw_nn A
  have hstep : ∀ (gap : Nat) (m : Fin n → Fin n → Int), IsValidFlow G wI A B m →
      Int.toNat (cap - flowVal m) = gap →
      ∃ mMax, IsValidFlow G wI A B mMax ∧ ∀ m', IsValidFlow G wI A B m' → flowVal m' ≤ flowVal mMax := by
    intro gap
    induction gap using Nat.strongRecOn with
    | ind gap ih =>
      intro m hm hgap
      by_cases hmax : ∀ m', IsValidFlow G wI A B m' → flowVal m' ≤ flowVal m
      · exact ⟨m, hm, hmax⟩
      · have hex : ∃ m', IsValidFlow G wI A B m' ∧ flowVal m < flowVal m' := by
          apply Classical.byContradiction; intro hno
          apply hmax; intro m' hm'
          apply Classical.byContradiction; intro hgt
          exact hno ⟨m', hm', by omega⟩
        obtain ⟨m', hm', hlt⟩ := hex
        have hle1 := hval_le m hm
        have hle2 := hval_le m' hm'
        have hgap_lt : Int.toNat (cap - flowVal m') < gap := by omega
        exact ih (Int.toNat (cap - flowVal m')) hgap_lt m' hm' rfl
  let m0 : Fin n → Fin n → Int := fun _ _ => 0
  have hm0 : IsValidFlow G wI A B m0 := by
    refine ⟨fun _ _ => Int.le_refl 0, fun _ _ h => by dsimp only [m0] at h; omega, ?_, ?_⟩
    · intro u; unfold rowSum; dsimp only [m0]; rw [sumFinInt_zero]
      by_cases h : A u <;> simp [h, hw_nn u]
    · intro v; unfold colSum; dsimp only [m0]; rw [sumFinInt_zero]
      by_cases h : B v <;> simp [h, hw_nn v]
  exact hstep (Int.toNat (cap - flowVal m0)) m0 hm0 rfl

/-- **Lemma 4 (Exact Pure-`Int` Weighted König Fractional Matching / Max-Flow Min-Cut):**
    For any finite graph `G : Graph (Fin n)`, nonnegative integer vertex weights `wI`, and
    disjoint subsets `A, B : Fin n → Prop`, there exists an exact integer flow `m : Fin n → Fin n → Int`
    supported on `E_G(A, B)` satisfying `IsValidFlow G wI A B m` together with a vertex cover
    `S ⊆ A ∪ B` of `G[A, B]` whose weight equals `flowVal m` exactly (`flowVal m = wtSet wI S`). -/
theorem weighted_konig_flow {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int)
    (hw_nn : ∀ v, 0 ≤ wI v) (A B : Fin n → Prop) (hdisj : ∀ x, ¬ (A x ∧ B x)) :
    ∃ (m : Fin n → Fin n → Int) (S : Fin n → Prop),
      IsValidFlow G wI A B m ∧
      (∀ x, S x → A x ∨ B x) ∧
      (∀ u v, A u → B v → G.Adj u v → S u ∨ S v) ∧
      flowVal m = wtSet wI S := by
  obtain ⟨m, hm, hmax⟩ := exists_max_valid_flow G wI hw_nn A B
  let ReachA (u : Fin n) : Prop := ∃ k, ReachN G wI A B m k false u
  let ReachB (v : Fin n) : Prop := ∃ k, ReachN G wI A B m k true v
  -- No unsaturated vertex in B is reachable (otherwise augment_of_reachN contradicts hmax)
  have hB_sat : ∀ v, B v → ReachB v → colSum m v = wI v := by
    intro v hBv ⟨k, hrk⟩
    have hle := hm.col_le v
    simp only [hBv, ↓reduceIte] at hle
    apply Classical.byContradiction; intro hne
    have hlt : colSum m v < wI v := by omega
    obtain ⟨m', hm', hfv'⟩ := augment_of_reachN k m hm v hrk hBv hlt
    have := hmax m' hm'
    omega
  -- Every unreachable vertex in A is saturated
  have hA_sat : ∀ u, A u → ¬ ReachA u → rowSum m u = wI u := by
    intro u hAu hnr
    have hle := hm.row_le u
    simp only [hAu, ↓reduceIte] at hle
    apply Classical.byContradiction; intro hne
    exact hnr ⟨0, ReachN.start u hAu (by omega)⟩
  -- Define vertex cover S = (A \ ReachA) ⊔ (B ∩ ReachB)
  let S (x : Fin n) : Prop := (A x ∧ ¬ ReachA x) ∨ (B x ∧ ReachB x)
  have hS_sub : ∀ x, S x → A x ∨ B x := fun x h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)
  have hS_cov : ∀ u v, A u → B v → G.Adj u v → S u ∨ S v := by
    intro u v hAu hBv huv
    by_cases hr : ReachA u
    · obtain ⟨k, hrk⟩ := hr
      exact Or.inr (Or.inr ⟨hBv, ⟨k + 1, ReachN.fwd u v hrk hAu hBv huv⟩⟩)
    · exact Or.inl (Or.inl ⟨hAu, hr⟩)
  -- Key flow-cut exactness:
  -- 1. If ReachA u and m u v > 0, then ReachB v (by fwd).
  -- 2. If ReachB v and m u v > 0, then ReachA u (by bwd).
  have hflow_iff : ∀ u v, 0 < m u v → (ReachA u ↔ ReachB v) := by
    intro u v hpos
    obtain ⟨hAu, hBv, huv⟩ := hm.supp u v hpos
    constructor
    · rintro ⟨k, hrk⟩; exact ⟨k + 1, ReachN.fwd u v hrk hAu hBv huv⟩
    · rintro ⟨k, hrk⟩; exact ⟨k + 1, ReachN.bwd v u hrk hAu hBv hpos⟩
  have hzero_of_ne : ∀ u v, (ReachA u ∧ ¬ ReachB v) ∨ (¬ ReachA u ∧ ReachB v) → m u v = 0 := by
    intro u v h
    have hnn := hm.nonneg u v
    apply Classical.byContradiction; intro hne
    have hpos : 0 < m u v := by omega
    have hiff := hflow_iff u v hpos
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h1 (hiff.mpr h2)
  -- Split flowVal m into (¬ ReachA u) part and (ReachA u) part
  have hsplit : flowVal m =
      sumFinInt (fun u => if ¬ ReachA u then rowSum m u else 0) +
      sumFinInt (fun u => if ReachA u then rowSum m u else 0) := by
    unfold flowVal; rw [← sumFinInt_add]
    apply sumFinInt_congr; intro u; by_cases h : ReachA u <;> simp [h]
  have hpartA : sumFinInt (fun u => if ¬ ReachA u then rowSum m u else 0) =
      wtSet wI (fun u => A u ∧ ¬ ReachA u) := by
    unfold wtSet; apply sumFinInt_congr; intro u
    by_cases hnr : ¬ ReachA u
    · by_cases hAu : A u
      · simp [hnr, hAu, hA_sat u hAu hnr]
      · have h0 : rowSum m u = 0 := by
          have hle := hm.row_le u; simp only [hAu, ↓reduceIte] at hle
          have hnn : 0 ≤ rowSum m u := sumFinInt_nonneg fun v => hm.nonneg u v
          omega
        simp [hnr, hAu, h0]
    · simp [hnr]
  have hpartB : sumFinInt (fun u => if ReachA u then rowSum m u else 0) =
      wtSet wI (fun v => B v ∧ ReachB v) := by
    have h1 : sumFinInt (fun u => if ReachA u then rowSum m u else 0) =
        sumFinInt (fun u => sumFinInt (fun v => if ReachA u then m u v else 0)) := by
      apply sumFinInt_congr; intro u
      by_cases hr : ReachA u
      · simp [hr, rowSum]
      · simp [hr, sumFinInt_zero]
    rw [h1, sumFinInt_comm]
    unfold wtSet; apply sumFinInt_congr; intro v
    by_cases hrv : ReachB v
    · have heq_col : sumFinInt (fun u => if ReachA u then m u v else 0) = colSum m v := by
        unfold colSum; apply sumFinInt_congr; intro u
        by_cases hru : ReachA u
        · simp [hru]
        · simp only [hru, ↓reduceIte]; exact (hzero_of_ne u v (Or.inr ⟨hru, hrv⟩)).symm
      rw [heq_col]
      by_cases hBv : B v
      · simp [hBv, hrv, hB_sat v hBv hrv]
      · have h0 : colSum m v = 0 := by
          have hle := hm.col_le v; simp only [hBv, ↓reduceIte] at hle
          have hnn : 0 ≤ colSum m v := sumFinInt_nonneg fun u => hm.nonneg u v
          omega
        simp [hBv, hrv, h0]
    · have h0 : sumFinInt (fun u => if ReachA u then m u v else 0) = 0 := by
        refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
        by_cases hru : ReachA u
        · simp only [hru, ↓reduceIte]; exact hzero_of_ne u v (Or.inl ⟨hru, hrv⟩)
        · simp [hru]
      simp [hrv, h0]
  have hS_wt : wtSet wI S = wtSet wI (fun u => A u ∧ ¬ ReachA u) + wtSet wI (fun v => B v ∧ ReachB v) :=
    wtSet_union_disjoint wI fun x ⟨h1, h2⟩ => hdisj x ⟨h1.1, h2.1⟩
  exact ⟨m, S, hm, hS_sub, hS_cov, by omega⟩

end R4Erdos1111

end
