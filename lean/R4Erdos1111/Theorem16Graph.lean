module
public import R4Erdos1111.OddGirthFractional
public import R4Erdos1111.BipartiteFlow
public import R4Erdos1111.Theorem16AlgebraBridge

/-
  R4Erdos1111.Theorem16Graph — zero-Mathlib, Lean 4.35.0 core only.

  Complete, self-contained, unconditional, object-level formalization of
  Erdős Problem #1111 Theorem 16 directly over finite graphs `Graph (Fin n)`:

    "For EVERY finite graph G in class F (triangle-free, no two anticomplete
     odd cycles — ZERO regularity, connectivity, symmetry, or degree assumptions!)
     and EVERY vertex weighting w : Fin n → Nat with weighted independence number
     alpha_w(G) ≤ a:
       20 * (sum_v w v) ≤ 133 * a   (i.e. chi_f(G) ≤ 133/20 = 6.65)."

  Bridges the entire graph-to-polynomial reduction (§§1–6 of the v7 proof)
  inside Lean 4's kernel directly to the 21-box 4D free-B Bernstein certificates
  in `Theorem16Bernstein.lean` (`theorem16_all_21_boxes_refuted`):
    - Theorem A (`OddGirthFractional.lean`): odd-girth-L fractional bound 3 + 4/(L-3)
    - Theorem B: non-C5 2-layer deletion (`113 * d_w(z) < 20 * a`) & `113 * W_Z ≤ 406 * a`
    - Lemma 6: coupled `(W_Z, B)` cap `3390 * B ≤ 261 * a * W_Z + 1130 * a^2`
    - Lemmas 1–3 (Zero Transitivity): Master C5 identity, pairwise-≈ clique cap,
      Z-disjointness (`c_U = c_W`), M(v) independence & disjoint neighborhoods,
      common-neighbor clique cap, exact `(a - ε(y))` cancellation
    - Theorem C: shifted half-η set `H_v^sh` → `(M0_imp)` & `(M0_sg_imp)`
    - Lemma 4 (`BipartiteFlow.lean`): pure-`Int` weighted König fractional matching
    - Lemma 5 `(★)` + Theorem D + Lemma 7 → `(F3-gen)` → `(F3-16)`
    - 21-box contradiction (`Theorem16AlgebraBridge.lean` + `Theorem16Bernstein.lean`).

  Zero Real, zero Rat, zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/

@[expose] public section


namespace R4Erdos1111

open Classical

/-! ### Section 1: Graph-Level Definitions & Core Counterexample Structure -/

private def gInU {n : Nat} (G : Graph (Fin n)) (S : Fin n → Prop) (v : Fin n) : Prop :=
  S v ∧ ∃ c : Fin 5 → Fin n, IsC5 G c ∧ (∀ i, S (c i)) ∧ OnCycle c v

private def gInZ {n : Nat} (G : Graph (Fin n)) (S : Fin n → Prop) (v : Fin n) : Prop :=
  S v ∧ ¬ gInU G S v

private noncomputable def gDW {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int) (S : Fin n → Prop) (x : Fin n) : Int :=
  wtSet wI (fun u => S u ∧ G.Adj x u)

private noncomputable def gEps {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int) (S : Fin n → Prop) (aI : Int) (x : Fin n) : Int :=
  aI - gDW G wI S x

private noncomputable def gCW {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int) (S : Fin n → Prop) (x y : Fin n) : Int :=
  wtSet wI (fun u => S u ∧ G.Adj x u ∧ G.Adj y u)

private noncomputable def gDU {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int) (S : Fin n → Prop) (x : Fin n) : Int :=
  wtSet wI (fun u => gInU G S u ∧ G.Adj x u)

private noncomputable def gDZ {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int) (S : Fin n → Prop) (x : Fin n) : Int :=
  wtSet wI (fun u => gInZ G S u ∧ G.Adj x u)

private noncomputable def gCU {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int) (S : Fin n → Prop) (x y : Fin n) : Int :=
  wtSet wI (fun u => gInU G S u ∧ G.Adj x u ∧ G.Adj y u)

private def gEquivU {n : Nat} (G : Graph (Fin n)) (S : Fin n → Prop) (x y : Fin n) : Prop :=
  x = y ∨ (¬ G.Adj x y ∧ ∀ u u', S u → S u' → G.Adj x u → G.Adj y u' → ¬ G.Adj u u')

private def gMset {n : Nat} (G : Graph (Fin n)) (S : Fin n → Prop) (v y : Fin n) : Prop :=
  gInU G S y ∧ gEquivU G S v y

private noncomputable def gA {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int) (S : Fin n → Prop) : Int :=
  sumFinInt (fun v => if gInU G S v then wI v * gDU G wI S v else 0)

private noncomputable def gB {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int) (S : Fin n → Prop) : Int :=
  sumFinInt (fun v => if gInU G S v then wI v * gDZ G wI S v else 0)

private noncomputable def gE {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int) (S : Fin n → Prop) (aI : Int) : Int :=
  sumFinInt (fun v => if gInU G S v then wI v * gEps G wI S aI v else 0)

private theorem gFin5_elim {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

private theorem gC5_bit_double_count :
    ∀ b0 b1 b2 b3 b4 : Bool,
      !(b0 && b1) → !(b1 && b2) → !(b2 && b3) → !(b3 && b4) → !(b4 && b0) →
      let toI (b : Bool) : Int := if b then 1 else 0
      toI b0 + toI b1 + toI b2 + toI b3 + toI b4 =
        toI (b0 || b1 || b2 || b3 || b4) +
        (toI (b0 && b2) + toI (b1 && b3) + toI (b2 && b4) + toI (b3 && b0) + toI (b4 && b1)) := by
  decide

private theorem gEquiv_refl {n : Nat} {G : Graph (Fin n)} {S : Fin n → Prop} (x : Fin n) :
    gEquivU G S x x := Or.inl rfl

private theorem gEquiv_symm {n : Nat} {G : Graph (Fin n)} {S : Fin n → Prop} {x y : Fin n}
    (h : gEquivU G S x y) : gEquivU G S y x := by
  rcases h with rfl | ⟨hna, hne⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨fun h => hna (G.symm h), fun u u' hu hu' hyu hxu' huu' => hne u' u hu' hu hxu' hyu (G.symm huu')⟩

private theorem gCW_symm {n : Nat} {G : Graph (Fin n)} {wI : Fin n → Int} {S : Fin n → Prop} (x y : Fin n) :
    gCW G wI S x y = gCW G wI S y x :=
  wtSet_congr wI fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩

private theorem gCU_symm {n : Nat} {G : Graph (Fin n)} {wI : Fin n → Int} {S : Fin n → Prop} (x y : Fin n) :
    gCU G wI S x y = gCU G wI S y x :=
  wtSet_congr wI fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩

private theorem gNonneg_of_pos_mul {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  rcases Int.le_total 0 x with hnn | hnp
  · exact hnn
  · rcases Int.lt_or_eq_of_le hnp with hlt | _
    · have := Int.mul_neg_of_pos_of_neg hc hlt; omega
    · omega

private theorem gLe_of_pos_mul {c x y : Int} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  have : 0 ≤ c * (y - x) := by grind
  have := gNonneg_of_pos_mul hc this
  omega

/-- Bundled core facts of a vertex-minimal counterexample `(G, wI, S, aI)` to `20 * W ≤ 133 * a`. -/
private structure Thm16Core {n : Nat} (G : Graph (Fin n)) (wI : Fin n → Int)
    (S : Fin n → Prop) (aI : Int) : Prop where
  hF : InClassF G
  hw_nn : ∀ v, 0 ≤ wI v
  hw_pos : ∀ v, S v → 0 < wI v
  ha_pos : 0 < aI
  ha_ind : ∀ I : Fin n → Prop, (∀ v, I v → S v) →
    (∀ u v, I u → I v → ¬ G.Adj u v) → wtSet wI I ≤ aI
  hWgt : 133 * aI < 20 * wtSet wI S
  hMasterC5 : ∀ c : Fin 5 → Fin n, IsC5 G c → (∀ i, S (c i)) →
    (gEps G wI S aI (c 0) + gEps G wI S aI (c 1) + gEps G wI S aI (c 2) +
     gEps G wI S aI (c 3) + gEps G wI S aI (c 4)) +
    (gCW G wI S (c 0) (c 2) + gCW G wI S (c 1) (c 3) + gCW G wI S (c 2) (c 4) +
     gCW G wI S (c 3) (c 0) + gCW G wI S (c 4) (c 1)) ≤ 7 * aI - wtSet wI S
  hWU_plus_WZ : wtSet wI (gInU G S) + wtSet wI (gInZ G S) = wtSet wI S
  hWZ_nn : 0 ≤ wtSet wI (gInZ G S)
  hWZ_le : 113 * wtSet wI (gInZ G S) ≤ 406 * aI
  hWU_pos : 0 < wtSet wI (gInU G S)
  heta_pos : 0 < 7 * aI - wtSet wI S
  heta_lt : 20 * (7 * aI - wtSet wI S) < 7 * aI
  heps_nn : ∀ x, 0 ≤ gEps G wI S aI x
  hU_eps_lt : ∀ v, gInU G S v → gEps G wI S aI v < 7 * aI - wtSet wI S
  hdU_plus_dZ : ∀ v, gDU G wI S v + gDZ G wI S v = aI - gEps G wI S aI v
  hE_nn : 0 ≤ gE G wI S aI
  hE_lt : gE G wI S aI < wtSet wI (gInU G S) * (7 * aI - wtSet wI S)
  hB_nn : 0 ≤ gB G wI S
  hA_eq : gA G wI S = wtSet wI (gInU G S) * aI - gE G wI S aI - gB G wI S
  hB_unc : 3390 * gB G wI S ≤ 600 * aI * wtSet wI (gInZ G S)
  hB_cpl : 3390 * gB G wI S ≤ 261 * aI * wtSet wI (gInZ G S) + 1130 * aI ^ 2
  hLemma2_com : ∀ x y, gInU G S x → gInU G S y → ¬ gEquivU G S x y → ¬ G.Adj x y →
    (∃ z, S z ∧ G.Adj x z ∧ G.Adj y z) →
    gCW G wI S x y < (7 * aI - wtSet wI S) - gEps G wI S aI x - gEps G wI S aI y
  hLemma2_all : ∀ x y, gInU G S x → gInU G S y → ¬ gEquivU G S x y →
    gCW G wI S x y < (7 * aI - wtSet wI S) - gEps G wI S aI x
  hZ_disj : ∀ x y, gInU G S x → gInU G S y → ¬ gEquivU G S x y → gCU G wI S x y = gCW G wI S x y
  hM_indep : ∀ v x y, gInU G S v → gMset G S v x → gMset G S v y → ¬ G.Adj x y
  hM_cW_lb : ∀ v x, gInU G S v → gMset G S v x → aI - gEps G wI S aI v - gEps G wI S aI x ≤ gCW G wI S v x
  hM_pt_cap : ∀ v u, gInU G S v → S u → G.Adj v u →
    113 * wtSet wI (fun y => gMset G S v y ∧ G.Adj u y) ≤ 20 * aI
  hM_cap_W : ∀ v, gInU G S v →
    113 * sumFinInt (fun y => if gMset G S v y then wI y * gCW G wI S v y else 0) ≤ 20 * aI * gDW G wI S v
  hM_cap_U : ∀ v, gInU G S v →
    113 * sumFinInt (fun y => if gMset G S v y then wI y * gCU G wI S v y else 0) ≤ 20 * aI * gDU G wI S v
  hM_cancel : ∀ y, gInU G S y →
    113 * sumFinInt (fun v => if gMset G S y v then wI v * ((7 * aI - wtSet wI S) - gEps G wI S aI v) else 0) ≤
    20 * aI * (7 * aI - wtSet wI S)

/-! ### Section 2: Part 1 — Theorem B, Lemma 6, and Zero-Transitivity Lemmas 1–3 -/

set_option maxHeartbeats 800000 in
private theorem thm16_build_core {n : Nat} (G : Graph (Fin n)) (hF : InClassF G)
    (w : Fin n → Nat) (S : Fin n → Prop) (a : Nat)
    (ha_ind : ∀ I : Fin n → Prop, (∀ v, I v → S v) →
      (∀ u v, I u → I v → ¬ G.Adj u v) → wtSet (fun v => (w v : Int)) I ≤ (a : Int))
    (hIH : ∀ (S' : Fin n → Prop), cardProp S' < cardProp S →
      ∀ (a' : Nat),
        (∀ I : Fin n → Prop, (∀ v, I v → S' v) →
          (∀ u v, I u → I v → ¬ G.Adj u v) → wtSet (fun v => (w v : Int)) I ≤ (a' : Int)) →
        20 * wtSet (fun v => (w v : Int)) S' ≤ 133 * (a' : Int))
    (hWgt : 133 * (a : Int) < 20 * wtSet (fun v => (w v : Int)) S) :
    Thm16Core G (fun v => (w v : Int)) S (a : Int) := by
  let wI : Fin n → Int := fun v => (w v : Int)
  let aI : Int := (a : Int)
  let W : Int := wtSet wI S
  change 133 * aI < 20 * W at hWgt
  have hw_nn : ∀ v, 0 ≤ wI v := fun v => Int.natCast_nonneg (w v)
  -- Strict positivity of aI and of wI v on S
  have ha_pos : 0 < aI := by
    by_cases ha0 : a = 0
    · have hW0 : W = 0 := by
        unfold W wtSet
        refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
        by_cases hv : S v
        · have hsing := ha_ind (fun u => u = v) (fun u hu => hu ▸ hv)
            (fun u1 u2 h1 h2 huv => by rw [h1, h2] at huv; exact G.loopless v huv)
          have hle : wI v ≤ wtSet wI (fun u => u = v) := by
            have h1 := sumFinInt_le_of_mem (f := fun u => if u = v then wI u else 0)
              (fun u => by by_cases h : u = v <;> simp [h, hw_nn]) v
            simp only [↓reduceIte] at h1
            exact Int.le_trans h1 (Int.le_of_eq (sumFinInt_congr fun u => by by_cases h : u = v <;> simp [h]))
          have hwv := hw_nn v
          have haI0 : aI = 0 := by dsimp only [aI]; omega
          have hw0 : wI v = 0 := by change wtSet wI (fun u => u = v) ≤ aI at hsing; omega
          simp [hv, hw0]
        · simp [hv]
      have haI0 : aI = 0 := by dsimp only [aI]; omega
      omega
    · dsimp only [aI]; omega
  have hw_pos : ∀ v, S v → 0 < wI v := by
    intro v hv
    by_cases h0 : w v = 0
    · let S' : Fin n → Prop := fun u => S u ∧ u ≠ v
      have hlt : cardProp S' < cardProp S :=
        cardProp_lt_of_sub_witness (fun u hu => hu.1) hv (fun h => h.2 rfl)
      have hih := hIH S' hlt a (fun I hIS' hIind => ha_ind I (fun u hu => (hIS' u hu).1) hIind)
      have hWeq : wtSet wI S' = W := by
        have hp := wtSet_partition wI S (fun u => u = v)
        have h1 : wtSet wI (fun u => S u ∧ u = v) = 0 := by
          unfold wtSet
          refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
          by_cases h : S u ∧ u = v
          · rcases h with ⟨_, rfl⟩; simp [wI, h0]
          · simp [h]
        change W = wtSet wI (fun u => S u ∧ u = v) + wtSet wI S' at hp
        omega
      change 20 * wtSet wI S' ≤ 133 * aI at hih
      omega
    · dsimp only [wI]; omega
  have hdW_le : ∀ x, gDW G wI S x ≤ aI := fun x =>
    ha_ind (fun u => S u ∧ G.Adj x u) (fun _ h => h.1)
      (fun _ _ hu hv huv => nbhd_indep hF.1 hu.2 hv.2 huv)
  have heps_nn : ∀ x, 0 ≤ gEps G wI S aI x := fun x => by dsimp only [gEps]; have := hdW_le x; omega
  have hcW_nn : ∀ x y, 0 ≤ gCW G wI S x y := fun _ _ => wtSet_nonneg hw_nn _
  -- Step 1: Master C5 identity
  have hMasterC5 : ∀ c : Fin 5 → Fin n, IsC5 G c → (∀ i, S (c i)) →
      (gEps G wI S aI (c 0) + gEps G wI S aI (c 1) + gEps G wI S aI (c 2) +
       gEps G wI S aI (c 3) + gEps G wI S aI (c 4)) +
      (gCW G wI S (c 0) (c 2) + gCW G wI S (c 1) (c 3) + gCW G wI S (c 2) (c 4) +
       gCW G wI S (c 3) (c 0) + gCW G wI S (c 4) (c 1)) ≤ 7 * aI - W := by
    intro c hc hSc
    have hcov : wtSet wI (fun u => S u ∧ ClosedNbhd G (WalkSet c) u) =
        wtSet wI (fun u => S u ∧ (G.Adj (c 0) u ∨ G.Adj (c 1) u ∨ G.Adj (c 2) u ∨ G.Adj (c 3) u ∨ G.Adj (c 4) u)) := by
      apply wtSet_congr; intro u
      constructor
      · rintro ⟨hSu, hnb⟩
        refine ⟨hSu, ?_⟩
        rcases hnb with ⟨i, rfl⟩ | ⟨a0, ⟨i, rfl⟩, hau⟩
        · match i with
          | ⟨0, _⟩ => exact Or.inr (Or.inl (G.symm (hc 0)))
          | ⟨1, _⟩ => exact Or.inl (hc 0)
          | ⟨2, _⟩ => exact Or.inr (Or.inl (hc 1))
          | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inl (hc 2)))
          | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl (hc 3))))
        · match i with
          | ⟨0, _⟩ => exact Or.inl (G.symm hau)
          | ⟨1, _⟩ => exact Or.inr (Or.inl (G.symm hau))
          | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl (G.symm hau)))
          | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl (G.symm hau))))
          | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (G.symm hau))))
      · rintro ⟨hSu, h | h | h | h | h⟩
        · exact ⟨hSu, Or.inr ⟨c 0, ⟨0, rfl⟩, G.symm h⟩⟩
        · exact ⟨hSu, Or.inr ⟨c 1, ⟨1, rfl⟩, G.symm h⟩⟩
        · exact ⟨hSu, Or.inr ⟨c 2, ⟨2, rfl⟩, G.symm h⟩⟩
        · exact ⟨hSu, Or.inr ⟨c 3, ⟨3, rfl⟩, G.symm h⟩⟩
        · exact ⟨hSu, Or.inr ⟨c 4, ⟨4, rfl⟩, G.symm h⟩⟩
    have hdc : gDW G wI S (c 0) + gDW G wI S (c 1) + gDW G wI S (c 2) + gDW G wI S (c 3) + gDW G wI S (c 4) =
        wtSet wI (fun u => S u ∧ ClosedNbhd G (WalkSet c) u) +
        (gCW G wI S (c 0) (c 2) + gCW G wI S (c 1) (c 3) + gCW G wI S (c 2) (c 4) +
         gCW G wI S (c 3) (c 0) + gCW G wI S (c 4) (c 1)) := by
      rw [hcov]
      dsimp only [gDW, gCW, wtSet]
      simp only [← sumFinInt_add]
      apply sumFinInt_congr; intro u
      by_cases hSu : S u
      · let b0 := decide (G.Adj (c 0) u)
        let b1 := decide (G.Adj (c 1) u)
        let b2 := decide (G.Adj (c 2) u)
        let b3 := decide (G.Adj (c 3) u)
        let b4 := decide (G.Adj (c 4) u)
        have hnc : ∀ i j : Fin 5, G.Adj (c i) (c j) → !(decide (G.Adj (c i) u) && decide (G.Adj (c j) u)) = true := by
          intro i j hij
          cases hi : decide (G.Adj (c i) u) <;> cases hj : decide (G.Adj (c j) u)
          · rfl
          · rfl
          · rfl
          · exfalso; exact hF.1 (c i) (c j) u hij (of_decide_eq_true hj) (of_decide_eq_true hi)
        have hbit := gC5_bit_double_count b0 b1 b2 b3 b4
          (hnc 0 1 (hc 0)) (hnc 1 2 (hc 1)) (hnc 2 3 (hc 2)) (hnc 3 4 (hc 3)) (hnc 4 0 (hc 4))
        have hmul := congrArg (· * wI u) hbit
        have hterm : ∀ (P : Prop) {inst : Decidable (S u ∧ P)},
            (@ite _ (S u ∧ P) inst (wI u) 0) = (if decide P then 1 else 0) * wI u := by
          intro P inst; by_cases hp : P <;> simp [hSu, hp]
        have hterm2 : ∀ (P Q : Prop) {inst : Decidable (S u ∧ P ∧ Q)},
            (@ite _ (S u ∧ P ∧ Q) inst (wI u) 0) = (if decide P && decide Q then 1 else 0) * wI u := by
          intro P Q inst; by_cases hp : P <;> by_cases hq : Q <;> simp [hSu, hp, hq]
        have hterm5 : ∀ {inst : Decidable (S u ∧ (G.Adj (c 0) u ∨ G.Adj (c 1) u ∨ G.Adj (c 2) u ∨ G.Adj (c 3) u ∨ G.Adj (c 4) u))},
            (@ite _ (S u ∧ (G.Adj (c 0) u ∨ G.Adj (c 1) u ∨ G.Adj (c 2) u ∨ G.Adj (c 3) u ∨ G.Adj (c 4) u)) inst (wI u) 0) =
            (if b0 || b1 || b2 || b3 || b4 then 1 else 0) * wI u := by
          intro inst
          by_cases h0 : G.Adj (c 0) u <;> by_cases h1 : G.Adj (c 1) u <;>
          by_cases h2 : G.Adj (c 2) u <;> by_cases h3 : G.Adj (c 3) u <;>
          by_cases h4 : G.Adj (c 4) u <;> simp [hSu, b0, b1, b2, b3, b4, h0, h1, h2, h3, h4]
        rw [hterm5, hterm2, hterm2, hterm2, hterm2, hterm2, hterm, hterm, hterm, hterm, hterm]
        dsimp only [b0, b1, b2, b3, b4] at hmul ⊢
        grind
      · simp [hSu]
    have hRest : wtSet wI (fun u => S u ∧ ¬ ClosedNbhd G (WalkSet c) u) ≤ 2 * aI := by
      obtain ⟨f, hfb, hfp⟩ := inClassF_rest_bipartite hF ⟨by decide, isC5_iff_isClosedWalk5.mp hc⟩
      have hcol2 : ColorableOn G (fun u => S u ∧ ¬ ClosedNbhd G (WalkSet c) u) 2 :=
        ⟨f, fun u hu => hfb u hu.2, fun u v hu hv huv => hfp u v hu.2 hv.2 huv⟩
      simpa using wtSet_le_of_colorableOn hw_nn hcol2 (fun I hI hIind =>
        ha_ind I (fun v hv => (hI v hv).1) hIind)
    have hpart := wtSet_partition wI S (ClosedNbhd G (WalkSet c))
    dsimp only [gEps]
    omega
  -- Step 2: Theorem B(1) (2-layer BFS deletion from z ∈ Z => 113 * dW z < 20 * aI)
  have hThmB1 : ∀ z, gInZ G S z → 113 * gDW G wI S z < 20 * aI := by
    intro z hZz
    let L1 (u : Fin n) : Prop := S u ∧ G.Adj z u
    let L2 (u : Fin n) : Prop := S u ∧ u ≠ z ∧ ¬ G.Adj z u ∧ ∃ x, L1 x ∧ G.Adj x u
    let L02 (u : Fin n) : Prop := u = z ∨ L2 u
    let Lge3 (u : Fin n) : Prop := S u ∧ ¬ L02 u ∧ ¬ L1 u
    have hL02_ind : ∀ u v, L02 u → L02 v → ¬ G.Adj u v := by
      intro u v hu hv huv
      rcases hu with rfl | ⟨hSu, huz, hnz_u, u', ⟨hSu', hzu'⟩, hu'u⟩ <;>
      rcases hv with rfl | ⟨hSv, hvz, hnz_v, v', ⟨hSv', hzv'⟩, hv'v⟩
      · exact G.loopless _ huv
      · exact hnz_v huv
      · exact hnz_u (G.symm huv)
      · by_cases heq : u' = v'
        · subst heq; exact hF.1 u' u v hu'u huv hv'v
        · let c : Fin 5 → Fin n := fun i =>
            match i.val with
            | 0 => z | 1 => u' | 2 => u | 3 => v | _ => v'
          have hc : IsC5 G c := gFin5_elim hzu' hu'u huv (G.symm hv'v) (G.symm hzv')
          have hSc : ∀ i, S (c i) := gFin5_elim hZz.1 hSu' hSu hSv hSv'
          exact hZz.2 ⟨hZz.1, c, hc, hSc, ⟨0, rfl⟩⟩
    have hL02_le : wtSet wI L02 ≤ aI := ha_ind L02 (fun u hu => hu.elim (fun h => h ▸ hZz.1) (fun h => h.1)) hL02_ind
    have hL1_ind : ∀ u v, L1 u → L1 v → ¬ G.Adj u v := fun _ _ h1 h2 huv => nbhd_indep hF.1 h1.2 h2.2 huv
    have hno_edge : ∀ u v, L1 u → Lge3 v → ¬ G.Adj u v := by
      intro u v h1 hv huv
      by_cases hvz : v = z
      · exact hv.2.1 (Or.inl hvz)
      · by_cases hzv : G.Adj z v
        · exact hv.2.2 ⟨hv.1, hzv⟩
        · exact hv.2.1 (Or.inr ⟨hv.1, hvz, hzv, u, h1, huv⟩)
    have hlt : cardProp Lge3 < cardProp S :=
      cardProp_lt_of_sub_witness (fun _ h => h.1) hZz.1 (fun h => h.2.1 (Or.inl rfl))
    have hd_nn : 0 ≤ gDW G wI S z := wtSet_nonneg hw_nn _
    have hd_le := hdW_le z
    have hsub_cast : ((a - Int.toNat (gDW G wI S z) : Nat) : Int) = aI - gDW G wI S z := by
      have : Int.toNat (gDW G wI S z) ≤ a := by omega
      omega
    have hih := hIH Lge3 hlt (a - Int.toNat (gDW G wI S z)) (fun I hI hIind => by
      rw [hsub_cast]
      have hdisj : ∀ u, ¬ (L1 u ∧ I u) := fun u ⟨h1, h2⟩ => (hI u h2).2.2 h1
      have hindU : wtSet wI (fun u => L1 u ∨ I u) ≤ aI := by
        apply ha_ind _ (fun u hu => hu.elim (fun h => h.1) (fun h => (hI u h).1))
        intro u v hu hv huv
        rcases hu with h1 | h1 <;> rcases hv with h2 | h2
        · exact hL1_ind u v h1 h2 huv
        · exact hno_edge u v h1 (hI v h2) huv
        · exact hno_edge v u h2 (hI u h1) (G.symm huv)
        · exact hIind u v h1 h2 huv
      rw [wtSet_union_disjoint wI hdisj] at hindU
      change wtSet wI I ≤ aI - wtSet wI L1
      omega)
    rw [hsub_cast] at hih
    have hdisj01 : ∀ u, ¬ (L02 u ∧ L1 u) := by
      intro u ⟨h02, _, hzu⟩
      rcases h02 with rfl | ⟨_, _, hnz, _⟩
      · exact G.loopless _ hzu
      · exact hnz hzu
    have hpart : W = wtSet wI L02 + gDW G wI S z + wtSet wI Lge3 := by
      have hp := wtSet_partition wI S (fun u => L02 u ∨ L1 u)
      have h1 : wtSet wI (fun u => S u ∧ (L02 u ∨ L1 u)) = wtSet wI L02 + gDW G wI S z := by
        rw [wtSet_congr wI (Q := fun u => L02 u ∨ L1 u) (fun u =>
          ⟨fun h => h.2, fun h => ⟨h.elim (fun h0 => h0.elim (fun he => he ▸ hZz.1) (fun h2 => h2.1)) (fun h1 => h1.1), h⟩⟩)]
        exact wtSet_union_disjoint wI hdisj01
      have h2 : wtSet wI (fun u => S u ∧ ¬ (L02 u ∨ L1 u)) = wtSet wI Lge3 :=
        wtSet_congr wI fun u =>
          ⟨fun ⟨hs, h⟩ => ⟨hs, fun h0 => h (Or.inl h0), fun h1 => h (Or.inr h1)⟩,
           fun ⟨hs, h0, h1⟩ => ⟨hs, fun h => h.elim h0 h1⟩⟩
      change W = wtSet wI (fun u => S u ∧ (L02 u ∨ L1 u)) + wtSet wI (fun u => S u ∧ ¬ (L02 u ∨ L1 u)) at hp
      omega
    change 20 * wtSet wI Lge3 ≤ 133 * (aI - gDW G wI S z) at hih
    omega
  -- Step 3: Theorem B(2) (113 * W_Z <= 406 * aI) via OddGirthFractional.theoremB2_WZ_cap
  let W_U := wtSet wI (gInU G S)
  let W_Z := wtSet wI (gInZ G S)
  have hWU_plus_WZ : W_U + W_Z = W := by
    have hp := wtSet_partition wI S (gInU G S)
    have h1 : wtSet wI (fun v => S v ∧ gInU G S v) = W_U :=
      wtSet_congr wI fun _ => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    change W = wtSet wI (fun v => S v ∧ gInU G S v) + W_Z at hp
    omega
  have hWZ_nn : 0 ≤ W_Z := wtSet_nonneg hw_nn _
  have hnoC5_Z : ∀ c : Fin 5 → Fin n, IsC5 G c → (∀ i, gInZ G S (c i)) → False := fun c hc hZc =>
    (hZc 0).2 ⟨(hZc 0).1, c, hc, fun i => (hZc i).1, ⟨0, rfl⟩⟩
  have hWZ_le : 113 * W_Z ≤ 406 * aI :=
    theoremB2_WZ_cap G hF (gInZ G S) wI hw_nn aI (Int.le_of_lt ha_pos)
      (fun I hI hIind => ha_ind I (fun v hv => (hI v hv).1) hIind)
      hnoC5_Z
      (fun z hz => by
        have hsub : wtSet wI (fun u => gInZ G S u ∧ G.Adj z u) ≤ gDW G wI S z :=
          wtSet_mono hw_nn fun _ h => ⟨h.1.1, h.2⟩
        have hlt := hThmB1 z hz
        omega)
  have hWU_pos : 0 < W_U := by omega
  let eta := 7 * aI - W
  have heta_lt : 20 * eta < 7 * aI := by dsimp only [eta]; omega
  have hU_nonempty : ∃ v, gInU G S v := by
    apply Classical.byContradiction; intro hno
    have h0 : W_U = 0 := by
      unfold W_U wtSet
      refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
      have : ¬ gInU G S v := fun hv => hno ⟨v, hv⟩
      simp [this]
    omega
  have hU_eps_lt : ∀ v, gInU G S v → gEps G wI S aI v < eta := by
    intro v ⟨_, c, hc, hSc, ⟨k, hvk⟩⟩
    subst hvk
    have hm := hMasterC5 c hc hSc
    have hpos : 0 < gCW G wI S (c 0) (c 2) :=
      wtSet_pos_of_mem hw_nn ⟨hSc 1, hc 0, G.symm (hc 1)⟩ (hw_pos (c 1) (hSc 1))
    have h0 := heps_nn (c 0); have h1 := heps_nn (c 1); have h2 := heps_nn (c 2)
    have h3 := heps_nn (c 3); have h4 := heps_nn (c 4)
    have c1 := hcW_nn (c 1) (c 3); have c2 := hcW_nn (c 2) (c 4)
    have c3 := hcW_nn (c 3) (c 0); have c4 := hcW_nn (c 4) (c 1)
    refine gFin5_elim (P := fun j => gEps G wI S aI (c j) < eta) ?_ ?_ ?_ ?_ ?_ k <;> (dsimp only [eta]; omega)
  have heta_pos : 0 < eta := by
    obtain ⟨v0, hv0⟩ := hU_nonempty
    have := hU_eps_lt v0 hv0; have := heps_nn v0; omega
  -- Step 4: dU + dZ, A, B, E, and Lemma 6 (uncoupled + coupled B caps)
  have hdU_plus_dZ : ∀ v, gDU G wI S v + gDZ G wI S v = aI - gEps G wI S aI v := by
    intro v
    have hp := wtSet_partition wI (fun u => S u ∧ G.Adj v u) (gInU G S)
    have h1 : wtSet wI (fun u => (S u ∧ G.Adj v u) ∧ gInU G S u) = gDU G wI S v :=
      wtSet_congr wI fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩
    have h2 : wtSet wI (fun u => (S u ∧ G.Adj v u) ∧ ¬ gInU G S u) = gDZ G wI S v :=
      wtSet_congr wI fun _ => ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    dsimp only [gEps, gDW]; omega
  have hE_nn : 0 ≤ gE G wI S aI := sumFinInt_nonneg fun v => by
    by_cases h : gInU G S v
    · simp only [h, ↓reduceIte]; exact Int.mul_nonneg (hw_nn v) (heps_nn v)
    · simp [h]
  have hB_nn : 0 ≤ gB G wI S := sumFinInt_nonneg fun v => by
    by_cases h : gInU G S v
    · simp only [h, ↓reduceIte]; exact Int.mul_nonneg (hw_nn v) (wtSet_nonneg hw_nn _)
    · simp [h]
  have hE_lt : gE G wI S aI < W_U * eta := by
    have hrhs : W_U * eta = sumFinInt (fun v => if gInU G S v then wI v * eta else 0) := by
      dsimp only [W_U, wtSet]; rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]
    rw [hrhs]
    obtain ⟨v0, hv0⟩ := hU_nonempty
    apply sumFinInt_lt_of_le_and_lt
    · intro v
      by_cases h : gInU G S v
      · simp only [h, ↓reduceIte]; exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (hU_eps_lt v h)) (hw_nn v)
      · simp [h]
    · refine ⟨v0, ?_⟩; simp only [hv0, ↓reduceIte]
      exact Int.mul_lt_mul_of_pos_left (hU_eps_lt v0 hv0) (hw_pos v0 hv0.1)
  have hA_eq : gA G wI S = W_U * aI - gE G wI S aI - gB G wI S := by
    have h1 : W_U * aI = sumFinInt (fun v => if gInU G S v then wI v * aI else 0) := by
      dsimp only [W_U, wtSet]; rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]
    dsimp only [gA, gE, gB]; rw [h1, ← sumFinInt_sub, ← sumFinInt_sub]
    apply sumFinInt_congr; intro v
    by_cases h : gInU G S v
    · simp only [h, ↓reduceIte]; have hd := hdU_plus_dZ v; grind
    · simp [h]
  have hB_swap : gB G wI S = sumFinInt (fun z => if gInZ G S z then wI z * gDU G wI S z else 0) := by
    have hL : gB G wI S = sumFinInt (fun v => sumFinInt (fun z =>
        if gInU G S v ∧ gInZ G S z ∧ G.Adj v z then wI v * wI z else 0)) := by
      apply sumFinInt_congr; intro v
      by_cases hv : gInU G S v
      · simp only [hv, ↓reduceIte, gDZ, wtSet, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro z
        by_cases hz : gInZ G S z <;> by_cases ha' : G.Adj v z <;> simp [hz, ha']
      · simp only [hv, ↓reduceIte]; symm
        refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero; simp
    have hR : sumFinInt (fun z => if gInZ G S z then wI z * gDU G wI S z else 0) =
        sumFinInt (fun z => sumFinInt (fun v =>
          if gInU G S v ∧ gInZ G S z ∧ G.Adj v z then wI v * wI z else 0)) := by
      apply sumFinInt_congr; intro z
      by_cases hz : gInZ G S z
      · simp only [hz, ↓reduceIte, gDU, wtSet, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro v
        by_cases hv : gInU G S v <;> by_cases ha' : G.Adj v z
        · have hsym : G.Adj z v := G.symm ha'; simp [hv, ha', hsym, Int.mul_comm]
        · have hsym : ¬ G.Adj z v := fun h => ha' (G.symm h); simp [hv, ha', hsym]
        · simp [hv, ha']
        · simp [hv, ha']
      · simp only [hz, ↓reduceIte]; symm
        refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero; simp
    rw [hL, hR, sumFinInt_comm]
  let EZ : Int := sumFinInt (fun z => if gInZ G S z then wI z * gDZ G wI S z else 0)
  have hEZ_plus_B : 113 * (EZ + gB G wI S) ≤ 20 * aI * W_Z := by
    have hsum : EZ + gB G wI S = sumFinInt (fun z => if gInZ G S z then wI z * gDW G wI S z else 0) := by
      rw [hB_swap]; dsimp only [EZ]; rw [← sumFinInt_add]
      apply sumFinInt_congr; intro z
      by_cases hz : gInZ G S z
      · simp only [hz, ↓reduceIte]
        have hd := hdU_plus_dZ z; dsimp only [gEps] at hd; grind
      · simp [hz]
    rw [hsum, ← sumFinInt_mul_left]
    have hrhs : 20 * aI * W_Z = sumFinInt (fun z => if gInZ G S z then wI z * (20 * aI) else 0) := by
      dsimp only [W_Z, wtSet]; rw [← sumFinInt_mul_left]
      apply sumFinInt_congr; intro z; by_cases hz : gInZ G S z <;> simp [hz, Int.mul_comm]
    rw [hrhs]
    apply sumFinInt_le; intro z
    by_cases hz : gInZ G S z
    · simp only [hz, ↓reduceIte]
      have hlt := hThmB1 z hz
      have hm := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) (hw_nn z)
      grind
    · simp [hz]
  have hEZ_nn : 0 ≤ EZ := sumFinInt_nonneg fun z => by
    by_cases hz : gInZ G S z
    · simp only [hz, ↓reduceIte]; exact Int.mul_nonneg (hw_nn z) (wtSet_nonneg hw_nn _)
    · simp [hz]
  have hB_unc : 3390 * gB G wI S ≤ 600 * aI * W_Z := by
    have h600 : 600 * aI * W_Z = 30 * (20 * aI * W_Z) := by grind
    omega
  -- Lemma 6 coupled cap via Z_hi / Z_lo split + lemma6_Zlo_cap
  have hB_cpl : 3390 * gB G wI S ≤ 261 * aI * W_Z + 1130 * aI ^ 2 := by
    let Zhi (z : Fin n) : Prop := gInZ G S z ∧ aI < 10 * gDZ G wI S z
    let Zlo (z : Fin n) : Prop := gInZ G S z ∧ 10 * gDZ G wI S z ≤ aI
    have hZpart : W_Z = wtSet wI Zhi + wtSet wI Zlo := by
      have hp := wtSet_partition wI (gInZ G S) (fun z => aI < 10 * gDZ G wI S z)
      have h1 : wtSet wI (fun z => gInZ G S z ∧ ¬ (aI < 10 * gDZ G wI S z)) = wtSet wI Zlo :=
        wtSet_congr wI fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      change W_Z = wtSet wI Zhi + wtSet wI (fun z => gInZ G S z ∧ ¬ (aI < 10 * gDZ G wI S z)) at hp
      omega
    have hZhi_le : aI * wtSet wI Zhi ≤ 10 * EZ := by
      have hL : aI * wtSet wI Zhi = sumFinInt (fun z => if Zhi z then wI z * aI else 0) := by
        unfold wtSet; rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro z; by_cases h : Zhi z <;> simp [h, Int.mul_comm]
      have hR : 10 * EZ = sumFinInt (fun z => if gInZ G S z then wI z * (10 * gDZ G wI S z) else 0) := by
        dsimp only [EZ]; rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro z; by_cases h : gInZ G S z <;> simp [h]; grind
      rw [hL, hR]
      apply sumFinInt_le; intro z
      by_cases h : Zhi z
      · simp only [h, h.1, ↓reduceIte]
        exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h.2) (hw_nn z)
      · simp only [h, ↓reduceIte]
        by_cases hz : gInZ G S z
        · simp only [hz, ↓reduceIte]
          exact Int.mul_nonneg (hw_nn z) (Int.mul_nonneg (by decide) (wtSet_nonneg hw_nn _))
        · simp [hz]
    have hZlo_le : 3 * wtSet wI Zlo ≤ 10 * aI :=
      lemma6_Zlo_cap G hF Zlo wI hw_nn aI (Int.le_of_lt ha_pos)
        (fun I hI hIind => ha_ind I (fun v hv => (hI v hv).1.1) hIind)
        (fun c hc hZc => hnoC5_Z c hc (fun i => (hZc i).1))
        (fun z hz => by
          have hsub : wtSet wI (fun u => Zlo u ∧ G.Adj z u) ≤ gDZ G wI S z :=
            wtSet_mono hw_nn fun _ h => ⟨h.1.1, h.2⟩
          have := hz.2; omega)
    have h1 : 3 * aI * wtSet wI Zlo ≤ 10 * aI ^ 2 := by
      have hm := Int.mul_le_mul_of_nonneg_left hZlo_le (Int.le_of_lt ha_pos)
      grind
    have h2 : 3 * aI * W_Z ≤ 10 * aI ^ 2 + 30 * EZ := by
      have hmul : 3 * aI * W_Z = 3 * (aI * wtSet wI Zhi) + 3 * aI * wtSet wI Zlo := by rw [hZpart]; grind
      omega
    have h3390 : 3390 * gB G wI S + 3390 * EZ ≤ 600 * aI * W_Z := by
      have h600 : 600 * aI * W_Z = 30 * (20 * aI * W_Z) := by grind
      omega
    have h339 : 339 * aI * W_Z ≤ 1130 * aI ^ 2 + 3390 * EZ := by
      have h113 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 113)
      grind
    have hsub : 600 * aI * W_Z - 339 * aI * W_Z = 261 * aI * W_Z := by grind
    omega
  -- Step 5: Lemma 2 & Lemma 3 (Zero Transitivity!)
  have hLemma2_com : ∀ x y, gInU G S x → gInU G S y → ¬ gEquivU G S x y → ¬ G.Adj x y →
      (∃ z, S z ∧ G.Adj x z ∧ G.Adj y z) →
      gCW G wI S x y < eta - gEps G wI S aI x - gEps G wI S aI y := by
    intro x y hUx hUy hneq hna ⟨z, hSz, hxz, hyz⟩
    have hex_edge : ∃ u u', S u ∧ S u' ∧ G.Adj x u ∧ G.Adj y u' ∧ G.Adj u u' := by
      apply Classical.byContradiction; intro hno
      apply hneq; right; refine ⟨hna, fun u u' hu hu' hxu hyu' huu' => hno ⟨u, u', hu, hu', hxu, hyu', huu'⟩⟩
    obtain ⟨u, u', hSu, hSu', hxu, hyu', huu'⟩ := hex_edge
    let c : Fin 5 → Fin n := fun i => match i.val with | 0 => x | 1 => z | 2 => y | 3 => u' | _ => u
    have hc : IsC5 G c := gFin5_elim hxz (G.symm hyz) hyu' (G.symm huu') (G.symm hxu)
    have hSc : ∀ i, S (c i) := gFin5_elim hUx.1 hSz hUy.1 hSu' hSu
    have hm := hMasterC5 c hc hSc
    have hcx_pos : 0 < gCW G wI S u z :=
      wtSet_pos_of_mem hw_nn ⟨hUx.1, G.symm hxu, G.symm hxz⟩ (hw_pos x hUx.1)
    have he1 := heps_nn z; have he3 := heps_nn u'; have he4 := heps_nn u
    have hc1 := hcW_nn z u'; have hc2 := hcW_nn y u; have hc3 := hcW_nn u' x
    change (gEps G wI S aI x + gEps G wI S aI z + gEps G wI S aI y + gEps G wI S aI u' + gEps G wI S aI u) +
      (gCW G wI S x y + gCW G wI S z u' + gCW G wI S y u + gCW G wI S u' x + gCW G wI S u z) ≤ eta at hm
    omega
  have hLemma2_all : ∀ x y, gInU G S x → gInU G S y → ¬ gEquivU G S x y →
      gCW G wI S x y < eta - gEps G wI S aI x := by
    intro x y hUx hUy hneq
    by_cases hadj : G.Adj x y
    · have h0 : gCW G wI S x y = 0 := by
        unfold gCW wtSet
        refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
        by_cases h : S u ∧ G.Adj x u ∧ G.Adj y u
        · exact (hF.1 x y u hadj h.2.2 h.2.1).elim
        · simp [h]
      have := hU_eps_lt x hUx; omega
    · by_cases hcom : ∃ z, S z ∧ G.Adj x z ∧ G.Adj y z
      · have h1 := hLemma2_com x y hUx hUy hneq hadj hcom
        have h2 := heps_nn y; omega
      · have h0 : gCW G wI S x y = 0 := by
          unfold gCW wtSet
          refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
          have : ¬ (S u ∧ G.Adj x u ∧ G.Adj y u) := fun h => hcom ⟨u, h⟩
          simp [this]
        have := hU_eps_lt x hUx; omega
  -- Lemma 3(1): Pairwise-≈ clique cap (113 * wtSet I < 20 * aI)
  have hPairCliqueCap : ∀ (I : Fin n → Prop), (∀ x, I x → S x) →
      (∀ x y, I x → I y → gEquivU G S x y) → (∃ v0, I v0) →
      113 * wtSet wI I < 20 * aI := by
    intro I hIS hIeq ⟨v0, hv0⟩
    let NI (u : Fin n) : Prop := S u ∧ ∃ x, I x ∧ G.Adj x u
    have hI_ind : ∀ u v, I u → I v → ¬ G.Adj u v := by
      intro u v hu hv huv
      rcases hIeq u v hu hv with rfl | ⟨hna, _⟩
      · exact G.loopless u huv
      · exact hna huv
    have hNI_ind : ∀ u v, NI u → NI v → ¬ G.Adj u v := by
      intro u v ⟨hsu, x, hIx, hxu⟩ ⟨hsv, y, hIy, hyv⟩ huv
      rcases hIeq x y hIx hIy with rfl | ⟨_, hne⟩
      · exact nbhd_indep hF.1 hxu hyv huv
      · exact hne u v hsu hsv hxu hyv huv
    have hdisj : ∀ u, ¬ (I u ∧ NI u) := fun u ⟨hIu, _, x, hIx, hxu⟩ => hI_ind x u hIx hIu hxu
    have hI_le : wtSet wI I ≤ aI := ha_ind I hIS hI_ind
    have hNI_le : wtSet wI NI ≤ aI := ha_ind NI (fun _ h => h.1) hNI_ind
    let S' (u : Fin n) : Prop := S u ∧ ¬ I u ∧ ¬ NI u
    have hlt : cardProp S' < cardProp S :=
      cardProp_lt_of_sub_witness (fun _ h => h.1) (hIS v0 hv0) (fun h => h.2.1 hv0)
    have hI_nn : 0 ≤ wtSet wI I := wtSet_nonneg hw_nn I
    have hsub_cast : ((a - Int.toNat (wtSet wI I) : Nat) : Int) = aI - wtSet wI I := by
      have : Int.toNat (wtSet wI I) ≤ a := by omega
      omega
    have hih := hIH S' hlt (a - Int.toNat (wtSet wI I)) (fun J hJS' hJind => by
      rw [hsub_cast]
      have hIJ_disj : ∀ u, ¬ (I u ∧ J u) := fun u ⟨hIu, hJu⟩ => (hJS' u hJu).2.1 hIu
      have hIJ_ind : wtSet wI (fun u => I u ∨ J u) ≤ aI := by
        apply ha_ind _ (fun u hu => hu.elim (hIS u) (fun h => (hJS' u h).1))
        intro u v hu hv huv
        rcases hu with h1 | h1 <;> rcases hv with h2 | h2
        · exact hI_ind u v h1 h2 huv
        · exact (hJS' v h2).2.2 ⟨(hJS' v h2).1, u, h1, huv⟩
        · exact (hJS' u h1).2.2 ⟨(hJS' u h1).1, v, h2, G.symm huv⟩
        · exact hJind u v h1 h2 huv
      rw [wtSet_union_disjoint wI hIJ_disj] at hIJ_ind
      change wtSet wI J ≤ aI - wtSet wI I
      omega)
    rw [hsub_cast] at hih
    have hWS' : W - wtSet wI I - wtSet wI NI = wtSet wI S' := by
      have h1 : wtSet wI (fun u => I u ∨ NI u) = wtSet wI I + wtSet wI NI := wtSet_union_disjoint wI hdisj
      have hp := wtSet_partition wI S (fun u => I u ∨ NI u)
      have h2 : wtSet wI (fun u => S u ∧ (I u ∨ NI u)) = wtSet wI (fun u => I u ∨ NI u) :=
        wtSet_congr wI fun u => ⟨fun h => h.2, fun h => ⟨h.elim (hIS u) (fun h' => h'.1), h⟩⟩
      have h3 : wtSet wI (fun u => S u ∧ ¬ (I u ∨ NI u)) = wtSet wI S' :=
        wtSet_congr wI fun _ =>
          ⟨fun ⟨hs, h⟩ => ⟨hs, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩,
           fun ⟨hs, h1, h2⟩ => ⟨hs, fun h => h.elim h1 h2⟩⟩
      change W = wtSet wI (fun u => S u ∧ (I u ∨ NI u)) + wtSet wI (fun u => S u ∧ ¬ (I u ∨ NI u)) at hp
      omega
    change 20 * wtSet wI S' ≤ 133 * (aI - wtSet wI I) at hih
    omega
  -- Lemma 3(1b): Z-disjointness => cU x y = cW x y for x ≠≈ y in U
  have hZ_single : ∀ z x y, gInZ G S z → gInU G S x → gInU G S y → G.Adj z x → G.Adj z y → gEquivU G S x y := by
    intro z x y hZz hUx hUy hzx hzy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · apply Classical.byContradiction; intro hneq
      have hna : ¬ G.Adj x y := nbhd_indep hF.1 hzx hzy
      have hex_edge : ∃ u u', S u ∧ S u' ∧ G.Adj x u ∧ G.Adj y u' ∧ G.Adj u u' := by
        apply Classical.byContradiction; intro hno
        apply hneq; right; refine ⟨hna, fun u u' hu hu' hxu hyu' huu' => hno ⟨u, u', hu, hu', hxu, hyu', huu'⟩⟩
      obtain ⟨u, u', hSu, hSu', hxu, hyu', huu'⟩ := hex_edge
      let c : Fin 5 → Fin n := fun i => match i.val with | 0 => z | 1 => x | 2 => u | 3 => u' | _ => y
      have hc : IsC5 G c := gFin5_elim hzx hxu huu' (G.symm hyu') (G.symm hzy)
      have hSc : ∀ i, S (c i) := gFin5_elim hZz.1 hUx.1 hSu hSu' hUy.1
      exact hZz.2 ⟨hZz.1, c, hc, hSc, ⟨0, rfl⟩⟩
  have hZ_disj : ∀ x y, gInU G S x → gInU G S y → ¬ gEquivU G S x y → gCU G wI S x y = gCW G wI S x y := by
    intro x y hUx hUy hneq
    apply wtSet_congr; intro u
    constructor
    · rintro ⟨hUu, h1, h2⟩; exact ⟨hUu.1, h1, h2⟩
    · rintro ⟨hSu, h1, h2⟩
      by_cases hUu : gInU G S u
      · exact ⟨hUu, h1, h2⟩
      · exact (hneq (hZ_single u x y ⟨hSu, hUu⟩ hUx hUy (G.symm h1) (G.symm h2))).elim
  -- Lemma 3(2): M(v) common-neighbor lower bound, independence, and disjoint neighborhoods
  have hM_cW_lb : ∀ v x, gInU G S v → gMset G S v x → aI - gEps G wI S aI v - gEps G wI S aI x ≤ gCW G wI S v x := by
    intro v x _ ⟨_, hvx⟩
    have hind : wtSet wI (fun u => S u ∧ (G.Adj v u ∨ G.Adj x u)) ≤ aI := by
      apply ha_ind _ (fun _ h => h.1)
      intro u1 u2 ⟨hs1, h1⟩ ⟨hs2, h2⟩ hu12
      rcases hvx with rfl | ⟨_, hne⟩
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact nbhd_indep hF.1 h1 h2 hu12
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact nbhd_indep hF.1 h1 h2 hu12
        · exact hne u1 u2 hs1 hs2 h1 h2 hu12
        · exact hne u2 u1 hs2 hs1 h2 h1 (G.symm hu12)
        · exact nbhd_indep hF.1 h1 h2 hu12
    have huni := wtSet_union_add_inter wI (fun u => S u ∧ G.Adj v u) (fun u => S u ∧ G.Adj x u)
    have h1 : wtSet wI (fun u => (S u ∧ G.Adj v u) ∨ (S u ∧ G.Adj x u)) =
        wtSet wI (fun u => S u ∧ (G.Adj v u ∨ G.Adj x u)) :=
      wtSet_congr wI fun _ =>
        ⟨fun h => h.elim (fun ⟨hs, h1⟩ => ⟨hs, Or.inl h1⟩) (fun ⟨hs, h2⟩ => ⟨hs, Or.inr h2⟩),
         fun ⟨hs, h⟩ => h.elim (fun h1 => Or.inl ⟨hs, h1⟩) (fun h2 => Or.inr ⟨hs, h2⟩)⟩
    have h2 : wtSet wI (fun u => (S u ∧ G.Adj v u) ∧ (S u ∧ G.Adj x u)) = gCW G wI S v x :=
      wtSet_congr wI fun _ => ⟨fun ⟨⟨hs, h1⟩, ⟨_, h2⟩⟩ => ⟨hs, h1, h2⟩, fun ⟨hs, h1, h2⟩ => ⟨⟨hs, h1⟩, ⟨hs, h2⟩⟩⟩
    dsimp only [gEps, gDW] at *; omega
  have hM_indep : ∀ v x y, gInU G S v → gMset G S v x → gMset G S v y → ¬ G.Adj x y := by
    intro v x y hUv hMx hMy hxy
    have hcx := hM_cW_lb v x hUv hMx
    have hcy := hM_cW_lb v y hUv hMy
    have hev := hU_eps_lt v hUv; have hex := hU_eps_lt x hMx.1; have hey := hU_eps_lt y hMy.1
    have hcom_x : ∃ a1, S a1 ∧ G.Adj v a1 ∧ G.Adj x a1 := by
      apply Classical.byContradiction; intro hno
      have h0 : gCW G wI S v x = 0 := by
        unfold gCW wtSet; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
        have : ¬ (S u ∧ G.Adj v u ∧ G.Adj x u) := fun h => hno ⟨u, h⟩; simp [this]
      omega
    have hcom_y : ∃ b1, S b1 ∧ G.Adj v b1 ∧ G.Adj y b1 := by
      apply Classical.byContradiction; intro hno
      have h0 : gCW G wI S v y = 0 := by
        unfold gCW wtSet; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
        have : ¬ (S u ∧ G.Adj v u ∧ G.Adj y u) := fun h => hno ⟨u, h⟩; simp [this]
      omega
    obtain ⟨a1, hSa1, hva1, hxa1⟩ := hcom_x
    obtain ⟨b1, hSb1, hvb1, hyb1⟩ := hcom_y
    let c : Fin 5 → Fin n := fun i => match i.val with | 0 => v | 1 => a1 | 2 => x | 3 => y | _ => b1
    have hc : IsC5 G c := gFin5_elim hva1 (G.symm hxa1) hxy hyb1 (G.symm hvb1)
    have hSc : ∀ i, S (c i) := gFin5_elim hUv.1 hSa1 hMx.1.1 hMy.1.1 hSb1
    have hm := hMasterC5 c hc hSc
    have hcy_s : gCW G wI S y v = gCW G wI S v y := gCW_symm y v
    have he1 := heps_nn a1; have he4 := heps_nn b1
    have hc1 := hcW_nn a1 y; have hc2 := hcW_nn x b1; have hc4 := hcW_nn b1 a1
    change (gEps G wI S aI v + gEps G wI S aI a1 + gEps G wI S aI x + gEps G wI S aI y + gEps G wI S aI b1) +
      (gCW G wI S v x + gCW G wI S a1 y + gCW G wI S x b1 + gCW G wI S y v + gCW G wI S b1 a1) ≤ eta at hm
    dsimp only [eta] at hm hcx hcy hev hex hey heta_lt ⊢
    omega
  have hM_disj_nbhd : ∀ v x y, gInU G S v → gMset G S v x → gMset G S v y → ¬ gEquivU G S x y →
      ∀ u, S u → G.Adj x u → G.Adj y u → False := by
    intro v x y hUv hMx hMy hneq u hSu hxu hyu
    have hna : ¬ G.Adj x y := hM_indep v x y hUv hMx hMy
    have hlt := hLemma2_com x y hMx.1 hMy.1 hneq hna ⟨u, hSu, hxu, hyu⟩
    have hcx := hM_cW_lb v x hUv hMx
    have hcy := hM_cW_lb v y hUv hMy
    -- Inclusion-exclusion inside N_S(v): c(v,x) + c(v,y) <= dW v + c(x,y)
    have hie : gCW G wI S v x + gCW G wI S v y ≤ gDW G wI S v + gCW G wI S x y := by
      dsimp only [gCW, gDW, wtSet]
      rw [← sumFinInt_add, ← sumFinInt_add]
      apply sumFinInt_le; intro z
      by_cases hs : S z <;> by_cases hv : G.Adj v z <;> by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;>
        simp [hs, hv, hx, hy] <;> have := hw_nn z <;> omega
    have hev := hU_eps_lt v hUv
    dsimp only [gEps] at hlt hcx hcy hev ⊢
    omega
  -- Lemma 3(3): Common-neighbor clique cap
  have hM_pt_cap : ∀ v u, gInU G S v → S u → G.Adj v u →
      113 * wtSet wI (fun y => gMset G S v y ∧ G.Adj u y) ≤ 20 * aI := by
    intro v u hUv hSu hvu
    by_cases hex : ∃ y0, gMset G S v y0 ∧ G.Adj u y0
    · have hlt := hPairCliqueCap (fun y => gMset G S v y ∧ G.Adj u y)
        (fun y hy => hy.1.1.1)
        (fun x y hx hy => Classical.byContradiction fun hneq =>
          hM_disj_nbhd v x y hUv hx.1 hy.1 hneq u hSu (G.symm hx.2) (G.symm hy.2))
        hex
      omega
    · have h0 : wtSet wI (fun y => gMset G S v y ∧ G.Adj u y) = 0 := by
        unfold wtSet; refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
        have : ¬ (gMset G S v y ∧ G.Adj u y) := fun h => hex ⟨y, h⟩; simp [this]
      omega
  have hM_cap_gen : ∀ (P : Fin n → Prop), (∀ u, P u → S u) →
      ∀ v, gInU G S v →
        113 * sumFinInt (fun y => if gMset G S v y then wI y * wtSet wI (fun u => P u ∧ G.Adj v u ∧ G.Adj y u) else 0) ≤
        20 * aI * wtSet wI (fun u => P u ∧ G.Adj v u) := by
    intro P hPS v hUv
    have hswap : sumFinInt (fun y => if gMset G S v y then wI y * wtSet wI (fun u => P u ∧ G.Adj v u ∧ G.Adj y u) else 0) =
        sumFinInt (fun u => if P u ∧ G.Adj v u then wI u * wtSet wI (fun y => gMset G S v y ∧ G.Adj u y) else 0) := by
      have hL : sumFinInt (fun y => if gMset G S v y then wI y * wtSet wI (fun u => P u ∧ G.Adj v u ∧ G.Adj y u) else 0) =
          sumFinInt (fun y => sumFinInt (fun u =>
            if gMset G S v y ∧ P u ∧ G.Adj v u ∧ G.Adj y u then wI y * wI u else 0)) := by
        apply sumFinInt_congr; intro y
        by_cases hy : gMset G S v y
        · simp only [hy, ↓reduceIte, wtSet, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro u
          by_cases hpu : P u <;> by_cases hvu : G.Adj v u <;> by_cases hyu : G.Adj y u <;> simp [hpu, hvu, hyu]
        · simp only [hy, ↓reduceIte]; symm
          refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero; simp
      have hR : sumFinInt (fun u => if P u ∧ G.Adj v u then wI u * wtSet wI (fun y => gMset G S v y ∧ G.Adj u y) else 0) =
          sumFinInt (fun u => sumFinInt (fun y =>
            if gMset G S v y ∧ P u ∧ G.Adj v u ∧ G.Adj y u then wI y * wI u else 0)) := by
        apply sumFinInt_congr; intro u
        by_cases hpu : P u ∧ G.Adj v u
        · simp only [hpu, wtSet, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro y
          by_cases hy : gMset G S v y <;> by_cases huy : G.Adj u y
          · have hsym : G.Adj y u := G.symm huy; simp [hy, huy, hsym, Int.mul_comm]
          · have hsym : ¬ G.Adj y u := fun h => huy (G.symm h); simp [hy, huy, hsym]
          · simp [hy]
          · simp [hy]
        · simp only [hpu, ↓reduceIte]; symm
          refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
          have : ¬ (gMset G S v y ∧ P u ∧ G.Adj v u ∧ G.Adj y u) := fun h => hpu ⟨h.2.1, h.2.2.1⟩
          simp [this]
      rw [hL, hR, sumFinInt_comm]
    rw [hswap, ← sumFinInt_mul_left]
    have hrhs : 20 * aI * wtSet wI (fun u => P u ∧ G.Adj v u) =
        sumFinInt (fun u => if P u ∧ G.Adj v u then wI u * (20 * aI) else 0) := by
      unfold wtSet; rw [← sumFinInt_mul_left]
      apply sumFinInt_congr; intro u; by_cases h : P u ∧ G.Adj v u <;> simp [h, Int.mul_comm]
    rw [hrhs]
    apply sumFinInt_le; intro u
    by_cases h : P u ∧ G.Adj v u
    · simp only [h]
      have hcap := hM_pt_cap v u hUv (hPS u h.1) h.2
      have hm := Int.mul_le_mul_of_nonneg_left hcap (hw_nn u)
      grind
    · simp [h]
  have hM_cap_W : ∀ v, gInU G S v →
      113 * sumFinInt (fun y => if gMset G S v y then wI y * gCW G wI S v y else 0) ≤ 20 * aI * gDW G wI S v :=
    hM_cap_gen S (fun _ h => h)
  have hM_cap_U : ∀ v, gInU G S v →
      113 * sumFinInt (fun y => if gMset G S v y then wI y * gCU G wI S v y else 0) ≤ 20 * aI * gDU G wI S v :=
    hM_cap_gen (gInU G S) (fun _ h => h.1)
  -- Lemma 3(4): Exact (aI - eps y)-cancellation
  have hM_cancel : ∀ y, gInU G S y →
      113 * sumFinInt (fun v => if gMset G S y v then wI v * (eta - gEps G wI S aI v) else 0) ≤ 20 * aI * eta := by
    intro y hUy
    have hey_lt := hU_eps_lt y hUy
    have hd_pos : 0 < aI - gEps G wI S aI y := by omega
    have hpt : ∀ v, (aI - gEps G wI S aI y) * (if gMset G S y v then wI v * (eta - gEps G wI S aI v) else 0) ≤
        eta * (if gMset G S y v then wI v * gCW G wI S y v else 0) := by
      intro v
      by_cases hv : gMset G S y v
      · simp only [hv, ↓reduceIte]
        have hlb := hM_cW_lb y v hUy hv
        have hev_nn := heps_nn v
        have h1 : (aI - gEps G wI S aI y) * (eta - gEps G wI S aI v) ≤
            eta * (aI - gEps G wI S aI y - gEps G wI S aI v) := by
          have hdiff : eta * (aI - gEps G wI S aI y - gEps G wI S aI v) -
              (aI - gEps G wI S aI y) * (eta - gEps G wI S aI v) =
              (aI - eta - gEps G wI S aI y) * gEps G wI S aI v := by grind
          have hnn : 0 ≤ (aI - eta - gEps G wI S aI y) * gEps G wI S aI v :=
            Int.mul_nonneg (by omega) hev_nn
          omega
        have h2 : eta * (aI - gEps G wI S aI y - gEps G wI S aI v) ≤ eta * gCW G wI S y v :=
          Int.mul_le_mul_of_nonneg_left hlb (Int.le_of_lt heta_pos)
        have h3 : (aI - gEps G wI S aI y) * (eta - gEps G wI S aI v) ≤ eta * gCW G wI S y v := by omega
        have hm := Int.mul_le_mul_of_nonneg_left h3 (hw_nn v)
        grind
      · simp [hv]
    have hsum := sumFinInt_le hpt
    rw [sumFinInt_mul_left, sumFinInt_mul_left] at hsum
    have hcap := hM_cap_W y hUy
    have hdw_eq : gDW G wI S y = aI - gEps G wI S aI y := by dsimp only [gEps]; omega
    rw [hdw_eq] at hcap
    have hm1 : 113 * ((aI - gEps G wI S aI y) * sumFinInt (fun v => if gMset G S y v then wI v * (eta - gEps G wI S aI v) else 0)) ≤
        eta * (113 * sumFinInt (fun v => if gMset G S y v then wI v * gCW G wI S y v else 0)) := by grind
    have hm2 : eta * (113 * sumFinInt (fun v => if gMset G S y v then wI v * gCW G wI S y v else 0)) ≤
        eta * (20 * aI * (aI - gEps G wI S aI y)) :=
      Int.mul_le_mul_of_nonneg_left hcap (Int.le_of_lt heta_pos)
    have hfin : (aI - gEps G wI S aI y) * (113 * sumFinInt (fun v => if gMset G S y v then wI v * (eta - gEps G wI S aI v) else 0)) ≤
        (aI - gEps G wI S aI y) * (20 * aI * eta) := by grind
    exact gLe_of_pos_mul hd_pos hfin
  exact {
    hF := hF, hw_nn := hw_nn, hw_pos := hw_pos, ha_pos := ha_pos, ha_ind := ha_ind,
    hWgt := hWgt, hMasterC5 := hMasterC5, hWU_plus_WZ := hWU_plus_WZ, hWZ_nn := hWZ_nn,
    hWZ_le := hWZ_le, hWU_pos := hWU_pos, heta_pos := heta_pos, heta_lt := heta_lt,
    heps_nn := heps_nn, hU_eps_lt := hU_eps_lt, hdU_plus_dZ := hdU_plus_dZ,
    hE_nn := hE_nn, hE_lt := hE_lt, hB_nn := hB_nn, hA_eq := hA_eq,
    hB_unc := hB_unc, hB_cpl := hB_cpl, hLemma2_com := hLemma2_com,
    hLemma2_all := hLemma2_all, hZ_disj := hZ_disj, hM_indep := hM_indep,
    hM_cW_lb := hM_cW_lb, hM_pt_cap := hM_pt_cap, hM_cap_W := hM_cap_W,
    hM_cap_U := hM_cap_U, hM_cancel := hM_cancel
  }

/-! ### Section 3: Part 2 — Theorem C (`(M0_imp)` and `(M0_sg_imp)`) -/

set_option maxHeartbeats 800000 in
private theorem thm16_M0_and_M0sg {n : Nat} {G : Graph (Fin n)} {wI : Fin n → Int}
    {S : Fin n → Prop} {aI : Int} (C : Thm16Core G wI S aI) :
    M0_graph_int aI (wtSet wI (gInZ G S)) (7 * aI - wtSet wI S) (gE G wI S aI) (gB G wI S) ≤ 0 ∧
    M0sg_graph_int aI (wtSet wI (gInZ G S)) (7 * aI - wtSet wI S) (gE G wI S aI) (gB G wI S) ≤ 0 := by
  let W := wtSet wI S
  let W_U := wtSet wI (gInU G S)
  let W_Z := wtSet wI (gInZ G S)
  let eta := 7 * aI - W
  let A := gA G wI S
  let B := gB G wI S
  let E := gE G wI S aI
  have hWU_eq : 7 * aI - eta - W_Z = W_U := by have := C.hWU_plus_WZ; dsimp only [eta, W_U, W_Z, W]; omega
  -- Pointwise shifted half-eta bound for each v ∈ U
  let HvSh (v y : Fin n) : Prop :=
    S y ∧ y ≠ v ∧ ¬ G.Adj v y ∧ (∃ z, S z ∧ G.Adj v z ∧ G.Adj y z) ∧
    eta * (eta - gEps G wI S aI v) < 2 * eta * gCW G wI S v y + (eta - gEps G wI S aI v) * gEps G wI S aI y
  let M0 (v y : Fin n) : Prop := y = v ∨ (gMset G S v y ∧ HvSh v y)
  let ShTerm (v : Fin n) : Int :=
    (eta - gEps G wI S aI v) *
      wtSet (fun y => wI y * gEps G wI S aI y) (fun y => gInU G S y ∧ ¬ M0 v y ∧ ¬ G.Adj v y)
  have hSh_nn : ∀ v, gInU G S v → 0 ≤ ShTerm v := fun v hv => by
    dsimp only [ShTerm]
    apply Int.mul_nonneg (by have := C.hU_eps_lt v hv; dsimp only [eta]; omega)
    exact wtSet_nonneg (fun y => Int.mul_nonneg (C.hw_nn y) (C.heps_nn y)) _
  -- Step 1-3 pointwise bound: 2 * 113 * eta * I_all_U(v) + 113 * ShTerm v ≤ ...
  have hPt : ∀ v, gInU G S v →
      2 * 113 * eta * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) + 113 * ShTerm v ≤
      113 * eta * (eta - gEps G wI S aI v) * (W_U + gEps G wI S aI v + gDZ G wI S v) +
      40 * eta * (aI - eta) * (aI - gDZ G wI S v) := by
    intro v hv
    let ev := gEps G wI S aI v
    let etav := eta - ev
    have hetav_pos : 0 < etav := by dsimp only [etav, ev, eta]; have := C.hU_eps_lt v hv; omega
    have hetav_le : etav ≤ eta := by dsimp only [etav, ev]; have := C.heps_nn v; omega
    -- {v} ∪ HvSh v is independent in S
    have hHv_ind : ∀ x y, (x = v ∨ HvSh v x) → (y = v ∨ HvSh v y) → ¬ G.Adj x y := by
      intro x y hx hy hxy
      rcases hx with rfl | ⟨hSx, _, hnvx, ⟨a1, hSa1, hva1, hxa1⟩, hcx⟩ <;>
      rcases hy with rfl | ⟨hSy, _, hnvy, ⟨b1, hSb1, hvb1, hyb1⟩, hcy⟩
      · exact G.loopless _ hxy
      · exact hnvy hxy
      · exact hnvx (G.symm hxy)
      · let c : Fin 5 → Fin n := fun i => match i.val with | 0 => v | 1 => a1 | 2 => x | 3 => y | _ => b1
        have hc : IsC5 G c := gFin5_elim hva1 (G.symm hxa1) hxy hyb1 (G.symm hvb1)
        have hSc : ∀ i, S (c i) := gFin5_elim hv.1 hSa1 hSx hSy hSb1
        have hm := C.hMasterC5 c hc hSc
        have he1 := C.heps_nn a1; have he4 := C.heps_nn b1
        have hcy_s : gCW G wI S y v = gCW G wI S v y := gCW_symm y v
        have hc1 : 0 ≤ gCW G wI S a1 y := wtSet_nonneg C.hw_nn _
        have hc2 : 0 ≤ gCW G wI S x b1 := wtSet_nonneg C.hw_nn _
        have hc4 : 0 ≤ gCW G wI S b1 a1 := wtSet_nonneg C.hw_nn _
        have hsum_le : gCW G wI S v x + gEps G wI S aI x + gCW G wI S v y + gEps G wI S aI y ≤ etav := by
          change (gEps G wI S aI v + gEps G wI S aI a1 + gEps G wI S aI x + gEps G wI S aI y + gEps G wI S aI b1) +
            (gCW G wI S v x + gCW G wI S a1 y + gCW G wI S x b1 + gCW G wI S y v + gCW G wI S b1 a1) ≤ eta at hm
          dsimp only [etav, ev]; omega
        have hmul_sum := Int.mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * eta by have := C.heta_pos; omega)
        have hex_nn := C.heps_nn x; have hey_nn := C.heps_nn y
        have hle_x : etav * gEps G wI S aI x ≤ 2 * eta * gEps G wI S aI x :=
          Int.mul_le_mul_of_nonneg_right (by omega) hex_nn
        have hle_y : etav * gEps G wI S aI y ≤ 2 * eta * gEps G wI S aI y :=
          Int.mul_le_mul_of_nonneg_right (by omega) hey_nn
        dsimp only [etav, ev] at hcx hcy hmul_sum hle_x hle_y ⊢
        grind
    let HvStar (y : Fin n) : Prop := gInU G S y ∧ HvSh v y ∧ ¬ M0 v y
    let LvStar (y : Fin n) : Prop := gInU G S y ∧ ¬ G.Adj v y ∧ ¬ M0 v y ∧ ¬ HvStar y
    let tv : Int := wtSet wI (M0 v)
    let hv_wt : Int := wtSet wI HvStar
    have hM0_sub_M : ∀ y, M0 v y → gMset G S v y := fun y hy =>
      hy.elim (fun h => h.symm ▸ ⟨hv, gEquiv_refl v⟩) (fun h => h.1)
    have hM0_no_adj : ∀ y, M0 v y → ¬ G.Adj v y := fun y hy hadj =>
      C.hM_indep v v y hv ⟨hv, gEquiv_refl v⟩ (hM0_sub_M y hy) hadj
    have hth_le : tv + hv_wt ≤ aI := by
      have hdisj : ∀ y, ¬ (M0 v y ∧ HvStar y) := fun _ ⟨h1, h2⟩ => h2.2.2 h1
      have hind : wtSet wI (fun y => M0 v y ∨ HvStar y) ≤ aI := by
        apply C.ha_ind _ (fun y hy => hy.elim (fun h => (hM0_sub_M y h).1.1) (fun h => h.1.1))
        intro x y hx hy hxy
        have hx' : x = v ∨ HvSh v x := hx.elim (fun h => h.elim Or.inl (fun h2 => Or.inr h2.2)) (fun h => Or.inr h.2.1)
        have hy' : y = v ∨ HvSh v y := hy.elim (fun h => h.elim Or.inl (fun h2 => Or.inr h2.2)) (fun h => Or.inr h.2.1)
        exact hHv_ind x y hx' hy' hxy
      rw [wtSet_union_disjoint wI hdisj] at hind
      exact hind
    let Dv : Int := sumFinInt (fun y => if M0 v y then wI y * gCU G wI S v y else 0)
    -- Pointwise bound across the 4-way partition of U:
    have h4pt : ∀ y,
        (if gInU G S y then 2 * eta * (wI y * gCU G wI S v y) else 0) +
        (if gInU G S y ∧ ¬ M0 v y ∧ ¬ G.Adj v y then etav * (wI y * gEps G wI S aI y) else 0) ≤
        (if M0 v y then 2 * eta * (wI y * gCU G wI S v y) else 0) +
        (if HvStar y then 2 * eta * etav * wI y else 0) +
        (if LvStar y then eta * etav * wI y else 0) := by
      intro y
      by_cases hUy : gInU G S y
      · by_cases hM0y : M0 v y
        · have hnh : ¬ HvStar y := fun h => h.2.2 hM0y
          have hnl : ¬ LvStar y := fun h => h.2.2.1 hM0y
          simp [hUy, hM0y, hnh, hnl]
        · by_cases hadj : G.Adj v y
          · have hnh : ¬ HvStar y := fun h => h.2.1.2.2.1 hadj
            have hnl : ¬ LvStar y := fun h => h.2.1 hadj
            have hn2 : ¬ (gInU G S y ∧ ¬ M0 v y ∧ ¬ G.Adj v y) := fun h => h.2.2 hadj
            have hc0 : gCU G wI S v y = 0 := by
              unfold gCU wtSet; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
              by_cases h : gInU G S u ∧ G.Adj v u ∧ G.Adj y u
              · exact (C.hF.1 v y u hadj h.2.2 h.2.1).elim
              · simp [h]
            simp only [hUy, hM0y, hnh, hnl, hc0, ↓reduceIte]; grind
          · have hsh_cond : gInU G S y ∧ ¬ M0 v y ∧ ¬ G.Adj v y := ⟨hUy, hM0y, hadj⟩
            by_cases hhs : HvSh v y
            · have hSt : HvStar y := ⟨hUy, hhs, hM0y⟩
              have hnl : ¬ LvStar y := fun h => h.2.2.2 hSt
              have hneq : ¬ gEquivU G S v y := fun heq => hM0y (Or.inr ⟨⟨hUy, heq⟩, hhs⟩)
              have hlt := C.hLemma2_com v y hv hUy hneq hadj hhs.2.2.2.1
              have hc_le : gCU G wI S v y ≤ gCW G wI S v y := wtSet_mono C.hw_nn fun _ h => ⟨h.1.1, h.2⟩
              have h2e : 2 * eta * gCU G wI S v y + etav * gEps G wI S aI y ≤ 2 * eta * etav := by
                have h1 : 2 * eta * gCU G wI S v y ≤ 2 * eta * (etav - gEps G wI S aI y) :=
                  Int.mul_le_mul_of_nonneg_left (by dsimp only [etav, ev, eta] at *; omega) (by have := C.heta_pos; omega)
                have h2 : etav * gEps G wI S aI y ≤ 2 * eta * gEps G wI S aI y :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (C.heps_nn y)
                grind
              have hm := Int.mul_le_mul_of_nonneg_left h2e (C.hw_nn y)
              simp only [hUy, hM0y, hsh_cond, hSt, hnl, ↓reduceIte]; grind
            · have hnh : ¬ HvStar y := fun h => hhs h.2.1
              have hLv : LvStar y := ⟨hUy, hadj, hM0y, hnh⟩
              have h2e : 2 * eta * gCU G wI S v y + etav * gEps G wI S aI y ≤ eta * etav := by
                by_cases hcom : ∃ z, S z ∧ G.Adj v z ∧ G.Adj y z
                · have hnyv : y ≠ v := fun h => hM0y (Or.inl h)
                  have hnot : ¬ (eta * etav < 2 * eta * gCW G wI S v y + etav * gEps G wI S aI y) :=
                    fun hgt => hhs ⟨hUy.1, hnyv, hadj, hcom, hgt⟩
                  have hc_le : gCU G wI S v y ≤ gCW G wI S v y := wtSet_mono C.hw_nn fun _ h => ⟨h.1.1, h.2⟩
                  have hmul := Int.mul_le_mul_of_nonneg_left hc_le (show 0 ≤ 2 * eta by have := C.heta_pos; omega)
                  omega
                · have hc0 : gCU G wI S v y = 0 := by
                    unfold gCU wtSet; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
                    have : ¬ (gInU G S u ∧ G.Adj v u ∧ G.Adj y u) := fun h => hcom ⟨u, h.1.1, h.2⟩
                    simp [this]
                  have hey := C.hU_eps_lt y hUy
                  rw [hc0]; have := Int.mul_le_mul_of_nonneg_left (show gEps G wI S aI y ≤ eta by dsimp only [eta]; omega) (Int.le_of_lt hetav_pos)
                  grind
              have hm := Int.mul_le_mul_of_nonneg_left h2e (C.hw_nn y)
              simp only [hUy, hM0y, hsh_cond, hnh, hLv, ↓reduceIte]; grind
      · have hm0 : ¬ M0 v y := fun h => hUy (hM0_sub_M y h).1
        have hnh : ¬ HvStar y := fun h => hUy h.1
        have hnl : ¬ LvStar y := fun h => hUy h.1
        simp [hUy, hm0, hnh, hnl]
    have h4sum := sumFinInt_le h4pt
    rw [sumFinInt_add, sumFinInt_add, sumFinInt_add] at h4sum
    -- Identify each summed piece cleanly
    have hL1 : sumFinInt (fun y => if gInU G S y then 2 * eta * (wI y * gCU G wI S v y) else 0) =
        2 * eta * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) := by
      rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro y; by_cases h : gInU G S y <;> simp [h]
    have hL2 : sumFinInt (fun y => if gInU G S y ∧ ¬ M0 v y ∧ ¬ G.Adj v y then etav * (wI y * gEps G wI S aI y) else 0) =
        ShTerm v := by
      dsimp only [ShTerm, etav, ev, eta, wtSet]; rw [← sumFinInt_mul_left]
      apply sumFinInt_congr; intro y; by_cases h : gInU G S y ∧ ¬ M0 v y ∧ ¬ G.Adj v y <;> simp [h]
    have hR1 : sumFinInt (fun y => if M0 v y then 2 * eta * (wI y * gCU G wI S v y) else 0) = 2 * eta * Dv := by
      dsimp only [Dv]; rw [← sumFinInt_mul_left]
      apply sumFinInt_congr; intro y; by_cases h : M0 v y <;> simp [h]
    have hR2 : sumFinInt (fun y => if HvStar y then 2 * eta * etav * wI y else 0) = 2 * eta * etav * hv_wt := by
      dsimp only [hv_wt, wtSet]; rw [← sumFinInt_mul_left]
      apply sumFinInt_congr; intro y; by_cases h : HvStar y <;> simp [h]
    have hR3 : sumFinInt (fun y => if LvStar y then eta * etav * wI y else 0) = eta * etav * wtSet wI LvStar := by
      unfold wtSet; rw [← sumFinInt_mul_left]
      apply sumFinInt_congr; intro y; by_cases h : LvStar y <;> simp [h]
    have hLv_eq : wtSet wI LvStar = W_U - gDU G wI S v - tv - hv_wt := by
      have hsum : W_U = gDU G wI S v + tv + hv_wt + wtSet wI LvStar := by
        dsimp only [W_U, gDU, tv, hv_wt, wtSet]
        rw [← sumFinInt_add, ← sumFinInt_add, ← sumFinInt_add]
        apply sumFinInt_congr; intro y
        by_cases hUy : gInU G S y
        · by_cases hM0y : M0 v y
          · have hna := hM0_no_adj y hM0y
            have hnh : ¬ HvStar y := fun h => h.2.2 hM0y
            have hnl : ¬ LvStar y := fun h => h.2.2.1 hM0y
            simp [hUy, hM0y, hna, hnh, hnl]
          · by_cases hadj : G.Adj v y
            · have hnh : ¬ HvStar y := fun h => h.2.1.2.2.1 hadj
              have hnl : ¬ LvStar y := fun h => h.2.1 hadj
              simp [hUy, hM0y, hadj, hnh, hnl]
            · by_cases hhs : HvSh v y
              · have hSt : HvStar y := ⟨hUy, hhs, hM0y⟩
                have hnl : ¬ LvStar y := fun h => h.2.2.2 hSt
                simp [hUy, hM0y, hadj, hSt, hnl]
              · have hnh : ¬ HvStar y := fun h => hhs h.2.1
                have hLv : LvStar y := ⟨hUy, hadj, hM0y, hnh⟩
                simp [hUy, hM0y, hadj, hnh, hLv]
        · have hm0 : ¬ M0 v y := fun h => hUy (hM0_sub_M y h).1
          have hnh : ¬ HvStar y := fun h => hUy h.1
          have hnl : ¬ LvStar y := fun h => hUy h.1
          simp [hUy, hm0, hnh, hnl]
      omega
    rw [hL1, hL2, hR1, hR2, hR3, hLv_eq] at h4sum
    -- Substitute hv_wt ≤ aI - tv and aI - gDU v = ev + gDZ v:
    have hhv_mul : eta * etav * hv_wt ≤ eta * etav * (aI - tv) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (Int.le_of_lt C.heta_pos) (Int.le_of_lt hetav_pos))
    have hstep2 : 2 * eta * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) + ShTerm v ≤
        eta * etav * (W_U + ev + gDZ G wI S v) + 2 * eta * (Dv - etav * tv) := by
      have hd := C.hdU_plus_dZ v
      have halg1 : 2 * eta * Dv + 2 * eta * etav * hv_wt + eta * etav * (W_U - gDU G wI S v - tv - hv_wt) =
          eta * etav * (W_U - gDU G wI S v - tv) + eta * etav * hv_wt + 2 * eta * Dv := by grind
      have h1 : W_U - gDU G wI S v - tv + (aI - tv) = W_U + ev + gDZ G wI S v - 2 * tv := by dsimp only [ev]; omega
      have halg2 : eta * etav * (W_U - gDU G wI S v - tv) + eta * etav * (aI - tv) + 2 * eta * Dv =
          eta * etav * (W_U + ev + gDZ G wI S v) + 2 * eta * (Dv - etav * tv) := by
        have h2 : eta * etav * (W_U - gDU G wI S v - tv) + eta * etav * (aI - tv) =
            eta * etav * (W_U - gDU G wI S v - tv + (aI - tv)) := by grind
        rw [h2, h1]; grind
      omega
    -- Step 3: 113 * (Dv - etav * tv) ≤ 20 * (aI - eta) * (aI - gDZ v)
    have hstep3 : 113 * (Dv - etav * tv) ≤ 20 * (aI - eta) * (aI - gDZ G wI S v) := by
      have hDv_cap : 113 * Dv ≤ 20 * aI * gDU G wI S v := by
        have hle : Dv ≤ sumFinInt (fun y => if gMset G S v y then wI y * gCU G wI S v y else 0) :=
          sumFinInt_le fun y => by
            by_cases h1 : M0 v y
            · simp [h1, hM0_sub_M y h1]
            · by_cases h2 : gMset G S v y
              · simp only [h1, h2, ↓reduceIte]; exact Int.mul_nonneg (C.hw_nn y) (wtSet_nonneg C.hw_nn _)
              · simp [h1, h2]
        have hcap := C.hM_cap_U v hv
        omega
      have hDv_le_dt : Dv ≤ gDU G wI S v * tv := by
        have hrhs : gDU G wI S v * tv = sumFinInt (fun y => if M0 v y then wI y * gDU G wI S v else 0) := by
          dsimp only [tv, wtSet]; rw [← sumFinInt_mul_left]
          apply sumFinInt_congr; intro y; by_cases h : M0 v y <;> simp [h, Int.mul_comm]
        rw [hrhs]
        apply sumFinInt_le; intro y
        by_cases h : M0 v y
        · simp only [h, ↓reduceIte]
          exact Int.mul_le_mul_of_nonneg_left (wtSet_mono C.hw_nn fun _ h' => ⟨h'.1, h'.2.1⟩) (C.hw_nn y)
        · simp [h]
      have hdZ_le_a : gDZ G wI S v ≤ aI := by
        have hd := C.hdU_plus_dZ v; have hdu : 0 ≤ gDU G wI S v := wtSet_nonneg C.hw_nn _
        have he := C.heps_nn v; omega
      have hrhs_nn : 0 ≤ 20 * (aI - eta) * (aI - gDZ G wI S v) :=
        Int.mul_nonneg (Int.mul_nonneg (by decide) (by have := C.heta_lt; omega)) (by omega)
      have hdu_nn : 0 ≤ gDU G wI S v := wtSet_nonneg C.hw_nn _
      have htv_nn : 0 ≤ tv := wtSet_nonneg C.hw_nn _
      rcases Int.le_total (gDU G wI S v) etav with hsmall | hbig
      · -- gDU v ≤ etav => Dv ≤ gDU v * tv ≤ etav * tv => Dv - etav * tv ≤ 0 ≤ RHS
        have hm := Int.mul_le_mul_of_nonneg_right hsmall htv_nn
        omega
      · -- etav ≤ gDU v (> 0): multiply by gDU v > 0
        have hdu_pos : 0 < gDU G wI S v := by omega
        have h1 : gDU G wI S v * (113 * (Dv - etav * tv)) ≤ 113 * Dv * (gDU G wI S v - etav) := by
          have : etav * Dv ≤ etav * (gDU G wI S v * tv) := Int.mul_le_mul_of_nonneg_left hDv_le_dt (Int.le_of_lt hetav_pos)
          grind
        have h2 : 113 * Dv * (gDU G wI S v - etav) ≤ (20 * aI * gDU G wI S v) * (gDU G wI S v - etav) :=
          Int.mul_le_mul_of_nonneg_right hDv_cap (by omega)
        have h3 : gDU G wI S v - etav = aI - eta - gDZ G wI S v := by
          have hd := C.hdU_plus_dZ v; dsimp only [etav, ev] at *; omega
        have h4 : aI * (aI - eta - gDZ G wI S v) ≤ (aI - eta) * (aI - gDZ G wI S v) := by
          have hid := lemma16_1_4b_id aI eta (gDZ G wI S v)
          have hnn : 0 ≤ eta * gDZ G wI S v := Int.mul_nonneg (Int.le_of_lt C.heta_pos) (wtSet_nonneg C.hw_nn _)
          omega
        have h5 : (20 * aI * gDU G wI S v) * (gDU G wI S v - etav) ≤ gDU G wI S v * (20 * (aI - eta) * (aI - gDZ G wI S v)) := by
          rw [h3]
          have hm := Int.mul_le_mul_of_nonneg_left h4 (show 0 ≤ 20 * gDU G wI S v by omega)
          grind
        exact gLe_of_pos_mul hdu_pos (by omega)
    have hm3 : 2 * eta * (113 * (Dv - etav * tv)) ≤ 2 * eta * (20 * (aI - eta) * (aI - gDZ G wI S v)) :=
      Int.mul_le_mul_of_nonneg_left hstep3 (by have := C.heta_pos; omega)
    grind
  -- Sum hPt over v ∈ U weighted by wI v
  have hSum := sumFinInt_le (fun v => show
      (if gInU G S v then wI v * (2 * 113 * eta * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) + 113 * ShTerm v) else 0) ≤
      (if gInU G S v then wI v * (113 * eta * (eta - gEps G wI S aI v) * (W_U + gEps G wI S aI v + gDZ G wI S v) +
        40 * eta * (aI - eta) * (aI - gDZ G wI S v)) else 0) from by
    by_cases hv : gInU G S v
    · simp only [hv, ↓reduceIte]; exact Int.mul_le_mul_of_nonneg_left (hPt v hv) (C.hw_nn v)
    · simp [hv])
  -- LHS term 1: ∑_{v∈U} w_v ∑_{y∈U} w_y c_U(v, y) = ∑_{u∈U} w_u d_U(u)^2 ≥ A^2 / W_U
  have hLHS_sq : A ^ 2 ≤ W_U * sumFinInt (fun v => if gInU G S v then wI v * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) else 0) := by
    have hswap : sumFinInt (fun v => if gInU G S v then wI v * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) else 0) =
        sumFinInt (fun u => (if gInU G S u then wI u else 0) * (gDU G wI S u) ^ 2) := by
      have h1 : sumFinInt (fun v => if gInU G S v then wI v * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) else 0) =
          sumFinInt (fun v => sumFinInt (fun u =>
            if gInU G S u ∧ gInU G S v ∧ G.Adj v u then wI v * wI u * gDU G wI S u else 0)) := by
        apply sumFinInt_congr; intro v
        by_cases hv : gInU G S v
        · simp only [hv, ↓reduceIte]
          have hinner : sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) =
              sumFinInt (fun u => if gInU G S u ∧ G.Adj v u then wI u * gDU G wI S u else 0) := by
            have hA1 : sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) =
                sumFinInt (fun y => sumFinInt (fun u => if gInU G S y ∧ gInU G S u ∧ G.Adj v u ∧ G.Adj y u then wI y * wI u else 0)) := by
              apply sumFinInt_congr; intro y
              by_cases hy : gInU G S y
              · simp only [hy, ↓reduceIte, gCU, wtSet, ← sumFinInt_mul_left]
                apply sumFinInt_congr; intro u
                by_cases hu : gInU G S u <;> by_cases hvu : G.Adj v u <;> by_cases hyu : G.Adj y u <;> simp [hu, hvu, hyu]
              · simp only [hy, ↓reduceIte]; symm
                refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero; simp
            have hA2 : sumFinInt (fun u => if gInU G S u ∧ G.Adj v u then wI u * gDU G wI S u else 0) =
                sumFinInt (fun u => sumFinInt (fun y => if gInU G S y ∧ gInU G S u ∧ G.Adj v u ∧ G.Adj y u then wI y * wI u else 0)) := by
              apply sumFinInt_congr; intro u
              by_cases hu : gInU G S u ∧ G.Adj v u
              · simp only [hu, gDU, wtSet, ← sumFinInt_mul_left]
                apply sumFinInt_congr; intro y
                by_cases hy : gInU G S y <;> by_cases huy : G.Adj u y
                · have hsym : G.Adj y u := G.symm huy; simp [hy, huy, hsym, Int.mul_comm]
                · have hsym : ¬ G.Adj y u := fun h => huy (G.symm h); simp [hy, huy, hsym]
                · simp [hy]
                · simp [hy]
              · simp only [hu, ↓reduceIte]; symm
                refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
                have : ¬ (gInU G S y ∧ gInU G S u ∧ G.Adj v u ∧ G.Adj y u) := fun h => hu ⟨h.2.1, h.2.2.1⟩
                simp [this]
            rw [hA1, hA2, sumFinInt_comm]
          rw [hinner, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro u
          by_cases hu : gInU G S u <;> by_cases hvu : G.Adj v u <;> simp [hu, hvu, Int.mul_assoc]
        · simp only [hv, ↓reduceIte]; symm
          refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
          have : ¬ (gInU G S u ∧ gInU G S v ∧ G.Adj v u) := fun h => hv h.2.1
          simp
      rw [h1, sumFinInt_comm]
      apply sumFinInt_congr; intro u
      by_cases hu : gInU G S u
      · have h2 : sumFinInt (fun v => if gInU G S u ∧ gInU G S v ∧ G.Adj v u then wI v * wI u * gDU G wI S u else 0) =
            gDU G wI S u * (wI u * gDU G wI S u) := by
          dsimp only [gDU, wtSet]; rw [← sumFinInt_mul_right]
          apply sumFinInt_congr; intro v
          by_cases hv : gInU G S v <;> by_cases hvu : G.Adj v u
          · have hsym : G.Adj u v := G.symm hvu; simp [hu, hv, hvu, hsym, Int.mul_assoc]
          · have hsym : ¬ G.Adj u v := fun h => hvu (G.symm h); simp [hu, hv, hvu, hsym]
          · simp [hu, hv]
          · simp [hu, hv]
        rw [h2]; simp only [hu, ↓reduceIte]; grind
      · simp only [hu, ↓reduceIte, Int.zero_mul]
        refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
        have : ¬ (gInU G S u ∧ gInU G S v ∧ G.Adj v u) := fun h => hu h.1
        simp
    rw [hswap]
    have hcs := sumFinInt_cauchy_schwarz (fun u => if gInU G S u then wI u else 0) (gDU G wI S)
      (fun u => by by_cases h : gInU G S u <;> simp [h, C.hw_nn u])
    have hA_congr : sumFinInt (fun u => (if gInU G S u then wI u else 0) * gDU G wI S u) = A := by
      apply sumFinInt_congr; intro u; by_cases h : gInU G S u <;> simp [h]
    rw [hA_congr] at hcs
    exact hcs
  -- Cauchy-Schwarz on eps: E^2 <= W_U * ∑_{v∈U} w_v eps(v)^2
  have hE_sq : E ^ 2 ≤ W_U * sumFinInt (fun v => if gInU G S v then wI v * (gEps G wI S aI v) ^ 2 else 0) := by
    have hcs := sumFinInt_cauchy_schwarz (fun v => if gInU G S v then wI v else 0) (gEps G wI S aI)
      (fun v => by by_cases h : gInU G S v <;> simp [h, C.hw_nn v])
    have h1 : sumFinInt (fun v => (if gInU G S v then wI v else 0) * gEps G wI S aI v) = E := by
      apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]
    have h2 : sumFinInt (fun v => (if gInU G S v then wI v else 0) * (gEps G wI S aI v) ^ 2) =
        sumFinInt (fun v => if gInU G S v then wI v * (gEps G wI S aI v) ^ 2 else 0) := by
      apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]
    rw [h1, h2] at hcs; exact hcs
  -- Evaluate RHS of hSum cleanly:
  let EpsSq : Int := sumFinInt (fun v => if gInU G S v then wI v * (gEps G wI S aI v) ^ 2 else 0)
  have hRHS_le : sumFinInt (fun v => if gInU G S v then wI v *
      (113 * eta * (eta - gEps G wI S aI v) * (W_U + gEps G wI S aI v + gDZ G wI S v) +
       40 * eta * (aI - eta) * (aI - gDZ G wI S v)) else 0) ≤
      113 * eta * (eta * W_U ^ 2 - E * W_U + eta * E - EpsSq + eta * B) +
      40 * eta * (aI - eta) * (W_U * aI - B) := by
    have hpt_r : ∀ v, (if gInU G S v then wI v *
        (113 * eta * (eta - gEps G wI S aI v) * (W_U + gEps G wI S aI v + gDZ G wI S v) +
         40 * eta * (aI - eta) * (aI - gDZ G wI S v)) else 0) ≤
        (if gInU G S v then
          113 * eta * (eta * W_U * wI v - W_U * (wI v * gEps G wI S aI v) + eta * (wI v * gEps G wI S aI v)
            - wI v * (gEps G wI S aI v) ^ 2 + eta * (wI v * gDZ G wI S v)) +
          40 * eta * (aI - eta) * (aI * wI v - wI v * gDZ G wI S v) else 0) := by
      intro v
      by_cases hv : gInU G S v
      · simp only [hv, ↓reduceIte]
        have hdrop : 0 ≤ 113 * eta * (wI v * (gEps G wI S aI v * gDZ G wI S v)) :=
          Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt C.heta_pos))
            (Int.mul_nonneg (C.hw_nn v) (Int.mul_nonneg (C.heps_nn v) (wtSet_nonneg C.hw_nn _)))
        grind
      · simp [hv]
    have hs := sumFinInt_le hpt_r
    have heval : sumFinInt (fun v => if gInU G S v then
          113 * eta * (eta * W_U * wI v - W_U * (wI v * gEps G wI S aI v) + eta * (wI v * gEps G wI S aI v)
            - wI v * (gEps G wI S aI v) ^ 2 + eta * (wI v * gDZ G wI S v)) +
          40 * eta * (aI - eta) * (aI * wI v - wI v * gDZ G wI S v) else 0) =
        113 * eta * (eta * W_U ^ 2 - E * W_U + eta * E - EpsSq + eta * B) +
        40 * eta * (aI - eta) * (W_U * aI - B) := by
      have hc1 : ∀ (c : Int) (f : Fin n → Int),
          sumFinInt (fun v => if gInU G S v then c * f v else 0) = c * sumFinInt (fun v => if gInU G S v then f v else 0) := by
        intro c f; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]
      have hadd : ∀ (f g : Fin n → Int),
          sumFinInt (fun v => if gInU G S v then f v + g v else 0) =
          sumFinInt (fun v => if gInU G S v then f v else 0) + sumFinInt (fun v => if gInU G S v then g v else 0) := by
        intro f g; rw [← sumFinInt_add]; apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]
      have hsub : ∀ (f g : Fin n → Int),
          sumFinInt (fun v => if gInU G S v then f v - g v else 0) =
          sumFinInt (fun v => if gInU G S v then f v else 0) - sumFinInt (fun v => if gInU G S v then g v else 0) := by
        intro f g; rw [← sumFinInt_sub]; apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]
      rw [hadd, hc1, hc1, hadd, hsub, hadd, hsub, hsub, hc1, hc1, hc1, hc1, hc1]
      change 113 * eta * (eta * W_U * W_U - W_U * E + eta * E - EpsSq + eta * B) +
             40 * eta * (aI - eta) * (aI * W_U - B) = _
      grind
    omega
  -- Combine into unified inequality keeping S_tot := ∑_{v∈U} w_v * ShTerm v:
  let Stot : Int := sumFinInt (fun v => if gInU G S v then wI v * ShTerm v else 0)
  have hMain : 2 * 113 * eta * A ^ 2 + 113 * W_U * Stot ≤
      W_U * (113 * eta * (eta * W_U ^ 2 - E * W_U + eta * E - EpsSq + eta * B) +
             40 * eta * (aI - eta) * (W_U * aI - B)) := by
    have hLsplit : sumFinInt (fun v => if gInU G S v then wI v * (2 * 113 * eta * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) + 113 * ShTerm v) else 0) =
        2 * 113 * eta * sumFinInt (fun v => if gInU G S v then wI v * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) else 0) +
        113 * Stot := by
      have h1 : sumFinInt (fun v => if gInU G S v then wI v * (2 * 113 * eta * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) + 113 * ShTerm v) else 0) =
          sumFinInt (fun v => (if gInU G S v then 2 * 113 * eta * (wI v * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0)) else 0) +
                              (if gInU G S v then 113 * (wI v * ShTerm v) else 0)) := by
        apply sumFinInt_congr; intro v; by_cases hv : gInU G S v <;> simp [hv]; grind
      rw [h1, sumFinInt_add]
      congr 1
      · rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro v; by_cases hv : gInU G S v <;> simp [hv]
      · dsimp only [Stot]; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro v; by_cases hv : gInU G S v <;> simp [hv]
    rw [hLsplit] at hSum
    have hm1 := Int.mul_le_mul_of_nonneg_left (show 2 * 113 * eta * sumFinInt (fun v => if gInU G S v then wI v * sumFinInt (fun y => if gInU G S y then wI y * gCU G wI S v y else 0) else 0) + 113 * Stot ≤
      113 * eta * (eta * W_U ^ 2 - E * W_U + eta * E - EpsSq + eta * B) + 40 * eta * (aI - eta) * (W_U * aI - B) by omega) (Int.le_of_lt C.hWU_pos)
    have hm2 := Int.mul_le_mul_of_nonneg_left hLHS_sq (show 0 ≤ 2 * 113 * eta by have := C.heta_pos; omega)
    grind
  have hMain2 : eta * M0_graph_int aI W_Z eta E B + 113 * W_U * Stot ≤ 0 := by
    have hm_e := Int.mul_le_mul_of_nonneg_left hE_sq (show 0 ≤ 113 * eta by have := C.heta_pos; omega)
    dsimp only [M0_graph_int]
    rw [hWU_eq]
    have hA_eq' : W_U * aI - E - B = A := C.hA_eq.symm
    rw [hA_eq']
    grind
  -- Part A: M0_graph_int ≤ 0 (drop Stot ≥ 0 and cancel eta > 0)
  have hStot_nn : 0 ≤ Stot := sumFinInt_nonneg fun v => by
    by_cases hv : gInU G S v
    · simp only [hv, ↓reduceIte]; exact Int.mul_nonneg (C.hw_nn v) (hSh_nn v hv)
    · simp [hv]
  have hM0_le : M0_graph_int aI W_Z eta E B ≤ 0 := by
    have hnn : 0 ≤ 113 * W_U * Stot := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt C.hWU_pos)) hStot_nn
    have h1 : eta * M0_graph_int aI W_Z eta E B ≤ eta * 0 := by omega
    exact gLe_of_pos_mul C.heta_pos h1
  -- Part B: Lower bound 113 * W_U * Stot for (M0_sg_imp)
  have hStot_lb : E * (113 * (W_U * eta - E) * W_U - 113 * eta * (W_U * aI - E) - 20 * aI * eta * W_U) ≤
      113 * W_U * Stot := by
    -- Decompose Stot ≥ S_all - S_M - S_N
    have hpt_s : ∀ v, gInU G S v →
        (eta - gEps G wI S aI v) * (E -
          sumFinInt (fun y => if gMset G S v y then wI y * gEps G wI S aI y else 0) -
          sumFinInt (fun y => if gInU G S y ∧ G.Adj v y then wI y * gEps G wI S aI y else 0)) ≤ ShTerm v := by
      intro v hv
      have hetav_nn : 0 ≤ eta - gEps G wI S aI v := by have := C.hU_eps_lt v hv; dsimp only [eta]; omega
      dsimp only [ShTerm]
      apply Int.mul_le_mul_of_nonneg_left _ hetav_nn
      dsimp only [E, gE, wtSet]
      rw [← sumFinInt_sub, ← sumFinInt_sub]
      apply sumFinInt_le; intro y
      have hwy_nn : 0 ≤ wI y * gEps G wI S aI y := Int.mul_nonneg (C.hw_nn y) (C.heps_nn y)
      by_cases hUy : gInU G S y
      · by_cases hMy : gMset G S v y
        · have hna : ¬ G.Adj v y := C.hM_indep v v y hv ⟨hv, gEquiv_refl v⟩ hMy
          by_cases hM0y : M0 v y <;> simp [hUy, hMy, hna, hM0y] <;> omega
        · have hnm0 : ¬ M0 v y := fun h => hMy (h.elim (fun he => he.symm ▸ ⟨hv, gEquiv_refl v⟩) (fun h2 => h2.1))
          by_cases hadj : G.Adj v y <;> simp [hUy, hMy, hnm0, hadj] <;> omega
      · have hnm : ¬ gMset G S v y := fun h => hUy h.1
        have hnm0 : ¬ M0 v y := fun h => hnm (h.elim (fun he => he.symm ▸ ⟨hv, gEquiv_refl v⟩) (fun h2 => h2.1))
        simp [hUy, hnm, hnm0]
    let Sall := (W_U * eta - E) * E
    let SM := sumFinInt (fun v => if gInU G S v then wI v * ((eta - gEps G wI S aI v) *
        sumFinInt (fun y => if gMset G S v y then wI y * gEps G wI S aI y else 0)) else 0)
    let SN := sumFinInt (fun v => if gInU G S v then wI v * ((eta - gEps G wI S aI v) *
        sumFinInt (fun y => if gInU G S y ∧ G.Adj v y then wI y * gEps G wI S aI y else 0)) else 0)
    have hS_decomp : Sall - SM - SN ≤ Stot := by
      have hSall_eq : Sall = sumFinInt (fun v => if gInU G S v then wI v * ((eta - gEps G wI S aI v) * E) else 0) := by
        dsimp only [Sall, W_U, E, gE, wtSet]
        have h1 : sumFinInt (fun v => if gInU G S v then wI v * ((eta - gEps G wI S aI v) * sumFinInt (fun x => if gInU G S x then wI x * gEps G wI S aI x else 0)) else 0) =
            sumFinInt (fun v => if gInU G S v then wI v * (eta - gEps G wI S aI v) else 0) * sumFinInt (fun x => if gInU G S x then wI x * gEps G wI S aI x else 0) := by
          rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h, Int.mul_assoc]
        have h2 : sumFinInt (fun v => if gInU G S v then wI v * (eta - gEps G wI S aI v) else 0) =
            sumFinInt (fun v => if gInU G S v then wI v else 0) * eta - sumFinInt (fun v => if gInU G S v then wI v * gEps G wI S aI v else 0) := by
          rw [← sumFinInt_mul_right, ← sumFinInt_sub]; apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]; grind
        rw [h1, h2]
      rw [hSall_eq]
      dsimp only [SM, SN, Stot]; rw [← sumFinInt_sub, ← sumFinInt_sub]
      apply sumFinInt_le; intro v
      by_cases hv : gInU G S v
      · simp only [hv, ↓reduceIte]
        have h1 := Int.mul_le_mul_of_nonneg_left (hpt_s v hv) (C.hw_nn v)
        grind
      · simp [hv]
    -- Bound 113 * SM ≤ 20 * aI * eta * E (by symmetry of M and Lemma 3(4)!)
    have hSM_le : 113 * SM ≤ 20 * aI * eta * E := by
      have hSM_swap : SM = sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y *
          sumFinInt (fun v => if gMset G S y v then wI v * (eta - gEps G wI S aI v) else 0) else 0) := by
        have hL : SM = sumFinInt (fun v => sumFinInt (fun y =>
            if gInU G S v ∧ gMset G S v y then wI v * (eta - gEps G wI S aI v) * (wI y * gEps G wI S aI y) else 0)) := by
          apply sumFinInt_congr; intro v
          by_cases hv : gInU G S v
          · simp only [hv, ↓reduceIte]
            rw [← Int.mul_assoc, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro y; by_cases hy : gMset G S v y <;> simp [hy]
          · simp only [hv, ↓reduceIte]; symm
            refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero; simp
        have hR : sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y *
              sumFinInt (fun v => if gMset G S y v then wI v * (eta - gEps G wI S aI v) else 0) else 0) =
            sumFinInt (fun y => sumFinInt (fun v =>
              if gInU G S v ∧ gMset G S v y then wI v * (eta - gEps G wI S aI v) * (wI y * gEps G wI S aI y) else 0)) := by
          apply sumFinInt_congr; intro y
          by_cases hy : gInU G S y
          · simp only [hy, ↓reduceIte, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro v
            have hsym : gMset G S y v ↔ (gInU G S v ∧ gMset G S v y) :=
              ⟨fun ⟨hUv, heq⟩ => ⟨hUv, ⟨hy, gEquiv_symm heq⟩⟩, fun ⟨hUv, ⟨_, heq⟩⟩ => ⟨hUv, gEquiv_symm heq⟩⟩
            by_cases h : gMset G S y v
            · simp [h, hsym.mp h, Int.mul_comm]
            · have h' : ¬ (gInU G S v ∧ gMset G S v y) := fun x => h (hsym.mpr x)
              simp [h, h']
          · simp only [hy, ↓reduceIte]; symm
            refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
            have : ¬ (gInU G S v ∧ gMset G S v y) := fun h => hy h.2.1
            simp [this]
        rw [hL, hR, sumFinInt_comm]
      rw [hSM_swap, ← sumFinInt_mul_left]
      have hrhs : 20 * aI * eta * E = sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y * (20 * aI * eta) else 0) := by
        dsimp only [E, gE]; rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro y; by_cases h : gInU G S y <;> simp [h]; grind
      rw [hrhs]
      apply sumFinInt_le; intro y
      by_cases hy : gInU G S y
      · simp only [hy, ↓reduceIte]
        have hcan := C.hM_cancel y hy
        have hm := Int.mul_le_mul_of_nonneg_left hcan (Int.mul_nonneg (C.hw_nn y) (C.heps_nn y))
        grind
      · simp [hy]
    -- Bound W_U * SN ≤ eta * E * (W_U * aI - E)
    have hSN_le : W_U * SN ≤ eta * E * (W_U * aI - E) := by
      have hSN_1 : SN ≤ eta * sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y * gDU G wI S y else 0) := by
        have hpt_n : ∀ v, (if gInU G S v then wI v * ((eta - gEps G wI S aI v) *
              sumFinInt (fun y => if gInU G S y ∧ G.Adj v y then wI y * gEps G wI S aI y else 0)) else 0) ≤
            (if gInU G S v then eta * (wI v * sumFinInt (fun y => if gInU G S y ∧ G.Adj v y then wI y * gEps G wI S aI y else 0)) else 0) := by
          intro v
          by_cases hv : gInU G S v
          · simp only [hv, ↓reduceIte]
            have hsum_nn : 0 ≤ sumFinInt (fun y => if gInU G S y ∧ G.Adj v y then wI y * gEps G wI S aI y else 0) :=
              sumFinInt_nonneg fun y => by by_cases h : gInU G S y ∧ G.Adj v y <;> simp [h, Int.mul_nonneg (C.hw_nn y) (C.heps_nn y)]
            have h1 := Int.mul_le_mul_of_nonneg_right (show eta - gEps G wI S aI v ≤ eta by have := C.heps_nn v; omega) hsum_nn
            have h2 := Int.mul_le_mul_of_nonneg_left h1 (C.hw_nn v)
            grind
          · simp [hv]
        have hle1 := sumFinInt_le hpt_n
        have hswap_n : sumFinInt (fun v => if gInU G S v then eta * (wI v * sumFinInt (fun y => if gInU G S y ∧ G.Adj v y then wI y * gEps G wI S aI y else 0)) else 0) =
            eta * sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y * gDU G wI S y else 0) := by
          have hpull : sumFinInt (fun v => if gInU G S v then eta * (wI v * sumFinInt (fun y => if gInU G S y ∧ G.Adj v y then wI y * gEps G wI S aI y else 0)) else 0) =
              eta * sumFinInt (fun v => if gInU G S v then wI v * sumFinInt (fun y => if gInU G S y ∧ G.Adj v y then wI y * gEps G wI S aI y else 0) else 0) := by
            rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro v; by_cases hv : gInU G S v <;> simp [hv]
          rw [hpull]; congr 1
          have hL : sumFinInt (fun v => if gInU G S v then wI v * sumFinInt (fun y => if gInU G S y ∧ G.Adj v y then wI y * gEps G wI S aI y else 0) else 0) =
              sumFinInt (fun v => sumFinInt (fun y => if gInU G S v ∧ gInU G S y ∧ G.Adj v y then wI v * (wI y * gEps G wI S aI y) else 0)) := by
            apply sumFinInt_congr; intro v
            by_cases hv : gInU G S v
            · simp only [hv, ↓reduceIte, ← sumFinInt_mul_left]
              apply sumFinInt_congr; intro y; by_cases hy : gInU G S y <;> by_cases ha' : G.Adj v y <;> simp [hy, ha']
            · simp only [hv, ↓reduceIte]; symm
              refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero; simp
          have hR : sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y * gDU G wI S y else 0) =
              sumFinInt (fun y => sumFinInt (fun v => if gInU G S v ∧ gInU G S y ∧ G.Adj v y then wI v * (wI y * gEps G wI S aI y) else 0)) := by
            apply sumFinInt_congr; intro y
            by_cases hy : gInU G S y
            · simp only [hy, ↓reduceIte, gDU, wtSet, ← sumFinInt_mul_left]
              apply sumFinInt_congr; intro v
              by_cases hv : gInU G S v <;> by_cases ha' : G.Adj v y
              · have hsym : G.Adj y v := G.symm ha'; simp [hv, ha', hsym, Int.mul_comm]
              · have hsym : ¬ G.Adj y v := fun h => ha' (G.symm h); simp [hv, ha', hsym]
              · simp [hv, ha']
              · simp [hv, ha']
            · simp only [hy, ↓reduceIte]; symm
              refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
              have : ¬ (gInU G S v ∧ gInU G S y ∧ G.Adj v y) := fun h => hy h.2.1
              simp
          rw [hL, hR, sumFinInt_comm]
        omega
      have hSN_2 : sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y * gDU G wI S y else 0) ≤
          aI * E - EpsSq := by
        have hle : sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y * gDU G wI S y else 0) ≤
            sumFinInt (fun y => if gInU G S y then aI * (wI y * gEps G wI S aI y) - wI y * (gEps G wI S aI y) ^ 2 else 0) := by
          apply sumFinInt_le; intro y
          by_cases hy : gInU G S y
          · simp only [hy, ↓reduceIte]
            have hdu_le : gDU G wI S y ≤ aI - gEps G wI S aI y := by
              have hd := C.hdU_plus_dZ y; have hdz : 0 ≤ gDZ G wI S y := wtSet_nonneg C.hw_nn _; omega
            have hm := Int.mul_le_mul_of_nonneg_left hdu_le (Int.mul_nonneg (C.hw_nn y) (C.heps_nn y))
            grind
          · simp [hy]
        have heq : sumFinInt (fun y => if gInU G S y then aI * (wI y * gEps G wI S aI y) - wI y * (gEps G wI S aI y) ^ 2 else 0) =
            aI * E - EpsSq := by
          dsimp only [E, gE, EpsSq]; rw [← sumFinInt_mul_left, ← sumFinInt_sub]
          apply sumFinInt_congr; intro y; by_cases hy : gInU G S y <;> simp [hy]
        omega
      have hm1 := Int.mul_le_mul_of_nonneg_left hSN_2 (Int.le_of_lt C.heta_pos)
      have hm2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans hSN_1 hm1) (Int.le_of_lt C.hWU_pos)
      have hm3 := Int.mul_le_mul_of_nonneg_left hE_sq (Int.le_of_lt C.heta_pos)
      grind
    have hmul_S := Int.mul_le_mul_of_nonneg_left hS_decomp (show 0 ≤ 113 * W_U by have := C.hWU_pos; omega)
    have hmul_M := Int.mul_le_mul_of_nonneg_left hSM_le (Int.le_of_lt C.hWU_pos)
    have hmul_N := Int.mul_le_mul_of_nonneg_left hSN_le (by decide : (0 : Int) ≤ 113)
    dsimp only [Sall] at hmul_S
    grind
  have hM0sg_le : M0sg_graph_int aI W_Z eta E B ≤ 0 := by
    dsimp only [M0sg_graph_int]; rw [hWU_eq]; omega
  exact ⟨hM0_le, hM0sg_le⟩

/-! ### Section 4: Part 3 — Lemma 5 `(★)`, Theorem D `(F3-gen)`, and `(F3-16)` -/

/-- **Lemma 5 (Pointwise 5-Term `C_5` Inequality `(★)` via Pure-`Int` Weighted König Flow):** -/
private theorem thm16_lemma5_star {n : Nat} {G : Graph (Fin n)} {wI : Fin n → Int}
    {S : Fin n → Prop} {aI : Int} (C : Thm16Core G wI S aI)
    {z x y : Fin n} (hUz : gInU G S z) (hUx : gInU G S x) (hUy : gInU G S y)
    (hzx : G.Adj z x) (hzy : G.Adj z y) (_hneq : ¬ gEquivU G S x y) :
    let eta := 7 * aI - wtSet wI S
    let Astar (u : Fin n) : Prop := gInU G S u ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ gMset G S z u
    let Bstar (v' : Fin n) : Prop := gInU G S v' ∧ G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ gMset G S z v'
    gCW G wI S x y * (aI - gCW G wI S x y) +
    sumFinInt (fun u => if Astar u then wI u * gCW G wI S z u else 0) +
    sumFinInt (fun v' => if Bstar v' then wI v' * gCW G wI S z v' else 0) ≤
    (eta - gEps G wI S aI z) * (aI - gCW G wI S x y) -
    (gEps G wI S aI x + gEps G wI S aI y) * (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y) := by
  let eta := 7 * aI - wtSet wI S
  let etaz := eta - gEps G wI S aI z
  have hetaz_pos : 0 < etaz := by have := C.hU_eps_lt z hUz; dsimp only [etaz, eta]; omega
  let Aset (u : Fin n) : Prop := S u ∧ G.Adj x u ∧ ¬ G.Adj y u
  let Bset (v' : Fin n) : Prop := S v' ∧ G.Adj y v' ∧ ¬ G.Adj x v'
  let Cset (u : Fin n) : Prop := S u ∧ G.Adj x u ∧ G.Adj y u
  let Astar (u : Fin n) : Prop := gInU G S u ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ gMset G S z u
  let Bstar (v' : Fin n) : Prop := gInU G S v' ∧ G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ gMset G S z v'
  have hdisjAB : ∀ u, ¬ (Aset u ∧ Bset u) := fun _ ⟨h1, h2⟩ => h1.2.2 h2.2.1
  -- Apply Lemma 4 (weighted_konig_flow) on G[Aset, Bset]
  obtain ⟨m, Scov, hm_valid, hScov_sub, hScov_cov, hfv_eq⟩ :=
    weighted_konig_flow G wI C.hw_nn Aset Bset hdisjAB
  -- Lower bound M = flowVal m = wtSet wI Scov ≥ aI - eps x - eps y - cW x y
  have hA_eq : wtSet wI Aset = gDW G wI S x - gCW G wI S x y := by
    have hp := wtSet_partition wI (fun u => S u ∧ G.Adj x u) (fun u => G.Adj y u)
    have h1 : wtSet wI (fun u => (S u ∧ G.Adj x u) ∧ G.Adj y u) = gCW G wI S x y :=
      wtSet_congr wI fun _ => ⟨fun ⟨⟨hs, hx⟩, hy⟩ => ⟨hs, hx, hy⟩, fun ⟨hs, hx, hy⟩ => ⟨⟨hs, hx⟩, hy⟩⟩
    have h2 : wtSet wI (fun u => (S u ∧ G.Adj x u) ∧ ¬ G.Adj y u) = wtSet wI Aset :=
      wtSet_congr wI fun _ => ⟨fun ⟨⟨hs, hx⟩, hy⟩ => ⟨hs, hx, hy⟩, fun ⟨hs, hx, hy⟩ => ⟨⟨hs, hx⟩, hy⟩⟩
    dsimp only [gDW]; omega
  have hB_eq : wtSet wI Bset = gDW G wI S y - gCW G wI S x y := by
    have hp := wtSet_partition wI (fun u => S u ∧ G.Adj y u) (fun u => G.Adj x u)
    have h1 : wtSet wI (fun u => (S u ∧ G.Adj y u) ∧ G.Adj x u) = gCW G wI S x y :=
      wtSet_congr wI fun _ => ⟨fun ⟨⟨hs, hy⟩, hx⟩ => ⟨hs, hx, hy⟩, fun ⟨hs, hx, hy⟩ => ⟨⟨hs, hy⟩, hx⟩⟩
    have h2 : wtSet wI (fun u => (S u ∧ G.Adj y u) ∧ ¬ G.Adj x u) = wtSet wI Bset :=
      wtSet_congr wI fun _ => ⟨fun ⟨⟨hs, hy⟩, hx⟩ => ⟨hs, hy, hx⟩, fun ⟨hs, hy, hx⟩ => ⟨⟨hs, hy⟩, hx⟩⟩
    dsimp only [gDW]; omega
  have hM_lb : aI - gEps G wI S aI x - gEps G wI S aI y - gCW G wI S x y ≤ flowVal m := by
    let Iind (u : Fin n) : Prop := ((Aset u ∨ Bset u) ∧ ¬ Scov u) ∨ Cset u
    have hI_ind : ∀ u v, Iind u → Iind v → ¬ G.Adj u v := by
      intro u v hu hv huv
      rcases hu with ⟨hABu, hnu⟩ | hCu <;> rcases hv with ⟨hABv, hnv⟩ | hCv
      · rcases hABu with hAu | hBu <;> rcases hABv with hAv | hBv
        · exact nbhd_indep C.hF.1 hAu.2.1 hAv.2.1 huv
        · exact (hScov_cov u v hAu hBv huv).elim hnu hnv
        · exact (hScov_cov v u hAv hBu (G.symm huv)).elim hnv hnu
        · exact nbhd_indep C.hF.1 hBu.2.1 hBv.2.1 huv
      · rcases hABu with hAu | hBu
        · exact nbhd_indep C.hF.1 hAu.2.1 hCv.2.1 huv
        · exact nbhd_indep C.hF.1 hBu.2.1 hCv.2.2 huv
      · rcases hABv with hAv | hBv
        · exact nbhd_indep C.hF.1 hCu.2.1 hAv.2.1 huv
        · exact nbhd_indep C.hF.1 hCu.2.2 hBv.2.1 huv
      · exact nbhd_indep C.hF.1 hCu.2.1 hCv.2.1 huv
    have hI_le : wtSet wI Iind ≤ aI := C.ha_ind Iind (fun u hu => by
      rcases hu with ⟨hAB, _⟩ | hC
      · exact hAB.elim (fun h => h.1) (fun h => h.1)
      · exact hC.1) hI_ind
    have hI_wt : wtSet wI Iind = wtSet wI Aset + wtSet wI Bset - wtSet wI Scov + gCW G wI S x y := by
      have hdisjC : ∀ u, ¬ (((Aset u ∨ Bset u) ∧ ¬ Scov u) ∧ Cset u) := fun u ⟨⟨hAB, _⟩, hC⟩ =>
        hAB.elim (fun hA => hA.2.2 hC.2.2) (fun hB => hB.2.2 hC.2.1)
      rw [wtSet_union_disjoint wI hdisjC]
      have hp := wtSet_partition wI (fun u => Aset u ∨ Bset u) Scov
      have h1 : wtSet wI (fun u => (Aset u ∨ Bset u) ∧ Scov u) = wtSet wI Scov :=
        wtSet_congr wI fun u => ⟨fun h => h.2, fun h => ⟨hScov_sub u h, h⟩⟩
      have h2 : wtSet wI (fun u => Aset u ∨ Bset u) = wtSet wI Aset + wtSet wI Bset :=
        wtSet_union_disjoint wI hdisjAB
      change wtSet wI (fun u => (Aset u ∨ Bset u) ∧ ¬ Scov u) + gCW G wI S x y = _
      omega
    dsimp only [gEps] at *
    omega
  -- For every active flow edge (u, v') with m u v' > 0, (x, z, y, v', u) is a C5
  have hedge_le : ∀ u v', m u v' * (gCW G wI S z u + gCW G wI S z v') ≤
      m u v' * (etaz - gEps G wI S aI x - gEps G wI S aI y - gCW G wI S x y) := by
    intro u v'
    have hnn := hm_valid.nonneg u v'
    by_cases hpos : 0 < m u v'
    · obtain ⟨hAu, hBv', huv'⟩ := hm_valid.supp u v' hpos
      let c : Fin 5 → Fin n := fun i => match i.val with | 0 => x | 1 => z | 2 => y | 3 => v' | _ => u
      have hc : IsC5 G c := gFin5_elim (G.symm hzx) hzy hBv'.2.1 (G.symm huv') (G.symm hAu.2.1)
      have hSc : ∀ i, S (c i) := gFin5_elim hUx.1 hUz.1 hUy.1 hBv'.1 hAu.1
      have hm := C.hMasterC5 c hc hSc
      have he3 := C.heps_nn v'; have he4 := C.heps_nn u
      have hc2 : 0 ≤ gCW G wI S y u := wtSet_nonneg C.hw_nn _
      have hc3 : 0 ≤ gCW G wI S v' x := wtSet_nonneg C.hw_nn _
      have hcu_s : gCW G wI S u z = gCW G wI S z u := gCW_symm u z
      have hle : gCW G wI S z u + gCW G wI S z v' ≤ etaz - gEps G wI S aI x - gEps G wI S aI y - gCW G wI S x y := by
        change (gEps G wI S aI x + gEps G wI S aI z + gEps G wI S aI y + gEps G wI S aI v' + gEps G wI S aI u) +
          (gCW G wI S x y + gCW G wI S z v' + gCW G wI S y u + gCW G wI S v' x + gCW G wI S u z) ≤ eta at hm
        dsimp only [etaz]; omega
      exact Int.mul_le_mul_of_nonneg_left hle hnn
    · have hz0 : m u v' = 0 := by omega
      rw [hz0]; simp
  have hflow_sum : sumFinInt (fun u => rowSum m u * gCW G wI S z u) +
      sumFinInt (fun v' => colSum m v' * gCW G wI S z v') ≤
      flowVal m * (etaz - gEps G wI S aI x - gEps G wI S aI y - gCW G wI S x y) := by
    have h1 := sumFinInt_le fun u => sumFinInt_le fun v' => hedge_le u v'
    have hL : sumFinInt (fun u => sumFinInt (fun v' => m u v' * (gCW G wI S z u + gCW G wI S z v'))) =
        sumFinInt (fun u => rowSum m u * gCW G wI S z u) + sumFinInt (fun v' => colSum m v' * gCW G wI S z v') := by
      have hsp : sumFinInt (fun u => sumFinInt (fun v' => m u v' * (gCW G wI S z u + gCW G wI S z v'))) =
          sumFinInt (fun u => sumFinInt (fun v' => m u v' * gCW G wI S z u)) +
          sumFinInt (fun u => sumFinInt (fun v' => m u v' * gCW G wI S z v')) := by
        rw [← sumFinInt_add]
        apply sumFinInt_congr; intro u; rw [← sumFinInt_add]
        apply sumFinInt_congr; intro v'; exact Int.mul_add _ _ _
      rw [hsp]; congr 1
      · apply sumFinInt_congr; intro u; exact sumFinInt_mul_right _ _
      · rw [sumFinInt_comm]; apply sumFinInt_congr; intro v'; exact sumFinInt_mul_right _ _
    have hR : sumFinInt (fun u => sumFinInt (fun v' => m u v' * (etaz - gEps G wI S aI x - gEps G wI S aI y - gCW G wI S x y))) =
        flowVal m * (etaz - gEps G wI S aI x - gEps G wI S aI y - gCW G wI S x y) := by
      unfold flowVal rowSum
      rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro u; exact sumFinInt_mul_right _ _
    omega
  -- Lower bound rowSum / colSum sums on Astar / Bstar
  have hRow_lb : sumFinInt (fun u => if Astar u then wI u * gCW G wI S z u else 0) -
      etaz * (wtSet wI Aset - flowVal m) ≤ sumFinInt (fun u => rowSum m u * gCW G wI S z u) := by
    have hgap : wtSet wI Aset - flowVal m = sumFinInt (fun u => (if Aset u then wI u else 0) - rowSum m u) := by
      unfold wtSet flowVal; rw [sumFinInt_sub]
      congr 1; exact sumFinInt_congr fun u => by by_cases h : Aset u <;> simp [h]
    rw [hgap, ← sumFinInt_mul_left, ← sumFinInt_sub]
    apply sumFinInt_le; intro u
    have hrow_nn : 0 ≤ rowSum m u := sumFinInt_nonneg fun v' => hm_valid.nonneg u v'
    have hrow_le := hm_valid.row_le u
    have hc_nn : 0 ≤ gCW G wI S z u := wtSet_nonneg C.hw_nn _
    by_cases hAs : Astar u
    · have hAu : Aset u := ⟨hAs.1.1, hAs.2.1, hAs.2.2.1⟩
      have hneq_zu : ¬ gEquivU G S z u := fun h => hAs.2.2.2 ⟨hAs.1, h⟩
      have hc_lt : gCW G wI S z u < etaz := C.hLemma2_all z u hUz hAs.1 hneq_zu
      simp only [hAs, hAu, ↓reduceIte] at hrow_le ⊢
      have hm := Int.mul_le_mul_of_nonneg_left (show gCW G wI S z u ≤ etaz by omega) (show 0 ≤ wI u - rowSum m u by omega)
      grind
    · simp only [hAs, ↓reduceIte]
      have h1 : 0 ≤ etaz * ((if Aset u then wI u else 0) - rowSum m u) :=
        Int.mul_nonneg (Int.le_of_lt hetaz_pos) (by by_cases hA : Aset u <;> simp [hA] at hrow_le ⊢ <;> omega)
      have h2 : 0 ≤ rowSum m u * gCW G wI S z u := Int.mul_nonneg hrow_nn hc_nn
      omega
  have hCol_lb : sumFinInt (fun v' => if Bstar v' then wI v' * gCW G wI S z v' else 0) -
      etaz * (wtSet wI Bset - flowVal m) ≤ sumFinInt (fun v' => colSum m v' * gCW G wI S z v') := by
    have hfv_col : flowVal m = sumFinInt (fun v' => colSum m v') := sumFinInt_comm m
    have hgap : wtSet wI Bset - flowVal m = sumFinInt (fun v' => (if Bset v' then wI v' else 0) - colSum m v') := by
      rw [hfv_col]; unfold wtSet; rw [sumFinInt_sub]
      congr 1; exact sumFinInt_congr fun v' => by by_cases h : Bset v' <;> simp [h]
    rw [hgap, ← sumFinInt_mul_left, ← sumFinInt_sub]
    apply sumFinInt_le; intro v'
    have hcol_nn : 0 ≤ colSum m v' := sumFinInt_nonneg fun u => hm_valid.nonneg u v'
    have hcol_le := hm_valid.col_le v'
    have hc_nn : 0 ≤ gCW G wI S z v' := wtSet_nonneg C.hw_nn _
    by_cases hBs : Bstar v'
    · have hBv' : Bset v' := ⟨hBs.1.1, hBs.2.1, hBs.2.2.1⟩
      have hneq_zv : ¬ gEquivU G S z v' := fun h => hBs.2.2.2 ⟨hBs.1, h⟩
      have hc_lt : gCW G wI S z v' < etaz := C.hLemma2_all z v' hUz hBs.1 hneq_zv
      simp only [hBs, hBv', ↓reduceIte] at hcol_le ⊢
      have hm := Int.mul_le_mul_of_nonneg_left (show gCW G wI S z v' ≤ etaz by omega) (show 0 ≤ wI v' - colSum m v' by omega)
      grind
    · simp only [hBs, ↓reduceIte]
      have h1 : 0 ≤ etaz * ((if Bset v' then wI v' else 0) - colSum m v') :=
        Int.mul_nonneg (Int.le_of_lt hetaz_pos) (by by_cases hB : Bset v' <;> simp [hB] at hcol_le ⊢ <;> omega)
      have h2 : 0 ≤ colSum m v' * gCW G wI S z v' := Int.mul_nonneg hcol_nn hc_nn
      omega
  -- Combine with M ≥ aI - s - c and lemma14_2_star_id!
  let sxy := gEps G wI S aI x + gEps G wI S aI y
  let cxy := gCW G wI S x y
  have hAB_sum : wtSet wI Aset + wtSet wI Bset = 2 * aI - sxy - 2 * cxy := by
    dsimp only [sxy, cxy, gEps] at *; omega
  have hcoef_pos : 0 < etaz + sxy + cxy := by
    have := C.heps_nn x; have := C.heps_nn y; have hc_nn : 0 ≤ cxy := wtSet_nonneg C.hw_nn _
    dsimp only [sxy]; omega
  have hM_sub := Int.mul_le_mul_of_nonneg_left hM_lb (Int.le_of_lt hcoef_pos)
  have hms : (etaz + sxy + cxy) * (aI - sxy - cxy) ≤ (etaz + sxy + cxy) * flowVal m := by
    have heq : aI - sxy - cxy = aI - gEps G wI S aI x - gEps G wI S aI y - gCW G wI S x y := by
      dsimp only [sxy, cxy]; omega
    rw [heq]; exact hM_sub
  have hsum_AB : sumFinInt (fun u => if Astar u then wI u * gCW G wI S z u else 0) +
      sumFinInt (fun v' => if Bstar v' then wI v' * gCW G wI S z v' else 0) ≤
      etaz * (wtSet wI Aset + wtSet wI Bset) - (etaz + sxy + cxy) * flowVal m := by
    have hfs : flowVal m * (etaz - gEps G wI S aI x - gEps G wI S aI y - gCW G wI S x y) =
        flowVal m * (etaz - sxy - cxy) := by
      have heq : etaz - gEps G wI S aI x - gEps G wI S aI y - gCW G wI S x y = etaz - sxy - cxy := by
        dsimp only [sxy, cxy]; omega
      rw [heq]
    have h1 : etaz * (wtSet wI Aset - flowVal m) + etaz * (wtSet wI Bset - flowVal m) +
        flowVal m * (etaz - sxy - cxy) =
        etaz * (wtSet wI Aset + wtSet wI Bset) - (etaz + sxy + cxy) * flowVal m := by grind
    omega
  have h2 : etaz * (2 * aI - sxy - 2 * cxy) - (etaz + sxy + cxy) * (aI - sxy - cxy) =
      etaz * (aI - cxy) - sxy * (aI - sxy - 2 * cxy) - cxy * (aI - cxy) := by grind
  rw [hAB_sum] at hsum_AB
  have h3 : cxy * (aI - cxy) + sumFinInt (fun u => if Astar u then wI u * gCW G wI S z u else 0) +
      sumFinInt (fun v' => if Bstar v' then wI v' * gCW G wI S z v' else 0) ≤
      etaz * (aI - cxy) - sxy * (aI - sxy - 2 * cxy) := by omega
  simpa only [etaz, sxy, cxy, eta, Int.sub_sub] using h3

set_option maxHeartbeats 1200000 in
/-- **Theorem D (`(F3-gen)` → `(F3-16)`):**
    Proves `F3_graph_int rN rD kN kD e0 zeta ... ≤ 0` for `(1, 3, 1, 1)` and `(2, 5, 6, 5)`. -/
private theorem thm16_F3_poly {n : Nat} {G : Graph (Fin n)} {wI : Fin n → Int}
    {S : Fin n → Prop} {aI : Int} (C : Thm16Core G wI S aI)
    (he_lo : aI ≤ 4 * (7 * aI - wtSet wI S))
    (rN rD kN kD : Int)
    (hcase : (rN = 1 ∧ rD = 3 ∧ kN = 1 ∧ kD = 1) ∨ (rN = 2 ∧ rD = 5 ∧ kN = 6 ∧ kD = 5))
    (e0 zeta : Bool)
    (he0_f : e0 = false → 3 * (7 * aI - wtSet wI S) ≤ aI)
    (he0_t : e0 = true → aI ≤ 3 * (7 * aI - wtSet wI S)) :
    F3_graph_int rN rD kN kD e0 zeta aI (wtSet wI (gInZ G S)) (7 * aI - wtSet wI S)
      (gE G wI S aI) (gB G wI S) ≤ 0 := by
  let W := wtSet wI S
  let W_U := wtSet wI (gInU G S)
  let W_Z := wtSet wI (gInZ G S)
  let eta := 7 * aI - W
  let A := gA G wI S
  let B := gB G wI S
  let E := gE G wI S aI
  have hWU_eq : 7 * aI - eta - W_Z = W_U := by have := C.hWU_plus_WZ; dsimp only [eta, W_U, W_Z, W]; omega
  -- Sum Lemma 5 (★) weighted by wI z * wI x * wI y over (z, x, y) with z ∈ U, x, y ∈ N_U(z), x ≉ y
  let goodT (z x y : Fin n) : Prop :=
    gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y
  let Astar (z x y u : Fin n) : Prop := gInU G S u ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ gMset G S z u
  have hStarSum := sumFinInt_le fun z => sumFinInt_le fun x => sumFinInt_le fun y =>
    show (if goodT z x y then wI z * wI x * wI y * (
        gCW G wI S x y * (aI - gCW G wI S x y) +
        sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) +
        sumFinInt (fun v' => if Astar z y x v' then wI v' * gCW G wI S z v' else 0)) else 0) ≤
      (if goodT z x y then wI z * wI x * wI y * (
        (eta - gEps G wI S aI z) * (aI - gCW G wI S x y) -
        (gEps G wI S aI x + gEps G wI S aI y) * (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y)) else 0) from by
      by_cases hg : goodT z x y
      · simp only [hg, ↓reduceIte]
        have h5 := thm16_lemma5_star C hg.1 hg.2.1 hg.2.2.2.1 hg.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2
        exact Int.mul_le_mul_of_nonneg_left h5 (Int.mul_nonneg (Int.mul_nonneg (C.hw_nn z) (C.hw_nn x)) (C.hw_nn y))
      · simp [hg]
  -- Evaluate each summed term cleanly using Z-disjointness (cU = cW for x ≉ y):
  -- Helper: ∑_{z∈U} if G.Adj z x ∧ G.Adj z y then wI z else 0 = cW x y whenever x ≉ y in U!
  have hsumZ_cW : ∀ x y, gInU G S x → gInU G S y → ¬ gEquivU G S x y →
      sumFinInt (fun z => if gInU G S z ∧ G.Adj z x ∧ G.Adj z y then wI z else 0) = gCW G wI S x y := by
    intro x y hUx hUy hneq
    rw [← C.hZ_disj x y hUx hUy hneq]
    unfold gCU wtSet
    apply sumFinInt_congr; intro z
    by_cases hz : gInU G S z <;> by_cases h1 : G.Adj z x <;> by_cases h2 : G.Adj z y
    · simp [hz, h1, h2, G.symm h1, G.symm h2]
    · have h2' : ¬ G.Adj y z := fun h => h2 (G.symm h); simp [hz, h1, h2, h2']
    · have h1' : ¬ G.Adj x z := fun h => h1 (G.symm h); simp [hz, h1, h2, h1']
    · have h1' : ¬ G.Adj x z := fun h => h1 (G.symm h); simp [hz, h1, h2, h1']
    · simp [hz]
    · simp [hz]
    · simp [hz]
    · simp [hz]
  -- Helper sum over (x, y) ∈ U × U with x ≉ y of wI x * wI y * F(x, y) * cW x y:
  have hCollapseZ : ∀ (F : Fin n → Fin n → Int),
      sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if goodT z x y then wI z * wI x * wI y * F x y else 0))) =
      sumFinInt (fun x => sumFinInt (fun y =>
        if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then wI x * wI y * gCW G wI S x y * F x y else 0)) := by
    intro F
    rw [sumFinInt_comm]
    apply sumFinInt_congr; intro x
    rw [sumFinInt_comm]
    apply sumFinInt_congr; intro y
    by_cases hxy : gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y
    · have heq : sumFinInt (fun z => if goodT z x y then wI z * wI x * wI y * F x y else 0) =
          sumFinInt (fun z => if gInU G S z ∧ G.Adj z x ∧ G.Adj z y then wI z else 0) * (wI x * wI y * F x y) := by
        rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro z
        have hiff : goodT z x y ↔ (gInU G S z ∧ G.Adj z x ∧ G.Adj z y) :=
          ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, hxy.1, h2, hxy.2.1, h3, hxy.2.2⟩⟩
        by_cases hz : gInU G S z ∧ G.Adj z x ∧ G.Adj z y
        · simp [hz, hiff.mpr hz]; grind
        · have hz' : ¬ goodT z x y := fun h => hz (hiff.mp h)
          simp [hz, hz']
      rw [heq, hsumZ_cW x y hxy.1 hxy.2.1 hxy.2.2]
      simp only [hxy]; grind
    · simp only [hxy, ↓reduceIte]
      refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero
      have : ¬ goodT z x y := fun h => hxy ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
      simp [this]
  -- Split LHS & RHS of hStarSum into named sums:
  let T1 : Int := sumFinInt (fun x => sumFinInt (fun y =>
    if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then wI x * wI y * (gCW G wI S x y) ^ 2 * (aI - gCW G wI S x y) else 0))
  let T4 : Int := sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
    if goodT z x y then wI z * wI x * wI y * sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) else 0)))
  let R1 : Int := sumFinInt (fun x => sumFinInt (fun y =>
    if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then wI x * wI y * gCW G wI S x y * eta * (aI - gCW G wI S x y) else 0))
  let Rzeta : Int := sumFinInt (fun z => if gInU G S z then wI z * gEps G wI S aI z *
    sumFinInt (fun x => sumFinInt (fun y =>
      if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then
        wI x * wI y * (aI - gCW G wI S x y) else 0)) else 0)
  let Reps : Int := sumFinInt (fun x => sumFinInt (fun y =>
    if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then
      wI x * wI y * gCW G wI S x y * (gEps G wI S aI x + gEps G wI S aI y) *
        (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y) else 0))
  -- Symmetry of Terms 4 & 5
  have hT45_symm : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
      if goodT z x y then wI z * wI x * wI y * sumFinInt (fun v' => if Astar z y x v' then wI v' * gCW G wI S z v' else 0) else 0))) = T4 := by
    apply sumFinInt_congr; intro z
    rw [sumFinInt_comm]
    apply sumFinInt_congr; intro x
    apply sumFinInt_congr; intro y
    have hsym : goodT z y x ↔ goodT z x y :=
      ⟨fun h => ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, fun he => h.2.2.2.2.2 (gEquiv_symm he)⟩,
       fun h => ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, fun he => h.2.2.2.2.2 (gEquiv_symm he)⟩⟩
    by_cases h : goodT z x y
    · simp only [h, hsym.mpr h, ↓reduceIte]; grind
    · have h' : ¬ goodT z y x := fun g => h (hsym.mp g)
      simp [h, h']
  have hStarSplit : T1 + 2 * T4 + Rzeta + Reps ≤ R1 := by
    have hL : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if goodT z x y then wI z * wI x * wI y * (
          gCW G wI S x y * (aI - gCW G wI S x y) +
          sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) +
          sumFinInt (fun v' => if Astar z y x v' then wI v' * gCW G wI S z v' else 0)) else 0))) = T1 + 2 * T4 := by
      have hsp : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if goodT z x y then wI z * wI x * wI y * (
            gCW G wI S x y * (aI - gCW G wI S x y) +
            sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) +
            sumFinInt (fun v' => if Astar z y x v' then wI v' * gCW G wI S z v' else 0)) else 0))) =
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if goodT z x y then wI z * wI x * wI y * (gCW G wI S x y * (aI - gCW G wI S x y)) else 0))) +
          T4 +
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if goodT z x y then wI z * wI x * wI y * sumFinInt (fun v' => if Astar z y x v' then wI v' * gCW G wI S z v' else 0) else 0))) := by
        rw [← sumFinInt_add, ← sumFinInt_add]; apply sumFinInt_congr; intro z
        rw [← sumFinInt_add, ← sumFinInt_add]; apply sumFinInt_congr; intro x
        rw [← sumFinInt_add, ← sumFinInt_add]; apply sumFinInt_congr; intro y
        by_cases h : goodT z x y <;> simp [h]; grind
      rw [hsp, hT45_symm, hCollapseZ (fun x y => gCW G wI S x y * (aI - gCW G wI S x y))]
      have hT1eq : sumFinInt (fun x => sumFinInt (fun y =>
          if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then
            wI x * wI y * gCW G wI S x y * (gCW G wI S x y * (aI - gCW G wI S x y)) else 0)) = T1 := by
        apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
        by_cases h : gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y <;> simp [h]; grind
      rw [hT1eq]; omega
    have hR : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if goodT z x y then wI z * wI x * wI y * (
          (eta - gEps G wI S aI z) * (aI - gCW G wI S x y) -
          (gEps G wI S aI x + gEps G wI S aI y) * (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y)) else 0))) =
        R1 - Rzeta - Reps := by
      have hsp : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if goodT z x y then wI z * wI x * wI y * (
            (eta - gEps G wI S aI z) * (aI - gCW G wI S x y) -
            (gEps G wI S aI x + gEps G wI S aI y) * (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y)) else 0))) =
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if goodT z x y then wI z * wI x * wI y * (eta * (aI - gCW G wI S x y)) else 0))) -
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if goodT z x y then wI z * wI x * wI y * (gEps G wI S aI z * (aI - gCW G wI S x y)) else 0))) -
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if goodT z x y then wI z * wI x * wI y * ((gEps G wI S aI x + gEps G wI S aI y) *
              (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y)) else 0))) := by
        rw [← sumFinInt_sub, ← sumFinInt_sub]; apply sumFinInt_congr; intro z
        rw [← sumFinInt_sub, ← sumFinInt_sub]; apply sumFinInt_congr; intro x
        rw [← sumFinInt_sub, ← sumFinInt_sub]; apply sumFinInt_congr; intro y
        by_cases h : goodT z x y <;> simp [h]; grind
      rw [hsp, hCollapseZ (fun x y => eta * (aI - gCW G wI S x y)),
          hCollapseZ (fun x y => (gEps G wI S aI x + gEps G wI S aI y) *
            (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y))]
      have hR1eq : sumFinInt (fun x => sumFinInt (fun y =>
          if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then
            wI x * wI y * gCW G wI S x y * (eta * (aI - gCW G wI S x y)) else 0)) = R1 := by
        apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
        by_cases h : gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y <;> simp [h]; grind
      have hRzEq : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if goodT z x y then wI z * wI x * wI y * (gEps G wI S aI z * (aI - gCW G wI S x y)) else 0))) = Rzeta := by
        apply sumFinInt_congr; intro z
        by_cases hz : gInU G S z
        · simp only [hz, ↓reduceIte, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro x
          apply sumFinInt_congr; intro y
          by_cases h : gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y
          · have hg : goodT z x y := ⟨hz, h⟩
            simp only [h, hg, ↓reduceIte]; grind
          · have hng : ¬ goodT z x y := fun g => h g.2
            simp [h, hng]
        · simp only [hz, ↓reduceIte]
          refine (sumFinInt_congr fun x => ?_).trans sumFinInt_zero
          refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
          have hng : ¬ goodT z x y := fun g => hz g.1
          simp [hng]
      have hReEq : sumFinInt (fun x => sumFinInt (fun y =>
          if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then
            wI x * wI y * gCW G wI S x y * ((gEps G wI S aI x + gEps G wI S aI y) *
              (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y)) else 0)) = Reps := by
        apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
        by_cases h : gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y <;> simp [h]; grind
      rw [hR1eq, hRzEq, hReEq]
    omega
  -- Step 2 of Theorem D: Decompose T4 = T4_full - T4_eq
  let T4_full : Int := sumFinInt (fun z => sumFinInt (fun u =>
    if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
      wI z * wI u * (gCW G wI S z u) ^ 2 * (aI - gEps G wI S aI z - gDZ G wI S z - gCW G wI S z u) else 0))
  let T4_eq : Int := sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
    if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y then
      wI z * wI x * wI y * sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) else 0)))
  have hT4_eq_decomp : T4 = T4_full - T4_eq := by
    have hfull_eq : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y then
          wI z * wI x * wI y * sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) else 0))) =
        T4_full := by
      apply sumFinInt_congr; intro z
      by_cases hz : gInU G S z
      · -- Swap (x, y) with u
        have hswap1 : sumFinInt (fun x => sumFinInt (fun y =>
            if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y then
              wI z * wI x * wI y * sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) else 0)) =
            sumFinInt (fun u => sumFinInt (fun x => sumFinInt (fun y =>
              if gInU G S u ∧ ¬ gEquivU G S z u ∧ (gInU G S x ∧ G.Adj z x ∧ G.Adj x u) ∧
                 (gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u) then
                wI z * wI x * wI y * (wI u * gCW G wI S z u) else 0))) := by
          have h1 : sumFinInt (fun x => sumFinInt (fun y =>
              if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y then
                wI z * wI x * wI y * sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) else 0)) =
              sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun u =>
                if gInU G S u ∧ ¬ gEquivU G S z u ∧ (gInU G S x ∧ G.Adj z x ∧ G.Adj x u) ∧
                   (gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u) then
                  wI z * wI x * wI y * (wI u * gCW G wI S z u) else 0))) := by
            apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
            by_cases hxy : gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y
            · simp only [hz, hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2, and_self, true_and, ↓reduceIte, ← sumFinInt_mul_left]
              apply sumFinInt_congr; intro u
              by_cases hu : Astar z x y u
              · have hne : ¬ gEquivU G S z u := fun he => hu.2.2.2 ⟨hu.1, he⟩
                simp [hu, hu.1, hu.2.1, hu.2.2.1, hne]
              · have hno : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ G.Adj x u ∧ ¬ G.Adj y u) :=
                  fun ⟨h1, hne, h2, h3⟩ => hu ⟨h1, h2, h3, fun hm => hne hm.2⟩
                simp [hu, hno]
            · have hnot : ¬ (gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y) := fun g => hxy g.2
              simp only [hnot, ↓reduceIte]; symm
              refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
              have hno : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ (gInU G S x ∧ G.Adj z x ∧ G.Adj x u) ∧
                  (gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u)) :=
                fun g => hxy ⟨g.2.2.1.1, g.2.2.1.2.1, g.2.2.2.1, g.2.2.2.2.1⟩
              simp [hno]
          rw [h1]
          calc sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun u =>
                if gInU G S u ∧ ¬ gEquivU G S z u ∧ (gInU G S x ∧ G.Adj z x ∧ G.Adj x u) ∧
                   (gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u) then
                  wI z * wI x * wI y * (wI u * gCW G wI S z u) else 0)))
              = sumFinInt (fun x => sumFinInt (fun u => sumFinInt (fun y =>
                if gInU G S u ∧ ¬ gEquivU G S z u ∧ (gInU G S x ∧ G.Adj z x ∧ G.Adj x u) ∧
                   (gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u) then
                  wI z * wI x * wI y * (wI u * gCW G wI S z u) else 0))) :=
                sumFinInt_congr fun _ => sumFinInt_comm _
            _ = _ := sumFinInt_comm _
        rw [hswap1]
        apply sumFinInt_congr; intro u
        by_cases hu : gInU G S u ∧ ¬ gEquivU G S z u
        · have hfact : sumFinInt (fun x => sumFinInt (fun y =>
              if gInU G S u ∧ ¬ gEquivU G S z u ∧ (gInU G S x ∧ G.Adj z x ∧ G.Adj x u) ∧
                 (gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u) then
                wI z * wI x * wI y * (wI u * gCW G wI S z u) else 0)) =
              wtSet wI (fun x => gInU G S x ∧ G.Adj z x ∧ G.Adj x u) *
              wtSet wI (fun y => gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u) *
              (wI z * wI u * gCW G wI S z u) := by
            unfold wtSet
            rw [← sumFinInt_mul_right, ← sumFinInt_mul_right]
            apply sumFinInt_congr; intro x
            by_cases hx : gInU G S x ∧ G.Adj z x ∧ G.Adj x u
            · simp only [hx]
              rw [← sumFinInt_mul_left, ← sumFinInt_mul_right]
              apply sumFinInt_congr; intro y
              by_cases hy : gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u
              · simp only [hu.1, hu.2, hy, and_self, ↓reduceIte]; grind
              · have hno : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ (gInU G S x ∧ G.Adj z x ∧ G.Adj x u) ∧
                    (gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u)) := fun g => hy g.2.2.2
                simp [hy]
            · simp only [hx, ↓reduceIte, Int.zero_mul]
              refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
              have hno : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ (gInU G S x ∧ G.Adj z x ∧ G.Adj x u) ∧
                  (gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u)) := fun g => hx g.2.2.1
              simp
          have hcx : wtSet wI (fun x => gInU G S x ∧ G.Adj z x ∧ G.Adj x u) = gCW G wI S z u := by
            rw [← C.hZ_disj z u hz hu.1 hu.2]
            apply wtSet_congr; intro x
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, G.symm h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, G.symm h3⟩⟩
          have hcy : wtSet wI (fun y => gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u) =
              aI - gEps G wI S aI z - gDZ G wI S z - gCW G wI S z u := by
            have hp := wtSet_partition wI (fun y => gInU G S y ∧ G.Adj z y) (fun y => G.Adj y u)
            have h1 : wtSet wI (fun y => (gInU G S y ∧ G.Adj z y) ∧ G.Adj y u) = gCW G wI S z u := by
              rw [← hcx]; apply wtSet_congr; intro y; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
            have h2 : wtSet wI (fun y => (gInU G S y ∧ G.Adj z y) ∧ ¬ G.Adj y u) =
                wtSet wI (fun y => gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u) :=
              wtSet_congr wI fun _ => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
            have hd := C.hdU_plus_dZ z; dsimp only [gDU] at hd hp ⊢; omega
          rw [hfact, hcx, hcy]; simp only [hz, hu.1, hu.2]; grind
        · have hno : ¬ (gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u) := fun g => hu g.2
          simp only [hno, ↓reduceIte]
          refine (sumFinInt_congr fun x => ?_).trans sumFinInt_zero
          refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
          have hno2 : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ (gInU G S x ∧ G.Adj z x ∧ G.Adj x u) ∧
              (gInU G S y ∧ G.Adj z y ∧ ¬ G.Adj y u)) := fun g => hu ⟨g.1, g.2.1⟩
          simp [hno2]
      · have hL0 : sumFinInt (fun x => sumFinInt (fun y =>
            if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y then
              wI z * wI x * wI y * sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) else 0)) = 0 := by
          refine (sumFinInt_congr fun x => ?_).trans sumFinInt_zero
          refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
          simp [hz]
        have hR0 : sumFinInt (fun u => if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
            wI z * wI u * (gCW G wI S z u) ^ 2 * (aI - gEps G wI S aI z - gDZ G wI S z - gCW G wI S z u) else 0) = 0 := by
          refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
          simp [hz]
        exact hL0.trans hR0.symm
    have hsplit : T4 + T4_eq = T4_full := by
      rw [← hfull_eq]; dsimp only [T4, T4_eq]; rw [← sumFinInt_add]
      apply sumFinInt_congr; intro z; rw [← sumFinInt_add]
      apply sumFinInt_congr; intro x; rw [← sumFinInt_add]
      apply sumFinInt_congr; intro y
      by_cases hbase : gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y
      · by_cases heq : gEquivU G S x y
        · have hng : ¬ goodT z x y := fun g => g.2.2.2.2.2 heq
          simp [hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, heq, hng]
        · have hg : goodT z x y := ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, heq⟩
          simp [hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, heq, hg]
      · have hng : ¬ goodT z x y := fun g => hbase ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1⟩
        have hne : ¬ (gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y) :=
          fun g => hbase ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1⟩
        simp [hbase, hng, hne]
    omega
  -- Cauchy-Schwarz on eps: E^2 <= W_U * EpsSq
  let EpsSq : Int := sumFinInt (fun v => if gInU G S v then wI v * (gEps G wI S aI v) ^ 2 else 0)
  have hE_sq : E ^ 2 ≤ W_U * EpsSq := by
    have hcs := sumFinInt_cauchy_schwarz (fun v => if gInU G S v then wI v else 0) (gEps G wI S aI)
      (fun v => by by_cases h : gInU G S v <;> simp [h, C.hw_nn v])
    have h1 : sumFinInt (fun v => (if gInU G S v then wI v else 0) * gEps G wI S aI v) = E := by
      apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]
    have h2 : sumFinInt (fun v => (if gInU G S v then wI v else 0) * (gEps G wI S aI v) ^ 2) = EpsSq := by
      apply sumFinInt_congr; intro v; by_cases h : gInU G S v <;> simp [h]
    rw [h1, h2] at hcs; exact hcs
  -- Bound 113 * W_U * (2 * T4_eq) ≤ 40 * eta * aI * E * (W_U * aI - E)
  have hT4_eq_ub : 113 * W_U * (2 * T4_eq) ≤ 40 * eta * aI * E * (W_U * aI - E) := by
    have hpt_eq : ∀ z x y,
        (if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y then
          wI z * wI x * wI y * sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) else 0) ≤
        (if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y then
          eta * (wI z * wI x * wI y * gEps G wI S aI y) else 0) := by
      intro z x y
      by_cases h : gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y
      · simp only [h]
        -- sum_{u ∈ Astar} wI u * cW z u ≤ eta * wtSet (Astar) ≤ eta * (dW x - cW x y) ≤ eta * eps y
        have h1 : sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) ≤
            eta * wtSet wI (Astar z x y) := by
          unfold wtSet; rw [← sumFinInt_mul_left]
          apply sumFinInt_le; intro u
          by_cases hu : Astar z x y u
          · simp only [hu, ↓reduceIte]
            have hneq : ¬ gEquivU G S z u := fun he => hu.2.2.2 ⟨hu.1, he⟩
            have hlt := C.hLemma2_all z u h.1 hu.1 hneq
            have hez := C.heps_nn z
            have hm := Int.mul_le_mul_of_nonneg_left (show gCW G wI S z u ≤ eta by dsimp only [eta]; omega) (C.hw_nn u)
            grind
          · simp [hu]
        have h2 : wtSet wI (Astar z x y) ≤ gEps G wI S aI y := by
          have hsub : wtSet wI (Astar z x y) ≤ wtSet wI (fun u => S u ∧ G.Adj x u ∧ ¬ G.Adj y u) :=
            wtSet_mono C.hw_nn fun _ hu => ⟨hu.1.1, hu.2.1, hu.2.2.1⟩
          have hp := wtSet_partition wI (fun u => S u ∧ G.Adj x u) (fun u => G.Adj y u)
          have hci : wtSet wI (fun u => (S u ∧ G.Adj x u) ∧ G.Adj y u) = gCW G wI S x y :=
            wtSet_congr wI fun _ => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
          have hca : wtSet wI (fun u => (S u ∧ G.Adj x u) ∧ ¬ G.Adj y u) = wtSet wI (fun u => S u ∧ G.Adj x u ∧ ¬ G.Adj y u) :=
            wtSet_congr wI fun _ => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
          have hlb := C.hM_cW_lb y x h.2.2.2.1 ⟨h.2.1, gEquiv_symm h.2.2.2.2.2⟩
          rw [gCW_symm] at hlb
          dsimp only [gEps, gDW] at hlb hp ⊢; omega
        have h3 : sumFinInt (fun u => if Astar z x y u then wI u * gCW G wI S z u else 0) ≤ eta * gEps G wI S aI y :=
          Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt C.heta_pos))
        have hm := Int.mul_le_mul_of_nonneg_left h3 (Int.mul_nonneg (Int.mul_nonneg (C.hw_nn z) (C.hw_nn x)) (C.hw_nn y))
        grind
      · simp [h]
    have hle1 := sumFinInt_le fun z => sumFinInt_le fun x => sumFinInt_le fun y => hpt_eq z x y
    -- Swap z inside: ∑_z w_z 1_{z∈U, z~x, z~y} = c_U(y, x)!
    have heval : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y then
          eta * (wI z * wI x * wI y * gEps G wI S aI y) else 0))) =
        eta * sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y *
          sumFinInt (fun x => if gMset G S y x then wI x * gCU G wI S y x else 0) else 0) := by
      have h1 : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y then
            eta * (wI z * wI x * wI y * gEps G wI S aI y) else 0))) =
          eta * sumFinInt (fun y => sumFinInt (fun x => sumFinInt (fun z =>
            if gInU G S y ∧ gMset G S y x ∧ gInU G S z ∧ G.Adj y z ∧ G.Adj x z then
              wI z * wI x * wI y * gEps G wI S aI y else 0))) := by
        rw [← sumFinInt_mul_left]
        calc sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
              if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y then
                eta * (wI z * wI x * wI y * gEps G wI S aI y) else 0)))
            = sumFinInt (fun z => sumFinInt (fun y => sumFinInt (fun x =>
              if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y then
                eta * (wI z * wI x * wI y * gEps G wI S aI y) else 0))) :=
              sumFinInt_congr fun _ => sumFinInt_comm _
          _ = sumFinInt (fun y => sumFinInt (fun z => sumFinInt (fun x =>
              if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y then
                eta * (wI z * wI x * wI y * gEps G wI S aI y) else 0))) := sumFinInt_comm _
          _ = sumFinInt (fun y => sumFinInt (fun x => sumFinInt (fun z =>
              if gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y then
                eta * (wI z * wI x * wI y * gEps G wI S aI y) else 0))) :=
              sumFinInt_congr fun _ => sumFinInt_comm _
          _ = sumFinInt (fun y => eta * sumFinInt (fun x => sumFinInt (fun z =>
              if gInU G S y ∧ gMset G S y x ∧ gInU G S z ∧ G.Adj y z ∧ G.Adj x z then
                wI z * wI x * wI y * gEps G wI S aI y else 0))) := by
              apply sumFinInt_congr; intro y
              rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro x
              rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro z
              have hiff : (gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y) ↔
                  (gInU G S y ∧ gMset G S y x ∧ gInU G S z ∧ G.Adj y z ∧ G.Adj x z) :=
                ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h4, ⟨h2, gEquiv_symm h6⟩, h1, G.symm h5, G.symm h3⟩,
                 fun ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ => ⟨h4, h2, G.symm h6, h1, G.symm h5, gEquiv_symm h3⟩⟩
              by_cases hc : gInU G S y ∧ gMset G S y x ∧ gInU G S z ∧ G.Adj y z ∧ G.Adj x z
              · simp [hc, hiff.mpr hc]
              · have hc' : ¬ (gInU G S z ∧ gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ gEquivU G S x y) :=
                  fun g => hc (hiff.mp g)
                simp [hc, hc']
      rw [h1]; congr 1
      apply sumFinInt_congr; intro y
      by_cases hy : gInU G S y
      · simp only [hy, ↓reduceIte, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro x
        by_cases hx : gMset G S y x
        · simp only [hx, ↓reduceIte, gCU, wtSet]
          rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro z
          by_cases hz : gInU G S z ∧ G.Adj y z ∧ G.Adj x z
          · simp [hz.1, hz.2.1, hz.2.2]; grind
          · have hno : ¬ (gInU G S y ∧ gMset G S y x ∧ gInU G S z ∧ G.Adj y z ∧ G.Adj x z) := fun g => hz g.2.2
            simp [hz]
        · simp only [hx, ↓reduceIte, Int.mul_zero]
          refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero
          have hno : ¬ (gInU G S y ∧ gMset G S y x ∧ gInU G S z ∧ G.Adj y z ∧ G.Adj x z) := fun g => hx g.2.1
          simp
      · simp only [hy, ↓reduceIte]
        refine (sumFinInt_congr fun x => ?_).trans sumFinInt_zero
        refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero
        have hno : ¬ (gInU G S y ∧ gMset G S y x ∧ gInU G S z ∧ G.Adj y z ∧ G.Adj x z) := fun g => hy g.1
        simp
    -- Apply hM_cap_U y: 113 * ∑_{x∈M(y)} w_x c_U(y, x) ≤ 20 * aI * d_U(y) ≤ 20 * aI * (aI - eps y)
    have hcap_sum : 113 * sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y *
          sumFinInt (fun x => if gMset G S y x then wI x * gCU G wI S y x else 0) else 0) ≤
        20 * aI * (aI * E - EpsSq) := by
      rw [← sumFinInt_mul_left]
      have hrhs : 20 * aI * (aI * E - EpsSq) = sumFinInt (fun y => if gInU G S y then
          20 * aI * (wI y * gEps G wI S aI y * (aI - gEps G wI S aI y)) else 0) := by
        dsimp only [E, gE, EpsSq]; rw [← sumFinInt_mul_left, ← sumFinInt_sub, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro y; by_cases hy : gInU G S y <;> simp [hy]; grind
      rw [hrhs]
      apply sumFinInt_le; intro y
      by_cases hy : gInU G S y
      · simp only [hy, ↓reduceIte]
        have hcap := C.hM_cap_U y hy
        have hdu_le : gDU G wI S y ≤ aI - gEps G wI S aI y := by
          have hd := C.hdU_plus_dZ y; have hdz : 0 ≤ gDZ G wI S y := wtSet_nonneg C.hw_nn _; omega
        have h1 : 113 * sumFinInt (fun x => if gMset G S y x then wI x * gCU G wI S y x else 0) ≤
            20 * aI * (aI - gEps G wI S aI y) := by
          have hm := Int.mul_le_mul_of_nonneg_left hdu_le (show 0 ≤ 20 * aI by have := C.ha_pos; omega)
          omega
        have hm := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg (C.hw_nn y) (C.heps_nn y))
        grind
      · simp [hy]
    have hm1 := Int.mul_le_mul_of_nonneg_left hcap_sum (show 0 ≤ 2 * eta * W_U by exact Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt C.heta_pos)) (Int.le_of_lt C.hWU_pos))
    have hm2 := Int.mul_le_mul_of_nonneg_left hE_sq (show 0 ≤ 40 * eta * aI by exact Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt C.heta_pos)) (Int.le_of_lt C.ha_pos))
    have hT4le : T4_eq ≤ eta * sumFinInt (fun y => if gInU G S y then wI y * gEps G wI S aI y *
        sumFinInt (fun x => if gMset G S y x then wI x * gCU G wI S y x else 0) else 0) := by
      dsimp only [T4_eq]; rw [← heval]; exact hle1
    have hm3 := Int.mul_le_mul_of_nonneg_left hT4le (show 0 ≤ 2 * 113 * W_U by have := C.hWU_pos; omega)
    grind
  -- Step 3 of Theorem D: Recombine Reps with -2 * c(z, u)^2 * eps(z) from 2 * T4_full!
  let EpsRecomb : Int := Reps - 2 * sumFinInt (fun z => sumFinInt (fun u =>
    if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then wI z * wI u * (gCW G wI S z u) ^ 2 * gEps G wI S aI z else 0))
  have hEpsRecomb_lb : -(if e0 then 2 * (3 * eta - aI) * aI * E * (W_U * aI - E) else 0) ≤ W_U * EpsRecomb := by
    -- By symmetry of (x, y) in Reps, Reps = 2 * ∑_{z ≉ u} w_z w_u c(z,u) eps(z) (aI - eps(z) - eps(u) - 2 c(z,u))
    have hReps_sym : Reps = 2 * sumFinInt (fun z => sumFinInt (fun u =>
        if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
          wI z * wI u * gCW G wI S z u * gEps G wI S aI z *
            (aI - gEps G wI S aI z - gEps G wI S aI u - 2 * gCW G wI S z u) else 0)) := by
      have hsp : Reps = sumFinInt (fun x => sumFinInt (fun y =>
          if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then
            wI x * wI y * gCW G wI S x y * gEps G wI S aI x * (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y) else 0)) +
          sumFinInt (fun x => sumFinInt (fun y =>
          if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then
            wI x * wI y * gCW G wI S x y * gEps G wI S aI y * (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y) else 0)) := by
        dsimp only [Reps]; rw [← sumFinInt_add]; apply sumFinInt_congr; intro x
        rw [← sumFinInt_add]; apply sumFinInt_congr; intro y
        by_cases h : gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y <;> simp [h]; grind
      have hswap2 : sumFinInt (fun x => sumFinInt (fun y =>
          if gInU G S x ∧ gInU G S y ∧ ¬ gEquivU G S x y then
            wI x * wI y * gCW G wI S x y * gEps G wI S aI y * (aI - gEps G wI S aI x - gEps G wI S aI y - 2 * gCW G wI S x y) else 0)) =
          sumFinInt (fun z => sumFinInt (fun u =>
          if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
            wI z * wI u * gCW G wI S z u * gEps G wI S aI z * (aI - gEps G wI S aI z - gEps G wI S aI u - 2 * gCW G wI S z u) else 0)) := by
        rw [sumFinInt_comm]; apply sumFinInt_congr; intro z; apply sumFinInt_congr; intro u
        have hiff : (gInU G S u ∧ gInU G S z ∧ ¬ gEquivU G S u z) ↔ (gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u) :=
          ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun he => h3 (gEquiv_symm he)⟩,
           fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun he => h3 (gEquiv_symm he)⟩⟩
        by_cases h : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u
        · simp only [h, hiff.mpr h]; rw [gCW_symm u z]; grind
        · have h' : ¬ (gInU G S u ∧ gInU G S z ∧ ¬ gEquivU G S u z) := fun g => h (hiff.mp g)
          simp [h, h']
      rw [hsp, hswap2]; omega
    let cap3 : Int := if e0 then 3 * eta - aI else 0
    have hcap3_nn : 0 ≤ cap3 := by
      dsimp only [cap3]; split
      · rename_i ht; have := he0_t ht; omega
      · exact Int.le_refl 0
    have hpt_rec : ∀ z u,
        -(if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then 2 * cap3 * (wI z * gEps G wI S aI z * (wI u * gCW G wI S z u)) else 0) ≤
        (if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
          2 * (wI z * wI u * gCW G wI S z u * gEps G wI S aI z *
            (aI - gEps G wI S aI z - gEps G wI S aI u - 2 * gCW G wI S z u)) -
          2 * (wI z * wI u * (gCW G wI S z u) ^ 2 * gEps G wI S aI z) else 0) := by
      intro z u
      by_cases h : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u
      · simp only [h]
        by_cases hc0 : gCW G wI S z u = 0
        · rw [hc0]; simp
        · have hc_pos : 0 < gCW G wI S z u := by have hc_nn : 0 ≤ gCW G wI S z u := wtSet_nonneg C.hw_nn _; omega
          have hcom : ∃ t, S t ∧ G.Adj z t ∧ G.Adj u t := by
            apply Classical.byContradiction; intro hno
            have h0 : gCW G wI S z u = 0 := by
              unfold gCW wtSet; refine (sumFinInt_congr fun t => ?_).trans sumFinInt_zero
              have : ¬ (S t ∧ G.Adj z t ∧ G.Adj u t) := fun g => hno ⟨t, g⟩; simp [this]
            omega
          have hna : ¬ G.Adj z u := by
            intro hadj; obtain ⟨t, _, hzt, hut⟩ := hcom; exact C.hF.1 z u t hadj hut hzt
          have hlt := C.hLemma2_com z u h.1 h.2.1 h.2.2 hna hcom
          have hlt2 := C.hLemma2_all z u h.1 h.2.1 h.2.2
          have hbound : -cap3 ≤ aI - gEps G wI S aI z - gEps G wI S aI u - 3 * gCW G wI S z u := by
            have hez := C.heps_nn z; have heu := C.heps_nn u
            -- eps z + eps u + c < eta and c < eta => eps z + eps u + 3c < 3*eta => aI - (eps z + eps u + 3c) > aI - 3*eta
            dsimp only [cap3]; split
            · omega
            · rename_i hf
              have hff : e0 = false := by cases e0 <;> simp_all
              have h3 := he0_f hff; omega
          have hfac_nn : 0 ≤ 2 * (wI z * wI u * gCW G wI S z u * gEps G wI S aI z) :=
            Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (C.hw_nn z) (C.hw_nn u)) (Int.le_of_lt hc_pos)) (C.heps_nn z))
          have hm := Int.mul_le_mul_of_nonneg_left hbound hfac_nn
          grind
      · simp [h]
    have hsum_rec := sumFinInt_le fun z => sumFinInt_le fun u => hpt_rec z u
    -- For each z ∈ U, ∑_{u ∈ U \ M(z)} wI u * cW z u ≤ aI * dU z ≤ aI * (aI - eps z)!
    have hinner_ub : ∀ z, gInU G S z →
        sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u then wI u * gCW G wI S z u else 0) ≤
        aI * (aI - gEps G wI S aI z) := by
      intro z hz
      have hswap : sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u then wI u * gCW G wI S z u else 0) =
          sumFinInt (fun x => if gInU G S x ∧ G.Adj z x then wI x * wtSet wI (fun u => gInU G S u ∧ ¬ gEquivU G S z u ∧ G.Adj x u) else 0) := by
        have hL : sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u then wI u * gCW G wI S z u else 0) =
            sumFinInt (fun u => sumFinInt (fun x => if gInU G S u ∧ ¬ gEquivU G S z u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x then wI u * wI x else 0)) := by
          apply sumFinInt_congr; intro u
          by_cases hu : gInU G S u ∧ ¬ gEquivU G S z u
          · simp only [hu]
            rw [← C.hZ_disj z u hz hu.1 hu.2]
            dsimp only [gCU, wtSet]; rw [← sumFinInt_mul_left]
            apply sumFinInt_congr; intro x
            by_cases hx : gInU G S x ∧ G.Adj z x ∧ G.Adj u x <;> simp [hx]
          · simp only [hu, ↓reduceIte]; symm
            refine (sumFinInt_congr fun x => ?_).trans sumFinInt_zero
            have hno : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x) := fun g => hu ⟨g.1, g.2.1⟩
            simp [hno]
        have hR : sumFinInt (fun x => if gInU G S x ∧ G.Adj z x then wI x * wtSet wI (fun u => gInU G S u ∧ ¬ gEquivU G S z u ∧ G.Adj x u) else 0) =
            sumFinInt (fun x => sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x then wI u * wI x else 0)) := by
          apply sumFinInt_congr; intro x
          by_cases hx : gInU G S x ∧ G.Adj z x
          · simp only [hx.1, hx.2, and_self, true_and, ↓reduceIte, wtSet, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro u
            by_cases hu1 : gInU G S u <;> by_cases hu2 : gEquivU G S z u <;> by_cases hxu : G.Adj x u
            · simp [hu1, hu2, hxu]
            · simp [hu1, hu2, hxu]
            · simp [hu1, hu2, hxu, G.symm hxu, Int.mul_comm]
            · have hsym : ¬ G.Adj u x := fun h => hxu (G.symm h); simp [hu1, hu2, hxu, hsym]
            · simp [hu1, hu2, hxu]
            · simp [hu1, hu2, hxu]
            · simp [hu1, hu2, hxu]
            · simp [hu1, hu2, hxu]
          · simp only [hx, ↓reduceIte]; symm
            refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
            have hno : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x) := fun g => hx ⟨g.2.2.1, g.2.2.2.1⟩
            simp [hno]
        rw [hL, hR, sumFinInt_comm]
      rw [hswap]
      have h1 : sumFinInt (fun x => if gInU G S x ∧ G.Adj z x then wI x * wtSet wI (fun u => gInU G S u ∧ ¬ gEquivU G S z u ∧ G.Adj x u) else 0) ≤
          aI * gDU G wI S z := by
        dsimp only [gDU, wtSet]; rw [← sumFinInt_mul_left]
        apply sumFinInt_le; intro x
        by_cases hx : gInU G S x ∧ G.Adj z x
        · simp only [hx.1, hx.2, and_self, ↓reduceIte]
          have hind : wtSet wI (fun u => gInU G S u ∧ ¬ gEquivU G S z u ∧ G.Adj x u) ≤ aI :=
            C.ha_ind _ (fun _ h => h.1.1) (fun _ _ h1 h2 huv => nbhd_indep C.hF.1 h1.2.2 h2.2.2 huv)
          have hm := Int.mul_le_mul_of_nonneg_left hind (C.hw_nn x)
          rw [Int.mul_comm aI (wI x)]; exact hm
        · simp [hx]
      have hdu_le : gDU G wI S z ≤ aI - gEps G wI S aI z := by
        have hd := C.hdU_plus_dZ z; have hdz : 0 ≤ gDZ G wI S z := wtSet_nonneg C.hw_nn _; omega
      have hm := Int.mul_le_mul_of_nonneg_left hdu_le (Int.le_of_lt C.ha_pos)
      omega
    have hRHS_re : sumFinInt (fun z => sumFinInt (fun u =>
        if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
          2 * (wI z * wI u * gCW G wI S z u * gEps G wI S aI z *
            (aI - gEps G wI S aI z - gEps G wI S aI u - 2 * gCW G wI S z u)) -
          2 * (wI z * wI u * (gCW G wI S z u) ^ 2 * gEps G wI S aI z) else 0)) = EpsRecomb := by
      dsimp only [EpsRecomb]; rw [hReps_sym, ← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_sub]
      apply sumFinInt_congr; intro z
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_sub]
      apply sumFinInt_congr; intro u
      by_cases h : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u <;> simp [h]
    have hLHS_re : sumFinInt (fun z => sumFinInt (fun u =>
        if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
          2 * cap3 * (wI z * gEps G wI S aI z * (wI u * gCW G wI S z u)) else 0)) ≤
        2 * cap3 * aI * (aI * E - EpsSq) := by
      have h1 : sumFinInt (fun z => sumFinInt (fun u =>
          if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
            2 * cap3 * (wI z * gEps G wI S aI z * (wI u * gCW G wI S z u)) else 0)) =
          2 * cap3 * sumFinInt (fun z => if gInU G S z then wI z * gEps G wI S aI z *
            sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u then wI u * gCW G wI S z u else 0) else 0) := by
        rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro z
        by_cases hz : gInU G S z
        · simp only [hz, ↓reduceIte, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro u
          by_cases hu : gInU G S u ∧ ¬ gEquivU G S z u
          · simp only [hu]; grind
          · simp [hu]
        · simp only [hz, ↓reduceIte, Int.mul_zero]
          refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
          have hno : ¬ (gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u) := fun g => hz g.1
          simp
      rw [h1]
      have h2 : sumFinInt (fun z => if gInU G S z then wI z * gEps G wI S aI z *
            sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u then wI u * gCW G wI S z u else 0) else 0) ≤
          aI * (aI * E - EpsSq) := by
        have hrhs : aI * (aI * E - EpsSq) = sumFinInt (fun z => if gInU G S z then
            wI z * gEps G wI S aI z * (aI * (aI - gEps G wI S aI z)) else 0) := by
          dsimp only [E, gE, EpsSq]; rw [← sumFinInt_mul_left, ← sumFinInt_sub, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro z; by_cases hz : gInU G S z <;> simp [hz]; grind
        rw [hrhs]
        apply sumFinInt_le; intro z
        by_cases hz : gInU G S z
        · simp only [hz, ↓reduceIte]
          exact Int.mul_le_mul_of_nonneg_left (hinner_ub z hz) (Int.mul_nonneg (C.hw_nn z) (C.heps_nn z))
        · simp [hz]
      have hm := Int.mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * cap3 by omega)
      grind
    have hneg_sum : sumFinInt (fun z => sumFinInt (fun u =>
        -(if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
          2 * cap3 * (wI z * gEps G wI S aI z * (wI u * gCW G wI S z u)) else 0))) =
        -sumFinInt (fun z => sumFinInt (fun u =>
          if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then
            2 * cap3 * (wI z * gEps G wI S aI z * (wI u * gCW G wI S z u)) else 0)) := by
      have hneg : ∀ {m : Nat} (f : Fin m → Int), sumFinInt (fun i => -f i) = -sumFinInt f := by
        intro m f; induction m with
        | zero => rfl
        | succ m ih => simp only [sumFinInt, ih (fun i => f i.succ)]; omega
      rw [← hneg]; apply sumFinInt_congr; intro z; exact hneg _
    rw [hneg_sum, hRHS_re] at hsum_rec
    have hm1 := Int.mul_le_mul_of_nonneg_left (show -(2 * cap3 * aI * (aI * E - EpsSq)) ≤ EpsRecomb by omega) (Int.le_of_lt C.hWU_pos)
    have hm2 := Int.mul_le_mul_of_nonneg_left hE_sq (show 0 ≤ 2 * cap3 * aI by exact Int.mul_nonneg (by omega) (Int.le_of_lt C.ha_pos))
    dsimp only [cap3] at hm1 hm2
    cases e0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2 ⊢ <;> grind
  -- Step 4 of Theorem D: Lower bound 113 * Rzeta (when zeta = true, else 0 ≤ Rzeta!)
  have hRzeta_nn : 0 ≤ Rzeta := by
    apply sumFinInt_nonneg; intro z
    by_cases hz : gInU G S z
    · simp only [hz, ↓reduceIte]
      apply Int.mul_nonneg (Int.mul_nonneg (C.hw_nn z) (C.heps_nn z))
      apply sumFinInt_nonneg; intro x; apply sumFinInt_nonneg; intro y
      by_cases h : gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y
      · simp only [h]
        have hlt := C.hLemma2_all x y h.1 h.2.2.1 h.2.2.2.2
        have hex := C.heps_nn x
        exact Int.mul_nonneg (Int.mul_nonneg (C.hw_nn x) (C.hw_nn y)) (by have := C.heta_lt; omega)
      · simp [h]
    · simp [hz]
  have hRzeta_lb : (if zeta then (aI - eta) * ((aI - eta) * (113 * (aI - eta) - 20 * aI) * E - 206 * eta * B * aI) else 0) ≤ 113 * Rzeta := by
    cases zeta
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have hpt_z : ∀ z, gInU G S z →
          (aI - eta) * ((aI - eta) * (113 * (aI - eta) - 20 * aI) * (wI z * gEps G wI S aI z) -
            206 * eta * aI * (wI z * gDZ G wI S z)) ≤
          113 * (wI z * gEps G wI S aI z * sumFinInt (fun x => sumFinInt (fun y =>
            if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then
              wI x * wI y * (aI - gCW G wI S x y) else 0))) := by
        intro z hz
        have hinner1 : (aI - eta) * sumFinInt (fun x => sumFinInt (fun y =>
            if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then wI x * wI y else 0)) ≤
            sumFinInt (fun x => sumFinInt (fun y =>
            if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then
              wI x * wI y * (aI - gCW G wI S x y) else 0)) := by
          rw [← sumFinInt_mul_left]; apply sumFinInt_le; intro x
          rw [← sumFinInt_mul_left]; apply sumFinInt_le; intro y
          by_cases h : gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y
          · simp only [h]
            have hlt := C.hLemma2_all x y h.1 h.2.2.1 h.2.2.2.2
            have hex := C.heps_nn x
            have hm := Int.mul_le_mul_of_nonneg_left (show aI - eta ≤ aI - gCW G wI S x y by dsimp only [eta]; omega)
              (Int.mul_nonneg (C.hw_nn x) (C.hw_nn y))
            grind
          · simp [h]
        have hinner2 : gDU G wI S z * (113 * gDU G wI S z - 20 * aI) ≤
            113 * sumFinInt (fun x => sumFinInt (fun y =>
              if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then wI x * wI y else 0)) := by
          have hL : gDU G wI S z * (113 * gDU G wI S z - 20 * aI) =
              sumFinInt (fun x => if gInU G S x ∧ G.Adj z x then wI x * (113 * gDU G wI S z - 20 * aI) else 0) := by
            dsimp only [gDU, wtSet]; rw [← sumFinInt_mul_right]
            apply sumFinInt_congr; intro x; by_cases hx : gInU G S x ∧ G.Adj z x <;> simp [hx]
          rw [hL, ← sumFinInt_mul_left]
          apply sumFinInt_le; intro x
          by_cases hx : gInU G S x ∧ G.Adj z x
          · have hR_x : 113 * sumFinInt (fun y => if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then wI x * wI y else 0) =
                wI x * (113 * wtSet wI (fun y => gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y)) := by
              unfold wtSet; rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left]
              apply sumFinInt_congr; intro y
              by_cases hy : gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y
              · simp only [hx.1, hx.2, hy]; grind
              · simp [hx.1, hx.2, hy]
            rw [hR_x]; simp only [hx]
            have hp := wtSet_partition wI (fun y => gInU G S y ∧ G.Adj z y) (fun y => gEquivU G S x y)
            have h1 : wtSet wI (fun y => (gInU G S y ∧ G.Adj z y) ∧ gEquivU G S x y) =
                wtSet wI (fun y => gMset G S x y ∧ G.Adj z y) :=
              wtSet_congr wI fun _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
            have h2 : wtSet wI (fun y => (gInU G S y ∧ G.Adj z y) ∧ ¬ gEquivU G S x y) =
                wtSet wI (fun y => gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y) :=
              wtSet_congr wI fun _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
            have hcap := C.hM_pt_cap x z hx.1 hz.1 (G.symm hx.2)
            have hle : 113 * gDU G wI S z - 20 * aI ≤ 113 * wtSet wI (fun y => gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y) := by
              dsimp only [gDU] at hp ⊢; omega
            exact Int.mul_le_mul_of_nonneg_left hle (C.hw_nn x)
          · simp only [hx, ↓reduceIte]
            apply Int.mul_nonneg (by decide)
            apply sumFinInt_nonneg; intro y
            have hno : ¬ (gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y) := fun g => hx ⟨g.1, g.2.1⟩
            simp [hno]
        -- Quadratic zeta identity: (x0 - y0)(113*(x0 - y0) - 20*aI) >= (aI - eta)*(113*(aI - eta) - 20*aI) - 206*aI*y0
        have hquad : (aI - eta) * (113 * (aI - eta) - 20 * aI) - 206 * aI * gDZ G wI S z ≤
            gDU G wI S z * (113 * gDU G wI S z - 20 * aI) := by
          let x0 := aI - gEps G wI S aI z
          let y0 := gDZ G wI S z
          have hdu_eq : gDU G wI S z = x0 - y0 := by have := C.hdU_plus_dZ z; dsimp only [x0, y0]; omega
          have hx0_lb : aI - eta ≤ x0 := by have := C.hU_eps_lt z hz; dsimp only [x0, eta]; omega
          have hx0_ub : x0 ≤ aI := by have := C.heps_nn z; dsimp only [x0]; omega
          have hy0_nn : 0 ≤ y0 := wtSet_nonneg C.hw_nn _
          have hid : (x0 - y0) * (113 * (x0 - y0) - 20 * aI) =
              x0 * (113 * x0 - 20 * aI) - 206 * aI * y0 + 113 * y0 ^ 2 + 226 * (aI - x0) * y0 := by grind
          have hmono : (aI - eta) * (113 * (aI - eta) - 20 * aI) ≤ x0 * (113 * x0 - 20 * aI) := by
            have hd : x0 * (113 * x0 - 20 * aI) - (aI - eta) * (113 * (aI - eta) - 20 * aI) =
                (x0 - (aI - eta)) * (113 * (x0 + (aI - eta)) - 20 * aI) := by grind
            have hpos2 : 0 ≤ 113 * (x0 + (aI - eta)) - 20 * aI := by have := C.heta_lt; omega
            have hnn : 0 ≤ (x0 - (aI - eta)) * (113 * (x0 + (aI - eta)) - 20 * aI) := Int.mul_nonneg (by omega) hpos2
            omega
          have hsq : 0 ≤ 113 * y0 ^ 2 := by
            rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg (by decide) (Int.mul_nonneg hy0_nn hy0_nn)
          have hrem : 0 ≤ 226 * (aI - x0) * y0 := Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) hy0_nn
          dsimp only [y0] at hdu_eq hid hsq hrem ⊢
          rw [hdu_eq, hid]; omega
        -- Multiply by (aI - eta) * wI z * eps z and use eps z ≤ eta on the -206*aI*dZ term!
        have hae_nn : 0 ≤ aI - eta := by have := C.heta_lt; omega
        have h1 : (aI - eta) * ((aI - eta) * (113 * (aI - eta) - 20 * aI) - 206 * aI * gDZ G wI S z) ≤
            113 * sumFinInt (fun x => sumFinInt (fun y =>
              if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then
                wI x * wI y * (aI - gCW G wI S x y) else 0)) := by
          have hm1 := Int.mul_le_mul_of_nonneg_left (show (aI - eta) * (113 * (aI - eta) - 20 * aI) - 206 * aI * gDZ G wI S z ≤
            113 * sumFinInt (fun x => sumFinInt (fun y =>
              if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then wI x * wI y else 0)) by omega) hae_nn
          have hm2 := Int.mul_le_mul_of_nonneg_left hinner1 (by decide : (0 : Int) ≤ 113)
          grind
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg (C.hw_nn z) (C.heps_nn z))
        have hez_le : gEps G wI S aI z ≤ eta := Int.le_of_lt (C.hU_eps_lt z hz)
        have h3 : (aI - eta) * (206 * aI * gDZ G wI S z * (wI z * gEps G wI S aI z)) ≤
            (aI - eta) * (206 * aI * gDZ G wI S z * (wI z * eta)) := by
          apply Int.mul_le_mul_of_nonneg_left _ hae_nn
          apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt C.ha_pos)) (wtSet_nonneg C.hw_nn _))
          exact Int.mul_le_mul_of_nonneg_left hez_le (C.hw_nn z)
        grind
      have hsum_z := sumFinInt_le fun z => show
          (if gInU G S z then (aI - eta) * ((aI - eta) * (113 * (aI - eta) - 20 * aI) * (wI z * gEps G wI S aI z) -
            206 * eta * aI * (wI z * gDZ G wI S z)) else 0) ≤
          (if gInU G S z then 113 * (wI z * gEps G wI S aI z * sumFinInt (fun x => sumFinInt (fun y =>
            if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then
              wI x * wI y * (aI - gCW G wI S x y) else 0))) else 0) from by
        by_cases hz : gInU G S z
        · simp only [hz, ↓reduceIte]; exact hpt_z z hz
        · simp [hz]
      have hLeval : sumFinInt (fun z => if gInU G S z then (aI - eta) * ((aI - eta) * (113 * (aI - eta) - 20 * aI) * (wI z * gEps G wI S aI z) -
            206 * eta * aI * (wI z * gDZ G wI S z)) else 0) =
          (aI - eta) * ((aI - eta) * (113 * (aI - eta) - 20 * aI) * E - 206 * eta * B * aI) := by
        have hc : ∀ (c : Int) (f : Fin n → Int),
            sumFinInt (fun z => if gInU G S z then c * f z else 0) = c * sumFinInt (fun z => if gInU G S z then f z else 0) := by
          intro c f; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro z; by_cases h : gInU G S z <;> simp [h]
        have hs : ∀ (f g : Fin n → Int),
            sumFinInt (fun z => if gInU G S z then f z - g z else 0) =
            sumFinInt (fun z => if gInU G S z then f z else 0) - sumFinInt (fun z => if gInU G S z then g z else 0) := by
          intro f g; rw [← sumFinInt_sub]; apply sumFinInt_congr; intro z; by_cases h : gInU G S z <;> simp [h]
        rw [hc, hs, hc, hc]; change (aI - eta) * ((aI - eta) * (113 * (aI - eta) - 20 * aI) * E - 206 * eta * aI * B) = _; grind
      have hReval : sumFinInt (fun z => if gInU G S z then 113 * (wI z * gEps G wI S aI z * sumFinInt (fun x => sumFinInt (fun y =>
            if gInU G S x ∧ G.Adj z x ∧ gInU G S y ∧ G.Adj z y ∧ ¬ gEquivU G S x y then
              wI x * wI y * (aI - gCW G wI S x y) else 0))) else 0) = 113 * Rzeta := by
        dsimp only [Rzeta]; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro z; by_cases h : gInU G S z <;> simp [h]
      omega
  -- Assemble (F3-gen): cubic sum Gsum + zeta_term ≤ RHS_err
  let Gsum : Int := sumFinInt (fun z => sumFinInt (fun u =>
    if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then
      wI z * wI u * (g1_int aI eta (gCW G wI S z u) - 2 * gDZ G wI S z * (gCW G wI S z u) ^ 2) else 0))
  have hCubicEq : T1 + 2 * T4_full - R1 + 2 * sumFinInt (fun z => sumFinInt (fun u =>
      if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u then wI z * wI u * (gCW G wI S z u) ^ 2 * gEps G wI S aI z else 0)) = Gsum := by
    dsimp only [T1, T4_full, R1, Gsum]
    rw [← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_sub, ← sumFinInt_mul_left, ← sumFinInt_add]
    apply sumFinInt_congr; intro z
    rw [← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_sub, ← sumFinInt_mul_left, ← sumFinInt_add]
    apply sumFinInt_congr; intro u
    by_cases h : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u
    · by_cases hadj : G.Adj z u
      · have hc0 : gCW G wI S z u = 0 := by
          unfold gCW wtSet; refine (sumFinInt_congr fun t => ?_).trans sumFinInt_zero
          by_cases ht : S t ∧ G.Adj z t ∧ G.Adj u t
          · exact (C.hF.1 z u t hadj ht.2.2 ht.2.1).elim
          · simp [ht]
        have hno : ¬ (gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u) := fun g => g.2.2.2 hadj
        simp only [h, hc0]; grind
      · have hyes : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u := ⟨h.1, h.2.1, h.2.2, hadj⟩
        simp only [h, hyes, g1_int]; grind
    · have hno : ¬ (gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u) := fun g => h ⟨g.1, g.2.1, g.2.2.1⟩
      simp [h, hno]
  have hF3gen : 113 * W_U * Gsum +
      (if zeta then W_U * ((aI - eta) * ((aI - eta) * (113 * (aI - eta) - 20 * aI) * E - 206 * eta * B * aI)) else 0) ≤
      40 * eta * aI * E * (W_U * aI - E) +
      (if e0 then 2 * 113 * (3 * eta - aI) * aI * E * (W_U * aI - E) else 0) := by
    have hcomb : Gsum + Rzeta + EpsRecomb ≤ 2 * T4_eq := by
      dsimp only [EpsRecomb] at *; omega
    have hm1 := Int.mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 113 * W_U by have := C.hWU_pos; omega)
    have hm2 := Int.mul_le_mul_of_nonneg_left hRzeta_lb (Int.le_of_lt C.hWU_pos)
    have hm3 := Int.mul_le_mul_of_nonneg_left hEpsRecomb_lb (by decide : (0 : Int) ≤ 113)
    cases e0 <;> cases zeta <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm2 hm3 ⊢ <;> grind
  -- Apply Lemma 7 pointwise inside Gsum!
  let Sneq : Int := sumFinInt (fun z => sumFinInt (fun u =>
    if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then wI z * wI u * gCW G wI S z u else 0))
  let Np : Int := sumFinInt (fun z => sumFinInt (fun u =>
    if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then wI z * wI u else 0))
  let DZsum : Int := sumFinInt (fun z => sumFinInt (fun u =>
    if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then wI z * wI u * gDZ G wI S z * gCW G wI S z u else 0))
  have hL7_sum : rD * kD * A0_int rN rD aI eta * eta * Sneq - kD * B0_int rN rD aI eta * eta * Np - rD ^ 3 * kN * eta * DZsum ≤
      rD ^ 3 * kD * Gsum := by
    have hpt7 : ∀ z u,
        (if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then
          wI z * wI u * (rD * kD * A0_int rN rD aI eta * eta * gCW G wI S z u -
            kD * B0_int rN rD aI eta * eta - rD ^ 3 * kN * eta * gDZ G wI S z * gCW G wI S z u) else 0) ≤
        (if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then
          rD ^ 3 * kD * (wI z * wI u * (g1_int aI eta (gCW G wI S z u) - 2 * gDZ G wI S z * (gCW G wI S z u) ^ 2)) else 0) := by
      intro z u
      by_cases h : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u
      · simp only [h]
        have hc0 : 0 ≤ gCW G wI S z u := wtSet_nonneg C.hw_nn _
        have hc1 : gCW G wI S z u ≤ eta := by
          have := C.hLemma2_all z u h.1 h.2.1 h.2.2.1; have := C.heps_nn z; dsimp only [eta]; omega
        have hd0 : 0 ≤ gDZ G wI S z := wtSet_nonneg C.hw_nn _
        have hd1 : gDZ G wI S z ≤ aI - gCW G wI S z u := by
          rw [← C.hZ_disj z u h.1 h.2.1 h.2.2.1]
          have hcu_le : gCU G wI S z u ≤ gDU G wI S z := wtSet_mono C.hw_nn fun _ g => ⟨g.1, g.2.1⟩
          have hd := C.hdU_plus_dZ z; have he := C.heps_nn z; omega
        have h7 : rD * kD * A0_int rN rD aI eta * eta * gCW G wI S z u -
            kD * B0_int rN rD aI eta * eta - rD ^ 3 * kN * eta * gDZ G wI S z * gCW G wI S z u ≤
            rD ^ 3 * kD * (g1_int aI eta (gCW G wI S z u) - 2 * gDZ G wI S z * (gCW G wI S z u) ^ 2) := by
          rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · exact lemma7_pointwise_1_3 C.ha_pos C.heta_pos he_lo (Int.le_of_lt C.heta_lt) hc0 hc1 hd0 hd1
          · exact lemma7_pointwise_2_5 C.ha_pos C.heta_pos he_lo (Int.le_of_lt C.heta_lt) hc0 hc1 hd0 hd1
        have hm := Int.mul_le_mul_of_nonneg_left h7 (Int.mul_nonneg (C.hw_nn z) (C.hw_nn u))
        grind
      · simp [h]
    have hs7 := sumFinInt_le fun z => sumFinInt_le fun u => hpt7 z u
    have hLeq : sumFinInt (fun z => sumFinInt (fun u =>
        if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then
          wI z * wI u * (rD * kD * A0_int rN rD aI eta * eta * gCW G wI S z u -
            kD * B0_int rN rD aI eta * eta - rD ^ 3 * kN * eta * gDZ G wI S z * gCW G wI S z u) else 0)) =
        rD * kD * A0_int rN rD aI eta * eta * Sneq - kD * B0_int rN rD aI eta * eta * Np - rD ^ 3 * kN * eta * DZsum := by
      dsimp only [Sneq, Np, DZsum]
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_sub, ← sumFinInt_sub]
      apply sumFinInt_congr; intro z
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_sub, ← sumFinInt_sub]
      apply sumFinInt_congr; intro u
      by_cases h : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u <;> simp [h]; grind
    have hReq : sumFinInt (fun z => sumFinInt (fun u =>
        if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then
          rD ^ 3 * kD * (wI z * wI u * (g1_int aI eta (gCW G wI S z u) - 2 * gDZ G wI S z * (gCW G wI S z u) ^ 2)) else 0)) =
        rD ^ 3 * kD * Gsum := by
      dsimp only [Gsum]; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro z
      rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro u
      by_cases h : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u <;> simp [h]
    omega
  -- Bound Sneq, Np, and DZsum via D_T and Cauchy-Schwarz!
  let DT : Int := sumFinInt (fun z => if gInU G S z then wI z * sumFinInt (fun u => if gMset G S z u then wI u * gCU G wI S z u else 0) else 0)
  have hDT_le : 113 * DT ≤ 20 * aI * A := by
    dsimp only [DT, A, gA]; rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
    apply sumFinInt_le; intro z
    by_cases hz : gInU G S z
    · simp only [hz, ↓reduceIte]
      have hcap := C.hM_cap_U z hz
      have hm := Int.mul_le_mul_of_nonneg_left hcap (C.hw_nn z)
      grind
    · simp [hz]
  -- (1) W_U * Sneq ≥ A^2 - W_U * DT
  have hSneq_lb : A ^ 2 - W_U * DT ≤ W_U * Sneq := by
    -- Reuse the double-sum identity ∑_{z∈U} w_z ∑_{u∈U} w_u c_U(z, u) = ∑_{x∈U} w_x d_U(x)^2 ≥ A^2 / W_U!
    have hSall : sumFinInt (fun z => if gInU G S z then wI z * sumFinInt (fun u => if gInU G S u then wI u * gCU G wI S z u else 0) else 0) =
        Sneq + DT := by
      have hL : sumFinInt (fun z => if gInU G S z then wI z * sumFinInt (fun u => if gInU G S u then wI u * gCU G wI S z u else 0) else 0) =
          sumFinInt (fun z => sumFinInt (fun u => if gInU G S z ∧ gInU G S u then wI z * wI u * gCU G wI S z u else 0)) := by
        apply sumFinInt_congr; intro z
        by_cases hz : gInU G S z
        · simp only [hz, ↓reduceIte, ← sumFinInt_mul_left]; apply sumFinInt_congr; intro u
          by_cases hu : gInU G S u <;> simp [hu]; grind
        · simp only [hz, ↓reduceIte]; symm; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero; simp
      have hDT_eq : DT = sumFinInt (fun z => sumFinInt (fun u => if gInU G S z ∧ gMset G S z u then wI z * wI u * gCU G wI S z u else 0)) := by
        apply sumFinInt_congr; intro z
        by_cases hz : gInU G S z
        · simp only [hz, ↓reduceIte, ← sumFinInt_mul_left]; apply sumFinInt_congr; intro u
          by_cases hu : gMset G S z u <;> simp [hu]; grind
        · simp only [hz, ↓reduceIte]; symm; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero; simp
      rw [hL, hDT_eq]; dsimp only [Sneq]; rw [← sumFinInt_add]
      apply sumFinInt_congr; intro z; rw [← sumFinInt_add]; apply sumFinInt_congr; intro u
      by_cases hzu : gInU G S z ∧ gInU G S u
      · by_cases heq : gEquivU G S z u
        · have hM : gMset G S z u := ⟨hzu.2, heq⟩
          simp [hzu.1, hzu.2, hM, heq]
        · have hnm : ¬ gMset G S z u := fun g => heq g.2
          by_cases hadj : G.Adj z u
          · have hc0 : gCU G wI S z u = 0 := by
              unfold gCU wtSet; refine (sumFinInt_congr fun t => ?_).trans sumFinInt_zero
              by_cases ht : gInU G S t ∧ G.Adj z t ∧ G.Adj u t
              · exact (C.hF.1 z u t hadj ht.2.2 ht.2.1).elim
              · simp [ht]
            simp [hzu.1, hzu.2, hnm, hadj, hc0]
          · have hyes : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u := ⟨hzu.1, hzu.2, heq, hadj⟩
            rw [C.hZ_disj z u hzu.1 hzu.2 heq]
            simp [hzu.1, hzu.2, hnm, hyes]
      · have hnm : ¬ (gInU G S z ∧ gMset G S z u) := fun g => hzu ⟨g.1, g.2.1⟩
        have hno : ¬ (gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u) := fun g => hzu ⟨g.1, g.2.1⟩
        simp [hzu, hnm, hno]
    have hCS_A : A ^ 2 ≤ W_U * (Sneq + DT) := by
      rw [← hSall]
      have hswap : sumFinInt (fun z => if gInU G S z then wI z * sumFinInt (fun u => if gInU G S u then wI u * gCU G wI S z u else 0) else 0) =
          sumFinInt (fun x => (if gInU G S x then wI x else 0) * (gDU G wI S x) ^ 2) := by
        have h1 : sumFinInt (fun z => if gInU G S z then wI z * sumFinInt (fun u => if gInU G S u then wI u * gCU G wI S z u else 0) else 0) =
            sumFinInt (fun z => sumFinInt (fun x => if gInU G S x ∧ gInU G S z ∧ G.Adj z x then wI z * wI x * gDU G wI S x else 0)) := by
          apply sumFinInt_congr; intro z
          by_cases hz : gInU G S z
          · simp only [hz, ↓reduceIte]
            have hinner : sumFinInt (fun u => if gInU G S u then wI u * gCU G wI S z u else 0) =
                sumFinInt (fun x => if gInU G S x ∧ G.Adj z x then wI x * gDU G wI S x else 0) := by
              have hA1 : sumFinInt (fun u => if gInU G S u then wI u * gCU G wI S z u else 0) =
                  sumFinInt (fun u => sumFinInt (fun x => if gInU G S u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x then wI u * wI x else 0)) := by
                apply sumFinInt_congr; intro u
                by_cases hu : gInU G S u
                · simp only [hu, ↓reduceIte, gCU, wtSet, ← sumFinInt_mul_left]; apply sumFinInt_congr; intro x
                  by_cases hx : gInU G S x <;> by_cases h1 : G.Adj z x <;> by_cases h2 : G.Adj u x <;> simp [hx, h1, h2]
                · simp only [hu, ↓reduceIte]; symm; refine (sumFinInt_congr fun x => ?_).trans sumFinInt_zero; simp
              have hA2 : sumFinInt (fun x => if gInU G S x ∧ G.Adj z x then wI x * gDU G wI S x else 0) =
                  sumFinInt (fun x => sumFinInt (fun u => if gInU G S u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x then wI u * wI x else 0)) := by
                apply sumFinInt_congr; intro x
                by_cases hx : gInU G S x ∧ G.Adj z x
                · simp only [hx, gDU, wtSet, ← sumFinInt_mul_left]; apply sumFinInt_congr; intro u
                  by_cases hu : gInU G S u <;> by_cases hxu : G.Adj x u
                  · simp [hu, hxu, G.symm hxu, Int.mul_comm]
                  · have hs : ¬ G.Adj u x := fun g => hxu (G.symm g); simp [hu, hxu, hs]
                  · simp [hu]
                  · simp [hu]
                · simp only [hx, ↓reduceIte]; symm; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
                  have hno : ¬ (gInU G S u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x) := fun g => hx ⟨g.2.1, g.2.2.1⟩
                  simp [hno]
              rw [hA1, hA2, sumFinInt_comm]
            rw [hinner, ← sumFinInt_mul_left]; apply sumFinInt_congr; intro x
            by_cases hx : gInU G S x <;> by_cases hzx : G.Adj z x <;> simp [hx, hzx, Int.mul_assoc]
          · simp only [hz, ↓reduceIte]; symm; refine (sumFinInt_congr fun x => ?_).trans sumFinInt_zero
            have hno : ¬ (gInU G S x ∧ gInU G S z ∧ G.Adj z x) := fun g => hz g.2.1; simp
        rw [h1, sumFinInt_comm]
        apply sumFinInt_congr; intro x
        by_cases hx : gInU G S x
        · have h2 : sumFinInt (fun z => if gInU G S x ∧ gInU G S z ∧ G.Adj z x then wI z * wI x * gDU G wI S x else 0) =
              gDU G wI S x * (wI x * gDU G wI S x) := by
            dsimp only [gDU, wtSet]; rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro z
            by_cases hz : gInU G S z <;> by_cases hzx : G.Adj z x
            · simp [hx, hz, hzx, G.symm hzx, Int.mul_assoc]
            · have hs : ¬ G.Adj x z := fun g => hzx (G.symm g); simp [hx, hz, hzx, hs]
            · simp [hx, hz]
            · simp [hx, hz]
          rw [h2]; simp only [hx, ↓reduceIte]; grind
        · simp only [hx, ↓reduceIte, Int.zero_mul]; refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero
          have hno : ¬ (gInU G S x ∧ gInU G S z ∧ G.Adj z x) := fun g => hx g.1; simp
      rw [hswap]
      have hcs := sumFinInt_cauchy_schwarz (fun x => if gInU G S x then wI x else 0) (gDU G wI S)
        (fun x => by by_cases h : gInU G S x <;> simp [h, C.hw_nn x])
      have hA_c : sumFinInt (fun x => (if gInU G S x then wI x else 0) * gDU G wI S x) = A := by
        apply sumFinInt_congr; intro x; by_cases h : gInU G S x <;> simp [h]
      rw [hA_c] at hcs; exact hcs
    grind
  -- (2) aI * Np ≤ aI * W_U^2 - aI * A - DT
  have hNp_ub : aI * Np ≤ aI * W_U ^ 2 - aI * A - DT := by
    let Msum : Int := sumFinInt (fun z => sumFinInt (fun u => if gInU G S z ∧ gMset G S z u then wI z * wI u else 0))
    have hNp_eq : Np + A + Msum = W_U ^ 2 := by
      have hWU2 : W_U ^ 2 = sumFinInt (fun z => sumFinInt (fun u => if gInU G S z ∧ gInU G S u then wI z * wI u else 0)) := by
        rw [Int.pow_succ, Int.pow_one]; dsimp only [W_U, wtSet]
        rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro z
        by_cases hz : gInU G S z
        · simp only [hz, ↓reduceIte, ← sumFinInt_mul_left]; apply sumFinInt_congr; intro u
          by_cases hu : gInU G S u <;> simp [hu]
        · simp only [hz, ↓reduceIte, Int.zero_mul]; symm; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero; simp
      have hA_eq2 : A = sumFinInt (fun z => sumFinInt (fun u => if gInU G S z ∧ gInU G S u ∧ G.Adj z u then wI z * wI u else 0)) := by
        apply sumFinInt_congr; intro z
        by_cases hz : gInU G S z
        · simp only [hz, ↓reduceIte, gDU, wtSet, ← sumFinInt_mul_left]; apply sumFinInt_congr; intro u
          by_cases hu : gInU G S u <;> by_cases ha' : G.Adj z u <;> simp [hu, ha']
        · simp only [hz, ↓reduceIte]; symm; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero; simp
      rw [hWU2, hA_eq2]; dsimp only [Np, Msum]; rw [← sumFinInt_add, ← sumFinInt_add]
      apply sumFinInt_congr; intro z; rw [← sumFinInt_add, ← sumFinInt_add]; apply sumFinInt_congr; intro u
      by_cases hzu : gInU G S z ∧ gInU G S u
      · by_cases heq : gEquivU G S z u
        · have hM : gMset G S z u := ⟨hzu.2, heq⟩
          have hna : ¬ G.Adj z u := C.hM_indep z z u hzu.1 ⟨hzu.1, gEquiv_refl z⟩ hM
          simp [hzu.1, hzu.2, hM, hna, heq]
        · have hnm : ¬ gMset G S z u := fun g => heq g.2
          by_cases hadj : G.Adj z u
          · simp [hzu.1, hzu.2, hnm, hadj]
          · have hyes : gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u := ⟨hzu.1, hzu.2, heq, hadj⟩
            simp [hzu.1, hzu.2, hnm, hadj, hyes]
      · have hnm : ¬ (gInU G S z ∧ gMset G S z u) := fun g => hzu ⟨g.1, g.2.1⟩
        have hno1 : ¬ (gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u) := fun g => hzu ⟨g.1, g.2.1⟩
        have hno2 : ¬ (gInU G S z ∧ gInU G S u ∧ G.Adj z u) := fun g => hzu ⟨g.1, g.2.1⟩
        simp [hzu, hnm, hno1, hno2]
    have hDT_le_M : DT ≤ aI * Msum := by
      dsimp only [DT, Msum]; rw [← sumFinInt_mul_left]
      apply sumFinInt_le; intro z
      by_cases hz : gInU G S z
      · simp only [hz, ↓reduceIte, ← sumFinInt_mul_left]
        apply sumFinInt_le; intro u
        by_cases hu : gMset G S z u
        · simp only [hu, ↓reduceIte]
          have hcu_le : gCU G wI S z u ≤ aI := by
            have h1 : gCU G wI S z u ≤ gDU G wI S z := wtSet_mono C.hw_nn fun _ g => ⟨g.1, g.2.1⟩
            have hd := C.hdU_plus_dZ z; have hdz : 0 ≤ gDZ G wI S z := wtSet_nonneg C.hw_nn _; have he := C.heps_nn z; omega
          have hm := Int.mul_le_mul_of_nonneg_left hcu_le (Int.mul_nonneg (C.hw_nn z) (C.hw_nn u))
          grind
        · simp [hu]
      · simp only [hz, ↓reduceIte, false_and, sumFinInt_zero, Int.mul_zero, Int.le_refl]
    have hmul : aI * Np + aI * A + aI * Msum = aI * W_U ^ 2 := by rw [← hNp_eq]; grind
    omega
  -- (3) W_U * DZsum ≤ aI * B * (W_U * aI - B)
  have hDZsum_ub : W_U * DZsum ≤ aI * B * (W_U * aI - B) := by
    have hB_sq : B ^ 2 ≤ W_U * sumFinInt (fun z => if gInU G S z then wI z * (gDZ G wI S z) ^ 2 else 0) := by
      have hcs := sumFinInt_cauchy_schwarz (fun z => if gInU G S z then wI z else 0) (gDZ G wI S)
        (fun z => by by_cases h : gInU G S z <;> simp [h, C.hw_nn z])
      have h1 : sumFinInt (fun z => (if gInU G S z then wI z else 0) * gDZ G wI S z) = B := by
        apply sumFinInt_congr; intro z; by_cases h : gInU G S z <;> simp [h]
      have h2 : sumFinInt (fun z => (if gInU G S z then wI z else 0) * (gDZ G wI S z) ^ 2) =
          sumFinInt (fun z => if gInU G S z then wI z * (gDZ G wI S z) ^ 2 else 0) := by
        apply sumFinInt_congr; intro z; by_cases h : gInU G S z <;> simp [h]
      rw [h1, h2] at hcs; exact hcs
    have hDZ_1 : DZsum ≤ aI * (aI * B - sumFinInt (fun z => if gInU G S z then wI z * (gDZ G wI S z) ^ 2 else 0)) := by
      have h1 : DZsum ≤ sumFinInt (fun z => if gInU G S z then wI z * gDZ G wI S z * (aI * gDU G wI S z) else 0) := by
        dsimp only [DZsum]; apply sumFinInt_le; intro z
        by_cases hz : gInU G S z
        · have hpull : sumFinInt (fun u => if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then
                wI z * wI u * gDZ G wI S z * gCW G wI S z u else 0) =
              wI z * gDZ G wI S z * sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then wI u * gCW G wI S z u else 0) := by
            rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro u
            by_cases hu : gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u
            · simp only [hz, hu, and_self]; grind
            · simp [hz, hu]
          rw [hpull]; simp only [hz, ↓reduceIte]
          apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (C.hw_nn z) (wtSet_nonneg C.hw_nn _))
          have hle_u : sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then wI u * gCW G wI S z u else 0) ≤
              sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u then wI u * gCW G wI S z u else 0) :=
            sumFinInt_le fun u => by
              by_cases h1 : gInU G S u ∧ ¬ gEquivU G S z u
              · by_cases h2 : G.Adj z u
                · simp only [h1.1, h1.2, h2, not_true_eq_false, not_false_eq_true, and_self, and_false, ↓reduceIte]
                  exact Int.mul_nonneg (C.hw_nn u) (wtSet_nonneg C.hw_nn _)
                · simp [h1.1, h1.2, h2]
              · have hno : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u) := fun g => h1 ⟨g.1, g.2.1⟩
                simp [h1, hno]
          -- And ∑_{u ∉ M(z)} w_u c(z, u) = ∑_{x ∈ N_U(z)} w_x * w(N(x) ∩ (U\M(z))) ≤ aI * d_U(z)!
          have hswap_u : sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u then wI u * gCW G wI S z u else 0) ≤ aI * gDU G wI S z := by
            have hsw : sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u then wI u * gCW G wI S z u else 0) =
                sumFinInt (fun x => if gInU G S x ∧ G.Adj z x then wI x * wtSet wI (fun u => gInU G S u ∧ ¬ gEquivU G S z u ∧ G.Adj x u) else 0) := by
              have hL : sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u then wI u * gCW G wI S z u else 0) =
                  sumFinInt (fun u => sumFinInt (fun x => if gInU G S u ∧ ¬ gEquivU G S z u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x then wI u * wI x else 0)) := by
                apply sumFinInt_congr; intro u
                by_cases hu : gInU G S u ∧ ¬ gEquivU G S z u
                · simp only [hu]; rw [← C.hZ_disj z u hz hu.1 hu.2]; dsimp only [gCU, wtSet]; rw [← sumFinInt_mul_left]
                  apply sumFinInt_congr; intro x; by_cases hx : gInU G S x ∧ G.Adj z x ∧ G.Adj u x <;> simp [hx]
                · simp only [hu, ↓reduceIte]; symm; refine (sumFinInt_congr fun x => ?_).trans sumFinInt_zero
                  have hno : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x) := fun g => hu ⟨g.1, g.2.1⟩; simp [hno]
              have hR : sumFinInt (fun x => if gInU G S x ∧ G.Adj z x then wI x * wtSet wI (fun u => gInU G S u ∧ ¬ gEquivU G S z u ∧ G.Adj x u) else 0) =
                  sumFinInt (fun x => sumFinInt (fun u => if gInU G S u ∧ ¬ gEquivU G S z u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x then wI u * wI x else 0)) := by
                apply sumFinInt_congr; intro x
                by_cases hx : gInU G S x ∧ G.Adj z x
                · simp only [hx.1, hx.2, and_self, true_and, ↓reduceIte, wtSet, ← sumFinInt_mul_left]; apply sumFinInt_congr; intro u
                  by_cases hu1 : gInU G S u <;> by_cases hu2 : gEquivU G S z u <;> by_cases hxu : G.Adj x u
                  · simp [hu1, hu2, hxu]
                  · simp [hu1, hu2, hxu]
                  · simp [hu1, hu2, hxu, G.symm hxu, Int.mul_comm]
                  · have hs : ¬ G.Adj u x := fun g => hxu (G.symm g); simp [hu1, hu2, hxu, hs]
                  · simp [hu1, hu2, hxu]
                  · simp [hu1, hu2, hxu]
                  · simp [hu1, hu2, hxu]
                  · simp [hu1, hu2, hxu]
                · simp only [hx, ↓reduceIte]; symm; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
                  have hno : ¬ (gInU G S u ∧ ¬ gEquivU G S z u ∧ gInU G S x ∧ G.Adj z x ∧ G.Adj u x) := fun g => hx ⟨g.2.2.1, g.2.2.2.1⟩; simp [hno]
              rw [hL, hR, sumFinInt_comm]
            rw [hsw]; dsimp only [gDU, wtSet]; rw [← sumFinInt_mul_left]
            apply sumFinInt_le; intro x
            by_cases hx : gInU G S x ∧ G.Adj z x
            · simp only [hx.1, hx.2, and_self, ↓reduceIte]
              have hind : wtSet wI (fun u => gInU G S u ∧ ¬ gEquivU G S z u ∧ G.Adj x u) ≤ aI :=
                C.ha_ind _ (fun _ g => g.1.1) (fun _ _ g1 g2 huv => nbhd_indep C.hF.1 g1.2.2 g2.2.2 huv)
              have hm := Int.mul_le_mul_of_nonneg_left hind (C.hw_nn x); rw [Int.mul_comm aI (wI x)]; exact hm
            · simp [hx]
          omega
        · have h0 : sumFinInt (fun u => if gInU G S z ∧ gInU G S u ∧ ¬ gEquivU G S z u ∧ ¬ G.Adj z u then
              wI z * wI u * gDZ G wI S z * gCW G wI S z u else 0) = 0 := by
            refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
            simp [hz]
          rw [h0]; simp [hz]
      have h2 : sumFinInt (fun z => if gInU G S z then wI z * gDZ G wI S z * (aI * gDU G wI S z) else 0) ≤
          aI * (aI * B - sumFinInt (fun z => if gInU G S z then wI z * (gDZ G wI S z) ^ 2 else 0)) := by
        have hrhs : aI * (aI * B - sumFinInt (fun z => if gInU G S z then wI z * (gDZ G wI S z) ^ 2 else 0)) =
            sumFinInt (fun z => if gInU G S z then wI z * gDZ G wI S z * (aI * (aI - gDZ G wI S z)) else 0) := by
          dsimp only [B, gB]; rw [← sumFinInt_mul_left, ← sumFinInt_sub, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro z; by_cases hz : gInU G S z <;> simp [hz]; grind
        rw [hrhs]
        apply sumFinInt_le; intro z
        by_cases hz : gInU G S z
        · simp only [hz, ↓reduceIte]
          have hdu_le : gDU G wI S z ≤ aI - gDZ G wI S z := by have := C.hdU_plus_dZ z; have := C.heps_nn z; omega
          have hm1 := Int.mul_le_mul_of_nonneg_left hdu_le (Int.le_of_lt C.ha_pos)
          exact Int.mul_le_mul_of_nonneg_left hm1 (Int.mul_nonneg (C.hw_nn z) (wtSet_nonneg C.hw_nn _))
        · simp [hz]
      omega
    have hm1 := Int.mul_le_mul_of_nonneg_left hDZ_1 (Int.le_of_lt C.hWU_pos)
    have hm2 := Int.mul_le_mul_of_nonneg_left hB_sq (Int.le_of_lt C.ha_pos)
    grind
  -- Final assembly: multiply hL7_sum by 113 * aI * W_U, substitute (1), (2), (3), and cancel aI > 0!
  have hPos_rD : 0 < rD := by rcases hcase with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> decide
  have hPos_kD : 0 < kD := by rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
  have hPos_kN : 0 < kN := by rcases hcase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide
  have hA0_nn : 0 ≤ A0_int rN rD aI eta := by
    rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> (dsimp only [A0_int]; have := C.heta_lt; omega)
  have hB0_nn : 0 ≤ B0_int rN rD aI eta := by
    rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> (dsimp only [B0_int]; apply Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt C.heta_pos) (by decide)); have := C.heta_lt; omega)
  have hA0subB0_nn : 0 ≤ rD * aI * A0_int rN rD aI eta - B0_int rN rD aI eta := by
    rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
    · exact lemma7_A0_sub_B0_nonneg_1_3 C.heta_pos (Int.le_of_lt C.heta_lt)
    · exact lemma7_A0_sub_B0_nonneg_2_5 C.heta_pos (Int.le_of_lt C.heta_lt)
  have hF3_mul_aI : aI * F3_graph_int rN rD kN kD e0 zeta aI W_Z eta E B ≤ 0 := by
    have hrD3 : 0 < rD ^ 3 := by rcases hcase with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> decide
    have hmul_F3gen := Int.mul_le_mul_of_nonneg_left hF3gen (Int.mul_nonneg (Int.le_of_lt C.ha_pos) (Int.mul_nonneg (Int.le_of_lt hrD3) (Int.le_of_lt hPos_kD)))
    have hmul_L7 := Int.mul_le_mul_of_nonneg_left hL7_sum (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 113) (Int.le_of_lt C.ha_pos)) (Int.le_of_lt C.hWU_pos))
    have hmul_Sneq := Int.mul_le_mul_of_nonneg_left hSneq_lb
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 113) (Int.le_of_lt C.ha_pos))
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hPos_rD) (Int.le_of_lt hPos_kD)) hA0_nn) (Int.le_of_lt C.heta_pos)))
    have hmul_Np := Int.mul_le_mul_of_nonneg_left hNp_ub
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 113) (Int.le_of_lt C.hWU_pos))
        (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hPos_kD) hB0_nn) (Int.le_of_lt C.heta_pos)))
    have hmul_DZ := Int.mul_le_mul_of_nonneg_left hDZsum_ub
      (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 113) (Int.le_of_lt C.ha_pos))
        (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hrD3) (Int.le_of_lt hPos_kN)) (Int.le_of_lt C.heta_pos)))
    have hmul_DT := Int.mul_le_mul_of_nonneg_left hDT_le
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt C.hWU_pos) (Int.le_of_lt hPos_kD)) (Int.le_of_lt C.heta_pos)) hA0subB0_nn)
    dsimp only [F3_graph_int]
    rw [hWU_eq, show W_U * aI - E - B = A from C.hA_eq.symm]
    cases e0 <;> cases zeta <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmul_F3gen ⊢ <;> grind
  exact gLe_of_pos_mul C.ha_pos (by rw [Int.mul_zero]; exact hF3_mul_aI)

/-! ### Section 5: Main Subset Induction & Object-Level Theorem 16 (`chi_f(F) ≤ 133/20 = 6.65`) -/

private theorem erdos1111_subset_133_20 {n : Nat} (G : Graph (Fin n)) (hF : InClassF G)
    (w : Fin n → Nat) :
    ∀ (k : Nat) (S : Fin n → Prop), cardProp S = k →
      ∀ (a : Nat),
        (∀ I : Fin n → Prop, (∀ v, I v → S v) →
          (∀ u v, I u → I v → ¬ G.Adj u v) →
          wtSet (fun v => (w v : Int)) I ≤ (a : Int)) →
        20 * wtSet (fun v => (w v : Int)) S ≤ 133 * (a : Int) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hcard a ha_ind
    apply Classical.byContradiction
    intro hcontra
    have hWgt : 133 * (a : Int) < 20 * wtSet (fun v => (w v : Int)) S := by omega
    have hIH : ∀ (S' : Fin n → Prop), cardProp S' < cardProp S →
        ∀ (a' : Nat),
          (∀ I : Fin n → Prop, (∀ v, I v → S' v) →
            (∀ u v, I u → I v → ¬ G.Adj u v) →
            wtSet (fun v => (w v : Int)) I ≤ (a' : Int)) →
          20 * wtSet (fun v => (w v : Int)) S' ≤ 133 * (a' : Int) :=
      fun S' hlt a' ha' => ih (cardProp S') (hcard ▸ hlt) S' rfl a' ha'
    have C := thm16_build_core G hF w S a ha_ind hIH hWgt
    have ⟨hM0, hM0sg⟩ := thm16_M0_and_M0sg C
    have hF3_13 : (a : Int) ≤ 4 * (7 * (a : Int) - wtSet (fun v => (w v : Int)) S) →
        ∀ (e0 zeta : Bool),
          (e0 = false → 3 * (7 * (a : Int) - wtSet (fun v => (w v : Int)) S) ≤ (a : Int)) →
          (e0 = true → (a : Int) ≤ 3 * (7 * (a : Int) - wtSet (fun v => (w v : Int)) S)) →
          F3_graph_int 1 3 1 1 e0 zeta (a : Int) (wtSet (fun v => (w v : Int)) (gInZ G S))
            (7 * (a : Int) - wtSet (fun v => (w v : Int)) S)
            (gE G (fun v => (w v : Int)) S (a : Int)) (gB G (fun v => (w v : Int)) S) ≤ 0 :=
      fun he_lo e0 zeta hf ht => thm16_F3_poly C he_lo 1 3 1 1 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) e0 zeta hf ht
    have hF3_25 : (a : Int) ≤ 4 * (7 * (a : Int) - wtSet (fun v => (w v : Int)) S) →
        ∀ (e0 zeta : Bool),
          (e0 = false → 3 * (7 * (a : Int) - wtSet (fun v => (w v : Int)) S) ≤ (a : Int)) →
          (e0 = true → (a : Int) ≤ 3 * (7 * (a : Int) - wtSet (fun v => (w v : Int)) S)) →
          F3_graph_int 2 5 6 5 e0 zeta (a : Int) (wtSet (fun v => (w v : Int)) (gInZ G S))
            (7 * (a : Int) - wtSet (fun v => (w v : Int)) S)
            (gE G (fun v => (w v : Int)) S (a : Int)) (gB G (fun v => (w v : Int)) S) ≤ 0 :=
      fun he_lo e0 zeta hf ht => thm16_F3_poly C he_lo 2 5 6 5 (Or.inr ⟨rfl, rfl, rfl, rfl⟩) e0 zeta hf ht
    have hE1 : gE G (fun v => (w v : Int)) S (a : Int) ≤
        (7 * (a : Int) - (7 * (a : Int) - wtSet (fun v => (w v : Int)) S) -
          wtSet (fun v => (w v : Int)) (gInZ G S)) * (7 * (a : Int) - wtSet (fun v => (w v : Int)) S) := by
      have hwu : 7 * (a : Int) - (7 * (a : Int) - wtSet (fun v => (w v : Int)) S) -
          wtSet (fun v => (w v : Int)) (gInZ G S) = wtSet (fun v => (w v : Int)) (gInU G S) := by
        have := C.hWU_plus_WZ; omega
      rw [hwu]; exact Int.le_of_lt C.hE_lt
    exact thm16_contradiction_of_graph_ineqs C.ha_pos C.hWZ_nn C.hWZ_le C.heta_pos
      (Int.le_of_lt C.heta_lt) C.hE_nn hE1 C.hB_nn C.hB_unc C.hB_cpl hM0 hM0sg hF3_13 hF3_25

/-- **Theorem 16 (Erdős Problem #1111 — Object-Level Graph Theorem: `chi_f(F) ≤ 133/20 = 6.65`):**
    For EVERY finite graph `G : Graph (Fin n)` in class `F` (triangle-free with no two
    anticomplete odd cycles) and EVERY vertex weighting `w : Fin n → Nat` with
    `alpha_w(G) ≤ a`, we have `20 * sum_v w(v) ≤ 133 * a`. -/
theorem erdos1111_fractional_le_133_20 {n : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (w : Fin n → Nat) (a : Nat)
    (ha : AlphaWLe G w a) :
    20 * sumFinNat w ≤ 133 * a := by
  have hS := erdos1111_subset_133_20 G hF w (cardProp (fun _ : Fin n => True)) (fun _ => True) rfl a
    (fun I _ hIind => by
      have hle := ha (fun v => decide (I v))
        (fun u v hu hv => hIind u v (of_decide_eq_true hu) (of_decide_eq_true hv))
      have heq : wtSet (fun v => (w v : Int)) I =
          (sumFinNat (fun v => if decide (I v) then w v else 0) : Int) := by
        unfold wtSet
        rw [sumFinNat_toInt]
        apply sumFinInt_congr; intro v
        by_cases hv : I v <;> simp [hv]
      rw [heq]
      omega)
  have hTall : wtSet (fun v => (w v : Int)) (fun _ : Fin n => True) = (sumFinNat w : Int) := by
    rw [sumFinNat_toInt]
    unfold wtSet
    apply sumFinInt_congr; intro v; simp
  rw [hTall] at hS
  omega

/-- Concrete positive control: `C_5` (`w ≡ 1`, `a = 2`) satisfies `20 * 5 = 100 ≤ 266 = 133 * 2`. -/
theorem control_c5_fractional_bound_133_20 :
    20 * sumFinNat (fun _ : Fin 5 => 1) ≤ 133 * 2 := by
  decide

end R4Erdos1111

end
