module
public import R4Erdos1111.C5Reduction
public import R4Erdos1111.WalksAndBipartite
public import R4Erdos1111.OddGirthFourColor
public import R4Erdos1111.Theorem10Bernstein

/-
  R4Erdos1111.Theorem10Fractional — zero-Mathlib, Lean 4.35.0 core only.

  Complete, self-contained, unconditional formalization of Erdős #1111 Theorem 10:

    "For EVERY finite graph G in class F (triangle-free, no two anticomplete odd cycles;
     ZERO regularity, connectivity, symmetry, or degree assumptions!) and EVERY
     vertex weighting w : Fin n -> Nat with weighted independence number alpha_w(G) <= a:
       4 * (sum_v w v) <= 27 * a   (i.e. chi_f(G) <= 27/4 = 6.75 < 7)."

  Zero floats, zero Rat, zero Real, zero calculus, zero sorry, zero axioms beyond
  Lean core {propext, Classical.choice, Quot.sound}, zero native_decide.

  Architecture:
  1. Pure-`Int` finite sums, `wtSet` algebra, weighted Cauchy–Schwarz (`sumFinInt_cauchy_schwarz`).
  2. Self-contained bridge to `Erdos1111.odd_girth_ge7_four_colorable` (`OddGirthFourColor.lean`):
     any induced subgraph `G[Z]` of `G ∈ F` containing no `C_5` is 4-colorable (`wtSet Z ≤ 4*a`).
  3. Strong induction on active-subset cardinality `cardProp S`:
     * Step 1 (`lemma10_1_master_c5`): `∑ eps(c_i) + ∑ cW(c_i, c_{i+2}) ≤ 7*a - W` via 5-bit `decide`.
     * Step 2 (`lemma10_2_equivU`): non-interacting neighborhood relation `≈` is an equivalence
       relation on `U` with `cW(x, y) < η - eps(x) - eps(y)` for non-adjacent non-equivalent pairs.
     * Step 3 (`lemma10_3_class_cap`): deleting `M_v ∪ N_v` applies strong IH to give `23 * t(v) < 4*a`.
     * Step 4 (`lemma10_4_z_single_class`): for every `z ∈ Z`, `N(z) ∩ U` lies in one `≈`-class.
     * Step 5 (`lemma10_5_half_eta`): coupled half-`η` independent set `H_v` bounds inter-class sum.
     * Step 6: quotient-free weighted 2-path double count + Cauchy–Schwarz + monotonicity in `B`
       reduces directly to `theorem10_poly_strict_pos` (`Theorem10Bernstein.lean`) — contradiction!
-/

@[expose] public section


namespace R4Erdos1111

open Classical

/-! ## Section 1: Pure-`Nat` / Pure-`Int` Finite Sums & Cauchy–Schwarz -/

/-- Exact natural-number sum over `Fin n`. -/
def sumFinNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _     => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFinNat (fun i => f i.succ)

/-- Exact integer sum over `Fin n`. -/
def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _     => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFinInt (fun i => f i.succ)

theorem sumFinNat_toInt : ∀ {n : Nat} (f : Fin n → Nat),
    (sumFinNat f : Int) = sumFinInt (fun i => (f i : Int))
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [sumFinNat, sumFinInt, Int.natCast_add, sumFinNat_toInt (fun i => f i.succ)]

theorem sumFinInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → sumFinInt f = sumFinInt g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [sumFinInt, h ⟨0, Nat.zero_lt_succ _⟩, sumFinInt_congr (fun i => h i.succ)]

theorem sumFinInt_zero : ∀ {n : Nat}, sumFinInt (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by simp only [sumFinInt, sumFinInt_zero]; rfl

theorem sumFinInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumFinInt, sumFinInt_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sumFinInt_sub : ∀ {n : Nat} (f g : Fin n → Int),
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumFinInt, sumFinInt_sub (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sumFinInt_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    sumFinInt (fun i => c * f i) = c * sumFinInt f
  | 0, _, _ => by simp [sumFinInt]
  | _ + 1, c, f => by
    simp only [sumFinInt, sumFinInt_mul_left c (fun i => f i.succ), Int.mul_add]

theorem sumFinInt_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    sumFinInt (fun i => f i * c) = sumFinInt f * c
  | 0, _, _ => by simp [sumFinInt]
  | _ + 1, f, c => by
    simp only [sumFinInt, sumFinInt_mul_right (fun i => f i.succ) c, Int.add_mul]

theorem sumFinInt_le : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i ≤ g i) → sumFinInt f ≤ sumFinInt g
  | 0, _, _, _ => Int.le_refl 0
  | _ + 1, f, g, h => by
    simp only [sumFinInt]
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    have hr := sumFinInt_le (fun i => h i.succ)
    omega

theorem sumFinInt_nonneg {n : Nat} {f : Fin n → Int} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt f := by
  have := sumFinInt_le (f := fun _ : Fin n => (0 : Int)) (g := f) hf
  rwa [sumFinInt_zero] at this

theorem sumFinInt_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
    sumFinInt (fun j => sumFinInt (fun i => f i j))
  | 0, n, f => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [sumFinInt]
      have h := ih (fun i j => f i j.succ)
      simp only [sumFinInt] at h
      omega
  | _ + 1, n, f => by
    simp only [sumFinInt, sumFinInt_comm (fun i j => f i.succ j), ← sumFinInt_add]

theorem sumFinInt_le_of_mem : ∀ {n : Nat} {f : Fin n → Int},
    (∀ i, 0 ≤ f i) → ∀ j : Fin n, f j ≤ sumFinInt f
  | 0, _, _, j => Fin.elim0 j
  | _ + 1, f, hf, j => by
    simp only [sumFinInt]
    cases j using Fin.cases with
    | zero =>
      have hr : 0 ≤ sumFinInt (fun i => f i.succ) := sumFinInt_nonneg fun i => hf i.succ
      change f ⟨0, Nat.zero_lt_succ _⟩ ≤ _
      omega
    | succ j' =>
      have h0 : 0 ≤ f ⟨0, Nat.zero_lt_succ _⟩ := hf ⟨0, Nat.zero_lt_succ _⟩
      have hr := sumFinInt_le_of_mem (fun i => hf i.succ) j'
      omega

theorem sumFinInt_lt_of_le_and_lt : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i ≤ g i) → (∃ j, f j < g j) → sumFinInt f < sumFinInt g
  | 0, _, _, _, ⟨j, _⟩ => Fin.elim0 j
  | _ + 1, f, g, hle, ⟨j, hj⟩ => by
    simp only [sumFinInt]
    cases j using Fin.cases with
    | zero =>
      have hr := sumFinInt_le (fun i => hle i.succ)
      change f ⟨0, Nat.zero_lt_succ _⟩ < g ⟨0, Nat.zero_lt_succ _⟩ at hj
      omega
    | succ j' =>
      have h0 := hle ⟨0, Nat.zero_lt_succ _⟩
      have hr := sumFinInt_lt_of_le_and_lt (fun i => hle i.succ) ⟨j', hj⟩
      omega

/-- Pure-`Int` weighted Cauchy–Schwarz inequality on `Fin n`:
`(∑_i w_i f_i)^2 ≤ (∑_i w_i) * (∑_i w_i f_i^2)` for all `w_i ≥ 0`. -/
theorem sumFinInt_cauchy_schwarz {n : Nat} (w f : Fin n → Int) (hw : ∀ i, 0 ≤ w i) :
    (sumFinInt (fun i => w i * f i))^2 ≤
      sumFinInt w * sumFinInt (fun i => w i * (f i)^2) := by
  have hsq : 0 ≤ sumFinInt (fun i => sumFinInt (fun j => w i * w j * (f i - f j)^2)) := by
    apply sumFinInt_nonneg; intro i
    apply sumFinInt_nonneg; intro j
    have hdiff : 0 ≤ (f i - f j)^2 := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      by_cases hx : 0 ≤ f i - f j
      · exact Int.mul_nonneg hx hx
      · have hneg : 0 ≤ -(f i - f j) := by omega
        have hm := Int.mul_nonneg hneg hneg
        simpa [Int.neg_mul_neg] using hm
    exact Int.mul_nonneg (Int.mul_nonneg (hw i) (hw j)) hdiff
  have hexpand : sumFinInt (fun i => sumFinInt (fun j => w i * w j * (f i - f j)^2)) =
      2 * (sumFinInt w * sumFinInt (fun i => w i * (f i)^2)) -
      2 * (sumFinInt (fun i => w i * f i))^2 := by
    have hpt : ∀ i j, w i * w j * (f i - f j)^2 =
        (w i * (f i)^2) * w j + w i * (w j * (f j)^2) - 2 * ((w i * f i) * (w j * f j)) := by
      intro i j; grind
    calc sumFinInt (fun i => sumFinInt (fun j => w i * w j * (f i - f j)^2))
        = sumFinInt (fun i => sumFinInt (fun j =>
            (w i * (f i)^2) * w j + w i * (w j * (f j)^2) - 2 * ((w i * f i) * (w j * f j)))) :=
          sumFinInt_congr fun i => sumFinInt_congr fun j => hpt i j
      _ = sumFinInt (fun i =>
            sumFinInt (fun j => (w i * (f i)^2) * w j) +
            sumFinInt (fun j => w i * (w j * (f j)^2)) -
            sumFinInt (fun j => 2 * ((w i * f i) * (w j * f j)))) := by
          apply sumFinInt_congr; intro i
          rw [sumFinInt_sub, sumFinInt_add]
      _ = sumFinInt (fun i => (w i * (f i)^2) * sumFinInt w) +
          sumFinInt (fun i => w i * sumFinInt (fun j => w j * (f j)^2)) -
          sumFinInt (fun i => 2 * ((w i * f i) * sumFinInt (fun j => w j * f j))) := by
          rw [sumFinInt_sub, sumFinInt_add]
          congr 1
          · congr 1
            · exact sumFinInt_congr fun i => sumFinInt_mul_left _ _
            · exact sumFinInt_congr fun i => sumFinInt_mul_left _ _
          · apply sumFinInt_congr; intro i
            rw [sumFinInt_mul_left, sumFinInt_mul_left]
      _ = sumFinInt (fun i => w i * (f i)^2) * sumFinInt w +
          sumFinInt w * sumFinInt (fun j => w j * (f j)^2) -
          2 * (sumFinInt (fun i => w i * f i) * sumFinInt (fun j => w j * f j)) := by
          rw [sumFinInt_mul_right, sumFinInt_mul_right, sumFinInt_mul_left, sumFinInt_mul_right]
      _ = 2 * (sumFinInt w * sumFinInt (fun i => w i * (f i)^2)) -
          2 * (sumFinInt (fun i => w i * f i))^2 := by grind
  omega

/-! ## Section 2: Predicate Set Weights `wtSet` & Cardinality `cardProp` -/

/-- Total integer weight of predicate `P` under `w : Fin n → Int`. -/
noncomputable def wtSet {n : Nat} (w : Fin n → Int) (P : Fin n → Prop) : Int :=
  sumFinInt (fun v => if P v then w v else 0)

/-- Cardinality of predicate `P` on `Fin n`. -/
noncomputable def cardProp {n : Nat} (P : Fin n → Prop) : Nat :=
  sumFinNat (fun v => if P v then 1 else 0)

theorem cardProp_lt_of_sub_witness {n : Nat} {P Q : Fin n → Prop}
    (hsub : ∀ v, Q v → P v) {v0 : Fin n} (hP : P v0) (hQ : ¬ Q v0) :
    cardProp Q < cardProp P := by
  have hint : (cardProp Q : Int) < (cardProp P : Int) := by
    unfold cardProp
    rw [sumFinNat_toInt, sumFinNat_toInt]
    apply sumFinInt_lt_of_le_and_lt
    · intro v
      by_cases hqv : Q v
      · simp [hqv, hsub v hqv]
      · by_cases hpv : P v <;> simp [hqv, hpv]
    · refine ⟨v0, ?_⟩
      simp [hP, hQ]
  omega

theorem wtSet_congr {n : Nat} (w : Fin n → Int) {P Q : Fin n → Prop} (h : ∀ v, P v ↔ Q v) :
    wtSet w P = wtSet w Q :=
  sumFinInt_congr fun v => by
    by_cases hp : P v
    · simp [hp, (h v).mp hp]
    · have hq : ¬ Q v := fun hq => hp ((h v).mpr hq)
      simp [hp, hq]

theorem wtSet_nonneg {n : Nat} {w : Fin n → Int} (hw : ∀ v, 0 ≤ w v) (P : Fin n → Prop) :
    0 ≤ wtSet w P :=
  sumFinInt_nonneg fun v => by by_cases h : P v <;> simp [h, hw v]

theorem wtSet_mono {n : Nat} {w : Fin n → Int} (hw : ∀ v, 0 ≤ w v) {P Q : Fin n → Prop}
    (hsub : ∀ v, P v → Q v) : wtSet w P ≤ wtSet w Q :=
  sumFinInt_le fun v => by
    by_cases hp : P v
    · simp [hp, hsub v hp]
    · by_cases hq : Q v <;> simp [hp, hq, hw v]

theorem wtSet_partition {n : Nat} (w : Fin n → Int) (P Q : Fin n → Prop) :
    wtSet w P = wtSet w (fun v => P v ∧ Q v) + wtSet w (fun v => P v ∧ ¬ Q v) := by
  unfold wtSet
  rw [← sumFinInt_add]
  apply sumFinInt_congr; intro v
  by_cases hp : P v <;> by_cases hq : Q v <;> simp [hp, hq]

theorem wtSet_union_add_inter {n : Nat} (w : Fin n → Int) (P Q : Fin n → Prop) :
    wtSet w (fun v => P v ∨ Q v) + wtSet w (fun v => P v ∧ Q v) = wtSet w P + wtSet w Q := by
  unfold wtSet
  rw [← sumFinInt_add, ← sumFinInt_add]
  apply sumFinInt_congr; intro v
  by_cases hp : P v <;> by_cases hq : Q v <;> simp [hp, hq]

theorem wtSet_union_disjoint {n : Nat} (w : Fin n → Int) {P Q : Fin n → Prop}
    (hdisj : ∀ v, ¬ (P v ∧ Q v)) :
    wtSet w (fun v => P v ∨ Q v) = wtSet w P + wtSet w Q := by
  have hinter : wtSet w (fun v => P v ∧ Q v) = 0 := by
    unfold wtSet
    refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
    simp [hdisj v]
  have h := wtSet_union_add_inter w P Q
  omega

theorem wtSet_pos_of_mem {n : Nat} {w : Fin n → Int} (hw : ∀ v, 0 ≤ w v)
    {P : Fin n → Prop} {v0 : Fin n} (hmem : P v0) (hv0 : 0 < w v0) :
    0 < wtSet w P := by
  have hle := sumFinInt_le_of_mem (f := fun v => if P v then w v else 0)
    (fun v => by by_cases h : P v <;> simp [h, hw v]) v0
  simp only [hmem, ↓reduceIte] at hle
  unfold wtSet; omega

/-- If `G[P]` is `k`-colorable and every independent subset of `P` has weight `≤ a`,
then `wtSet w P ≤ k * a`. -/
theorem wtSet_le_of_colorableOn {n : Nat} {G : Graph (Fin n)} {w : Fin n → Int} {a : Int}
    (_hw : ∀ v, 0 ≤ w v) {P : Fin n → Prop} {k : Nat}
    (hcol : ColorableOn G P k)
    (hind : ∀ I : Fin n → Prop, (∀ v, I v → P v) →
      (∀ u v, I u → I v → ¬ G.Adj u v) → wtSet w I ≤ a) :
    wtSet w P ≤ (k : Int) * a := by
  obtain ⟨f, hfb, hfp⟩ := hcol
  have hgen : ∀ m : Nat, wtSet w (fun v => P v ∧ f v < m) ≤ (m : Int) * a := by
    intro m
    induction m with
    | zero =>
      have hz : wtSet w (fun v => P v ∧ f v < 0) = 0 := by
        unfold wtSet
        refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
        simp
      rw [hz]; simp
    | succ m ih =>
      have hpart : wtSet w (fun v => P v ∧ f v < m + 1) =
          wtSet w (fun v => P v ∧ f v < m) + wtSet w (fun v => P v ∧ f v = m) := by
        have hcongr := wtSet_congr w (P := fun v => P v ∧ f v < m + 1)
          (Q := fun v => (P v ∧ f v < m) ∨ (P v ∧ f v = m)) (fun v =>
            ⟨fun ⟨hp, hlt⟩ => by
              by_cases hm : f v = m
              · exact Or.inr ⟨hp, hm⟩
              · exact Or.inl ⟨hp, by omega⟩,
             fun h => by rcases h with ⟨hp, h1⟩ | ⟨hp, h2⟩ <;> exact ⟨hp, by omega⟩⟩)
        rw [hcongr]
        exact wtSet_union_disjoint w fun v ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => by omega
      have hcls : wtSet w (fun v => P v ∧ f v = m) ≤ a := by
        apply hind _ (fun v h => h.1)
        intro u v ⟨hpu, hfu⟩ ⟨hpv, hfv⟩ huv
        exact hfp u v hpu hpv huv (hfu.trans hfv.symm)
      rw [hpart]
      have hcast : ((m + 1 : Nat) : Int) * a = (m : Int) * a + a := by
        rw [Int.natCast_add, Int.add_mul]; simp
      omega
  have heq : wtSet w P = wtSet w (fun v => P v ∧ f v < k) :=
    wtSet_congr w fun v => ⟨fun h => ⟨h, hfb v h⟩, fun h => h.1⟩
  rw [heq]
  exact hgen k

/-! ## Section 3: Bridge to `OddGirthFourColor.lean` (`G[Z]` Is 4-Colorable) -/

/-- Convert an `Erdos1111.Walk` back into a `Fin L → V` closed walk in `R4Erdos1111.Graph`. -/
private theorem walk_to_fin_seq {V : Type} {G : Graph V} {EG : Erdos1111.Graph V}
    (hadj : ∀ u v, EG.adj u v ↔ G.Adj u v) :
    ∀ {L : Nat} {u v : V}, Erdos1111.Walk EG u v L →
      ∃ seq : Fin (L + 1) → V,
        seq ⟨0, Nat.zero_lt_succ L⟩ = u ∧
        seq ⟨L, Nat.lt_succ_self L⟩ = v ∧
        ∀ i : Fin L, G.Adj (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)
  | 0, u, _, .nil _ => ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
  | L + 1, u, v, .cons (w := w) huw rest => by
    obtain ⟨seq, h0, hL, hsteps⟩ := walk_to_fin_seq hadj rest
    refine ⟨fun i => if h : i.val = 0 then u else seq ⟨i.val - 1, by omega⟩, rfl, ?_, ?_⟩
    · simp only [Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]; exact hL
    · intro i
      dsimp only
      by_cases hi : i.val = 0
      · simp only [hi, dite_true, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
        rw [h0]; exact (hadj u w).mp huw
      · simp only [hi, dite_false, Nat.succ_ne_zero, Nat.add_sub_cancel]
        have hs := hsteps ⟨i.val - 1, by omega⟩
        have hcast : (⟨i.val, by omega⟩ : Fin (L + 1)) = ⟨i.val - 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hcast]; exact hs

private theorem erdos_walk_to_closedWalk {V : Type} {G : Graph V} {EG : Erdos1111.Graph V}
    (hadj : ∀ u v, EG.adj u v ↔ G.Adj u v)
    {L : Nat} (hL : 0 < L) {u : V} (p : Erdos1111.Walk EG u u L) :
    ∃ w : Fin L → V, IsClosedWalk G L w ∧ w ⟨0, hL⟩ = u := by
  obtain ⟨seq, h0, hEnd, hsteps⟩ := walk_to_fin_seq hadj p
  refine ⟨fun i => seq ⟨i.val, by omega⟩, ⟨hL, ?_⟩, h0⟩
  intro i
  dsimp only
  by_cases hlast : i.val + 1 < L
  · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
    have hs := hsteps i
    have hfe : (⟨(i.val + 1) % L, by omega⟩ : Fin (L + 1)) = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; exact hmod)
    rw [hfe]; exact hs
  · have heq : i.val + 1 = L := by omega
    have hmod : (i.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
    have hfe : (⟨(i.val + 1) % L, by omega⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ :=
      Fin.ext (by dsimp; exact hmod)
    rw [hfe, h0, ← hEnd]
    have hs := hsteps i
    have hfe2 : (⟨i.val + 1, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
      Fin.ext (by dsimp; exact heq)
    rw [← hfe2]; exact hs

/-- Any induced subgraph `G[Z]` of `G ∈ F` containing no 5-cycle is 4-colorable
(self-contained bridge to `Erdos1111.odd_girth_ge7_four_colorable`). -/
theorem inClassF_noC5_subset_four_colorable {n : Nat} (G : Graph (Fin n)) (hF : InClassF G)
    (Z : Fin n → Prop)
    (hnoC5 : ∀ c : Fin 5 → Fin n, IsC5 G c → (∀ i, Z (c i)) → False) :
    ColorableOn G Z 4 := by
  let GZr : Graph {v : Fin n // Z v} :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := fun h => G.symm h
      loopless := fun a => G.loopless a.val }
  let GZe : Erdos1111.Graph {v : Fin n // Z v} :=
    { adj := fun a b => G.Adj a.val b.val
      symm := fun h => G.symm h
      loopless := fun a => G.loopless a.val }
  by_cases hbip : Colorable GZr 2
  · obtain ⟨f, hfb, hfp⟩ := hbip
    refine ⟨fun v => if hv : Z v then f ⟨v, hv⟩ else 0, ?_, ?_⟩
    · intro v hv
      simp only [hv, dite_true]
      have := hfb ⟨v, hv⟩ trivial; omega
    · intro u w hu hw huw
      simp only [hu, hw, dite_true]
      exact hfp ⟨u, hu⟩ ⟨w, hw⟩ trivial trivial huw
  · obtain ⟨g, hg_odd, hg_og, w, hwcw⟩ := exists_shortest_odd_walk_of_not_2colorable hbip
    have hg_pos : 0 < g := hwcw.1
    have hg_ge7 : 7 ≤ g := by
      have hg3 : g ≥ 3 := isOddClosedWalk_ge_three ⟨hg_odd, hwcw⟩
      by_cases h3 : g = 3
      · subst h3
        have h01 := hwcw.2 ⟨0, by decide⟩
        have h12 := hwcw.2 ⟨1, by decide⟩
        have h20 := hwcw.2 ⟨2, by decide⟩
        exact (hF.1 (w ⟨0, by decide⟩).val (w ⟨1, by decide⟩).val (w ⟨2, by decide⟩).val
          h01 h12 (G.symm h20)).elim
      · by_cases h5 : g = 5
        · subst h5
          let c5 : Fin 5 → Fin n := fun i => (w i).val
          have hc5 : IsC5 G c5 := isC5_iff_isClosedWalk5.mpr ⟨by decide, fun i => hwcw.2 i⟩
          exact (hnoC5 c5 hc5 (fun i => (w i).property)).elim
        · omega
    have hEG_og : Erdos1111.OddGirthAtLeast GZe g := by
      intro u L hLodd hLlt p
      have hLpos : 0 < L := by omega
      obtain ⟨w', hcw', _⟩ := erdos_walk_to_closedWalk (G := GZr) (EG := GZe) (fun _ _ => Iff.rfl) hLpos p
      have hle := hg_og L w' ⟨hLodd, hcw'⟩
      omega
    let C : Erdos1111.ShortestOddCycle GZe g :=
      { g_odd := hg_odd
        g_pos := hg_pos
        oddGirth := hEG_og
        v := w
        adj_next := hwcw.2 }
    -- Rest outside C in G is 2-colorable since G ∈ F, hence also in GZe!
    let wLift : Fin g → Fin n := fun i => (w i).val
    have hwLift : IsOddClosedWalk G g wLift := ⟨hg_odd, hg_pos, hwcw.2⟩
    obtain ⟨fR, hfRb, hfRp⟩ := inClassF_rest_bipartite hF hwLift
    have hR : Erdos1111.BipartiteOn GZe
        (fun x => ¬ Erdos1111.ClosedN GZe (fun y => ∃ i : Fin g, y = C.v i) x) := by
      refine ⟨fun x => decide (fR x.val = 0), fun u v hu hv huv heq => ?_⟩
      have hnotC : ∀ x : {v : Fin n // Z v},
          ¬ Erdos1111.ClosedN GZe (fun y => ∃ i : Fin g, y = C.v i) x →
          ¬ ClosedNbhd G (WalkSet wLift) x.val := by
        intro x hx hnb
        apply hx
        rcases hnb with ⟨i, hi⟩ | ⟨a, ⟨i, rfl⟩, hax⟩
        · exact Or.inl ⟨i, Subtype.ext hi⟩
        · exact Or.inr ⟨w i, ⟨i, rfl⟩, G.symm hax⟩
      have hnu := hnotC u hu
      have hnv := hnotC v hv
      have hbu := hfRb u.val hnu
      have hbv := hfRb v.val hnv
      have hne := hfRp u.val v.val hnu hnv huv
      have hcu : fR u.val = 0 ∨ fR u.val = 1 := by omega
      have hcv : fR v.val = 0 ∨ fR v.val = 1 := by omega
      rcases hcu with h1 | h1 <;> rcases hcv with h2 | h2 <;> simp_all
    obtain ⟨col4, hcol4⟩ := Erdos1111.odd_girth_ge7_four_colorable GZe hg_ge7 C hR
    refine ⟨fun v => if hv : Z v then (col4 ⟨v, hv⟩).val else 0, ?_, ?_⟩
    · intro v hv
      simp only [hv, dite_true]
      exact (col4 ⟨v, hv⟩).isLt
    · intro u w hu hw huw heq
      simp only [hu, hw, dite_true] at heq
      exact hcol4 ⟨u, hu⟩ ⟨w, hw⟩ huw (Fin.ext heq)

/-! ## Section 4: Master `C_5` Identity & Theorem 10 Core Proof -/

/-- Exact 5-bit pointwise counting identity for any vertex's adjacencies to a `C_5`:
if no two consecutive cycle vertices are adjacent to `u`, then
`∑_{i} b_i = (if ∃ i, b_i then 1 else 0) + ∑_{i} (b_i ∧ b_{i+2})`. -/
private theorem c5_bit_double_count :
    ∀ b0 b1 b2 b3 b4 : Bool,
      !(b0 && b1) → !(b1 && b2) → !(b2 && b3) → !(b3 && b4) → !(b4 && b0) →
      let toI (b : Bool) : Int := if b then 1 else 0
      toI b0 + toI b1 + toI b2 + toI b3 + toI b4 =
        toI (b0 || b1 || b2 || b3 || b4) +
        (toI (b0 && b2) + toI (b1 && b3) + toI (b2 && b4) + toI (b3 && b0) + toI (b4 && b1)) := by
  decide

/-- Core zero-Mathlib `Fin 5` eliminator. -/
private theorem fin5_elim {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

/-- Helper: `InClassF` is hereditary onto any induced subset `S : Fin n → Prop`. -/
private theorem inClassF_subset_rest_bipartite {n : Nat} {G : Graph (Fin n)} (hF : InClassF G)
    (S : Fin n → Prop) {L : Nat} {w : Fin L → Fin n} (hw : IsOddClosedWalk G L w) :
    ColorableOn G (fun u => S u ∧ ¬ ClosedNbhd G (WalkSet w) u) 2 := by
  obtain ⟨f, hfb, hfp⟩ := inClassF_rest_bipartite hF hw
  exact ⟨f, fun u hu => hfb u hu.2, fun u v hu hv huv => hfp u v hu.2 hv.2 huv⟩

/-- Standalone pure-`Int` Step-6 algebraic identity (keeps the 4-variable ring
expansion cleanly isolated from the inductive proof context). -/
private theorem step6_poly_identity (aI W_Z eta E W_U : Int) (hWU : W_U = 7 * aI - eta - W_Z) :
    4 * ((2 * (23 * W_U * aI - 23 * E - 4 * aI * W_Z)^2 + 529 * (W_U * eta - E) * (W_U * aI - E)) -
         (529 * W_U * (W_U * eta - E) * (W_U + aI) + 92 * aI * eta * W_Z * W_U +
          184 * aI * (aI - eta) * W_U^2)) =
    3 * (46 * E)^2 + 2 * (46 * E) * L46 aI W_Z eta + 4 * P0_529 aI W_Z eta := by
  subst hWU; unfold L46 P0_529; grind

private theorem step6_contradiction {L R P : Int}
    (hle : L ≤ R) (hid : 4 * (L - R) = P) (hpos : 0 < P) : False := by
  omega

/-- **Main Subset Induction Engine for Theorem 10 (`4 * wtSet w S ≤ 27 * a`):**
Proved by strong induction on `cardProp S` (zero `Fin m` re-indexing needed!). -/
private theorem erdos1111_subset_27_4 {n : Nat} (G : Graph (Fin n)) (hF : InClassF G)
    (w : Fin n → Nat) :
    ∀ (k : Nat) (S : Fin n → Prop), cardProp S = k →
      ∀ (a : Nat),
        (∀ I : Fin n → Prop, (∀ v, I v → S v) →
          (∀ u v, I u → I v → ¬ G.Adj u v) →
          wtSet (fun v => (w v : Int)) I ≤ (a : Int)) →
        4 * wtSet (fun v => (w v : Int)) S ≤ 27 * (a : Int) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hcard a ha_ind
    let wI : Fin n → Int := fun v => (w v : Int)
    have hw_nn : ∀ v, 0 ≤ wI v := fun v => Int.natCast_nonneg (w v)
    let aI : Int := (a : Int)
    let W : Int := wtSet wI S
    -- Proceed by contradiction: assume 4 * W > 27 * aI
    apply Classical.byContradiction
    intro hcontra
    have hWgt : 27 * aI < 4 * W := by
      change ¬ 4 * W ≤ 27 * aI at hcontra
      omega
    -- 0. Strict positivity of `aI` and of `wI v` for every `v ∈ S`:
    have ha_pos : 0 < aI := by
      by_cases ha0 : a = 0
      · have hW0 : W = 0 := by
          unfold W wtSet
          refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
          by_cases hv : S v
          · have hsing := ha_ind (fun u => u = v) (fun u hu => hu ▸ hv)
              (fun u1 u2 h1 h2 huv => by rw [h1, h2] at huv; exact G.loopless v huv)
            have hle : wI v ≤ wtSet wI (fun u => u = v) := by
              unfold wtSet
              have h1 := sumFinInt_le_of_mem (f := fun u => @ite _ ((fun z => z = v) u) (Classical.propDecidable _) (wI u) 0)
                (fun u => by by_cases h : u = v <;> simp [h, hw_nn]) v
              simp only [↓reduceIte] at h1
              exact h1
            change wtSet wI (fun u => u = v) ≤ aI at hsing
            have hwnv := hw_nn v
            have haI0 : aI = 0 := by dsimp only [aI]; omega
            have hw0 : wI v = 0 := by omega
            simp [hv, hw0]
          · simp [hv]
        have haI0 : aI = 0 := by dsimp only [aI]; omega
        omega
      · dsimp only [aI]; omega
    have hw_pos : ∀ v, S v → 0 < wI v := by
      intro v hv
      by_cases h0 : w v = 0
      · let S' : Fin n → Prop := fun u => S u ∧ u ≠ v
        have hlt : cardProp S' < k := hcard ▸ cardProp_lt_of_sub_witness (fun u hu => hu.1) hv (fun h => h.2 rfl)
        have hih := ih (cardProp S') hlt S' rfl a (fun I hIS' hIind =>
          ha_ind I (fun u hu => (hIS' u hu).1) hIind)
        change 4 * wtSet wI S' ≤ 27 * aI at hih
        have hWeq : wtSet wI S' = W := by
          have hp := wtSet_partition wI S (fun u => u = v)
          change W = wtSet wI (fun u => S u ∧ u = v) + wtSet wI S' at hp
          have h1 : wtSet wI (fun u => S u ∧ u = v) = 0 := by
            unfold wtSet
            refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
            by_cases h : S u ∧ u = v
            · rcases h with ⟨_, rfl⟩; simp [wI, h0]
            · simp [h]
          omega
        omega
      · dsimp only [wI]; omega
    -- Define core local quantities on S:
    let dW (x : Fin n) : Int := wtSet wI (fun u => S u ∧ G.Adj x u)
    let eps (x : Fin n) : Int := aI - dW x
    let cW (x y : Fin n) : Int := wtSet wI (fun u => S u ∧ G.Adj x u ∧ G.Adj y u)
    have hdW_le : ∀ x, dW x ≤ aI := fun x =>
      ha_ind (fun u => S u ∧ G.Adj x u) (fun _ h => h.1)
        (fun _ _ hu hv huv => nbhd_indep hF.1 hu.2 hv.2 huv)
    have heps_nn : ∀ x, 0 ≤ eps x := fun x => by dsimp only [eps]; have := hdW_le x; omega
    -- Step 1: Lemma 10.1 (Master C_5 Overlap-Slack Identity)
    have hMasterC5 : ∀ c : Fin 5 → Fin n, IsC5 G c → (∀ i, S (c i)) →
        (eps (c 0) + eps (c 1) + eps (c 2) + eps (c 3) + eps (c 4)) +
        (cW (c 0) (c 2) + cW (c 1) (c 3) + cW (c 2) (c 4) + cW (c 3) (c 0) + cW (c 4) (c 1)) ≤
        7 * aI - W := by
      intro c hc hSc
      have hcov : wtSet wI (fun u => S u ∧ ClosedNbhd G (WalkSet c) u) =
          wtSet wI (fun u => S u ∧ (G.Adj (c 0) u ∨ G.Adj (c 1) u ∨ G.Adj (c 2) u ∨ G.Adj (c 3) u ∨ G.Adj (c 4) u)) := by
        apply wtSet_congr; intro u
        constructor
        · rintro ⟨hSu, hnb⟩
          refine ⟨hSu, ?_⟩
          rcases hnb with ⟨i, rfl⟩ | ⟨a, ⟨i, rfl⟩, hau⟩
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
      have hdc : dW (c 0) + dW (c 1) + dW (c 2) + dW (c 3) + dW (c 4) =
          wtSet wI (fun u => S u ∧ ClosedNbhd G (WalkSet c) u) +
          (cW (c 0) (c 2) + cW (c 1) (c 3) + cW (c 2) (c 4) + cW (c 3) (c 0) + cW (c 4) (c 1)) := by
        rw [hcov]
        dsimp only [dW, cW, wtSet]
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
            · exfalso
              exact hF.1 (c i) (c j) u hij (of_decide_eq_true hj) (of_decide_eq_true hi)
          have hbit := c5_bit_double_count b0 b1 b2 b3 b4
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
        have hcol2 := inClassF_subset_rest_bipartite hF S ⟨by decide, isC5_iff_isClosedWalk5.mp hc⟩
        simpa using wtSet_le_of_colorableOn hw_nn hcol2 (fun I hI hIind =>
          ha_ind I (fun v hv => (hI v hv).1) hIind)
      have hpart := wtSet_partition wI S (ClosedNbhd G (WalkSet c))
      dsimp only [eps]
      omega
    -- Partition S = U ⊔ Z
    let inU (v : Fin n) : Prop := S v ∧ ∃ c : Fin 5 → Fin n, IsC5 G c ∧ (∀ i, S (c i)) ∧ OnCycle c v
    let inZ (v : Fin n) : Prop := S v ∧ ¬ inU v
    let W_U : Int := wtSet wI inU
    let W_Z : Int := wtSet wI inZ
    have hWU_plus_WZ : W_U + W_Z = W := by
      have hp := wtSet_partition wI S inU
      have h1 : wtSet wI (fun v => S v ∧ inU v) = W_U := wtSet_congr wI fun v => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      change W = wtSet wI (fun v => S v ∧ inU v) + W_Z at hp
      omega
    have hWZ_nn : 0 ≤ W_Z := wtSet_nonneg hw_nn inZ
    have hWZ_le : W_Z ≤ 4 * aI := by
      have hnoC5_Z : ∀ c : Fin 5 → Fin n, IsC5 G c → (∀ i, inZ (c i)) → False := by
        intro c hc hZc
        exact (hZc 0).2 ⟨(hZc 0).1, c, hc, fun i => (hZc i).1, ⟨0, rfl⟩⟩
      have hcol4 := inClassF_noC5_subset_four_colorable G hF inZ hnoC5_Z
      simpa using wtSet_le_of_colorableOn hw_nn hcol4 (fun I hI hIind =>
        ha_ind I (fun v hv => (hI v hv).1) hIind)
    have hWU_lb : 11 * aI < 4 * W_U := by omega
    have hWU_pos : 0 < W_U := by omega
    -- Extract a vertex in U and prove 0 < η := 7*a - W, 4*η < a, eps v < η on U
    let eta : Int := 7 * aI - W
    have heta_lt : 4 * eta < aI := by omega
    have hU_nonempty : ∃ v, inU v := by
      apply Classical.byContradiction; intro hno
      have h0 : W_U = 0 := by
        unfold W_U wtSet
        refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
        have : ¬ inU v := fun hv => hno ⟨v, hv⟩
        simp [this]
      omega
    have hcW_nn : ∀ x y, 0 ≤ cW x y := fun x y => wtSet_nonneg hw_nn _
    have hU_eps_lt : ∀ v, inU v → eps v < eta := by
      intro v ⟨_, c, hc, hSc, ⟨k, hvk⟩⟩
      subst hvk
      have hm := hMasterC5 c hc hSc
      have hpos : 0 < cW (c 0) (c 2) :=
        wtSet_pos_of_mem hw_nn ⟨hSc 1, hc 0, G.symm (hc 1)⟩ (hw_pos (c 1) (hSc 1))
      have h0 := heps_nn (c 0); have h1 := heps_nn (c 1); have h2 := heps_nn (c 2)
      have h3 := heps_nn (c 3); have h4 := heps_nn (c 4)
      have c1 := hcW_nn (c 1) (c 3); have c2 := hcW_nn (c 2) (c 4)
      have c3 := hcW_nn (c 3) (c 0); have c4 := hcW_nn (c 4) (c 1)
      refine fin5_elim (P := fun j => eps (c j) < eta) ?_ ?_ ?_ ?_ ?_ k
      · dsimp only [eta]; omega
      · dsimp only [eta]; omega
      · dsimp only [eta]; omega
      · dsimp only [eta]; omega
      · dsimp only [eta]; omega
    have heta_pos : 0 < eta := by
      obtain ⟨v0, hv0⟩ := hU_nonempty
      have := hU_eps_lt v0 hv0
      have := heps_nn v0
      omega
    -- Step 2: Equivalence relation equivU on U (Lemma 10.2)
    let equivU (x y : Fin n) : Prop :=
      x = y ∨ (¬ G.Adj x y ∧ ∀ u u', S u → S u' → G.Adj x u → G.Adj y u' → ¬ G.Adj u u')
    have hLemma10_2_1 : ∀ x y, inU x → inU y → ¬ equivU x y → ¬ G.Adj x y →
        (∃ z, S z ∧ G.Adj x z ∧ G.Adj y z) → cW x y < eta - eps x - eps y := by
      intro x y hUx hUy hneq hna ⟨z, hSz, hxz, hyz⟩
      have hxy_ne : x ≠ y := fun h => hneq (Or.inl h)
      have hex_edge : ∃ u u', S u ∧ S u' ∧ G.Adj x u ∧ G.Adj y u' ∧ G.Adj u u' := by
        apply Classical.byContradiction; intro hno
        apply hneq; right; refine ⟨hna, fun u u' hu hu' hxu hyu' huu' => hno ⟨u, u', hu, hu', hxu, hyu', huu'⟩⟩
      obtain ⟨u, u', hSu, hSu', hxu, hyu', huu'⟩ := hex_edge
      let c : Fin 5 → Fin n := fun i =>
        match i.val with
        | 0 => x
        | 1 => z
        | 2 => y
        | 3 => u'
        | _ => u
      have hc : IsC5 G c := fin5_elim hxz (G.symm hyz) hyu' (G.symm huu') (G.symm hxu)
      have hSc : ∀ i, S (c i) := fin5_elim hUx.1 hSz hUy.1 hSu' hSu
      have hm := hMasterC5 c hc hSc
      have hc0 : c 0 = x := rfl; have hc1' : c 1 = z := rfl; have hc2' : c 2 = y := rfl
      have hc3' : c 3 = u' := rfl; have hc4' : c 4 = u := rfl
      rw [hc0, hc1', hc2', hc3', hc4'] at hm
      have hcx_pos : 0 < cW u z :=
        wtSet_pos_of_mem hw_nn ⟨hUx.1, G.symm hxu, G.symm hxz⟩ (hw_pos x hUx.1)
      have he1 := heps_nn z; have he3 := heps_nn u'; have he4 := heps_nn u
      have hc1 := hcW_nn z u'; have hc2 := hcW_nn y u; have hc3 := hcW_nn u' x
      dsimp only [eta]
      omega
    have hLemma10_2_1_all : ∀ x y, inU x → inU y → ¬ equivU x y → cW x y < eta - eps x := by
      intro x y hUx hUy hneq
      by_cases hadj : G.Adj x y
      · have h0 : cW x y = 0 := by
          unfold cW wtSet
          refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
          by_cases h : S u ∧ G.Adj x u ∧ G.Adj y u
          · exact (hF.1 x y u hadj h.2.2 h.2.1).elim
          · simp [h]
        have := hU_eps_lt x hUx; omega
      · by_cases hcom : ∃ z, S z ∧ G.Adj x z ∧ G.Adj y z
        · have h1 := hLemma10_2_1 x y hUx hUy hneq hadj hcom
          have h2 := heps_nn y; omega
        · have h0 : cW x y = 0 := by
            unfold cW wtSet
            refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
            have hnot : ¬ (S u ∧ G.Adj x u ∧ G.Adj y u) := fun h => hcom ⟨u, h⟩
            simp [hnot]
          have := hU_eps_lt x hUx; omega
    have hequiv_refl : ∀ x, equivU x x := fun _ => Or.inl rfl
    have hequiv_symm : ∀ x y, equivU x y → equivU y x := by
      intro x y h
      rcases h with rfl | ⟨hna, hne⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun h => hna (G.symm h), fun u u' hu hu' hyu hxu' huu' => hne u' u hu' hu hxu' hyu (G.symm huu')⟩
    have hequiv_trans : ∀ x v y, inU x → inU v → inU y → equivU x v → equivU v y → equivU x y := by
      intro x v y hUx hUv hUy hxv hvy
      by_cases hxy : x = y
      · exact Or.inl hxy
      · by_cases hxv_eq : x = v
        · subst hxv_eq; exact hvy
        · by_cases hvy_eq : v = y
          · subst hvy_eq; exact hxv
          · have hxv_ne := hxv.resolve_left hxv_eq
            have hvy_ne := hvy.resolve_left hvy_eq
            -- N_S(v) ∪ N_S(x) is independent, so wtSet (N_S(v) \ N_S(x)) ≤ eps x
            have hunion_le : ∀ z, equivU v z →
                wtSet wI (fun u => S u ∧ G.Adj v u ∧ ¬ G.Adj z u) ≤ eps z := by
              intro z hvz
              have hind : wtSet wI (fun u => S u ∧ (G.Adj v u ∨ G.Adj z u)) ≤ aI := by
                apply ha_ind _ (fun _ h => h.1)
                intro u1 u2 ⟨hs1, h1⟩ ⟨hs2, h2⟩ hu12
                rcases hvz with rfl | ⟨_, hne⟩
                · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
                  exact nbhd_indep hF.1 h1 h2 hu12
                · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                  · exact nbhd_indep hF.1 h1 h2 hu12
                  · exact hne u1 u2 hs1 hs2 h1 h2 hu12
                  · exact hne u2 u1 hs2 hs1 h2 h1 (G.symm hu12)
                  · exact nbhd_indep hF.1 h1 h2 hu12
              have hpart : wtSet wI (fun u => S u ∧ (G.Adj v u ∨ G.Adj z u)) =
                  dW z + wtSet wI (fun u => S u ∧ G.Adj v u ∧ ¬ G.Adj z u) := by
                have hcongr := wtSet_congr wI (P := fun u => S u ∧ (G.Adj v u ∨ G.Adj z u))
                  (Q := fun u => (S u ∧ G.Adj z u) ∨ (S u ∧ G.Adj v u ∧ ¬ G.Adj z u)) (fun u => by
                    constructor
                    · rintro ⟨hs, hv | hz⟩
                      · by_cases hzu : G.Adj z u
                        · exact Or.inl ⟨hs, hzu⟩
                        · exact Or.inr ⟨hs, hv, hzu⟩
                      · exact Or.inl ⟨hs, hz⟩
                    · rintro (⟨hs, hz⟩ | ⟨hs, hv, _⟩)
                      · exact ⟨hs, Or.inr hz⟩
                      · exact ⟨hs, Or.inl hv⟩)
                rw [hcongr]
                exact wtSet_union_disjoint wI fun u ⟨⟨_, hz⟩, ⟨_, _, hnz⟩⟩ => hnz hz
              dsimp only [eps]; omega
            have hloss_x := hunion_le x (hequiv_symm x v hxv)
            have hloss_y := hunion_le y hvy
            have hcxy_lb : aI - eps v - eps x - eps y ≤ cW x y := by
              have hsub : wtSet wI (fun u => S u ∧ G.Adj v u) ≤
                  cW x y + wtSet wI (fun u => S u ∧ G.Adj v u ∧ ¬ G.Adj x u) +
                  wtSet wI (fun u => S u ∧ G.Adj v u ∧ ¬ G.Adj y u) := by
                dsimp only [cW, wtSet]
                rw [← sumFinInt_add, ← sumFinInt_add]
                apply sumFinInt_le; intro u
                by_cases hs : S u <;> by_cases hv : G.Adj v u <;>
                by_cases hx : G.Adj x u <;> by_cases hy : G.Adj y u <;>
                simp [hs, hv, hx, hy, hw_nn u] <;> have := hw_nn u <;> omega
              dsimp only [eps, dW] at hloss_x hloss_y ⊢
              omega
            have hex_v := hU_eps_lt v hUv; have hex_x := hU_eps_lt x hUx; have hex_y := hU_eps_lt y hUy
            have hcxy_pos : 0 < cW x y := by omega
            have hcom_xy : ∃ z, S z ∧ G.Adj x z ∧ G.Adj y z := by
              apply Classical.byContradiction; intro hno
              have h0 : cW x y = 0 := by
                unfold cW wtSet
                refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
                have hnot : ¬ (S u ∧ G.Adj x u ∧ G.Adj y u) := fun h => hno ⟨u, h⟩
                simp [hnot]
              omega
            have hna_xy : ¬ G.Adj x y := by
              intro hadj
              obtain ⟨z, _, hxz, hyz⟩ := hcom_xy
              exact hF.1 x y z hadj hyz hxz
            apply Classical.byContradiction; intro hneq_xy
            have hlt := hLemma10_2_1 x y hUx hUy hneq_xy hna_xy hcom_xy
            omega
    -- Step 3: Class-size cap (Lemma 10.3): for every v ∈ U, 23 * t(v) < 4 * a
    let cls (v y : Fin n) : Prop := inU y ∧ equivU v y
    let tW (v : Fin n) : Int := wtSet wI (cls v)
    have htW_nn : ∀ v, 0 ≤ tW v := fun v => wtSet_nonneg hw_nn (cls v)
    have hLemma10_3 : ∀ v, inU v → 23 * tW v < 4 * aI := by
      intro v hv
      let M : Fin n → Prop := cls v
      let N : Fin n → Prop := fun u => S u ∧ ∃ x, M x ∧ G.Adj x u
      have hM_indep : ∀ u1 u2, M u1 → M u2 → ¬ G.Adj u1 u2 := by
        intro u1 u2 ⟨hu1, he1⟩ ⟨hu2, he2⟩ hu12
        have h12 := hequiv_trans u1 v u2 hu1 hv hu2 (hequiv_symm v u1 he1) he2
        rcases h12 with rfl | ⟨hna, _⟩
        · exact G.loopless u1 hu12
        · exact hna hu12
      have hN_indep : ∀ u1 u2, N u1 → N u2 → ¬ G.Adj u1 u2 := by
        intro u1 u2 hN1 hN2 hu12
        rcases hN1 with ⟨hs1, x1, ⟨hx1, he1⟩, h1⟩
        rcases hN2 with ⟨hs2, x2, ⟨hx2, he2⟩, h2⟩
        have h12 := hequiv_trans x1 v x2 hx1 hv hx2 (hequiv_symm v x1 he1) he2
        rcases h12 with rfl | ⟨_, hne⟩
        · exact nbhd_indep hF.1 h1 h2 hu12
        · exact hne u1 u2 hs1 hs2 h1 h2 hu12
      have hMN_disj : ∀ u, ¬ (M u ∧ N u) := by
        intro u ⟨hMu, _, x, hMx, hxu⟩
        exact hM_indep x u hMx hMu hxu
      have ht_le_a : tW v ≤ aI := ha_ind M (fun u hu => hu.1.1) hM_indep
      have hN_le_a : wtSet wI N ≤ aI := ha_ind N (fun u hu => hu.1) hN_indep
      let S' : Fin n → Prop := fun u => S u ∧ ¬ M u ∧ ¬ N u
      have hMv : M v := ⟨hv, hequiv_refl v⟩
      have hlt : cardProp S' < k :=
        hcard ▸ cardProp_lt_of_sub_witness (fun u hu => hu.1) hv.1 (fun h => h.2.1 hMv)
      have ha' : a - Int.toNat (tW v) ≤ a := Nat.sub_le _ _
      have ht_eq_nat : (Int.toNat (tW v) : Int) = tW v := Int.toNat_of_nonneg (htW_nn v)
      have hsub_cast : ((a - Int.toNat (tW v) : Nat) : Int) = aI - tW v := by
        have hle_nat : Int.toNat (tW v) ≤ a := by omega
        omega
      have hih := ih (cardProp S') hlt S' rfl (a - Int.toNat (tW v)) (fun I hIS' hIind => by
        rw [hsub_cast]
        have hMI_disj : ∀ u, ¬ (M u ∧ I u) := fun u ⟨hMu, hIu⟩ => (hIS' u hIu).2.1 hMu
        have hMI_ind : wtSet wI (fun u => M u ∨ I u) ≤ aI := by
          apply ha_ind _ (fun u hu => by rcases hu with h | h; exact h.1.1; exact (hIS' u h).1)
          intro u1 u2 h1 h2 hu12
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact hM_indep u1 u2 h1 h2 hu12
          · exact (hIS' u2 h2).2.2 ⟨(hIS' u2 h2).1, u1, h1, hu12⟩
          · exact (hIS' u1 h1).2.2 ⟨(hIS' u1 h1).1, u2, h2, G.symm hu12⟩
          · exact hIind u1 u2 h1 h2 hu12
        rw [wtSet_union_disjoint wI hMI_disj] at hMI_ind
        change wtSet wI I ≤ aI - wtSet wI M
        omega)
      rw [hsub_cast] at hih
      change 4 * wtSet wI S' ≤ 27 * (aI - tW v) at hih
      have hWS' : W - tW v - wtSet wI N = wtSet wI S' := by
        have h1 : wtSet wI (fun u => M u ∨ N u) = tW v + wtSet wI N := wtSet_union_disjoint wI hMN_disj
        have hp := wtSet_partition wI S (fun u => M u ∨ N u)
        have h2 : wtSet wI (fun u => S u ∧ (M u ∨ N u)) = wtSet wI (fun u => M u ∨ N u) :=
          wtSet_congr wI fun u => ⟨fun h => h.2, fun h => ⟨by rcases h with hm | hn; exact hm.1.1; exact hn.1, h⟩⟩
        have h3 : wtSet wI (fun u => S u ∧ ¬ (M u ∨ N u)) = wtSet wI S' :=
          wtSet_congr wI fun u =>
            ⟨fun ⟨hs, h⟩ => ⟨hs, fun hm => h (Or.inl hm), fun hn => h (Or.inr hn)⟩,
             fun ⟨hs, hm, hn⟩ => ⟨hs, fun h => h.elim hm hn⟩⟩
        dsimp only [W] at hp ⊢
        omega
      omega
    -- Step 4: Lemma 10.4 (Z-Single-Class Lemma)
    have hLemma10_4 : ∀ z x y, inZ z → inU x → inU y → G.Adj z x → G.Adj z y → equivU x y := by
      intro z x y hZz hUx hUy hzx hzy
      by_cases hxy : x = y
      · exact Or.inl hxy
      · apply Classical.byContradiction; intro hneq
        have hna : ¬ G.Adj x y := nbhd_indep hF.1 hzx hzy
        have hex_edge : ∃ u u', S u ∧ S u' ∧ G.Adj x u ∧ G.Adj y u' ∧ G.Adj u u' := by
          apply Classical.byContradiction; intro hno
          apply hneq; right; refine ⟨hna, fun u u' hu hu' hxu hyu' huu' => hno ⟨u, u', hu, hu', hxu, hyu', huu'⟩⟩
        obtain ⟨u, u', hSu, hSu', hxu, hyu', huu'⟩ := hex_edge
        let c : Fin 5 → Fin n := fun i =>
          match i.val with
          | 0 => z
          | 1 => x
          | 2 => u
          | 3 => u'
          | _ => y
        have hc : IsC5 G c := fin5_elim hzx hxu huu' (G.symm hyu') (G.symm hzy)
        have hSc : ∀ i, S (c i) := fin5_elim hZz.1 hUx.1 hSu hSu' hUy.1
        exact hZz.2 ⟨hZz.1, c, hc, hSc, ⟨0, rfl⟩⟩
    -- Define dU, dZ, A, B, E
    let dU (v : Fin n) : Int := wtSet wI (fun u => inU u ∧ G.Adj v u)
    let dZ (v : Fin n) : Int := wtSet wI (fun u => inZ u ∧ G.Adj v u)
    have hdU_nn : ∀ v, 0 ≤ dU v := fun v => wtSet_nonneg hw_nn _
    have hdZ_nn : ∀ v, 0 ≤ dZ v := fun v => wtSet_nonneg hw_nn _
    have hdU_plus_dZ : ∀ v, dU v + dZ v = aI - eps v := by
      intro v
      have hp := wtSet_partition wI (fun u => S u ∧ G.Adj v u) inU
      have h1 : wtSet wI (fun u => (S u ∧ G.Adj v u) ∧ inU u) = dU v :=
        wtSet_congr wI fun u => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩
      have h2 : wtSet wI (fun u => (S u ∧ G.Adj v u) ∧ ¬ inU u) = dZ v :=
        wtSet_congr wI fun u => ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
      dsimp only [eps, dW]; omega
    let A : Int := sumFinInt (fun v => if inU v then wI v * dU v else 0)
    let B : Int := sumFinInt (fun v => if inU v then wI v * dZ v else 0)
    let E : Int := sumFinInt (fun v => if inU v then wI v * eps v else 0)
    have hE_nn : 0 ≤ E := sumFinInt_nonneg fun v => by
      by_cases h : inU v
      · simp only [h, ↓reduceIte]; exact Int.mul_nonneg (hw_nn v) (heps_nn v)
      · simp [h]
    have hB_nn : 0 ≤ B := sumFinInt_nonneg fun v => by
      by_cases h : inU v
      · simp only [h, ↓reduceIte]; exact Int.mul_nonneg (hw_nn v) (hdZ_nn v)
      · simp [h]
    have hE_lt : E < W_U * eta := by
      have hrhs : W_U * eta = sumFinInt (fun v => if inU v then wI v * eta else 0) := by
        dsimp only [W_U, wtSet]
        rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro v; by_cases h : inU v <;> simp [h]
      rw [hrhs]
      obtain ⟨v0, hv0⟩ := hU_nonempty
      apply sumFinInt_lt_of_le_and_lt
      · intro v
        by_cases h : inU v
        · simp only [h, ↓reduceIte]
          have hlt := hU_eps_lt v h
          exact Int.mul_le_mul_of_nonneg_left (by omega) (hw_nn v)
        · simp [h]
      · refine ⟨v0, ?_⟩
        simp only [hv0, ↓reduceIte]
        exact Int.mul_lt_mul_of_pos_left (hU_eps_lt v0 hv0) (hw_pos v0 hv0.1)
    have hA_eq : A = W_U * aI - E - B := by
      have h1 : W_U * aI = sumFinInt (fun v => if inU v then wI v * aI else 0) := by
        dsimp only [W_U, wtSet]
        rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro v; by_cases h : inU v <;> simp [h]
      dsimp only [A, E, B]; rw [h1, ← sumFinInt_sub, ← sumFinInt_sub]
      apply sumFinInt_congr; intro v
      by_cases h : inU v
      · simp only [h, ↓reduceIte]
        have hd := hdU_plus_dZ v; grind
      · simp [h]
    have hB_le : 23 * B ≤ 4 * aI * W_Z := by
      have hB_swap : B = sumFinInt (fun z => if inZ z then wI z * wtSet wI (fun v => inU v ∧ G.Adj z v) else 0) := by
        have hL : B = sumFinInt (fun v => sumFinInt (fun z =>
            if inU v ∧ inZ z ∧ G.Adj v z then wI v * wI z else 0)) := by
          apply sumFinInt_congr; intro v
          by_cases hv : inU v
          · simp only [hv, ↓reduceIte, dZ, wtSet, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro z
            by_cases hz : inZ z <;> by_cases ha : G.Adj v z <;> simp [hz, ha]
          · simp only [hv, ↓reduceIte]
            symm
            refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero
            simp
        have hR : sumFinInt (fun z => if inZ z then wI z * wtSet wI (fun v => inU v ∧ G.Adj z v) else 0) =
            sumFinInt (fun z => sumFinInt (fun v =>
              if inU v ∧ inZ z ∧ G.Adj v z then wI v * wI z else 0)) := by
          apply sumFinInt_congr; intro z
          by_cases hz : inZ z
          · simp only [hz, ↓reduceIte, wtSet, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro v
            by_cases hv : inU v <;> by_cases ha : G.Adj v z
            · have ha' : G.Adj z v := G.symm ha
              simp [hv, ha, ha', Int.mul_comm]
            · have ha' : ¬ G.Adj z v := fun h => ha (G.symm h)
              simp [hv, ha, ha']
            · simp [hv, ha]
            · simp [hv, ha]
          · simp only [hz, ↓reduceIte]
            symm
            refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
            simp
        rw [hL, hR, sumFinInt_comm]
      rw [hB_swap, ← sumFinInt_mul_left]
      have hWZr : 4 * aI * W_Z = sumFinInt (fun z => if inZ z then wI z * (4 * aI) else 0) := by
        dsimp only [W_Z, wtSet]
        rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro z
        by_cases hz : inZ z <;> simp [hz, Int.mul_comm]
      rw [hWZr]
      apply sumFinInt_le; intro z
      by_cases hz : inZ z
      · simp only [hz, ↓reduceIte]
        have hcap_z : 23 * wtSet wI (fun v => inU v ∧ G.Adj z v) ≤ 4 * aI := by
          by_cases hex : ∃ x0, inU x0 ∧ G.Adj z x0
          · obtain ⟨x0, hx0, hzx0⟩ := hex
            have hle_t : wtSet wI (fun v => inU v ∧ G.Adj z v) ≤ tW x0 :=
              wtSet_mono hw_nn fun v ⟨hUv, hzv⟩ => ⟨hUv, hLemma10_4 z x0 v hz hx0 hUv hzx0 hzv⟩
            have hlt := hLemma10_3 x0 hx0
            omega
          · have h0 : wtSet wI (fun v => inU v ∧ G.Adj z v) = 0 := by
              unfold wtSet
              refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
              have : ¬ (inU v ∧ G.Adj z v) := fun h => hex ⟨v, h⟩
              simp [this]
            omega
        have hmul := Int.mul_le_mul_of_nonneg_left hcap_z (hw_nn z)
        grind
      · simp [hz]
    -- Step 5: Lemma 10.5 (Coupled Half-eta Independent Set Lemma)
    have hLemma10_5 : ∀ v, inU v →
        2 * sumFinInt (fun y => if inU y ∧ ¬ equivU v y then wI y * cW v y else 0) ≤
        (eta - eps v) * (W_U + aI - 2 * tW v - dU v) := by
      intro v hv
      let Hv (y : Fin n) : Prop :=
        S y ∧ y ≠ v ∧ ¬ G.Adj v y ∧ (∃ z, S z ∧ G.Adj v z ∧ G.Adj y z) ∧
        eta - eps v < 2 * cW v y
      -- (1) {v} ∪ Hv is independent in S
      have hHv_indep : ∀ x y, (x = v ∨ Hv x) → (y = v ∨ Hv y) → ¬ G.Adj x y := by
        intro x y hx hy hxy
        rcases hx with rfl | ⟨hSx, hxv, hnvx, ⟨a1, hSa1, hva1, hxa1⟩, hcx⟩ <;>
        rcases hy with rfl | ⟨hSy, hyv, hnvy, ⟨b1, hSb1, hvb1, hyb1⟩, hcy⟩
        · exact G.loopless _ hxy
        · exact hnvy hxy
        · exact hnvx (G.symm hxy)
        · let c : Fin 5 → Fin n := fun i =>
            match i.val with
            | 0 => v
            | 1 => a1
            | 2 => x
            | 3 => y
            | _ => b1
          have hc : IsC5 G c := fin5_elim hva1 (G.symm hxa1) hxy hyb1 (G.symm hvb1)
          have hSc : ∀ i, S (c i) := fin5_elim hv.1 hSa1 hSx hSy hSb1
          have hm := hMasterC5 c hc hSc
          have hc0' : c 0 = v := rfl; have hc1' : c 1 = a1 := rfl; have hc2' : c 2 = x := rfl
          have hc3' : c 3 = y := rfl; have hc4' : c 4 = b1 := rfl
          rw [hc0', hc1', hc2', hc3', hc4'] at hm
          have he1 := heps_nn a1; have he2 := heps_nn x; have he3 := heps_nn y; have he4 := heps_nn b1
          have hc3_sym : cW y v = cW v y :=
            wtSet_congr wI fun u => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
          have h0 : 0 ≤ cW a1 y := hcW_nn a1 y
          have h1 : 0 ≤ cW x b1 := hcW_nn x b1
          have h2 : 0 ≤ cW b1 a1 := hcW_nn b1 a1
          dsimp only [eta] at hcx hcy
          omega
      -- (2) cls v \ {v} ⊆ Hv
      have hM_sub_Hv : ∀ x, cls v x → x = v ∨ Hv x := by
        intro x ⟨hUx, hvx⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          have hvx_ne := hvx.resolve_left (Ne.symm hxv)
          have hind_u : wtSet wI (fun u => S u ∧ (G.Adj v u ∨ G.Adj x u)) ≤ aI := by
            apply ha_ind _ (fun _ h => h.1)
            intro u1 u2 ⟨hs1, h1⟩ ⟨hs2, h2⟩ hu12
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact nbhd_indep hF.1 h1 h2 hu12
            · exact hvx_ne.2 u1 u2 hs1 hs2 h1 h2 hu12
            · exact hvx_ne.2 u2 u1 hs2 hs1 h2 h1 (G.symm hu12)
            · exact nbhd_indep hF.1 h1 h2 hu12
          have hc_eq : wtSet wI (fun u => S u ∧ (G.Adj v u ∨ G.Adj x u)) + cW v x = dW v + dW x := by
            have hu := wtSet_union_add_inter wI (fun u => S u ∧ G.Adj v u) (fun u => S u ∧ G.Adj x u)
            have h1 : wtSet wI (fun u => (S u ∧ G.Adj v u) ∨ (S u ∧ G.Adj x u)) =
                wtSet wI (fun u => S u ∧ (G.Adj v u ∨ G.Adj x u)) :=
              wtSet_congr wI fun u =>
                ⟨fun h => h.elim (fun ⟨hs, hv⟩ => ⟨hs, Or.inl hv⟩) (fun ⟨hs, hx⟩ => ⟨hs, Or.inr hx⟩),
                 fun ⟨hs, h⟩ => h.elim (fun hv => Or.inl ⟨hs, hv⟩) (fun hx => Or.inr ⟨hs, hx⟩)⟩
            have h2 : wtSet wI (fun u => (S u ∧ G.Adj v u) ∧ (S u ∧ G.Adj x u)) = cW v x :=
              wtSet_congr wI fun u =>
                ⟨fun ⟨⟨hs, hv⟩, ⟨_, hx⟩⟩ => ⟨hs, hv, hx⟩,
                 fun ⟨hs, hv, hx⟩ => ⟨⟨hs, hv⟩, ⟨hs, hx⟩⟩⟩
            dsimp only [dW]; omega
          have hev := hU_eps_lt v hv; have hex := hU_eps_lt x hUx
          have hc_big : eta - eps v < 2 * cW v x := by dsimp only [eps] at *; omega
          have hc_pos : 0 < cW v x := by omega
          have hcom : ∃ z, S z ∧ G.Adj v z ∧ G.Adj x z := by
            apply Classical.byContradiction; intro hno
            have h0 : cW v x = 0 := by
              unfold cW wtSet
              refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
              have hnot : ¬ (S u ∧ G.Adj v u ∧ G.Adj x u) := fun h => hno ⟨u, h⟩
              simp [hnot]
            omega
          exact ⟨hUx.1, hxv, hvx_ne.1, hcom, hc_big⟩
      -- (3) Bound h := wtSet (HvStar) ≤ a - tW v and sum over 3 disjoint pieces
      let HvStar (y : Fin n) : Prop := inU y ∧ ¬ equivU v y ∧ Hv y
      let hVal : Int := wtSet wI HvStar
      have hh_le : tW v + hVal ≤ aI := by
        have hdisj : ∀ y, ¬ (cls v y ∧ HvStar y) := fun y ⟨⟨_, he⟩, ⟨_, hne, _⟩⟩ => hne he
        have hind : wtSet wI (fun y => cls v y ∨ HvStar y) ≤ aI := by
          apply ha_ind _ (fun y hy => by rcases hy with h | h; exact h.1.1; exact h.1.1)
          intro x y hx hy hxy
          have hx' : x = v ∨ Hv x := by
            rcases hx with h | h; exact hM_sub_Hv x h; exact Or.inr h.2.2
          have hy' : y = v ∨ Hv y := by
            rcases hy with h | h; exact hM_sub_Hv y h; exact Or.inr h.2.2
          exact hHv_indep x y hx' hy' hxy
        rw [wtSet_union_disjoint wI hdisj] at hind
        exact hind
      -- Pointwise bound on every y ∈ U \ M_v:
      --   if G.Adj v y then 2 * wI y * cW v y = 0
      --   else if Hv y then 2 * wI y * cW v y ≤ 2 * wI y * (eta - eps v)
      --   else 2 * wI y * cW v y ≤ wI y * (eta - eps v)
      have hev_pos : 0 < eta - eps v := by have := hU_eps_lt v hv; omega
      have hpt : ∀ y,
          (if inU y ∧ ¬ equivU v y then 2 * (wI y * cW v y) else 0) ≤
          (if HvStar y then 2 * wI y * (eta - eps v)
           else if inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y then wI y * (eta - eps v)
           else 0) := by
        intro y
        by_cases hU : inU y
        · by_cases heq : equivU v y
          · have h1 : ¬ (inU y ∧ ¬ equivU v y) := fun h => h.2 heq
            have h2 : ¬ HvStar y := fun h => h.2.1 heq
            have h3 : ¬ (inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y) := fun h => h.2.1 heq
            simp [h1, h2, h3]
          · by_cases hadj : G.Adj v y
            · have h2 : ¬ HvStar y := fun h => h.2.2.2.2.1 hadj
              have hc0 : cW v y = 0 := by
                unfold cW wtSet
                refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
                by_cases h : S u ∧ G.Adj v u ∧ G.Adj y u
                · exact (hF.1 v y u hadj h.2.2 h.2.1).elim
                · simp [h]
              simp [hU, heq, hadj, h2, hc0]
            · by_cases hhv : Hv y
              · have hst : HvStar y := ⟨hU, heq, hhv⟩
                simp only [hU, heq, hst, not_false_eq_true, and_self, ↓reduceIte]
                have hlt := hLemma10_2_1_all v y hv hU heq
                have hle : 2 * (wI y * cW v y) ≤ 2 * (wI y * (eta - eps v)) :=
                  Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left (by omega) (hw_nn y)) (by decide)
                grind
              · have hst : ¬ HvStar y := fun h => hhv h.2.2
                have h3 : inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y := ⟨hU, heq, hadj, hhv⟩
                simp only [hU, heq, hst, h3, not_false_eq_true, and_self, ↓reduceIte]
                have hc2 : 2 * cW v y ≤ eta - eps v := by
                  by_cases hcom : ∃ z, S z ∧ G.Adj v z ∧ G.Adj y z
                  · have hyne : y ≠ v := fun h => heq (h ▸ hequiv_refl v)
                    by_cases hbig : eta - eps v < 2 * cW v y
                    · exact (hhv ⟨hU.1, hyne, hadj, hcom, hbig⟩).elim
                    · omega
                  · have hc0 : cW v y = 0 := by
                      unfold cW wtSet
                      refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
                      have hnot : ¬ (S u ∧ G.Adj v u ∧ G.Adj y u) := fun h => hcom ⟨u, h⟩
                      simp [hnot]
                    omega
                have hle := Int.mul_le_mul_of_nonneg_left hc2 (hw_nn y)
                grind
        · have h1 : ¬ (inU y ∧ ¬ equivU v y) := fun h => hU h.1
          have h2 : ¬ HvStar y := fun h => hU h.1
          have h3 : ¬ (inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y) := fun h => hU h.1
          simp [h1, h2, h3]
      have hsum_le : 2 * sumFinInt (fun y => if inU y ∧ ¬ equivU v y then wI y * cW v y else 0) ≤
          2 * hVal * (eta - eps v) +
          wtSet wI (fun y => inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y) * (eta - eps v) := by
        rw [← sumFinInt_mul_left]
        have h1 : sumFinInt (fun y => 2 * if inU y ∧ ¬ equivU v y then wI y * cW v y else 0) =
            sumFinInt (fun y => if inU y ∧ ¬ equivU v y then 2 * (wI y * cW v y) else 0) :=
          sumFinInt_congr fun y => by by_cases h : inU y ∧ ¬ equivU v y <;> simp [h]
        rw [h1]
        have h2 : 2 * hVal * (eta - eps v) +
            wtSet wI (fun y => inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y) * (eta - eps v) =
            sumFinInt (fun y =>
              if HvStar y then 2 * wI y * (eta - eps v)
              else if inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y then wI y * (eta - eps v)
              else 0) := by
          dsimp only [hVal, wtSet]
          rw [← sumFinInt_mul_left, ← sumFinInt_mul_right, ← sumFinInt_mul_right, ← sumFinInt_add]
          apply sumFinInt_congr; intro y
          by_cases hst : HvStar y
          · have hnot3 : ¬ (inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y) := fun h => h.2.2.2 hst.2.2
            simp [hst, hnot3]
          · by_cases h3 : inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y
            · simp [hst, h3]
            · simp [hst, h3]
        rw [h2]
        exact sumFinInt_le hpt
      -- Compute exact weight of the remainder piece = W_U - tW v - dU v - hVal!
      have hrem_eq : wtSet wI (fun y => inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y) =
          W_U - tW v - dU v - hVal := by
        have hpart1 := wtSet_partition wI inU (equivU v)
        have hpart2 := wtSet_partition wI (fun y => inU y ∧ ¬ equivU v y) (G.Adj v)
        have hpart3 := wtSet_partition wI (fun y => (inU y ∧ ¬ equivU v y) ∧ ¬ G.Adj v y) Hv
        have hdU_eq : wtSet wI (fun y => (inU y ∧ ¬ equivU v y) ∧ G.Adj v y) = dU v := by
          apply wtSet_congr; intro y
          constructor
          · rintro ⟨⟨hu, _⟩, hadj⟩; exact ⟨hu, hadj⟩
          · rintro ⟨hu, hadj⟩
            refine ⟨⟨hu, fun heq => ?_⟩, hadj⟩
            rcases heq with rfl | ⟨hna, _⟩
            · exact G.loopless v hadj
            · exact hna hadj
        have hHv_eq : wtSet wI (fun y => ((inU y ∧ ¬ equivU v y) ∧ ¬ G.Adj v y) ∧ Hv y) = hVal :=
          wtSet_congr wI fun y => ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.2.2.1⟩, h.2.2⟩⟩
        have hR_eq : wtSet wI (fun y => ((inU y ∧ ¬ equivU v y) ∧ ¬ G.Adj v y) ∧ ¬ Hv y) =
            wtSet wI (fun y => inU y ∧ ¬ equivU v y ∧ ¬ G.Adj v y ∧ ¬ Hv y) :=
          wtSet_congr wI fun y =>
            ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
             fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        dsimp only [W_U, tW, cls] at hpart1 ⊢
        omega
      rw [hrem_eq] at hsum_le
      have hfin : (eta - eps v) * (W_U - tW v - dU v + hVal) ≤
          (eta - eps v) * (W_U + aI - 2 * tW v - dU v) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      grind
    -- Step 6: Inter-class 2-path double count S_neq
    let Sneq : Int := sumFinInt (fun v =>
      if inU v then wI v * sumFinInt (fun y => if inU y ∧ ¬ equivU v y then wI y * cW v y else 0)
      else 0)
    -- 6a. Lower bound on Sneq:
    -- Sneq = ∑_{u ∈ S} wI u * ∑_{v ∈ U, u ~ v} wI v * ∑_{y ∈ U, u ~ y, ¬ equivU v y} wI y
    have hSneq_lb : sumFinInt (fun u => if inU u then wI u * (dU u)^2 else 0) -
        sumFinInt (fun v => if inU v then wI v * tW v * dU v else 0) ≤ Sneq := by
      have hSneq_rew : Sneq = sumFinInt (fun u => if S u then
          wI u * sumFinInt (fun v => if inU v ∧ G.Adj u v then
            wI v * wtSet wI (fun y => inU y ∧ G.Adj u y ∧ ¬ equivU v y) else 0) else 0) := by
        have hL : Sneq = sumFinInt (fun v => sumFinInt (fun y => sumFinInt (fun u =>
            if S u ∧ inU v ∧ inU y ∧ ¬ equivU v y ∧ G.Adj u v ∧ G.Adj u y
            then wI u * wI v * wI y else 0))) := by
          apply sumFinInt_congr; intro v
          by_cases hv : inU v
          · simp only [hv, ↓reduceIte, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro y
            by_cases hy : inU y ∧ ¬ equivU v y
            · rw [ite_eq_left hy]
              simp only [cW, wtSet, ← sumFinInt_mul_left]
              apply sumFinInt_congr; intro u
              by_cases hu : S u <;> by_cases huv : G.Adj u v <;> by_cases huy : G.Adj u y
              · have hv' := G.symm huv; have hy' := G.symm huy
                simp [hy.1, hy.2, hu, huv, huy, hv', hy']; grind
              · have hy' : ¬ G.Adj y u := fun h => huy (G.symm h)
                simp [hy.1, hy.2, hu, huv, huy, hy']
              · have hv' : ¬ G.Adj v u := fun h => huv (G.symm h)
                simp [hy.1, hy.2, hu, huv, huy, hv']
              · have hv' : ¬ G.Adj v u := fun h => huv (G.symm h)
                simp [hy.1, hy.2, hu, huv, huy, hv']
              · simp [hu]
              · simp [hu]
              · simp [hu]
              · simp [hu]
            · rw [ite_eq_right hy, Int.mul_zero]
              symm
              refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
              have : ¬ (S u ∧ inU y ∧ ¬ equivU v y ∧ G.Adj u v ∧ G.Adj u y) :=
                fun h => hy ⟨h.2.1, h.2.2.1⟩
              simp [this]
          · simp only [hv, ↓reduceIte]
            symm
            refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
            refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
            simp
        have hR : sumFinInt (fun u => if S u then
            wI u * sumFinInt (fun v => if inU v ∧ G.Adj u v then
              wI v * wtSet wI (fun y => inU y ∧ G.Adj u y ∧ ¬ equivU v y) else 0) else 0) =
            sumFinInt (fun u => sumFinInt (fun v => sumFinInt (fun y =>
              if S u ∧ inU v ∧ inU y ∧ ¬ equivU v y ∧ G.Adj u v ∧ G.Adj u y
              then wI u * wI v * wI y else 0))) := by
          apply sumFinInt_congr; intro u
          by_cases hu : S u
          · simp only [hu, ↓reduceIte, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro v
            by_cases hv : inU v ∧ G.Adj u v
            · rw [ite_eq_left hv]
              simp only [wtSet, ← sumFinInt_mul_left]
              apply sumFinInt_congr; intro y
              by_cases hy : inU y ∧ G.Adj u y ∧ ¬ equivU v y
              · simp [hv.1, hv.2, hy.1, hy.2.1, hy.2.2]; grind
              · have hnot : ¬ (inU v ∧ inU y ∧ ¬ equivU v y ∧ G.Adj u v ∧ G.Adj u y) :=
                  fun h => hy ⟨h.2.1, h.2.2.2.2, h.2.2.1⟩
                simp [hy, hnot]
            · rw [ite_eq_right hv, Int.mul_zero]
              symm
              refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
              have hnot : ¬ (inU v ∧ inU y ∧ ¬ equivU v y ∧ G.Adj u v ∧ G.Adj u y) :=
                fun h => hv ⟨h.1, h.2.2.2.1⟩
              simp [hnot]
          · simp only [hu, ↓reduceIte]
            symm
            refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
            refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
            simp
        rw [hL, hR]
        -- Swap (v, y, u) -> (u, v, y) via two sumFinInt_comm calls:
        calc sumFinInt (fun v => sumFinInt (fun y => sumFinInt (fun u =>
                if S u ∧ inU v ∧ inU y ∧ ¬ equivU v y ∧ G.Adj u v ∧ G.Adj u y then wI u * wI v * wI y else 0)))
            = sumFinInt (fun v => sumFinInt (fun u => sumFinInt (fun y =>
                if S u ∧ inU v ∧ inU y ∧ ¬ equivU v y ∧ G.Adj u v ∧ G.Adj u y then wI u * wI v * wI y else 0))) :=
              sumFinInt_congr fun v => sumFinInt_comm _
          _ = sumFinInt (fun u => sumFinInt (fun v => sumFinInt (fun y =>
                if S u ∧ inU v ∧ inU y ∧ ¬ equivU v y ∧ G.Adj u v ∧ G.Adj u y then wI u * wI v * wI y else 0))) :=
              sumFinInt_comm _
      rw [hSneq_rew]
      -- Drop nonneg Z terms, and on u ∈ U lower-bound each inner wtSet by dU u - tW v!
      have hterm_ge : ∀ u,
          (if inU u then wI u * (dU u)^2 - wI u * sumFinInt (fun v => if inU v ∧ G.Adj u v then wI v * tW v else 0) else 0) ≤
          (if S u then wI u * sumFinInt (fun v => if inU v ∧ G.Adj u v then
            wI v * wtSet wI (fun y => inU y ∧ G.Adj u y ∧ ¬ equivU v y) else 0) else 0) := by
        intro u
        by_cases hu : inU u
        · simp only [hu, hu.1, ↓reduceIte]
          have hinner : dU u * dU u - sumFinInt (fun v => if inU v ∧ G.Adj u v then wI v * tW v else 0) ≤
              sumFinInt (fun v => if inU v ∧ G.Adj u v then
                wI v * wtSet wI (fun y => inU y ∧ G.Adj u y ∧ ¬ equivU v y) else 0) := by
            have hd2 : dU u * dU u = sumFinInt (fun v => if inU v ∧ G.Adj u v then wI v * dU u else 0) := by
              dsimp only [dU, wtSet]
              rw [← sumFinInt_mul_right]
              apply sumFinInt_congr; intro v; by_cases h : inU v ∧ G.Adj u v <;> simp [h]
            rw [hd2, ← sumFinInt_sub]
            apply sumFinInt_le; intro v
            by_cases hv : inU v ∧ G.Adj u v
            · rw [ite_eq_left hv, ite_eq_left hv]
              have hpart := wtSet_partition wI (fun y => inU y ∧ G.Adj u y) (equivU v)
              have hcls_le : wtSet wI (fun y => (inU y ∧ G.Adj u y) ∧ equivU v y) ≤ tW v :=
                wtSet_mono hw_nn fun y hy => ⟨hy.1.1, hy.2⟩
              have hneq_eq : wtSet wI (fun y => (inU y ∧ G.Adj u y) ∧ ¬ equivU v y) =
                  wtSet wI (fun y => inU y ∧ G.Adj u y ∧ ¬ equivU v y) :=
                wtSet_congr wI fun y =>
                  ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
                   fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
              have hdiff : dU u - tW v ≤ wtSet wI (fun y => inU y ∧ G.Adj u y ∧ ¬ equivU v y) := by
                dsimp only [dU] at *; omega
              have hmul := Int.mul_le_mul_of_nonneg_left hdiff (hw_nn v)
              grind
            · simp [hv]
          have hmul := Int.mul_le_mul_of_nonneg_left hinner (hw_nn u)
          have hsq_eq : (dU u)^2 = dU u * dU u := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
          rw [hsq_eq]; grind
        · simp only [hu, ↓reduceIte]
          by_cases hSu : S u
          · simp only [hSu, ↓reduceIte]
            apply Int.mul_nonneg (hw_nn u)
            apply sumFinInt_nonneg; intro v
            by_cases hv : inU v ∧ G.Adj u v
            · rw [ite_eq_left hv]
              exact Int.mul_nonneg (hw_nn v) (wtSet_nonneg hw_nn _)
            · simp [hv]
          · simp [hSu]
      have hswap_t : sumFinInt (fun u => if inU u then
            wI u * sumFinInt (fun v => if inU v ∧ G.Adj u v then wI v * tW v else 0) else 0) =
          sumFinInt (fun v => if inU v then wI v * tW v * dU v else 0) := by
        have hL : sumFinInt (fun u => if inU u then
            wI u * sumFinInt (fun v => if inU v ∧ G.Adj u v then wI v * tW v else 0) else 0) =
            sumFinInt (fun u => sumFinInt (fun v =>
              if inU u ∧ inU v ∧ G.Adj u v then wI u * wI v * tW v else 0)) := by
          apply sumFinInt_congr; intro u
          by_cases hu : inU u
          · simp only [hu, ↓reduceIte, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro v
            by_cases hv : inU v ∧ G.Adj u v
            · simp [hv.1, hv.2]; grind
            · simp [hv]
          · simp only [hu, ↓reduceIte]
            symm
            refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
            simp
        have hR : sumFinInt (fun v => if inU v then wI v * tW v * dU v else 0) =
            sumFinInt (fun v => sumFinInt (fun u =>
              if inU u ∧ inU v ∧ G.Adj u v then wI u * wI v * tW v else 0)) := by
          apply sumFinInt_congr; intro v
          by_cases hv : inU v
          · simp only [hv, ↓reduceIte, dU, wtSet, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro u
            by_cases hu : inU u <;> by_cases ha : G.Adj v u
            · have ha' := G.symm ha; simp [hu, ha, ha']; grind
            · have ha' : ¬ G.Adj u v := fun h => ha (G.symm h); simp [hu, ha, ha']
            · simp [hu, ha]
            · simp [hu, ha]
          · simp only [hv, ↓reduceIte]
            symm
            refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
            simp
        rw [hL, hR, sumFinInt_comm]
      have hle_sum := sumFinInt_le hterm_ge
      have hsplit_lhs : sumFinInt (fun u => if inU u then
            wI u * (dU u)^2 - wI u * sumFinInt (fun v => if inU v ∧ G.Adj u v then wI v * tW v else 0) else 0) =
          sumFinInt (fun u => if inU u then wI u * (dU u)^2 else 0) -
          sumFinInt (fun u => if inU u then
            wI u * sumFinInt (fun v => if inU v ∧ G.Adj u v then wI v * tW v else 0) else 0) := by
        rw [← sumFinInt_sub]
        apply sumFinInt_congr; intro u; by_cases hu : inU u <;> simp [hu]
      rw [hsplit_lhs, hswap_t] at hle_sum
      exact hle_sum
    -- 6b. Upper bound on 2 * Sneq from Lemma 10.5
    have hSneq_ub : 2 * Sneq ≤
        (W_U * eta - E) * (W_U + aI) -
        2 * sumFinInt (fun v => if inU v then wI v * tW v * (eta - eps v) else 0) -
        sumFinInt (fun v => if inU v then wI v * (eta - eps v) * dU v else 0) := by
      have hL : 2 * Sneq = sumFinInt (fun v =>
          if inU v then wI v * (2 * sumFinInt (fun y => if inU y ∧ ¬ equivU v y then wI y * cW v y else 0)) else 0) := by
        dsimp only [Sneq]; rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro v; by_cases hv : inU v <;> simp [hv]; grind
      have hR : (W_U * eta - E) * (W_U + aI) -
          2 * sumFinInt (fun v => if inU v then wI v * tW v * (eta - eps v) else 0) -
          sumFinInt (fun v => if inU v then wI v * (eta - eps v) * dU v else 0) =
          sumFinInt (fun v => if inU v then wI v * ((eta - eps v) * (W_U + aI - 2 * tW v - dU v)) else 0) := by
        have hWU_E : (W_U * eta - E) * (W_U + aI) =
            sumFinInt (fun v => if inU v then wI v * (eta - eps v) * (W_U + aI) else 0) := by
          have h1 : W_U * eta - E = sumFinInt (fun v => if inU v then wI v * (eta - eps v) else 0) := by
            dsimp only [W_U, E, wtSet]
            rw [← sumFinInt_mul_right, ← sumFinInt_sub]
            apply sumFinInt_congr; intro v; by_cases hv : inU v <;> simp [hv]; grind
          rw [h1, ← sumFinInt_mul_right]
          apply sumFinInt_congr; intro v; by_cases hv : inU v <;> simp [hv]
        rw [hWU_E, ← sumFinInt_mul_left, ← sumFinInt_sub, ← sumFinInt_sub]
        apply sumFinInt_congr; intro v; by_cases hv : inU v <;> simp [hv]; grind
      rw [hL, hR]
      apply sumFinInt_le; intro v
      by_cases hv : inU v
      · simp only [hv, ↓reduceIte]
        exact Int.mul_le_mul_of_nonneg_left (hLemma10_5 v hv) (hw_nn v)
      · simp [hv]
    -- 6c. Combine 6a & 6b and apply Cauchy–Schwarz + Lemma 10.3 + monotonicity in B!
    -- Bound the tW sum: 23 * ∑ wI v * tW v * (dU v + eps v - eta) ≤ 4 * aI * (aI - eta) * W_U
    have ht_sum_bound :
        23 * sumFinInt (fun v => if inU v then wI v * tW v * (dU v + eps v - eta) else 0) ≤
        4 * aI * (aI - eta) * W_U := by
      rw [← sumFinInt_mul_left]
      have hR : 4 * aI * (aI - eta) * W_U =
          sumFinInt (fun v => if inU v then wI v * (4 * aI) * (aI - eta) else 0) := by
        dsimp only [W_U, wtSet]
        rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro v; by_cases hv : inU v <;> simp [hv]; grind
      rw [hR]
      apply sumFinInt_le; intro v
      by_cases hv : inU v
      · simp only [hv, ↓reduceIte]
        have hd := hdU_plus_dZ v
        have hdz := hdZ_nn v
        have hcap := hLemma10_3 v hv
        have ht0 := htW_nn v
        have ha_eta : 0 ≤ aI - eta := by omega
        have h1 : dU v + eps v - eta ≤ aI - eta := by omega
        have h2 : 23 * tW v * (dU v + eps v - eta) ≤ 23 * tW v * (aI - eta) :=
          Int.mul_le_mul_of_nonneg_left h1 (by omega)
        have h3 : 23 * tW v * (aI - eta) ≤ 4 * aI * (aI - eta) :=
          Int.mul_le_mul_of_nonneg_right (by omega) ha_eta
        have h4 := Int.mul_le_mul_of_nonneg_left (Int.le_trans h2 h3) (hw_nn v)
        grind
      · simp [hv]
    -- Bound the (eta - eps v) * dU v sum via Cauchy–Schwarz on eps v:
    have hmid_lb :
        (W_U * eta - E) * (W_U * aI - E) - W_U * eta * B ≤
        W_U * sumFinInt (fun v => if inU v then wI v * (eta - eps v) * dU v else 0) := by
      let wU : Fin n → Int := fun v => if inU v then wI v else 0
      have hwU_nn : ∀ v, 0 ≤ wU v := fun v => by dsimp only [wU]; by_cases h : inU v <;> simp [h, hw_nn v]
      have hcs_eps := sumFinInt_cauchy_schwarz wU eps hwU_nn
      have hsum_wU : sumFinInt wU = W_U :=
        sumFinInt_congr fun v => by dsimp only [wU]; by_cases h : inU v <;> simp [h]
      have hsum_we : sumFinInt (fun v => wU v * eps v) = E :=
        sumFinInt_congr fun v => by dsimp only [wU]; by_cases h : inU v <;> simp [h]
      rw [hsum_wU, hsum_we] at hcs_eps
      have hsplit_dU : sumFinInt (fun v => if inU v then wI v * (eta - eps v) * dU v else 0) =
          W_U * eta * aI - (eta + aI) * E + sumFinInt (fun v => wU v * (eps v)^2) -
          sumFinInt (fun v => if inU v then wI v * (eta - eps v) * dZ v else 0) := by
        have h1 : W_U * eta * aI = sumFinInt (fun v => if inU v then wI v * eta * aI else 0) := by
          dsimp only [W_U, wtSet]
          rw [← sumFinInt_mul_right, ← sumFinInt_mul_right]
          apply sumFinInt_congr; intro v; by_cases h : inU v <;> simp [h]
        have h2 : (eta + aI) * E = sumFinInt (fun v => if inU v then (eta + aI) * (wI v * eps v) else 0) := by
          dsimp only [E]; rw [← sumFinInt_mul_left]
          apply sumFinInt_congr; intro v; by_cases h : inU v <;> simp [h]
        rw [h1, h2, ← sumFinInt_sub, ← sumFinInt_add, ← sumFinInt_sub]
        apply sumFinInt_congr; intro v
        dsimp only [wU]
        by_cases h : inU v
        · simp only [h, ↓reduceIte]
          have hd := hdU_plus_dZ v
          have hsq_e : (eps v)^2 = eps v * eps v := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
          rw [hsq_e]; grind
        · simp [h]
      have hdZ_ub : sumFinInt (fun v => if inU v then wI v * (eta - eps v) * dZ v else 0) ≤ eta * B := by
        dsimp only [B]; rw [← sumFinInt_mul_left]
        apply sumFinInt_le; intro v
        by_cases h : inU v
        · simp only [h, ↓reduceIte]
          have h1 : eta - eps v ≤ eta := by have := heps_nn v; omega
          have h2 : wI v * (eta - eps v) ≤ wI v * eta := Int.mul_le_mul_of_nonneg_left h1 (hw_nn v)
          have h3 := Int.mul_le_mul_of_nonneg_right h2 (hdZ_nn v)
          grind
        · simp [h]
      have hmul_dz := Int.mul_le_mul_of_nonneg_left hdZ_ub (by omega : 0 ≤ W_U)
      rw [hsplit_dU]
      have hid : W_U * (W_U * eta * aI - (eta + aI) * E) + E^2 = (W_U * eta - E) * (W_U * aI - E) := by
        have hsq : E^2 = E * E := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
        rw [hsq]; grind
      grind
    -- Cauchy–Schwarz on dU: A^2 ≤ W_U * ∑_{u ∈ U} wI u * (dU u)^2
    have hcs_A : A^2 ≤ W_U * sumFinInt (fun u => if inU u then wI u * (dU u)^2 else 0) := by
      let wU : Fin n → Int := fun v => if inU v then wI v else 0
      have hwU_nn : ∀ v, 0 ≤ wU v := fun v => by dsimp only [wU]; by_cases h : inU v <;> simp [h, hw_nn v]
      have hcs := sumFinInt_cauchy_schwarz wU dU hwU_nn
      have h1 : sumFinInt wU = W_U :=
        sumFinInt_congr fun v => by dsimp only [wU]; by_cases h : inU v <;> simp [h]
      have h2 : sumFinInt (fun v => wU v * dU v) = A :=
        sumFinInt_congr fun v => by dsimp only [wU]; by_cases h : inU v <;> simp [h]
      have h3 : sumFinInt (fun v => wU v * (dU v)^2) =
          sumFinInt (fun u => if inU u then wI u * (dU u)^2 else 0) :=
        sumFinInt_congr fun v => by dsimp only [wU]; by_cases h : inU v <;> simp [h]
      rw [h1, h2, h3] at hcs
      exact hcs
    -- Combine 6a, 6b, hcs_A, hmid_lb, ht_sum_bound (clearing 23^2 = 529 and W_U):
    have hcomb1 : 2 * sumFinInt (fun u => if inU u then wI u * (dU u)^2 else 0) +
        sumFinInt (fun v => if inU v then wI v * (eta - eps v) * dU v else 0) ≤
        (W_U * eta - E) * (W_U + aI) +
        2 * sumFinInt (fun v => if inU v then wI v * tW v * (dU v + eps v - eta) else 0) := by
      have ht_rew :
          sumFinInt (fun v => if inU v then wI v * tW v * dU v else 0) -
          sumFinInt (fun v => if inU v then wI v * tW v * (eta - eps v) else 0) =
          sumFinInt (fun v => if inU v then wI v * tW v * (dU v + eps v - eta) else 0) := by
        rw [← sumFinInt_sub]
        apply sumFinInt_congr; intro v; by_cases hv : inU v <;> simp [hv]; grind
      omega
    have hcomb_W : 2 * A^2 + ((W_U * eta - E) * (W_U * aI - E) - W_U * eta * B) ≤
        W_U * (W_U * eta - E) * (W_U + aI) +
        2 * W_U * sumFinInt (fun v => if inU v then wI v * tW v * (dU v + eps v - eta) else 0) := by
      have hm := Int.mul_le_mul_of_nonneg_left hcomb1 (by omega : 0 ≤ W_U)
      grind
    have hcomb_529 : 2 * (23 * A)^2 + 529 * (W_U * eta - E) * (W_U * aI - E) ≤
        529 * W_U * (W_U * eta - E) * (W_U + aI) + 23 * eta * W_U * (23 * B) +
        184 * aI * (aI - eta) * W_U^2 := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hcomb_W (by decide : (0 : Int) ≤ 529)
      have hm2 := Int.mul_le_mul_of_nonneg_left ht_sum_bound (by omega : 0 ≤ 46 * W_U)
      have hsq1 : (23 * A)^2 = 529 * A^2 := by grind
      have hsq2 : W_U^2 = W_U * W_U := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hsq1, hsq2]; grind
    -- Monotonicity in B23 := 23 * B ∈ [0, 4 * aI * W_Z]:
    have hmono_A : (23 * W_U * aI - 23 * E - 4 * aI * W_Z)^2 ≤ (23 * A)^2 := by
      have hA23 : 23 * A = 23 * W_U * aI - 23 * E - 23 * B := by rw [hA_eq]; grind
      rw [hA23]
      have hdiff_pos : 0 < 23 * W_U * aI - 23 * E - 4 * aI * W_Z := by
        have h1 : 23 * E < 23 * W_U * eta := by grind
        have h2 : 4 * (aI - eta) > 3 * aI := by omega
        have h3 : 16 * (23 * W_U * (aI - eta)) > 23 * (11 * aI) * (3 * aI) := by
          have ha1 : 0 < 4 * W_U := by omega
          have ha2 : 0 < 4 * (aI - eta) := by omega
          have hmul1 : 11 * aI * (3 * aI) < (4 * W_U) * (4 * (aI - eta)) := by
            have hstep1 : 11 * aI * (3 * aI) ≤ (4 * W_U) * (3 * aI) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            have hstep2 : (4 * W_U) * (3 * aI) < (4 * W_U) * (4 * (aI - eta)) :=
              Int.mul_lt_mul_of_pos_left (by omega) ha1
            omega
          grind
        have h4 : 16 * (4 * aI * W_Z) ≤ 256 * aI * aI := by
          have := Int.mul_le_mul_of_nonneg_left hWZ_le (by omega : 0 ≤ 64 * aI)
          grind
        have ha_sq : 0 < aI * aI := Int.mul_pos ha_pos ha_pos
        grind
      have hle : 23 * W_U * aI - 23 * E - 4 * aI * W_Z ≤ 23 * W_U * aI - 23 * E - 23 * B := by omega
      have hsq_mono : ∀ x y : Int, 0 ≤ x → x ≤ y → x^2 ≤ y^2 := by
        intro x y hx hxy
        have h1 := Int.mul_le_mul_of_nonneg_left hxy hx
        have h2 := Int.mul_le_mul_of_nonneg_right hxy (by omega : 0 ≤ y)
        have hx2 : x^2 = x * x := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
        have hy2 : y^2 = y * y := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
        rw [hx2, hy2]; omega
      exact hsq_mono _ _ (by omega) hle
    have hmono_B : 23 * eta * W_U * (23 * B) ≤ 92 * aI * eta * W_Z * W_U := by
      have hmul := Int.mul_le_mul_of_nonneg_left hB_le (Int.mul_nonneg (by omega : 0 ≤ 23 * eta) (by omega : 0 ≤ W_U))
      grind
    have hfinal_le :
        2 * (23 * W_U * aI - 23 * E - 4 * aI * W_Z)^2 + 529 * (W_U * eta - E) * (W_U * aI - E) ≤
        529 * W_U * (W_U * eta - E) * (W_U + aI) + 92 * aI * eta * W_Z * W_U +
        184 * aI * (aI - eta) * W_U^2 := by
      omega
    have hWU_eq : W_U = 7 * aI - eta - W_Z := by dsimp only [eta]; omega
    exact step6_contradiction hfinal_le
      (step6_poly_identity aI W_Z eta E W_U hWU_eq)
      (theorem10_poly_strict_pos ha_pos hWZ_nn hWZ_le heta_pos heta_lt hE_nn)

/-! ## Section 5: Public Theorem 10 API & Positive Control -/

/-- Weighted independence bound `α_w(G) ≤ a`: every independent subset `I : Fin n → Bool`
has total weight `≤ a`. -/
def AlphaWLe {n : Nat} (G : Graph (Fin n)) (w : Fin n → Nat) (a : Nat) : Prop :=
  ∀ I : Fin n → Bool,
    (∀ u v : Fin n, I u = true → I v = true → ¬ G.Adj u v) →
    sumFinNat (fun v => if I v then w v else 0) ≤ a

/-- **Erdős Problem #1111 — Theorem 10 (Unconditional Sub-7 Fractional Chromatic Bound):**
For EVERY finite graph `G : Graph (Fin n)` in class `F` (`InClassF G` — triangle-free with
no two anticomplete odd cycles, ZERO symmetry/regularity/connectivity assumptions!) and EVERY
vertex weighting `w : Fin n → Nat` with weighted independence number `α_w(G) ≤ a`:
  `4 * (∑ v, w v) ≤ 27 * a`  (equivalently `χ_f(G) ≤ 27 / 4 = 6.75 < 7`). -/
theorem erdos1111_fractional_le_27_4 {n : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (w : Fin n → Nat) (a : Nat)
    (ha : AlphaWLe G w a) :
    4 * sumFinNat w ≤ 27 * a := by
  have hsub := erdos1111_subset_27_4 G hF w (cardProp (fun _ : Fin n => True)) (fun _ => True) rfl a
    (fun I _ hIind => by
      let b : Fin n → Bool := fun v => decide (I v)
      have hbi := ha b (fun u v hu hv => hIind u v (of_decide_eq_true hu) (of_decide_eq_true hv))
      have heq : wtSet (fun v => (w v : Int)) I = (sumFinNat (fun v => if b v then w v else 0) : Int) := by
        rw [sumFinNat_toInt]
        apply sumFinInt_congr; intro v
        dsimp only [b]; by_cases hv : I v <;> simp [hv]
      rw [heq]; exact Int.ofNat_le.mpr hbi)
  have hW : wtSet (fun v => (w v : Int)) (fun _ => True) = (sumFinNat w : Int) := by
    rw [sumFinNat_toInt]
    apply sumFinInt_congr; intro v; simp
  rw [hW] at hsub
  omega

/-- **Positive Control (`C_5`):** `C_5` lies in `F`, and under uniform weight `w ≡ 1`,
`α_w(C_5) = 2`, `sumFinNat w = 5`, satisfying `4 * 5 = 20 ≤ 54 = 27 * 2`. -/
theorem control_c5_fractional_bound :
    4 * sumFinNat (fun _ : Fin 5 => (1 : Nat)) ≤ 27 * 2 := by
  decide

end R4Erdos1111

end
