module
public import R4Erdos1111.MycielskiAndS

/-
  R4Erdos1111.GenMycielski — zero-Mathlib, Lean 4.35.0 core only.

  Formalizes the Generalized Mycielski Ceiling Theorem (`@proof-1111` #58):
  For any integer `r ≥ 2` and any graph `H`, let `M_r(H)` (`GenMyc r H`) be the
  `r`-level generalized Mycielskian (`r` copies of `V` indexed by `Fin r`, plus an
  apex `z` adjacent to layer `r - 1`; `r = 2` is the classical Mycielskian `M(H)`).

  Main results:
  * `genMyc_colorable_succ`      : `Colorable H k → Colorable (GenMyc r H) (k + 1)`.
  * `genMyc_in_F_implies_S`      : `r ≥ 2 → InClassF (GenMyc r H) → InClassS H`.
  * `genMyc_in_F_five_colorable` : `r ≥ 2 → InClassF (GenMyc r H) → Colorable (GenMyc r H) 5`.
  Thus NO Mycielskian or generalized Mycielskian `M_r(H)` (`r ≥ 2`) can ever
  achieve `χ ≥ 6` inside `F`.
-/

@[expose] public section


universe u

namespace R4Erdos1111

variable {V : Type u}

/-- Vertices of the `r`-level generalized Mycielskian `M_r(H)`: layers `0..r-1` plus apex. -/
inductive GenMycV (r : Nat) (V : Type u) : Type u where
  | layer : Fin r → V → GenMycV r V
  | apex  : GenMycV r V

/-- Adjacency of `M_r(H)`:
* Layer `0` is a copy of `H`;
* Consecutive layers `l` and `l + 1` carry `H`-edges;
* Top layer `r - 1` connects completely to `apex`. -/
def GenMycAdj (r : Nat) (H : Graph V) : GenMycV r V → GenMycV r V → Prop
  | .layer l1 u, .layer l2 v =>
      ((l1.val = 0 ∧ l2.val = 0) ∨ l1.val + 1 = l2.val ∨ l2.val + 1 = l1.val) ∧ H.Adj u v
  | .layer l _,  .apex       => l.val + 1 = r
  | .apex,       .layer l _  => l.val + 1 = r
  | .apex,       .apex       => False

/-- The `r`-level generalized Mycielskian graph `M_r(H)`. -/
def GenMyc (r : Nat) (H : Graph V) : Graph (GenMycV r V) where
  Adj := GenMycAdj r H
  symm := by
    intro a b h
    cases a <;> cases b <;> simp only [GenMycAdj] at h ⊢
    · refine ⟨?_, H.symm h.2⟩
      rcases h.1 with ⟨h1, h2⟩ | h1 | h2
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h2)
    · exact h
    · exact h
  loopless := by
    intro a h
    cases a <;> simp only [GenMycAdj] at h
    exact H.loopless _ h.2

/-- `χ(M_r(H)) ≤ χ(H) + 1` for every `r`. -/
theorem genMyc_colorable_succ {H : Graph V} {r k : Nat} (hc : Colorable H k) :
    Colorable (GenMyc r H) (k + 1) := by
  obtain ⟨f, hfb, hfp⟩ := hc
  let g : GenMycV r V → Nat := fun
    | .layer _ u => f u
    | .apex      => k
  refine ⟨g, ?_, ?_⟩
  · intro x _
    cases x with
    | layer _ u => simp only [g]; have := hfb u trivial; omega
    | apex      => simp only [g]; omega
  · intro x y _ _ hxy
    cases x with
    | layer _ u =>
      cases y with
      | layer _ v => exact hfp u v trivial trivial hxy.2
      | apex      => have := hfb u trivial; simp only [g]; omega
    | apex =>
      cases y with
      | layer _ v => have := hfb v trivial; simp only [g]; omega
      | apex      => exact hxy.elim

/-- Any triangle in `H` lifts to layer `0` of `M_r(H)` (for `r ≥ 1`). -/
theorem triangleFree_of_genMyc {H : Graph V} {r : Nat} (hr : 1 ≤ r)
    (htf : TriangleFree (GenMyc r H)) : TriangleFree H := by
  intro a b c hab hbc hac
  let l0 : Fin r := ⟨0, by omega⟩
  exact htf (.layer l0 a) (.layer l0 b) (.layer l0 c)
    ⟨Or.inl ⟨rfl, rfl⟩, hab⟩ ⟨Or.inl ⟨rfl, rfl⟩, hbc⟩ ⟨Or.inl ⟨rfl, rfl⟩, hac⟩

/-- **Generalized Mycielski Necessitation (`@proof-1111` #58):**
For every `r ≥ 2`, if `M_r(H) ∈ F` then `H ∈ S`.
Proof: an edge `xy` in `H - N_H[C]` spawns an explicit `(2r + 1)`-cycle
going up `(layer 0 x, layer 1 y, ..., apex)` and back down `(..., layer 1 x, layer 0 y)`
anticomplete to `layer 0 ∘ C`. -/
theorem genMyc_in_F_implies_S {H : Graph V} {r : Nat} (hr : 2 ≤ r)
    (hF : InClassF (GenMyc r H)) : InClassS H := by
  rw [inClassF_iff_no_anticomplete_walks] at hF
  rw [inClassS_iff_walks]
  obtain ⟨htfM, hnoAnti⟩ := hF
  refine ⟨triangleFree_of_genMyc (by omega) htfM, fun L w hw x y hx hy hxy => ?_⟩
  let l0 : Fin r := ⟨0, by omega⟩
  -- Lift w to W1 on layer 0
  let w1 : Fin L → GenMycV r V := fun i => .layer l0 (w i)
  have hw1 : IsOddClosedWalk (GenMyc r H) L w1 :=
    ⟨hw.1, hw.2.1, fun i => ⟨Or.inl ⟨rfl, rfl⟩, hw.2.2 i⟩⟩
  -- Construct the explicit (2r + 1)-cycle W2 using {x, y} across layers 0..r-1 and apex
  let M := 2 * r + 1
  let w2 : Fin M → GenMycV r V := fun t =>
    if h1 : t.val < r then
      .layer ⟨t.val, h1⟩ (if t.val % 2 = 0 then x else y)
    else if h2 : t.val = r then
      .apex
    else
      let lv := 2 * r - t.val
      .layer ⟨lv, by omega⟩ (if lv % 2 = 0 then y else x)
  have hw2_adj_xy : ∀ p q : Nat, (p % 2 ≠ q % 2) →
      H.Adj (if p % 2 = 0 then x else y) (if q % 2 = 0 then x else y) := by
    intro p q hne
    by_cases hp : p % 2 = 0
    · have hq : q % 2 ≠ 0 := by omega
      simp only [ite_eq_left hp, ite_eq_right hq]; exact hxy
    · have hq : q % 2 = 0 := by omega
      simp only [ite_eq_right hp, ite_eq_left hq]; exact H.symm hxy
  have hw2_adj_yx : ∀ p q : Nat, (p % 2 ≠ q % 2) →
      H.Adj (if p % 2 = 0 then y else x) (if q % 2 = 0 then y else x) := by
    intro p q hne
    by_cases hp : p % 2 = 0
    · have hq : q % 2 ≠ 0 := by omega
      simp only [ite_eq_left hp, ite_eq_right hq]; exact H.symm hxy
    · have hq : q % 2 = 0 := by omega
      simp only [ite_eq_right hp, ite_eq_left hq]; exact hxy
  have hw2 : IsOddClosedWalk (GenMyc r H) M w2 := by
    refine ⟨by omega, by omega, fun t => ?_⟩
    by_cases h1 : t.val + 1 < r
    · -- Going up inside layers 0..r-2 -> 1..r-1
      have ht : t.val < r := by omega
      have hmod : (t.val + 1) % M = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [w2, ht, dite_true, hmod, h1, GenMyc, GenMycAdj]
      exact ⟨Or.inr (Or.inl trivial), hw2_adj_xy t.val (t.val + 1) (by omega)⟩
    · by_cases h2 : t.val + 1 = r
      · -- Top of ascent: layer (r - 1) -> apex
        have ht : t.val < r := by omega
        have hmod : (t.val + 1) % M = r := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
        have hnr : ¬ (r < r) := by omega
        simp only [w2, ht, dite_true, hmod, hnr, dite_false, GenMyc, GenMycAdj]
        omega
      · by_cases h3 : t.val = r
        · -- Leaving apex: apex -> layer (r - 1)
          have hnr : ¬ (r < r) := by omega
          have hmod : (r + 1) % M = r + 1 := Nat.mod_eq_of_lt (by omega)
          have hnr1 : ¬ (r + 1 < r) := by omega
          have hne1 : ¬ (r + 1 = r) := by omega
          simp only [w2, h3, hnr, hmod, hnr1, hne1, dite_false, dite_true, GenMyc, GenMycAdj]
          omega
        · by_cases h4 : t.val < 2 * r
          · -- Going down inside layers r-1..1 -> r-2..0
            have hnt : ¬ (t.val < r) := by omega
            have hnet : ¬ (t.val = r) := h3
            have hmod : (t.val + 1) % M = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hnt1 : ¬ (t.val + 1 < r) := by omega
            have hnet1 : ¬ (t.val + 1 = r) := by omega
            simp only [w2, hnt, hnet, hmod, hnt1, hnet1, dite_false, GenMyc, GenMycAdj]
            refine ⟨Or.inr (Or.inr (by omega)), hw2_adj_yx (2 * r - t.val) (2 * r - (t.val + 1)) (by omega)⟩
          · -- Wrap-around: t = 2r (layer 0 y) -> 0 (layer 0 x)
            have ht2r : t.val = 2 * r := by omega
            have hnt : ¬ (t.val < r) := by omega
            have hnet : ¬ (t.val = r) := h3
            have hmod : (t.val + 1) % M = 0 := by
              have : t.val + 1 = M := by omega
              rw [this]; exact Nat.mod_self M
            have h0lt : 0 < r := by omega
            simp only [w2, hnt, hnet, hmod, h0lt, dite_false, dite_true, GenMyc, GenMycAdj]
            have hlv : 2 * r - t.val = 0 := by omega
            simp only [hlv, Nat.zero_mod, ↓reduceIte]
            exact ⟨Or.inl ⟨trivial, trivial⟩, H.symm hxy⟩
  -- Every vertex of w2 is either apex, or a layer with vertex x or y
  have hw2_verts : ∀ j : Fin M,
      w2 j = .apex ∨ (∃ l : Fin r, w2 j = .layer l x ∨ w2 j = .layer l y) := by
    intro j
    by_cases h1 : j.val < r
    · refine Or.inr ⟨⟨j.val, h1⟩, ?_⟩
      simp only [w2, h1, dite_true]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · by_cases h2 : j.val = r
      · have hnr : ¬ (r < r) := by omega
        exact Or.inl (by simp only [w2, h2, hnr, dite_false, dite_true])
      · refine Or.inr ⟨⟨2 * r - j.val, by omega⟩, ?_⟩
        simp only [w2, h1, h2, dite_false]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
  -- W1 and W2 are anticomplete in GenMyc r H
  apply hnoAnti L M w1 w2 hw1 hw2
  refine ⟨?_, ?_⟩
  · intro u ⟨i, hi⟩ ⟨j, hj⟩
    rw [hi] at hj
    rcases hw2_verts j with h | ⟨l, h | h⟩ <;> rw [h] at hj
    · cases hj
    · injection hj with _ hv; exact hx (Or.inl ⟨i, hv.symm⟩)
    · injection hj with _ hv; exact hy (Or.inl ⟨i, hv.symm⟩)
  · intro u v ⟨i, hi⟩ ⟨j, hj⟩ hadj
    rw [hi, hj] at hadj
    rcases hw2_verts j with h | ⟨l, h | h⟩ <;> rw [h] at hadj
    · -- layer 0 ~ apex requires 0 + 1 = r, contradicting r ≥ 2
      simp only [GenMyc, GenMycAdj] at hadj
      have h0 : l0.val = 0 := rfl
      omega
    · exact hx (Or.inr ⟨w i, ⟨i, rfl⟩, H.symm hadj.2⟩)
    · exact hy (Or.inr ⟨w i, ⟨i, rfl⟩, H.symm hadj.2⟩)

/-- **Generalized Mycielski Ceiling Theorem (`@proof-1111` #58):**
For EVERY `r ≥ 2` and EVERY graph `H`, if `M_r(H) ∈ F` then `M_r(H)` is 5-colourable. -/
theorem genMyc_in_F_five_colorable {H : Graph V} {r : Nat} (hr : 2 ≤ r)
    (hF : InClassF (GenMyc r H)) : Colorable (GenMyc r H) 5 :=
  genMyc_colorable_succ (sClass_four_colorable (genMyc_in_F_implies_S hr hF))

end R4Erdos1111

end
