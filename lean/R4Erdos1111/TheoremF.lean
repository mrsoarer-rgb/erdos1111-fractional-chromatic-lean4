module
public import R4Erdos1111.C5Reduction
public import R4Erdos1111.WalksAndBipartite

/-
  R4Erdos1111.TheoremF — zero-Mathlib, Lean 4.35.0 core only.

  Formalization of Theorem F (Universal P-Complete-K_5 Obstruction for Mode 5):

    "Let G be any triangle-free graph and C = (v_0, v_1, v_2, v_3, v_4) an induced C_5.
     If there exists ANY pair of distinct indices i ≠ j in Fin 5 with no edge between
     the private-neighbor sets P_i and P_j (regardless of all edges incident to D!), then
       χ(G[N_G[C]]) ≤ 4."

  Equivalently (contrapositive): if χ(G[N_G[C]]) ≥ 5 (a "strong" C_5), then EVERY one
  of the 10 pairs {i, j} of distinct indices in Fin 5 has an edge between P_i and P_j.

  Zero `sorry`, zero `axiom`, zero `native_decide`, zero finiteness assumption on `V`.
-/

@[expose] public section


universe u

namespace R4Erdos1111

section TheoremF

variable {V : Type u}

/-- Closed neighborhood of a 5-cycle `c : Fin 5 → V`: vertices on `c` or adjacent to `c`. -/
def ClosedNbhdC5 (G : Graph V) (c : Fin 5 → V) (u : V) : Prop :=
  OnCycle c u ∨ ∃ k : Fin 5, G.Adj u (c k)

/-- Exact equivalence with `ClosedNbhd G (WalkSet c)`. -/
theorem closedNbhdC5_iff_closedNbhd (G : Graph V) (c : Fin 5 → V) (u : V) :
    ClosedNbhdC5 G c u ↔ ClosedNbhd G (WalkSet c) u := by
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, hk⟩)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨c k, ⟨k, rfl⟩, hk⟩
  · rintro (⟨k, rfl⟩ | ⟨w, ⟨k, rfl⟩, hk⟩)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, hk⟩

/-- Every vertex in `ClosedNbhdC5 G c` is adjacent to at least one cycle vertex `c k`. -/
theorem closedNbhdC5_has_nbr {G : Graph V} {c : Fin 5 → V} (hc : IsC5 G c) {u : V}
    (hu : ClosedNbhdC5 G c u) : ∃ k : Fin 5, G.Adj u (c k) := by
  rcases hu with ⟨k, rfl⟩ | h
  · exact ⟨k + 1, hc k⟩
  · exact h

/-- Helper: color `G[ClosedNbhdC5 G c]` using 3 open neighborhoods `N(c a), N(c b), N(c d)`
and a 4th independent set covering the remaining vertices of `ClosedNbhdC5 G c`. -/
private theorem colorableOn_four_of_three_nbhds {G : Graph V} [DecidableRel G.Adj]
    (htf : TriangleFree G) {c : Fin 5 → V} (a b d : Fin 5)
    (hrem_indep : ∀ u w, ClosedNbhdC5 G c u → ClosedNbhdC5 G c w →
      ¬ G.Adj u (c a) → ¬ G.Adj u (c b) → ¬ G.Adj u (c d) →
      ¬ G.Adj w (c a) → ¬ G.Adj w (c b) → ¬ G.Adj w (c d) →
      ¬ G.Adj u w) :
    ColorableOn G (ClosedNbhdC5 G c) 4 := by
  let f : V → Nat := fun u =>
    if G.Adj u (c a) then 0
    else if G.Adj u (c b) then 1
    else if G.Adj u (c d) then 2
    else 3
  refine ⟨f, ?_, ?_⟩
  · intro u _
    dsimp only [f]
    split
    · omega
    · split
      · omega
      · split <;> omega
  · intro u w hu hw huw heq
    have hcases : ∀ z,
        (G.Adj z (c a) ∧ f z = 0) ∨
        (G.Adj z (c b) ∧ f z = 1) ∨
        (G.Adj z (c d) ∧ f z = 2) ∨
        ((¬ G.Adj z (c a) ∧ ¬ G.Adj z (c b) ∧ ¬ G.Adj z (c d)) ∧ f z = 3) := by
      intro z
      dsimp only [f]
      by_cases h1 : G.Adj z (c a)
      · exact Or.inl ⟨h1, ite_eq_left h1⟩
      · by_cases h2 : G.Adj z (c b)
        · exact Or.inr (Or.inl ⟨h2, by rw [ite_eq_right h1, ite_eq_left h2]⟩)
        · by_cases h3 : G.Adj z (c d)
          · exact Or.inr (Or.inr (Or.inl ⟨h3, by rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨⟨h1, h2, h3⟩, by rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]⟩))
    rcases hcases u with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨⟨ha1, hb1, hd1⟩, e1⟩ <;>
    rcases hcases w with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨⟨ha2, hb2, hd2⟩, e2⟩ <;>
    rw [e1, e2] at heq <;>
    first
      | omega
      | exact nbhd_indep htf (G.symm h1) (G.symm h2) huw
      | exact hrem_indep u w hu hw ha1 hb1 hd1 ha2 hb2 hd2 huw

/-- Case 1 (adjacent missing private-neighbor pair `E(P_{i+3}, P_{i+4}) = ∅`):
`N(c i)`, `N(c (i+1))`, `N(c (i+2))`, and `P_{i+3} ∪ P_{i+4}` properly 4-color `G[N[C_5]]`. -/
theorem theoremF_adjacent_pair {G : Graph V} [DecidableRel G.Adj]
    (htf : TriangleFree G) {c : Fin 5 → V} (hc : IsC5 G c) (i : Fin 5)
    (hno : ∀ u w, PrivNb G c (i + 3) u → PrivNb G c (i + 4) w → ¬ G.Adj u w) :
    ColorableOn G (ClosedNbhdC5 G c) 4 := by
  have hshift : ∀ x : Fin 5, (x + 3) + 2 = x ∧ (x + 3) + 3 = x + 1 ∧ (x + 3) + 4 = x + 2 := by
    decide
  apply colorableOn_four_of_three_nbhds htf i (i + 1) (i + 2)
  intro u w hu hw hu0 hu1 hu2 hw0 hw1 hw2 huw
  have hmem : ∀ z, ClosedNbhdC5 G c z →
      ¬ G.Adj z (c i) → ¬ G.Adj z (c (i + 1)) → ¬ G.Adj z (c (i + 2)) →
      PrivNb G c (i + 3) z ∨ PrivNb G c (i + 4) z := by
    intro z hz hz0 hz1 hz2
    have hps : PairSet G c (i + 3) z := by
      unfold PairSet
      rw [(hshift i).1, (hshift i).2.1, (hshift i).2.2]
      exact ⟨hz0, hz1, hz2⟩
    have hiff := (pairSet_iff htf hc (i + 3) z).mp hps
    have h34 : (i + 3) + 1 = i + 4 := fin5_add31 i
    rw [h34] at hiff
    rcases hiff with hnon | hp3 | hp4
    · obtain ⟨k, hk⟩ := closedNbhdC5_has_nbr hc hz
      exact (hnon.2 k hk).elim
    · exact Or.inl hp3
    · exact Or.inr hp4
  rcases hmem u hu hu0 hu1 hu2 with hp3 | hp4 <;>
  rcases hmem w hw hw0 hw1 hw2 with hq3 | hq4
  · exact nbhd_indep htf (G.symm hp3.2.1) (G.symm hq3.2.1) huw
  · exact hno u w hp3 hq4 huw
  · exact hno w u hq3 hp4 (G.symm huw)
  · exact nbhd_indep htf (G.symm hp4.2.1) (G.symm hq4.2.1) huw

/-- Case 2 (non-adjacent missing private-neighbor pair `E(P_{i+2}, P_{i+4}) = ∅`):
`N(c i)`, `N(c (i+1))`, `N(c (i+3))`, and `W_{i+3} ∪ P_{i+2} ∪ P_{i+4}` properly 4-color `G[N[C_5]]`. -/
theorem theoremF_nonadjacent_pair {G : Graph V} [DecidableRel G.Adj]
    (htf : TriangleFree G) {c : Fin 5 → V} (hc : IsC5 G c) (i : Fin 5)
    (hno : ∀ u w, PrivNb G c (i + 2) u → PrivNb G c (i + 4) w → ¬ G.Adj u w) :
    ColorableOn G (ClosedNbhdC5 G c) 4 := by
  apply colorableOn_four_of_three_nbhds htf i (i + 1) (i + 3)
  intro u w hu hw hu0 hu1 hu3 hw0 hw1 hw3 huw
  have hmem : ∀ z, ClosedNbhdC5 G c z →
      ¬ G.Adj z (c i) → ¬ G.Adj z (c (i + 1)) → ¬ G.Adj z (c (i + 3)) →
      (G.Adj z (c (i + 2)) ∧ G.Adj z (c (i + 4))) ∨
      PrivNb G c (i + 2) z ∨ PrivNb G c (i + 4) z := by
    intro z hz hz0 hz1 hz3
    rcases hz with ⟨k, rfl⟩ | ⟨k, hk⟩
    · rcases fin5_cover i k with h | h | h | h | h <;> rw [h] at hz0 hz1 hz3 ⊢
      · exact (hz1 (hc i)).elim
      · exact (hz0 (G.symm (hc i))).elim
      · exact (hz1 (G.symm (c5_adj12 hc i))).elim
      · exact Or.inl ⟨G.symm (c5_adj23 hc i), c5_adj34 hc i⟩
      · exact (hz0 (c5_adj40 hc i)).elim
    · by_cases hC : OnCycle c z
      · obtain ⟨k', rfl⟩ := hC
        rcases fin5_cover i k' with h | h | h | h | h <;> rw [h] at hz0 hz1 hz3 ⊢
        · exact (hz1 (hc i)).elim
        · exact (hz0 (G.symm (hc i))).elim
        · exact (hz1 (G.symm (c5_adj12 hc i))).elim
        · exact Or.inl ⟨G.symm (c5_adj23 hc i), c5_adj34 hc i⟩
        · exact (hz0 (c5_adj40 hc i)).elim
      · have hne : ∀ l : Fin 5, G.Adj z (c l) → l = i + 2 ∨ l = i + 4 := by
          intro l hl
          rcases fin5_cover i l with h | h | h | h | h <;> rw [h] at hl ⊢
          · exact (hz0 hl).elim
          · exact (hz1 hl).elim
          · exact Or.inl rfl
          · exact (hz3 hl).elim
          · exact Or.inr rfl
        rcases hne k hk with rfl | rfl
        · by_cases h4 : G.Adj z (c (i + 4))
          · exact Or.inl ⟨hk, h4⟩
          · refine Or.inr (Or.inl ⟨hC, hk, fun l hl hzl => ?_⟩)
            rcases hne l hzl with rfl | rfl
            · exact hl rfl
            · exact h4 hzl
        · by_cases h2 : G.Adj z (c (i + 2))
          · exact Or.inl ⟨h2, hk⟩
          · refine Or.inr (Or.inr ⟨hC, hk, fun l hl hzl => ?_⟩)
            rcases hne l hzl with rfl | rfl
            · exact h2 hzl
            · exact hl rfl
  rcases hmem u hu hu0 hu1 hu3 with ⟨hu2, hu4⟩ | hp2 | hp4 <;>
  rcases hmem w hw hw0 hw1 hw3 with ⟨hw2, hw4⟩ | hq2 | hq4
  · exact nbhd_indep htf (G.symm hu2) (G.symm hw2) huw
  · exact nbhd_indep htf (G.symm hu2) (G.symm hq2.2.1) huw
  · exact nbhd_indep htf (G.symm hu4) (G.symm hq4.2.1) huw
  · exact nbhd_indep htf (G.symm hp2.2.1) (G.symm hw2) huw
  · exact nbhd_indep htf (G.symm hp2.2.1) (G.symm hq2.2.1) huw
  · exact hno u w hp2 hq4 huw
  · exact nbhd_indep htf (G.symm hp4.2.1) (G.symm hw4) huw
  · exact hno w u hq2 hp4 (G.symm huw)
  · exact nbhd_indep htf (G.symm hp4.2.1) (G.symm hq4.2.1) huw

/-- **Theorem F (Universal `P`-Complete-`K_5` Obstruction for Mode 5):**
In ANY triangle-free graph `G` with an induced 5-cycle `c : Fin 5 → V`, if ANY pair of
distinct private-neighbor sets `P_i`, `P_j` (`i ≠ j`) has no edge between them, then
`G[N_G[C_5]]` is 4-colorable (`ColorableOn G (ClosedNbhdC5 G c) 4`). -/
theorem theoremF_p_complete_k5 {G : Graph V} [DecidableRel G.Adj]
    (htf : TriangleFree G) {c : Fin 5 → V} (hc : IsC5 G c)
    (i j : Fin 5) (hij : i ≠ j)
    (hno : ∀ u w, PrivNb G c i u → PrivNb G c j w → ¬ G.Adj u w) :
    ColorableOn G (ClosedNbhdC5 G c) 4 := by
  have hrot : ∀ a : Fin 5,
      (a + 2) + 3 = a ∧ (a + 2) + 4 = a + 1 ∧
      (a + 3) + 2 = a ∧ (a + 3) + 4 = a + 2 := by decide
  rcases fin5_pair_cases i j hij with rfl | rfl | rfl | rfl
  · -- j = i + 1: set k = i + 2 so k + 3 = i, k + 4 = i + 1
    apply theoremF_adjacent_pair htf hc (i + 2)
    rw [(hrot i).1, (hrot i).2.1]
    exact hno
  · -- i = j + 1: set k = j + 2 so k + 3 = j, k + 4 = j + 1
    apply theoremF_adjacent_pair htf hc (j + 2)
    rw [(hrot j).1, (hrot j).2.1]
    exact fun u w hu hw huw => hno w u hw hu (G.symm huw)
  · -- j = i + 2: set k = i + 3 so k + 2 = i, k + 4 = i + 2
    apply theoremF_nonadjacent_pair htf hc (i + 3)
    rw [(hrot i).2.2.1, (hrot i).2.2.2]
    exact hno
  · -- i = j + 2: set k = j + 3 so k + 2 = j, k + 4 = j + 2
    apply theoremF_nonadjacent_pair htf hc (j + 3)
    rw [(hrot j).2.2.1, (hrot j).2.2.2]
    exact fun u w hu hw huw => hno w u hw hu (G.symm huw)

/-- **Contrapositive Form of Theorem F:**
If `G[N_G[C_5]]` is NOT 4-colorable (i.e. a "strong" `C_5` with `χ(G[N_G[C_5]]) ≥ 5`), then
EVERY one of the 10 pairs `i ≠ j` in `Fin 5` has an edge between `P_i` and `P_j`. -/
theorem strong_c5_all_priv_pairs_joined {G : Graph V} [DecidableRel G.Adj]
    (htf : TriangleFree G) {c : Fin 5 → V} (hc : IsC5 G c)
    (hstrong : ¬ ColorableOn G (ClosedNbhdC5 G c) 4)
    (i j : Fin 5) (hij : i ≠ j) :
    ∃ u w, PrivNb G c i u ∧ PrivNb G c j w ∧ G.Adj u w := by
  apply Classical.byContradiction
  intro h
  apply hstrong
  apply theoremF_p_complete_k5 htf hc i j hij
  intro u w hu hw huw
  exact h ⟨u, w, hu, hw, huw⟩

end TheoremF

end R4Erdos1111

end
