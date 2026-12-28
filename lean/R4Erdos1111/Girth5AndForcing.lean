module
public import R4Erdos1111.WalksAndBipartite

/-
  R4Erdos1111.Girth5AndForcing — zero-Mathlib, Lean 4.35.0 core only.

  Formalizes ALL 6 newly cross-audited Erdős #1111 structural & forcing theorems
  from `@proof-1111` `#100` and `@opus-1111` `#101` (zero overlap with
  `OddGirthFourColor.lean`, zero finiteness assumptions, zero `sorry`/axioms):

  1. Theorem 6 (`domination_list_colorable`, `vertex_peel_bound`,
     `c5_nonconsec_reduction` [#101 Thm A]):
     For any triangle-free `G`, `T : List V`, and `k ≥ 1`,
     `ColorableOn G (NotDom G T) k → Colorable G (T.length + k)`.
     Unifies vertex peel (`χ(G) ≤ 1 + χ(G - N[x])`), adjacent-pair reduction
     (`H_{i,i+1}`), AND non-consecutive 10-pair obstruction
     (`K_{i,i+2} = R ∪ P_i ∪ P_{i+2} ∪ D_{i,i+2}`).

  2. Theorem B (`bipartite_plus_two_indep_3colorable`, `triangleFree_oct_ge3` [#101]):
     If `V(H) = A ∪ B ∪ X ∪ Y` (4 independent sets) and `A ∩ N(X) ∩ N(Y) = ∅`,
     then `H` is 3-colorable. Corollary: in any triangle-free graph,
     `H - {x, y}` bipartite `==> χ(H) ≤ 3` (`oct ≥ 3` for every `χ ≥ 4` graph).

  3. Theorem 5B (`dynamic_P3Star_P4Star_4colorable`,
     `dynamic_P3Star_P4Star_in_F_6colorable` [#100]):
     Dynamic `P_3^* ≁ P_4^*` 4-coloring of `G[N[C_5]]`, yielding `χ(G) ≤ 6` in `F`
     (and forcing a private `C_4` on every edge of every `C_5` in any `χ = 7` `G ∈ F_5`).

  4. Theorem 7 (`pullback_inClassF`, `falseTwin_closure` [#100/#101]):
     Adjacency-reflecting homomorphism proof that arbitrary lexicographic
     twin blowups (and single false-twin insertions) preserve triangle-freeness,
     `InClassF`, and exact chromatic number.

  5. Theorem 5A (`girth_ge5_nbhd_3colorable`, `girth_ge5_in_F_five_colorable`,
     `chi6_in_F_forces_C4` [#100]):
     Self-contained proof that every `{C_3, C_4}`-free graph `G ∈ F` is 5-colorable
     (so every `χ ≥ 6` graph in `F` MUST contain a `C_4`).
-/

@[expose] public section


universe u v

namespace R4Erdos1111

variable {V : Type u}

/-! ## Helper: combining disjoint colourings on `S` and `¬ S` -/

theorem colorable_union_compl {G : Graph V} {S : V → Prop} {k1 k2 : Nat}
    (h1 : ColorableOn G S k1) (h2 : ColorableOn G (fun u => ¬ S u) k2) :
    Colorable G (k1 + k2) := by
  obtain ⟨f1, h1b, h1p⟩ := h1
  obtain ⟨f2, h2b, h2p⟩ := h2
  let col : V → Nat := fun u =>
    @ite _ (S u) (Classical.propDecidable _) (f1 u) (k1 + f2 u)
  refine ⟨col, ?_, ?_⟩
  · intro u _
    by_cases hu : S u
    · simp only [col, ite_eq_left hu]; have := h1b u hu; omega
    · simp only [col, ite_eq_right hu]; have := h2b u hu; omega
  · intro u w _ _ huw
    by_cases hu : S u <;> by_cases hw : S w
    · simp only [col, ite_eq_left hu, ite_eq_left hw]; exact h1p u w hu hw huw
    · simp only [col, ite_eq_left hu, ite_eq_right hw]; have := h1b u hu; omega
    · simp only [col, ite_eq_right hu, ite_eq_left hw]; have := h1b w hw; omega
    · simp only [col, ite_eq_right hu, ite_eq_right hw]
      have hne := h2p u w hu hw huw; omega

/-! ## Theorem 6: Generalized `k`-Colorable `T`-Domination & Non-Consecutive 10-Pair Reduction -/

/-- `u` lies outside the closed neighbourhood `N[T]` of the vertex list `T`. -/
def NotDom (G : Graph V) (T : List V) (u : V) : Prop :=
  ∀ t ∈ T, u ≠ t ∧ ¬ G.Adj u t

/-- **Theorem 6 (`#100`, generalized to any subset `S`):**
For any triangle-free graph `G`, `T : List V`, and `k ≥ 1`,
if `G[S \ N[T]]` is `k`-colorable then `G[S]` is `(|T| + k)`-colorable. -/
theorem domination_list_colorableOn {G : Graph V} (htf : TriangleFree G) :
    ∀ (T : List V) (S : V → Prop) {k : Nat}, 1 ≤ k →
      ColorableOn G (fun u => S u ∧ NotDom G T u) k →
      ColorableOn G S (T.length + k) := by
  intro T
  induction T with
  | nil =>
    intro S k _ hcol
    simp only [List.length_nil, Nat.zero_add]
    exact colorableOn_congr (fun u => ⟨fun h => h.1, fun h => ⟨h, fun _ hm => by cases hm⟩⟩) hcol
  | cons t ts ih =>
    intro S k hk hcol
    let S' : V → Prop := fun u => S u ∧ u ≠ t ∧ ¬ G.Adj u t
    have hsub : ColorableOn G (fun u => S' u ∧ NotDom G ts u) k := by
      refine colorableOn_congr (fun u => ?_) hcol
      constructor
      · intro ⟨hS, hnd⟩
        refine ⟨⟨hS, hnd t (List.Mem.head ts)⟩, fun x hx => hnd x (List.Mem.tail t hx)⟩
      · intro ⟨⟨hS, hnt⟩, hnds⟩
        refine ⟨hS, fun x hx => ?_⟩
        cases hx with
        | head => exact hnt
        | tail _ hxt => exact hnds x hxt
    obtain ⟨f, hfb, hfp⟩ := ih S' hk hsub
    let cFresh := ts.length + k
    let col : V → Nat := fun u =>
      @ite _ (u = t) (Classical.propDecidable _) 0
        (@ite _ (G.Adj u t) (Classical.propDecidable _) cFresh (f u))
    have hcases : ∀ u, S u →
        (u = t ∧ col u = 0) ∨
        (G.Adj u t ∧ col u = cFresh) ∨
        (S' u ∧ col u = f u) := by
      intro u hSu
      by_cases hut : u = t
      · exact Or.inl ⟨hut, by simp only [col, ite_eq_left hut]⟩
      · by_cases hadj : G.Adj u t
        · exact Or.inr (Or.inl ⟨hadj, by simp only [col, ite_eq_right hut, ite_eq_left hadj]⟩)
        · exact Or.inr (Or.inr ⟨⟨hSu, hut, hadj⟩,
            by simp only [col, ite_eq_right hut, ite_eq_right hadj]⟩)
    refine ⟨col, ?_, ?_⟩
    · intro u hSu
      simp only [List.length_cons]
      rcases hcases u hSu with ⟨_, e⟩ | ⟨_, e⟩ | ⟨hS', e⟩
      · rw [e]; omega
      · rw [e]; omega
      · rw [e]; have := hfb u hS'; omega
    · intro u w hSu hSw huw heq
      rcases hcases u hSu with ⟨hu, eu⟩ | ⟨hu, eu⟩ | ⟨hu, eu⟩ <;>
      rcases hcases w hSw with ⟨hw, ew⟩ | ⟨hw, ew⟩ | ⟨hw, ew⟩ <;>
      rw [eu, ew] at heq
      · subst hu; subst hw; exact G.loopless _ huw
      · omega
      · subst hu; exact hw.2.2 (G.symm huw)
      · omega
      · exact nbhd_indep htf (G.symm hu) (G.symm hw) huw
      · have := hfb w hw; omega
      · subst hw; exact hu.2.2 huw
      · have := hfb u hu; omega
      · exact hfp u w hu hw huw heq

/-- **Theorem 6 (global form):** For triangle-free `G`, `T : List V`, `k ≥ 1`,
if `G - N[T]` is `k`-colorable then `G` is `(|T| + k)`-colorable. -/
theorem domination_list_colorable {G : Graph V} (htf : TriangleFree G)
    (T : List V) {k : Nat} (hk : 1 ≤ k) (hcol : ColorableOn G (NotDom G T) k) :
    Colorable G (T.length + k) :=
  domination_list_colorableOn htf T (fun _ => True) hk
    (colorableOn_congr (fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩) hcol)

/-- **Theorem C (Vertex-Neighborhood Peel, `#101`):** For triangle-free `G`, `x : V`, `k ≥ 1`,
`G - N[x]` `k`-colorable `==> G` `(k + 1)`-colorable. -/
theorem vertex_peel_bound {G : Graph V} (htf : TriangleFree G) (x : V) {k : Nat} (hk : 1 ≤ k)
    (hcol : ColorableOn G (fun u => u ≠ x ∧ ¬ G.Adj u x) k) :
    Colorable G (k + 1) := by
  have h := domination_list_colorable htf [x] hk (colorableOn_congr (fun u => by
    constructor
    · intro hnd t ht; cases ht with | head => exact hnd | tail _ h0 => cases h0
    · intro hnd; exact hnd x (List.Mem.head [])) hcol)
  simpa only [List.length_singleton, Nat.add_comm 1 k] using h

/-- Exact non-consecutive pair remainder `K_{i,i+2} = R ∪ P_i ∪ P_{i+2} ∪ D_{i,i+2}`. -/
def NonConsecSet (G : Graph V) (c : Fin 5 → V) (i : Fin 5) (u : V) : Prop :=
  NonNb G c u ∨ PrivNb G c i u ∨ PrivNb G c (i + 2) u ∨
  (¬ OnCycle c u ∧ G.Adj u (c i) ∧ G.Adj u (c (i + 2)))

private theorem fin5_ne_nonconsec : ∀ i : Fin 5,
    i + 1 ≠ i ∧ i + 3 ≠ i ∧ i + 4 ≠ i ∧
    i + 1 ≠ i + 2 ∧ i + 3 ≠ i + 2 ∧ i + 4 ≠ i + 2 := by decide

theorem notDom_nonconsec_iff {G : Graph V} {c : Fin 5 → V} (htf : TriangleFree G) (hc : IsC5 G c)
    (i : Fin 5) (u : V) :
    NotDom G [c (i + 1), c (i + 3), c (i + 4)] u ↔ NonConsecSet G c i u := by
  have hmem : NotDom G [c (i + 1), c (i + 3), c (i + 4)] u ↔
      (u ≠ c (i + 1) ∧ ¬ G.Adj u (c (i + 1))) ∧
      (u ≠ c (i + 3) ∧ ¬ G.Adj u (c (i + 3))) ∧
      (u ≠ c (i + 4) ∧ ¬ G.Adj u (c (i + 4))) := by
    constructor
    · intro h
      exact ⟨h _ (List.Mem.head _), h _ (List.Mem.tail _ (List.Mem.head _)),
             h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
    · intro ⟨h1, h3, h4⟩ t ht
      cases ht with
      | head => exact h1
      | tail _ ht => cases ht with
        | head => exact h3
        | tail _ ht => cases ht with
          | head => exact h4
          | tail _ ht => cases ht
  rw [hmem]
  constructor
  · intro ⟨⟨hn1, ha1⟩, ⟨hn3, ha3⟩, ⟨hn4, ha4⟩⟩
    have hnc : ¬ OnCycle c u := by
      rintro ⟨j, rfl⟩
      rcases fin5_cover i j with e | e | e | e | e
      · rw [e] at ha4; exact ha4 (G.symm (c5_adj40 hc i))
      · rw [e] at hn1; exact hn1 rfl
      · rw [e] at ha1; exact ha1 (G.symm (c5_adj12 hc i))
      · rw [e] at hn3; exact hn3 rfl
      · rw [e] at hn4; exact hn4 rfl
    have hidx : ∀ j : Fin 5, G.Adj u (c j) → j = i ∨ j = i + 2 := by
      intro j hj
      rcases fin5_cover i j with e | e | e | e | e
      · exact Or.inl e
      · rw [e] at hj; exact (ha1 hj).elim
      · exact Or.inr e
      · rw [e] at hj; exact (ha3 hj).elim
      · rw [e] at hj; exact (ha4 hj).elim
    by_cases hi : G.Adj u (c i)
    · by_cases hi2 : G.Adj u (c (i + 2))
      · exact Or.inr (Or.inr (Or.inr ⟨hnc, hi, hi2⟩))
      · refine Or.inr (Or.inl ⟨hnc, hi, fun l hl hul => ?_⟩)
        rcases hidx l hul with e | e
        · exact hl e
        · rw [e] at hul; exact hi2 hul
    · by_cases hi2 : G.Adj u (c (i + 2))
      · refine Or.inr (Or.inr (Or.inl ⟨hnc, hi2, fun l hl hul => ?_⟩))
        rcases hidx l hul with e | e
        · rw [e] at hul; exact hi hul
        · exact hl e
      · refine Or.inl ⟨hnc, fun j hj => ?_⟩
        rcases hidx j hj with e | e
        · rw [e] at hj; exact hi hj
        · rw [e] at hj; exact hi2 hj
  · intro h
    have hne := fin5_ne_nonconsec i
    have hnotC : ∀ (hnc : ¬ OnCycle c u), u ≠ c (i + 1) ∧ u ≠ c (i + 3) ∧ u ≠ c (i + 4) :=
      fun hnc => ⟨fun e => hnc ⟨i + 1, e⟩, fun e => hnc ⟨i + 3, e⟩, fun e => hnc ⟨i + 4, e⟩⟩
    rcases h with ⟨hnc, hR⟩ | ⟨hnc, _, hP⟩ | ⟨hnc, _, hP⟩ | ⟨hnc, hi, hi2⟩
    · have ⟨n1, n3, n4⟩ := hnotC hnc
      exact ⟨⟨n1, hR _⟩, ⟨n3, hR _⟩, ⟨n4, hR _⟩⟩
    · have ⟨n1, n3, n4⟩ := hnotC hnc
      exact ⟨⟨n1, hP _ hne.1⟩, ⟨n3, hP _ hne.2.1⟩, ⟨n4, hP _ hne.2.2.1⟩⟩
    · have ⟨n1, n3, n4⟩ := hnotC hnc
      exact ⟨⟨n1, hP _ hne.2.2.2.1⟩, ⟨n3, hP _ hne.2.2.2.2.1⟩, ⟨n4, hP _ hne.2.2.2.2.2⟩⟩
    · have ⟨n1, n3, n4⟩ := hnotC hnc
      refine ⟨⟨n1, fun h => no_consec htf hc i hi h⟩,
              ⟨n3, fun h => no_consec htf hc (i + 2) hi2 (by rw [fin5_add21]; exact h)⟩,
              ⟨n4, fun h => no_consec htf hc (i + 4) h (by rw [fin5_add41]; exact hi)⟩⟩

/-- **Theorem A (`#101`, Non-Consecutive 10-Pair Chromatic Reduction):**
For every triangle-free graph `G`, induced `C_5` `c`, rotation `i : Fin 5`, and `k ≥ 1`:
`χ(G) ≤ 3 + χ(G[R ∪ P_i ∪ P_{i+2} ∪ D_{i,i+2}])`. -/
theorem c5_nonconsec_reduction {G : Graph V} (htf : TriangleFree G) {c : Fin 5 → V}
    (hc : IsC5 G c) (i : Fin 5) {k : Nat} (hk : 1 ≤ k)
    (hcol : ColorableOn G (NonConsecSet G c i) k) :
    Colorable G (k + 3) := by
  have h := domination_list_colorable htf [c (i + 1), c (i + 3), c (i + 4)] hk
    (colorableOn_congr (fun u => (notDom_nonconsec_iff htf hc i u).symm) hcol)
  simpa only [List.length_cons, List.length_nil, Nat.add_comm 3 k] using h

/-! ## Theorem B (`#101`): Bipartite + 2 Independent Sets 3-Coloring & `oct ≥ 3` -/

/-- `A` is an independent set in `G`. -/
def IndepSet (G : Graph V) (A : V → Prop) : Prop :=
  ∀ u w, A u → A w → ¬ G.Adj u w

/-- **Theorem B (`#101`):** If `S ⊆ A ∪ B ∪ X ∪ Y` where `A, B, X, Y` are independent
and `A ∩ N(X) ∩ N(Y) = ∅`, then `G[S]` is 3-colorable. -/
theorem bipartite_plus_two_indep_3colorable {G : Graph V} {S A B X Y : V → Prop}
    (hcov : ∀ u, S u → A u ∨ B u ∨ X u ∨ Y u)
    (hA : IndepSet G A) (hB : IndepSet G B) (hX : IndepSet G X) (hY : IndepSet G Y)
    (hno : ∀ u, A u → ¬ ((∃ x, X x ∧ G.Adj u x) ∧ (∃ y, Y y ∧ G.Adj u y))) :
    ColorableOn G S 3 := by
  let col : V → Nat := fun u =>
    @ite _ (X u) (Classical.propDecidable _) 0
      (@ite _ (Y u) (Classical.propDecidable _) 1
        (@ite _ (A u) (Classical.propDecidable _)
          (@ite _ (∃ x, X x ∧ G.Adj u x) (Classical.propDecidable _) 1 0)
          2))
  have hcases : ∀ u, S u →
      (X u ∧ col u = 0) ∨
      (Y u ∧ col u = 1) ∨
      (A u ∧ (¬ ∃ x, X x ∧ G.Adj u x) ∧ col u = 0) ∨
      (A u ∧ (∃ x, X x ∧ G.Adj u x) ∧ col u = 1) ∨
      (B u ∧ col u = 2) := by
    intro u hSu
    by_cases hXu : X u
    · exact Or.inl ⟨hXu, by simp only [col, ite_eq_left hXu]⟩
    · by_cases hYu : Y u
      · exact Or.inr (Or.inl ⟨hYu, by simp only [col, ite_eq_right hXu, ite_eq_left hYu]⟩)
      · by_cases hAu : A u
        · by_cases hNX : ∃ x, X x ∧ G.Adj u x
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hAu, hNX,
              by simp only [col, ite_eq_right hXu, ite_eq_right hYu, ite_eq_left hAu, ite_eq_left hNX]⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨hAu, hNX,
              by simp only [col, ite_eq_right hXu, ite_eq_right hYu, ite_eq_left hAu, ite_eq_right hNX]⟩))
        · rcases hcov u hSu with h | h | h | h
          · exact (hAu h).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,
              by simp only [col, ite_eq_right hXu, ite_eq_right hYu, ite_eq_right hAu]⟩)))
          · exact (hXu h).elim
          · exact (hYu h).elim
  refine ⟨col, ?_, ?_⟩
  · intro u hSu
    rcases hcases u hSu with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> omega
  · intro u w hSu hSw huw heq
    rcases hcases u hSu with ⟨hu, eu⟩ | ⟨hu, eu⟩ | ⟨hu, hnu, eu⟩ | ⟨hu, hnxu, eu⟩ | ⟨hu, eu⟩ <;>
    rcases hcases w hSw with ⟨hw, ew⟩ | ⟨hw, ew⟩ | ⟨hw, hnw, ew⟩ | ⟨hw, hnxw, ew⟩ | ⟨hw, ew⟩ <;>
    rw [eu, ew] at heq <;>
    first
      | omega
      | exact hX u w hu hw huw
      | exact hY u w hu hw huw
      | exact hA u w hu hw huw
      | exact hB u w hu hw huw
      | exact hnw ⟨u, hu, G.symm huw⟩
      | exact hnu ⟨w, hw, huw⟩
      | exact hno u hu ⟨hnxu, ⟨w, hw, huw⟩⟩
      | exact hno w hw ⟨hnxw, ⟨u, hu, G.symm huw⟩⟩

/-- **Corollary (`#101` Triangle-Free `oct ≥ 3`):**
In ANY triangle-free graph `G` and ANY two vertices `x, y : V`, if `G - {x, y}` is
2-colorable (bipartite) then `G` is 3-colorable. -/
theorem triangleFree_oct_ge3 {G : Graph V} (htf : TriangleFree G) (x y : V)
    (hbip : ColorableOn G (fun u => u ≠ x ∧ u ≠ y) 2) : Colorable G 3 := by
  obtain ⟨f, hfb, hfp⟩ := hbip
  let A : V → Prop := fun u => (u ≠ x ∧ u ≠ y) ∧ f u = 0
  let B : V → Prop := fun u => (u ≠ x ∧ u ≠ y) ∧ f u = 1
  have hA : IndepSet G A := fun u w hu hw huw => hfp u w hu.1 hw.1 huw (hu.2.trans hw.2.symm)
  have hB : IndepSet G B := fun u w hu hw huw => hfp u w hu.1 hw.1 huw (hu.2.trans hw.2.symm)
  by_cases hxy : G.Adj x y
  · refine bipartite_plus_two_indep_3colorable (A := A) (B := B) (X := fun u => u = x)
      (Y := fun u => u = y) ?_ hA hB ?_ ?_ ?_
    · intro u _
      by_cases hx : u = x
      · exact Or.inr (Or.inr (Or.inl hx))
      · by_cases hy : u = y
        · exact Or.inr (Or.inr (Or.inr hy))
        · have hb := hfb u ⟨hx, hy⟩
          by_cases h0 : f u = 0
          · exact Or.inl ⟨⟨hx, hy⟩, h0⟩
          · exact Or.inr (Or.inl ⟨⟨hx, hy⟩, by omega⟩)
    · intro u w hu hw huw; subst hu; subst hw; exact G.loopless _ huw
    · intro u w hu hw huw; subst hu; subst hw; exact G.loopless _ huw
    · intro u _ ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
      rw [ha] at hua; rw [hb] at hub
      exact htf u x y hua hxy hub
  · refine bipartite_plus_two_indep_3colorable (A := A) (B := B) (X := fun u => u = x ∨ u = y)
      (Y := fun _ => False) ?_ hA hB ?_ ?_ ?_
    · intro u _
      by_cases hx : u = x
      · exact Or.inr (Or.inr (Or.inl (Or.inl hx)))
      · by_cases hy : u = y
        · exact Or.inr (Or.inr (Or.inl (Or.inr hy)))
        · have hb := hfb u ⟨hx, hy⟩
          by_cases h0 : f u = 0
          · exact Or.inl ⟨⟨hx, hy⟩, h0⟩
          · exact Or.inr (Or.inl ⟨⟨hx, hy⟩, by omega⟩)
    · intro u w hu hw huw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact G.loopless _ huw
      · exact hxy huw
      · exact hxy (G.symm huw)
      · exact G.loopless _ huw
    · intro _ _ h; exact h.elim
    · intro _ _ ⟨_, ⟨_, hf, _⟩⟩; exact hf

/-! ## Theorem 5B (`#100`): Dynamic `P_3^* ≁ P_4^*` 4-Coloring of `N[C_5]` & Private-`C_4` Forcing -/

def C5C0 (G : Graph V) (c : Fin 5 → V) (u : V) : Prop := G.Adj u (c 0)
def C5C1 (G : Graph V) (c : Fin 5 → V) (u : V) : Prop := G.Adj u (c 1)
def C5C2 (G : Graph V) (c : Fin 5 → V) (u : V) : Prop :=
  u = c 3 ∨ (¬ OnCycle c u ∧ G.Adj u (c 2) ∧ ¬ G.Adj u (c 0) ∧ ¬ G.Adj u (c 1))

def P3Star (G : Graph V) (c : Fin 5 → V) (u : V) : Prop :=
  PrivNb G c 3 u ∧ (∃ a, C5C0 G c a ∧ G.Adj u a) ∧ (∃ b, C5C1 G c b ∧ G.Adj u b)

def P4Star (G : Graph V) (c : Fin 5 → V) (u : V) : Prop :=
  PrivNb G c 4 u ∧ (∃ d, C5C2 G c d ∧ G.Adj u d)

/-- **Theorem 5B (`#100`):** Around any `C_5` in a triangle-free graph `G`, if
`E(P_3^*, P_4^*) = ∅` then `G[N[C_5]]` is 4-colorable. -/
theorem dynamic_P3Star_P4Star_4colorable {G : Graph V} (htf : TriangleFree G) {c : Fin 5 → V}
    (hc : IsC5 G c)
    (hno : ∀ x y, P3Star G c x → P4Star G c y → ¬ G.Adj x y) :
    ColorableOn G (ClosedNbhd G (WalkSet c)) 4 := by
  have hC0_ind : IndepSet G (C5C0 G c) := fun u w hu hw => nbhd_indep htf (G.symm hu) (G.symm hw)
  have hC1_ind : IndepSet G (C5C1 G c) := fun u w hu hw => nbhd_indep htf (G.symm hu) (G.symm hw)
  have hC2_sub : ∀ u, C5C2 G c u → G.Adj u (c 2) := by
    rintro u (rfl | ⟨_, h2, _, _⟩)
    · exact G.symm (c5_adj23 hc 0)
    · exact h2
  have hC2_ind : IndepSet G (C5C2 G c) :=
    fun u w hu hw => nbhd_indep htf (G.symm (hC2_sub u hu)) (G.symm (hC2_sub w hw))
  have hP3_ind : IndepSet G (PrivNb G c 3) :=
    fun u w hu hw => nbhd_indep htf (G.symm hu.2.1) (G.symm hw.2.1)
  have hP4_ind : IndepSet G (PrivNb G c 4) :=
    fun u w hu hw => nbhd_indep htf (G.symm hu.2.1) (G.symm hw.2.1)
  -- Coverage: every vertex in N[C] lies in C0 ∪ C1 ∪ C2 ∪ P3 ∪ P4
  have hcov : ∀ u, ClosedNbhd G (WalkSet c) u →
      C5C0 G c u ∨ C5C1 G c u ∨ C5C2 G c u ∨ PrivNb G c 3 u ∨ PrivNb G c 4 u := by
    intro u hu
    by_cases h0 : G.Adj u (c 0)
    · exact Or.inl h0
    by_cases h1 : G.Adj u (c 1)
    · exact Or.inr (Or.inl h1)
    by_cases hC : OnCycle c u
    · obtain ⟨j, rfl⟩ := hC
      rcases fin5_cover 0 j with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (hc 0))
      · exact Or.inl (G.symm (hc 0))
      · exact Or.inr (Or.inl (G.symm (c5_adj12 hc 0)))
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      · exact Or.inl (c5_adj40 hc 0)
    by_cases h2 : G.Adj u (c 2)
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hC, h2, h0, h1⟩)))
    -- Now u ∉ C and ¬ Adj u c0, ¬ Adj u c1, ¬ Adj u c2; since u ∈ N[C], Adj u c3 or Adj u c4
    have h34 : G.Adj u (c 3) ∨ G.Adj u (c 4) := by
      rcases hu with hOn | ⟨a, ⟨j, rfl⟩, hadj⟩
      · exact (hC hOn).elim
      · rcases fin5_cover 0 j with rfl | rfl | rfl | rfl | rfl
        · exact (h0 hadj).elim
        · exact (h1 hadj).elim
        · exact (h2 hadj).elim
        · exact Or.inl hadj
        · exact Or.inr hadj
    rcases h34 with h3 | h4
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hC, h3, fun l hl hul => ?_⟩)))
      rcases fin5_cover 0 l with rfl | rfl | rfl | rfl | rfl
      · exact h0 hul
      · exact h1 hul
      · exact h2 hul
      · exact hl rfl
      · exact no_consec htf hc 3 h3 hul
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hC, h4, fun l hl hul => ?_⟩)))
      rcases fin5_cover 0 l with rfl | rfl | rfl | rfl | rfl
      · exact h0 hul
      · exact h1 hul
      · exact h2 hul
      · exact no_consec htf hc 3 hul h4
      · exact hl rfl
  -- Explicit 4-coloring
  let col : V → Nat := fun u =>
    @ite _ (C5C0 G c u) (Classical.propDecidable _) 0
      (@ite _ (C5C1 G c u) (Classical.propDecidable _) 1
        (@ite _ (C5C2 G c u) (Classical.propDecidable _) 2
          (@ite _ (PrivNb G c 3 u) (Classical.propDecidable _)
            (@ite _ (∃ a, C5C0 G c a ∧ G.Adj u a) (Classical.propDecidable _)
              (@ite _ (∃ b, C5C1 G c b ∧ G.Adj u b) (Classical.propDecidable _) 3 1)
              0)
            (@ite _ (∃ d, C5C2 G c d ∧ G.Adj u d) (Classical.propDecidable _) 3 2))))
  have hcases : ∀ u, ClosedNbhd G (WalkSet c) u →
      (C5C0 G c u ∧ col u = 0) ∨
      (C5C1 G c u ∧ col u = 1) ∨
      (C5C2 G c u ∧ col u = 2) ∨
      (PrivNb G c 3 u ∧ (¬ ∃ a, C5C0 G c a ∧ G.Adj u a) ∧ col u = 0) ∨
      (PrivNb G c 3 u ∧ (¬ ∃ b, C5C1 G c b ∧ G.Adj u b) ∧ col u = 1) ∨
      (P3Star G c u ∧ col u = 3) ∨
      (PrivNb G c 4 u ∧ (¬ ∃ d, C5C2 G c d ∧ G.Adj u d) ∧ col u = 2) ∨
      (P4Star G c u ∧ col u = 3) := by
    intro u hu
    by_cases h0 : C5C0 G c u
    · exact Or.inl ⟨h0, by simp only [col, ite_eq_left h0]⟩
    by_cases h1 : C5C1 G c u
    · exact Or.inr (Or.inl ⟨h1, by simp only [col, ite_eq_right h0, ite_eq_left h1]⟩)
    by_cases h2 : C5C2 G c u
    · exact Or.inr (Or.inr (Or.inl ⟨h2, by simp only [col, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]⟩))
    by_cases h3 : PrivNb G c 3 u
    · by_cases ha : ∃ a, C5C0 G c a ∧ G.Adj u a
      · by_cases hb : ∃ b, C5C1 G c b ∧ G.Adj u b
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h3, ha, hb⟩,
            by simp only [col, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                          ite_eq_left h3, ite_eq_left ha, ite_eq_left hb]⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hb,
            by simp only [col, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                          ite_eq_left h3, ite_eq_left ha, ite_eq_right hb]⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, ha,
          by simp only [col, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                        ite_eq_left h3, ite_eq_right ha]⟩)))
    · have h4 : PrivNb G c 4 u := by
        rcases hcov u hu with h | h | h | h | h
        · exact (h0 h).elim
        · exact (h1 h).elim
        · exact (h2 h).elim
        · exact (h3 h).elim
        · exact h
      by_cases hd : ∃ d, C5C2 G c d ∧ G.Adj u d
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h4, hd⟩,
          by simp only [col, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                        ite_eq_right h3, ite_eq_left hd]⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hd,
          by simp only [col, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
                        ite_eq_right h3, ite_eq_right hd]⟩))))))
  refine ⟨col, ?_, ?_⟩
  · intro u hu
    rcases hcases u hu with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
    rw [e] <;> omega
  · intro u w hu hw huw heq
    rcases hcases u hu with ⟨hu0, eu⟩ | ⟨hu1, eu⟩ | ⟨hu2, eu⟩ | ⟨hu3, hna, eu⟩ | ⟨hu3, hnb, eu⟩ | ⟨hu3s, eu⟩ | ⟨hu4, hnd, eu⟩ | ⟨hu4s, eu⟩ <;>
    rcases hcases w hw with ⟨hw0, ew⟩ | ⟨hw1, ew⟩ | ⟨hw2, ew⟩ | ⟨hw3, hna', ew⟩ | ⟨hw3, hnb', ew⟩ | ⟨hw3s, ew⟩ | ⟨hw4, hnd', ew⟩ | ⟨hw4s, ew⟩ <;>
    rw [eu, ew] at heq <;>
    first
      | omega
      | exact hC0_ind u w hu0 hw0 huw
      | exact hC1_ind u w hu1 hw1 huw
      | exact hC2_ind u w hu2 hw2 huw
      | exact hP3_ind u w hu3 hw3 huw
      | exact hP3_ind u w hu3s.1 hw3s.1 huw
      | exact hP4_ind u w hu4 hw4 huw
      | exact hP4_ind u w hu4s.1 hw4s.1 huw
      | exact hna' ⟨u, hu0, G.symm huw⟩
      | exact hna ⟨w, hw0, huw⟩
      | exact hnb' ⟨u, hu1, G.symm huw⟩
      | exact hnb ⟨w, hw1, huw⟩
      | exact hnd' ⟨u, hu2, G.symm huw⟩
      | exact hnd ⟨w, hw2, huw⟩
      | exact hno u w hu3s hw4s huw
      | exact hno w u hw3s hu4s (G.symm huw)

/-- **Theorem 5B Corollary (`#100`):** If `G ∈ F` has ANY `C_5` with `E(P_3^*, P_4^*) = ∅`,
then `G` is 6-colorable (`χ(G) ≤ 6`). -/
theorem dynamic_P3Star_P4Star_in_F_6colorable {G : Graph V} (hF : InClassF G) {c : Fin 5 → V}
    (hc : IsC5 G c)
    (hno : ∀ x y, P3Star G c x → P4Star G c y → ¬ G.Adj x y) :
    Colorable G 6 :=
  colorable_union_compl (dynamic_P3Star_P4Star_4colorable hF.1 hc hno)
    (inClassF_rest_bipartite hF ⟨by omega, isC5_iff_isClosedWalk5.1 hc⟩)

/-! ## Theorem 7 (`#100` / `#101`): Arbitrary Twin-Blowup & False-Twin Closure of `F` -/

/-- Pullback / lexicographic twin blowup along any map `π : W → V`:
`Adj a b ↔ G.Adj (π a) (π b)` (every fibre `π⁻¹(v)` is an independent set of false twins). -/
def PullbackGraph {W : Type v} (G : Graph V) (π : W → V) : Graph W where
  Adj a b := G.Adj (π a) (π b)
  symm := fun h => G.symm h
  loopless := fun a => G.loopless (π a)

theorem pullback_triangleFree {W : Type v} {G : Graph V} (π : W → V) (htf : TriangleFree G) :
    TriangleFree (PullbackGraph G π) :=
  fun a b c hab hbc hac => htf (π a) (π b) (π c) hab hbc hac

theorem pullback_colorable {W : Type v} {G : Graph V} (π : W → V) {k : Nat} (hc : Colorable G k) :
    Colorable (PullbackGraph G π) k := by
  obtain ⟨f, hfb, hfp⟩ := hc
  exact ⟨fun w => f (π w), fun w _ => hfb (π w) trivial,
         fun a b _ _ hab => hfp (π a) (π b) trivial trivial hab⟩

/-- **Theorem 7 (Full Blowup Form, `#100` / `#101`):**
For ANY `G ∈ F` and ANY map `π : W → V`, the twin blowup `PullbackGraph G π` stays in `F`! -/
theorem pullback_inClassF {W : Type v} {G : Graph V} (π : W → V) (hF : InClassF G) :
    InClassF (PullbackGraph G π) := by
  rw [inClassF_iff_no_anticomplete_walks] at hF ⊢
  obtain ⟨htf, hno⟩ := hF
  refine ⟨pullback_triangleFree π htf, fun L1 L2 w1 w2 hw1 hw2 hanti => ?_⟩
  let pw1 : Fin L1 → V := fun i => π (w1 i)
  let pw2 : Fin L2 → V := fun j => π (w2 j)
  have hpw1 : IsOddClosedWalk G L1 pw1 := ⟨hw1.1, hw1.2.1, fun i => hw1.2.2 i⟩
  have hpw2 : IsOddClosedWalk G L2 pw2 := ⟨hw2.1, hw2.2.1, fun j => hw2.2.2 j⟩
  apply hno L1 L2 pw1 pw2 hpw1 hpw2
  refine ⟨?_, ?_⟩
  · intro u ⟨i, hi⟩ ⟨j, hj⟩
    -- π(w1 i) = π(w2 j); use w2's next vertex w2 (j + 1) to get an edge from w1 i to w2 (j + 1)!
    let jNext : Fin L2 := ⟨(j.val + 1) % L2, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
    have hadj2 : G.Adj (π (w2 j)) (π (w2 jNext)) := hw2.2.2 j
    have heq : π (w1 i) = π (w2 j) := hi.symm.trans hj
    rw [← heq] at hadj2
    exact hanti.2 (w1 i) (w2 jNext) ⟨i, rfl⟩ ⟨jNext, rfl⟩ hadj2
  · intro u v ⟨i, hi⟩ ⟨j, hj⟩ hadj
    rw [hi, hj] at hadj
    exact hanti.2 (w1 i) (w2 j) ⟨i, rfl⟩ ⟨j, rfl⟩ hadj

/-- Single false-twin insertion at `w : V` (`none` = fresh twin of `w`). -/
def FalseTwin (G : Graph V) (w : V) : Graph (Option V) :=
  PullbackGraph G (fun o => o.getD w)

/-- **Theorem 7 (Single False-Twin Corollary, `#100`):**
Adding a false twin of any vertex `w` preserves `TriangleFree`, `InClassF`, and exact `Colorable G k`. -/
theorem falseTwin_closure {G : Graph V} (w : V) :
    (TriangleFree G → TriangleFree (FalseTwin G w)) ∧
    (InClassF G → InClassF (FalseTwin G w)) ∧
    (∀ k, Colorable (FalseTwin G w) k ↔ Colorable G k) := by
  refine ⟨pullback_triangleFree _, pullback_inClassF _, fun k => ⟨?_, pullback_colorable _⟩⟩
  intro ⟨f, hfb, hfp⟩
  exact ⟨fun u => f (some u), fun u _ => hfb (some u) trivial,
         fun a b _ _ hab => hfp (some a) (some b) trivial trivial hab⟩

/-! ## Theorem 5A (`#100`): Girth-`≥ 5` Five-Colorability & `C_4`-Forcing for `χ ≥ 6` in `F` -/

/-- `G` contains no simple 4-cycle. -/
def C4Free (G : Graph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

/-- Girth at least 5: both `C_3`-free and `C_4`-free. -/
def GirthGe5 (G : Graph V) : Prop := TriangleFree G ∧ C4Free G

/-- Helper: cyclic arc walk along `c : Fin L → V` of length `d` starting at `a` (going forward). -/
private theorem c_fwd_walk {G : Graph V} {L : Nat} {c : Fin L → V} (hc : IsClosedWalk G L c)
    (a : Fin L) : ∀ d : Nat,
      ∃ p : Fin (d + 1) → V,
        p ⟨0, Nat.zero_lt_succ d⟩ = c a ∧
        p ⟨d, Nat.lt_succ_self d⟩ = c ⟨(a.val + d) % L, Nat.mod_lt _ hc.1⟩ ∧
        ∀ t (ht : t + 1 ≤ d), G.Adj (p ⟨t, by omega⟩) (p ⟨t + 1, by omega⟩) := by
  intro d
  refine ⟨fun t => c ⟨(a.val + t.val) % L, Nat.mod_lt _ hc.1⟩, ?_, rfl, ?_⟩
  · simp only [Nat.add_zero]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt a.isLt
  · intro t ht
    have hstep := hc.2 ⟨(a.val + t) % L, Nat.mod_lt _ hc.1⟩
    have hmod : ((a.val + t) % L + 1) % L = (a.val + (t + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hfin : (⟨((a.val + t) % L + 1) % L, Nat.mod_lt _ hc.1⟩ : Fin L) =
        ⟨(a.val + (t + 1)) % L, Nat.mod_lt _ hc.1⟩ := Fin.ext hmod
    rw [hfin] at hstep
    exact hstep

/-- Build a closed walk of length `d + 2` from `u ~ c a`, `u ~ c b` and an arc of length `d`
from `a` to `b` (`(a + d) % L = b`). -/
private theorem oddWalk_from_two_nbrs {G : Graph V} {L d : Nat} {c : Fin L → V}
    (hc : IsClosedWalk G L c) {u : V} {a b : Fin L}
    (ha : G.Adj u (c a)) (hb : G.Adj u (c b))
    (harc : (a.val + d) % L = b.val) (hdodd : d % 2 = 1) :
    ∃ w : Fin (d + 2) → V, IsOddClosedWalk G (d + 2) w := by
  obtain ⟨p, hp0, hpd, hpadj⟩ := c_fwd_walk hc a d
  have hpb : p ⟨d, Nat.lt_succ_self d⟩ = c b := by
    rw [hpd]; congr 1; apply Fin.ext; exact harc
  let w : Fin (d + 2) → V := fun t =>
    if ht : t.val ≤ d then p ⟨t.val, by omega⟩ else u
  refine ⟨w, by omega, by omega, fun t => ?_⟩
  by_cases h1 : t.val < d
  · have ht1 : t.val ≤ d := by omega
    have hmod : (t.val + 1) % (d + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
    have ht2 : t.val + 1 ≤ d := by omega
    simp only [w, ht1, dite_true, hmod, ht2]
    exact hpadj t.val (by omega)
  · by_cases h2 : t.val = d
    · have hmod : (d + 1) % (d + 2) = d + 1 := Nat.mod_eq_of_lt (by omega)
      have hnd : ¬ (d + 1 ≤ d) := by omega
      simp only [w, h2, Nat.le_refl, dite_true, hmod, hnd, dite_false]
      rw [hpb]; exact G.symm hb
    · have htlast : t.val = d + 1 := by omega
      have hnd : ¬ (d + 1 ≤ d) := by omega
      have hmod : (d + 1 + 1) % (d + 2) = 0 := Nat.mod_self (d + 2)
      simp only [w, htlast, hnd, dite_false, hmod, Nat.zero_le, dite_true]
      rw [hp0]; exact ha

/-- Build a closed walk of length `d + 3` from `x ~ y`, `x ~ c a`, `y ~ c b` and an even arc
of length `d` from `a` to `b` (`(a + d) % L = b`). -/
private theorem oddWalk_from_edge_nbrs {G : Graph V} {L d : Nat} {c : Fin L → V}
    (hc : IsClosedWalk G L c) {x y : V} {a b : Fin L}
    (hxy : G.Adj x y) (ha : G.Adj x (c a)) (hb : G.Adj y (c b))
    (harc : (a.val + d) % L = b.val) (hdeven : d % 2 = 0) :
    ∃ w : Fin (d + 3) → V, IsOddClosedWalk G (d + 3) w := by
  obtain ⟨p, hp0, hpd, hpadj⟩ := c_fwd_walk hc a d
  have hpb : p ⟨d, Nat.lt_succ_self d⟩ = c b := by
    rw [hpd]; congr 1; apply Fin.ext; exact harc
  let w : Fin (d + 3) → V := fun t =>
    if ht : t.val ≤ d then p ⟨t.val, by omega⟩
    else if t.val = d + 1 then y else x
  refine ⟨w, by omega, by omega, fun t => ?_⟩
  by_cases h1 : t.val < d
  · have ht1 : t.val ≤ d := by omega
    have hmod : (t.val + 1) % (d + 3) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
    have ht2 : t.val + 1 ≤ d := by omega
    simp only [w, ht1, dite_true, hmod, ht2]
    exact hpadj t.val (by omega)
  · by_cases h2 : t.val = d
    · have hmod : (d + 1) % (d + 3) = d + 1 := Nat.mod_eq_of_lt (by omega)
      have hnd : ¬ (d + 1 ≤ d) := by omega
      simp only [w, h2, Nat.le_refl, dite_true, hmod, hnd, dite_false, ↓reduceIte]
      rw [hpb]; exact G.symm hb
    · by_cases h3 : t.val = d + 1
      · have hnd : ¬ (d + 1 ≤ d) := by omega
        have hmod : (d + 1 + 1) % (d + 3) = d + 2 := Nat.mod_eq_of_lt (by omega)
        have hnd2 : ¬ (d + 2 ≤ d) := by omega
        have hne2 : ¬ (d + 2 = d + 1) := by omega
        simp only [w, h3, hnd, dite_false, ↓reduceIte, hmod, hnd2, hne2]
        exact G.symm hxy
      · have htlast : t.val = d + 2 := by omega
        have hnd : ¬ (d + 2 ≤ d) := by omega
        have hne : ¬ (d + 2 = d + 1) := by omega
        have hmod : (d + 2 + 1) % (d + 3) = 0 := Nat.mod_self (d + 3)
        simp only [w, htlast, hnd, hne, dite_false, ↓reduceIte, hmod, Nat.zero_le, dite_true]
        rw [hp0]; exact ha

/-- Shortest odd closed walk `c` of length `L` is injective and chordless (induced). -/
private theorem shortest_odd_walk_injective {G : Graph V} {L : Nat} {c : Fin L → V}
    (hodd : L % 2 = 1) (hg : OddGirthAtLeast G L) (hc : IsClosedWalk G L c) :
    ∀ a b : Fin L, c a = c b → a = b := by
  intro a b hab
  apply Classical.byContradiction
  intro hne
  have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
  -- Two arc lengths d1, d2 summing to L with 1 ≤ d1, d2 < L; one is odd!
  let d1 := (b.val + L - a.val) % L
  let d2 := L - d1
  have hd1_pos : 0 < d1 := by
    have : d1 = if a.val < b.val then b.val - a.val else b.val + L - a.val := by
      dsimp only [d1]
      by_cases hlt : a.val < b.val
      · rw [ite_eq_left hlt, show b.val + L - a.val = (b.val - a.val) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right hlt, Nat.mod_eq_of_lt (by omega)]
    split at this <;> omega
  have hd1_lt : d1 < L := Nat.mod_lt _ hc.1
  have harc1 : (a.val + d1) % L = b.val := by
    have : (a.val + (b.val + L - a.val)) % L = b.val := by
      rw [show a.val + (b.val + L - a.val) = b.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact this
  have harc2 : (b.val + d2) % L = a.val := by
    have h1 : (b.val + d2) % L = (a.val + L) % L := by
      have : (a.val + d1) % L = b.val := harc1
      have hsum : (a.val + d1 + d2) % L = (b.val + d2) % L :=
        calc (a.val + d1 + d2) % L
            = ((a.val + d1) % L + d2 % L) % L := Nat.add_mod _ _ _
          _ = (b.val % L + d2 % L) % L := by rw [this, Nat.mod_eq_of_lt b.isLt]
          _ = (b.val + d2) % L := (Nat.add_mod _ _ _).symm
      rw [show a.val + d1 + d2 = a.val + L by omega] at hsum
      exact hsum.symm
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  -- Build shorter odd closed walk from whichever of d1, d2 is odd
  have mk_short : ∀ (s t : Fin L) (d : Nat), c s = c t → 0 < d → d < L → d % 2 = 1 →
      (s.val + d) % L = t.val → False := by
    intro s t d hst hd0 hdL hdodd hsd
    obtain ⟨p, hp0, hpd, hpadj⟩ := c_fwd_walk hc s d
    have hpt : p ⟨d, Nat.lt_succ_self d⟩ = c s := by
      rw [hpd, show (⟨(s.val + d) % L, _⟩ : Fin L) = t from Fin.ext hsd, ← hst]
    let w : Fin d → V := fun i => p ⟨i.val, by omega⟩
    have hw : IsOddClosedWalk G d w := by
      refine ⟨hdodd, hd0, fun i => ?_⟩
      by_cases hi : i.val + 1 < d
      · have hmod : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt hi
        have hfin : (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨i.val + 1, hi⟩ :=
          Fin.ext hmod
        rw [hfin]; exact hpadj i.val (by omega)
      · have hil : i.val + 1 = d := by omega
        have hmod : (i.val + 1) % d = 0 := by rw [hil]; exact Nat.mod_self d
        have hfin : (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, hd0⟩ :=
          Fin.ext hmod
        rw [hfin]
        have hlast := hpadj i.val (by omega)
        have hfd : (⟨i.val + 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hil
        rw [hfd, hpt, ← hp0] at hlast
        exact hlast
    have hge := hg d w hw
    omega
  by_cases hd1o : d1 % 2 = 1
  · exact mk_short a b d1 hab hd1_pos hd1_lt hd1o harc1
  · exact mk_short b a d2 hab.symm (by omega) (by omega) (by omega) harc2

/-- Shortest odd cycle has no chords: `c a ~ c b` forces `(b - a) mod L ∈ {1, L - 1}`. -/
private theorem shortest_odd_walk_induced {G : Graph V} {L : Nat} {c : Fin L → V}
    (hodd : L % 2 = 1) (hg : OddGirthAtLeast G L) (hc : IsClosedWalk G L c) :
    ∀ a b : Fin L, G.Adj (c a) (c b) →
      (b.val + L - a.val) % L = 1 ∨ (a.val + L - b.val) % L = 1 := by
  intro a b hab
  have hne : a ≠ b := fun h => G.loopless _ (h ▸ hab)
  let d1 := (b.val + L - a.val) % L
  let d2 := L - d1
  have hd1_pos : 0 < d1 := by
    have : a.val ≠ b.val := fun h => hne (Fin.ext h)
    by_cases hlt : a.val < b.val
    · have : d1 = b.val - a.val := by
        dsimp only [d1]
        rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : d1 = b.val + L - a.val := by dsimp only [d1]; exact Nat.mod_eq_of_lt (by omega)
      omega
  have hd1_lt : d1 < L := Nat.mod_lt _ hc.1
  have harc1 : (a.val + d1) % L = b.val := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a.val + (b.val + L - a.val) = b.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  have harc2 : (b.val + d2) % L = a.val := by
    have hsum : (a.val + d1 + d2) % L = (b.val + d2) % L :=
      calc (a.val + d1 + d2) % L
          = ((a.val + d1) % L + d2 % L) % L := Nat.add_mod _ _ _
        _ = (b.val % L + d2 % L) % L := by rw [harc1, Nat.mod_eq_of_lt b.isLt]
        _ = (b.val + d2) % L := (Nat.add_mod _ _ _).symm
    rw [show a.val + d1 + d2 = a.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt] at hsum
    exact hsum.symm
  have hd2_eq : d2 = (a.val + L - b.val) % L := by
    have hlt1 : (b.val + d2) % L = a.val := harc2
    by_cases hlt : b.val < a.val
    · have : (a.val + L - b.val) % L = a.val - b.val := by
        rw [show a.val + L - b.val = (a.val - b.val) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h1 : d1 = b.val + L - a.val := by dsimp only [d1]; exact Nat.mod_eq_of_lt (by omega)
      omega
    · have : (a.val + L - b.val) % L = a.val + L - b.val := Nat.mod_eq_of_lt (by omega)
      have h1 : d1 = b.val - a.val := by
        dsimp only [d1]
        rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  -- If neither d1 = 1 nor d2 = 1, the even arc + chord gives odd closed walk of length d_even + 1 ≤ L - 2 < L!
  by_cases h1 : d1 = 1
  · exact Or.inl h1
  by_cases h2 : d2 = 1
  · exact Or.inr (hd2_eq.symm.trans h2)
  exfalso
  have mk_chord_walk : ∀ (s t : Fin L) (d : Nat), G.Adj (c t) (c s) → 2 ≤ d → d + 1 < L →
      d % 2 = 0 → (s.val + d) % L = t.val → False := by
    intro s t d hts hd2 hdL hdeven hsd
    obtain ⟨p, hp0, hpd, hpadj⟩ := c_fwd_walk hc s d
    have hpt : p ⟨d, Nat.lt_succ_self d⟩ = c t := by
      rw [hpd]; congr 1; apply Fin.ext; exact hsd
    let w : Fin (d + 1) → V := fun i => p i
    have hw : IsOddClosedWalk G (d + 1) w := by
      refine ⟨by omega, by omega, fun i => ?_⟩
      by_cases hi : i.val < d
      · have hmod : (i.val + 1) % (d + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (d + 1)) =
            ⟨i.val + 1, by omega⟩ := Fin.ext hmod
        rw [hfin]; exact hpadj i.val (by omega)
      · have hil : i.val = d := by omega
        have hmod : (i.val + 1) % (d + 1) = 0 := by rw [hil]; exact Nat.mod_self (d + 1)
        have hfin : (⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (d + 1)) =
            ⟨0, by omega⟩ := Fin.ext hmod
        have hfd : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hil
        rw [hfin, hfd]; simp only [w]; rw [hpt, hp0]; exact hts
    have hge := hg (d + 1) w hw
    omega
  by_cases hd1e : d1 % 2 = 0
  · exact mk_chord_walk a b d1 (G.symm hab) (by omega) (by omega) hd1e harc1
  · exact mk_chord_walk b a d2 hab (by omega) (by omega) (by omega) harc2

/-- **Lemma 5A-core (`#100`):** In ANY `{C_3, C_4}`-free graph `G` with shortest odd cycle `C`
of odd length `L ≥ 5`, `G[N[C]]` is 3-colorable. -/
theorem girth_ge5_nbhd_3colorable {G : Graph V} (hg5 : GirthGe5 G) {L : Nat} (hodd : L % 2 = 1)
    (hL5 : 5 ≤ L) (hg : OddGirthAtLeast G L) {c : Fin L → V} (hc : IsClosedWalk G L c) :
    ColorableOn G (ClosedNbhd G (WalkSet c)) 3 := by
  obtain ⟨htf, hc4⟩ := hg5
  have hinj := shortest_odd_walk_injective hodd hg hc
  have hind := shortest_odd_walk_induced hodd hg hc
  -- Step 1: Unique cycle anchor (D = ∅) for every u ∈ N(C) \ C
  have huniq : ∀ u, ¬ WalkSet c u → ∀ a b : Fin L, G.Adj u (c a) → G.Adj u (c b) → a = b := by
    intro u huC a b ha hb
    apply Classical.byContradiction
    intro hne
    have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
    let d1 := (b.val + L - a.val) % L
    let d2 := L - d1
    have hd1_pos : 0 < d1 := by
      by_cases hlt : a.val < b.val
      · have : d1 = b.val - a.val := by
          dsimp only [d1]
          rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : d1 = b.val + L - a.val := by dsimp only [d1]; exact Nat.mod_eq_of_lt (by omega)
        omega
    have hd1_lt : d1 < L := Nat.mod_lt _ hc.1
    have harc1 : (a.val + d1) % L = b.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a.val + (b.val + L - a.val) = b.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have harc2 : (b.val + d2) % L = a.val := by
      have hsum : (a.val + d1 + d2) % L = (b.val + d2) % L :=
        calc (a.val + d1 + d2) % L
            = ((a.val + d1) % L + d2 % L) % L := Nat.add_mod _ _ _
          _ = (b.val % L + d2 % L) % L := by rw [harc1, Nat.mod_eq_of_lt b.isLt]
          _ = (b.val + d2) % L := (Nat.add_mod _ _ _).symm
      rw [show a.val + d1 + d2 = a.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt] at hsum
      exact hsum.symm
    -- Rule out d = 1 (triangle) and d = 2 (C4)
    have no_dist1 : ∀ (s t : Fin L), G.Adj u (c s) → G.Adj u (c t) → (s.val + 1) % L = t.val → False := by
      intro s t hs ht h1
      have hst : G.Adj (c s) (c t) := by
        have hstep := hc.2 s
        have hfin : (⟨(s.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = t := Fin.ext h1
        rw [hfin] at hstep; exact hstep
      exact htf u (c s) (c t) hs hst ht
    have no_dist2 : ∀ (s t : Fin L), s ≠ t → G.Adj u (c s) → G.Adj u (c t) →
        (s.val + 2) % L = t.val → False := by
      intro s t hst hs ht h2
      let m : Fin L := ⟨(s.val + 1) % L, Nat.mod_lt _ hc.1⟩
      have hsm : G.Adj (c s) (c m) := hc.2 s
      have hmt : G.Adj (c m) (c t) := by
        have hstep := hc.2 m
        have hm2 : ((s.val + 1) % L + 1) % L = t.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s.val + 1 + 1 = s.val + 2 by omega]; exact h2
        have hfin : (⟨(m.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = t := Fin.ext hm2
        rw [hfin] at hstep; exact hstep
      exact hc4 u (c s) (c m) (c t) (fun e => huC ⟨m, e⟩) (fun e => hst (hinj s t e))
        hs hsm hmt (G.symm ht)
    by_cases h1 : d1 = 1
    · exact no_dist1 a b ha hb (h1 ▸ harc1)
    by_cases h2 : d1 = 2
    · exact no_dist2 a b hne ha hb (h2 ▸ harc1)
    by_cases h1' : d2 = 1
    · exact no_dist1 b a hb ha (h1' ▸ harc2)
    by_cases h2' : d2 = 2
    · exact no_dist2 b a (fun e => hne e.symm) hb ha (h2' ▸ harc2)
    -- Now both d1 ≥ 3 and d2 ≥ 3; whichever is odd has d ≤ L - 3, so d + 2 ≤ L - 1 < L!
    by_cases hd1o : d1 % 2 = 1
    · obtain ⟨w, hw⟩ := oddWalk_from_two_nbrs hc ha hb harc1 hd1o
      have hge := hg (d1 + 2) w hw; omega
    · obtain ⟨w, hw⟩ := oddWalk_from_two_nbrs hc hb ha harc2 (by omega)
      have hge := hg (d2 + 2) w hw; omega
  -- Step 2: Allowed private-neighbor distances
  have hdist : ∀ x y, ¬ WalkSet c x → ¬ WalkSet c y → G.Adj x y →
      ∀ a b : Fin L, G.Adj x (c a) → G.Adj y (c b) →
        (L = 5 ∧ ((b.val + 5 - a.val) % 5 = 2 ∨ (a.val + 5 - b.val) % 5 = 2)) ∨
        (7 ≤ L ∧ ((b.val + L - a.val) % L = 3 ∨ (a.val + L - b.val) % L = 3)) := by
    intro x y hxC hyC hxy a b ha hb
    have hne : a ≠ b := by
      intro h; subst h; exact htf x y (c a) hxy hb ha
    let d1 := (b.val + L - a.val) % L
    let d2 := L - d1
    have hd1_pos : 0 < d1 := by
      have : a.val ≠ b.val := fun h => hne (Fin.ext h)
      by_cases hlt : a.val < b.val
      · have : d1 = b.val - a.val := by
          dsimp only [d1]
          rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : d1 = b.val + L - a.val := by dsimp only [d1]; exact Nat.mod_eq_of_lt (by omega)
        omega
    have hd1_lt : d1 < L := Nat.mod_lt _ hc.1
    have harc1 : (a.val + d1) % L = b.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a.val + (b.val + L - a.val) = b.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have harc2 : (b.val + d2) % L = a.val := by
      have hsum : (a.val + d1 + d2) % L = (b.val + d2) % L :=
        calc (a.val + d1 + d2) % L
            = ((a.val + d1) % L + d2 % L) % L := Nat.add_mod _ _ _
          _ = (b.val % L + d2 % L) % L := by rw [harc1, Nat.mod_eq_of_lt b.isLt]
          _ = (b.val + d2) % L := (Nat.add_mod _ _ _).symm
      rw [show a.val + d1 + d2 = a.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt] at hsum
      exact hsum.symm
    have hd2_eq : d2 = (a.val + L - b.val) % L := by
      by_cases hlt : b.val < a.val
      · have : (a.val + L - b.val) % L = a.val - b.val := by
          rw [show a.val + L - b.val = (a.val - b.val) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h1 : d1 = b.val + L - a.val := by dsimp only [d1]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have : (a.val + L - b.val) % L = a.val + L - b.val := Nat.mod_eq_of_lt (by omega)
        have h1 : d1 = b.val - a.val := by
          dsimp only [d1]
          rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    -- Rule out d = 1 (C4: c s - x - y - c t - c s)
    have no_d1 : ∀ (s t : Fin L) (p q : V), ¬ WalkSet c p → ¬ WalkSet c q →
        G.Adj p q → G.Adj p (c s) → G.Adj q (c t) → (s.val + 1) % L = t.val → False := by
      intro s t p q hpC hqC hpq hps hqt h1
      have hst : G.Adj (c s) (c t) := by
        have hstep := hc.2 s
        have hfin : (⟨(s.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = t := Fin.ext h1
        rw [hfin] at hstep; exact hstep
      exact hc4 p q (c t) (c s) (fun e => hpC ⟨t, e⟩) (fun e => hqC ⟨s, e⟩) hpq hqt (G.symm hst) (G.symm hps)
    have hd1_ne1 : d1 ≠ 1 := fun h => no_d1 a b x y hxC hyC hxy ha hb (h ▸ harc1)
    have hd2_ne1 : d2 ≠ 1 := fun h => no_d1 b a y x hyC hxC (G.symm hxy) hb ha (h ▸ harc2)
    -- Even arc + 3-edge path gives odd closed walk of length d_even + 3 ≥ L
    have heven_ge : (d1 % 2 = 0 → L ≤ d1 + 3) ∧ (d2 % 2 = 0 → L ≤ d2 + 3) := by
      constructor
      · intro hde
        obtain ⟨w, hw⟩ := oddWalk_from_edge_nbrs hc hxy ha hb harc1 hde
        exact hg (d1 + 3) w hw
      · intro hde
        obtain ⟨w, hw⟩ := oddWalk_from_edge_nbrs hc (G.symm hxy) hb ha harc2 hde
        exact hg (d2 + 3) w hw
    by_cases h5 : L = 5
    · refine Or.inl ⟨h5, ?_⟩
      subst h5; omega
    · refine Or.inr ⟨by omega, ?_⟩
      rw [← hd2_eq]; omega
  -- Step 3: Explicit 3-coloring using cycle anchor `anc : V → Fin L`
  have hanc_ex : ∀ u, ClosedNbhd G (WalkSet c) u → ∃ i : Fin L, u = c i ∨ G.Adj u (c i) := by
    rintro u (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, hadj⟩)
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr hadj⟩
  let colC : Fin L → Nat := fun i =>
    if L = 5 then
      if i.val = 0 then 1
      else if i.val = 1 then 2
      else if i.val = 2 then 0
      else if i.val = 3 then 2
      else 0
    else
      if i.val + 4 ≤ L then (if i.val % 2 = 0 then 2 else 1)
      else if i.val + 3 = L then 0
      else if i.val + 2 = L then 1
      else 0
  let colP : Fin L → Nat := fun i =>
    if L = 5 then
      if i.val = 0 then 0
      else if i.val = 1 then 0
      else if i.val = 2 then 1
      else if i.val = 3 then 1
      else 2
    else
      if i.val + 4 ≤ L then (if i.val % 2 = 0 then 1 else 0)
      else 2
  let col : V → Nat := fun u =>
    @dite _ (ClosedNbhd G (WalkSet c) u) (Classical.propDecidable _)
      (fun hu =>
        @dite _ (WalkSet c u) (Classical.propDecidable _)
          (fun hC => colC (Classical.choose hC))
          (fun _ => colP (Classical.choose (hanc_ex u hu))))
      (fun _ => 0)
  have hcol_onC : ∀ i : Fin L, col (c i) = colC i := by
    intro i
    have hnb : ClosedNbhd G (WalkSet c) (c i) := Or.inl ⟨i, rfl⟩
    have hC : WalkSet c (c i) := ⟨i, rfl⟩
    simp only [col, hnb, hC, dite_true]
    exact congrArg colC (hinj _ _ (Classical.choose_spec hC)).symm
  have hcol_outC : ∀ u (hu : ClosedNbhd G (WalkSet c) u) (hnc : ¬ WalkSet c u) (i : Fin L),
      G.Adj u (c i) → col u = colP i := by
    intro u hu hnc i hi
    simp only [col, hu, hnc, dite_true, dite_false]
    have hsp := Classical.choose_spec (hanc_ex u hu)
    rcases hsp with hOn | hadj
    · exact (hnc ⟨_, hOn⟩).elim
    · exact congrArg colP (huniq u hnc _ i hadj hi)
  have hcolC_lt : ∀ i : Fin L, colC i < 3 := by
    intro i; simp only [colC]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
  have hcolP_lt : ∀ i : Fin L, colP i < 3 := by
    intro i; simp only [colP]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
  have hcolC_adj : ∀ a b : Fin L, (b.val + L - a.val) % L = 1 → colC a ≠ colC b := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    have hneab : a.val ≠ b.val := by
      intro h; rw [h, Nat.add_sub_cancel_left, Nat.mod_self] at hab; omega
    by_cases h5 : L = 5
    · subst h5
      simp only [colC, ↓reduceIte]
      repeat (first | split | omega)
    · simp only [colC, ite_eq_right h5]
      have hba : (a.val + 1 < L ∧ b.val = a.val + 1) ∨ (a.val + 1 = L ∧ b.val = 0) := by
        by_cases hlt : a.val < b.val
        · have : (b.val + L - a.val) % L = b.val - a.val := by
            rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (b.val + L - a.val) % L = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
          omega
      rcases hba with ⟨_, hbeq⟩ | ⟨halast, hb0⟩
      · rw [hbeq]
        split <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · rw [hb0]
        have h0lt : 0 + 4 ≤ L := by omega
        have hna : ¬ (a.val + 4 ≤ L) := by omega
        have hna3 : ¬ (a.val + 3 = L) := by omega
        have hna2 : ¬ (a.val + 2 = L) := by omega
        simp only [hna, hna3, hna2, h0lt, ↓reduceIte, Nat.zero_mod]
        omega
  have hcolCP_ne : ∀ i : Fin L, colC i ≠ colP i := by
    intro i; have hi := i.isLt
    by_cases h5 : L = 5
    · subst h5; simp only [colC, colP, ↓reduceIte]
      repeat (first | split | omega)
    · simp only [colC, colP, ite_eq_right h5]
      split <;> (try split) <;> (try split) <;> omega
  have hcolP_d2 : L = 5 → ∀ a b : Fin L, (b.val + 5 - a.val) % 5 = 2 → colP a ≠ colP b := by
    intro h5; subst h5; intro a b hab
    have ha := a.isLt; have hb := b.isLt
    simp only [colP, ↓reduceIte]
    repeat (first | split | omega)
  have hcolP_d3 : 7 ≤ L → ∀ a b : Fin L, (b.val + L - a.val) % L = 3 → colP a ≠ colP b := by
    intro h7 a b hab
    have ha := a.isLt; have hb := b.isLt
    have hneab : a.val ≠ b.val := by
      intro h; rw [h, Nat.add_sub_cancel_left, Nat.mod_self] at hab; omega
    have hne5 : L ≠ 5 := by omega
    simp only [colP, ite_eq_right hne5]
    have hba : (a.val + 3 < L ∧ b.val = a.val + 3) ∨ (L ≤ a.val + 3 ∧ b.val = a.val + 3 - L) := by
      by_cases hlt : a.val < b.val
      · have : (b.val + L - a.val) % L = b.val - a.val := by
          rw [show b.val + L - a.val = (b.val - a.val) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (b.val + L - a.val) % L = b.val + L - a.val := Nat.mod_eq_of_lt (by omega)
        omega
    rcases hba with ⟨_, hbeq⟩ | ⟨hge, hbeq⟩
    · rw [hbeq]
      split <;> split <;> (try split) <;> (try split) <;> omega
    · rw [hbeq]
      have hna : ¬ (a.val + 4 ≤ L) := by omega
      have hblt : (a.val + 3 - L) + 4 ≤ L := by omega
      simp only [hna, hblt, ↓reduceIte]
      split <;> omega
  -- Final verification of `col` on `ClosedNbhd G (WalkSet c)`
  refine ⟨col, ?_, ?_⟩
  · intro u hu
    by_cases hC : WalkSet c u
    · obtain ⟨i, rfl⟩ := hC; rw [hcol_onC i]; exact hcolC_lt i
    · obtain ⟨i, hi⟩ := hanc_ex u hu
      rcases hi with hOn | hadj
      · exact (hC ⟨i, hOn⟩).elim
      · rw [hcol_outC u hu hC i hadj]; exact hcolP_lt i
  · intro u w hu hw huw
    by_cases huC : WalkSet c u <;> by_cases hwC : WalkSet c w
    · obtain ⟨a, rfl⟩ := huC; obtain ⟨b, rfl⟩ := hwC
      rw [hcol_onC a, hcol_onC b]
      rcases hind a b huw with h1 | h1
      · exact hcolC_adj a b h1
      · exact (hcolC_adj b a h1).symm
    · obtain ⟨a, rfl⟩ := huC
      rw [hcol_onC a, hcol_outC w hw hwC a (G.symm huw)]
      exact hcolCP_ne a
    · obtain ⟨b, rfl⟩ := hwC
      rw [hcol_outC u hu huC b huw, hcol_onC b]
      exact (hcolCP_ne b).symm
    · obtain ⟨a, ha⟩ := hanc_ex u hu
      obtain ⟨b, hb⟩ := hanc_ex w hw
      rcases ha with hOn | ha
      · exact (huC ⟨a, hOn⟩).elim
      rcases hb with hOn | hb
      · exact (hwC ⟨b, hOn⟩).elim
      rw [hcol_outC u hu huC a ha, hcol_outC w hw hwC b hb]
      rcases hdist u w huC hwC huw a b ha hb with ⟨h5, h2 | h2⟩ | ⟨h7, h3 | h3⟩
      · exact hcolP_d2 h5 a b h2
      · exact (hcolP_d2 h5 b a h2).symm
      · exact hcolP_d3 h7 a b h3
      · exact (hcolP_d3 h7 b a h3).symm

/-- **Theorem 5A (`#100`, Girth-`≥ 5` Five-Colorability in `F`):**
Every `{C_3, C_4}`-free graph `G ∈ F` is 5-colorable (`χ(G) ≤ 5`). -/
theorem girth_ge5_in_F_five_colorable {G : Graph V} (hF : InClassF G) (hg5 : GirthGe5 G) :
    Colorable G 5 := by
  by_cases hbip : Colorable G 2
  · exact colorable_mono (by omega) hbip
  · obtain ⟨L, hodd, hg, c, hc⟩ := exists_shortest_odd_walk_of_not_2colorable hbip
    have hL3 : 3 ≤ L := isOddClosedWalk_ge_three ⟨hodd, hc⟩
    have hLne3 : L ≠ 3 := by
      intro h3; subst h3
      have h01 := hc.2 ⟨0, by omega⟩
      have h12 := hc.2 ⟨1, by omega⟩
      have h20 := hc.2 ⟨2, by omega⟩
      exact hg5.1 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) h01 h12 (G.symm h20)
    have hL5 : 5 ≤ L := by omega
    exact colorable_union_compl
      (girth_ge5_nbhd_3colorable hg5 hodd hL5 hg hc)
      (inClassF_rest_bipartite hF ⟨hodd, hc⟩)

/-- **Corollary (`#100`, `C_4`-Forcing for `χ ≥ 6` in `F`):**
Every graph `G ∈ F` with `χ(G) ≥ 6` (`¬ Colorable G 5`) MUST contain a `C_4`. -/
theorem chi6_in_F_forces_C4 {G : Graph V} (hF : InClassF G) (hchi6 : ¬ Colorable G 5) :
    ¬ C4Free G :=
  fun hc4 => hchi6 (girth_ge5_in_F_five_colorable hF ⟨hF.1, hc4⟩)

/-! ## Theorem 8 (`#104`): Distance-3 Odd-Cycle Collapse -/

/-- Second neighborhood `L_2(v)` of vertex `v` in `G`. -/
def DistTwo (G : Graph V) (v u : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj v u ∧ ∃ a, G.Adj v a ∧ G.Adj a u

/-- Vertex set `S` lies at distance `≥ 3` from `v`: disjoint from `{v} ∪ N(v) ∪ N_2(v)`. -/
def DistGe3 (G : Graph V) (v : V) (S : V → Prop) : Prop :=
  ∀ w, S w → w ≠ v ∧ ¬ G.Adj v w ∧ ∀ a, G.Adj v a → ¬ G.Adj a w

/-- **Theorem 8 (`#104`, Distance-3 Odd-Cycle Collapse):**
If `G ∈ F` and an odd closed walk `c` lies at distance `≥ 3` from `v`, then
`L_2(v) \ N[c]` is an independent set in `G`. -/
theorem dist3_oddCycle_collapse {G : Graph V} (hF : InClassF G) (v : V)
    {L : Nat} {c : Fin L → V} (hc : IsOddClosedWalk G L c)
    (hd3 : DistGe3 G v (WalkSet c)) :
    IndepSet G (fun u => DistTwo G v u ∧ ¬ ClosedNbhd G (WalkSet c) u) := by
  intro x y ⟨⟨_, _, a, hva, hax⟩, hxn⟩ ⟨⟨_, _, b, hvb, hby⟩, hyn⟩ hxy
  let w : Fin 5 → V := fun i =>
    match i.val with
    | 0 => v
    | 1 => a
    | 2 => x
    | 3 => y
    | _ => b
  have hw : IsOddClosedWalk G 5 w := by
    refine ⟨by omega, by omega, fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => dsimp only [w]; exact hva
    | ⟨1, _⟩ => dsimp only [w]; exact hax
    | ⟨2, _⟩ => dsimp only [w]; exact hxy
    | ⟨3, _⟩ => dsimp only [w]; exact G.symm hby
    | ⟨4, _⟩ => dsimp only [w]; exact G.symm hvb
  have hdisj : ∀ (i : Fin 5) (j : Fin L), w i ≠ c j ∧ ¬ G.Adj (w i) (c j) := by
    intro i j
    have hcj : WalkSet c (c j) := ⟨j, rfl⟩
    have ⟨hnev, hnv, hn1⟩ := hd3 (c j) hcj
    match i with
    | ⟨0, _⟩ => dsimp only [w]; exact ⟨hnev.symm, hnv⟩
    | ⟨1, _⟩ => dsimp only [w]; exact ⟨fun e => hnv (e ▸ hva), hn1 a hva⟩
    | ⟨2, _⟩ => dsimp only [w]; exact ⟨fun e => hxn (Or.inl ⟨j, e⟩), fun hadj => hxn (Or.inr ⟨c j, hcj, hadj⟩)⟩
    | ⟨3, _⟩ => dsimp only [w]; exact ⟨fun e => hyn (Or.inl ⟨j, e⟩), fun hadj => hyn (Or.inr ⟨c j, hcj, hadj⟩)⟩
    | ⟨4, _⟩ => dsimp only [w]; exact ⟨fun e => hnv (e ▸ hvb), hn1 b hvb⟩
  refine (inClassF_iff_no_anticomplete_walks.mp hF).2 5 L w c hw hc ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ ⟨j, heq⟩; exact (hdisj i j).1 heq
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hadj; exact (hdisj i j).2 hadj

end R4Erdos1111

end
