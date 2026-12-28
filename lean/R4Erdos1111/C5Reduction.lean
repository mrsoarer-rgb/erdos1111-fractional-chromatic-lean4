module

/-
  R4Erdos1111.C5Reduction  —  zero-Mathlib, Lean 4.35.0 core only.

  Structural C5 reduction used in the Erdős #1111 (F_5) attack.

  Scope note: every F_5 graph is triangle-free (`is_strict_in_F5` in
  p1_1111_lemma_sniper_c99.c, line 145, rejects non-triangle-free graphs),
  so all results below are stated for arbitrary triangle-free graphs, which
  is strictly more general.  No finiteness of the vertex type is needed.

  Main results
  * `nbhd_indep`             : in a triangle-free graph every N(x) is independent.
  * `three_nbhd_extension`   : chi(G) <= 3 + chi(G - (N(x) ∪ N(y) ∪ N(z)))  (any x y z).
  * `c5_injective`, `c5_induced` : a closed 5-walk in a triangle-free graph is an induced C5.
  * `c5_partition`           : V = C ∪ R ∪ ⋃ P_j ∪ D.
  * `doubleNb_nonadjacent`   : a double neighbour's two C-neighbours are non-adjacent
                               (indices differ by 2 mod 5).
  * `at_most_two_cycle_nbrs` : no outside vertex has 3 neighbours on C.
  * `doubleNb_dominated`     : {v_{i+2}, v_{i+3}, v_{i+4}} dominates all of D (every i).
  * `pairSet_iff`            : V(G) \ N[v_{i+2}, v_{i+3}, v_{i+4}]  =  R ∪ P_i ∪ P_{i+1}  exactly.
  * `c5_pair_reduction`      : chi(G) <= 3 + chi(G[R ∪ P_i ∪ P_{i+1}])  (every i).
  * `erdos1111_c5_reduction` : the i = 0 instance  chi(G) <= 3 + chi(G[R ∪ P_0 ∪ P_1]).

  "chi(G) <= 3 + chi(H)" is stated in its standard minimality-free form:
  for every k, H k-colourable  ==>  G (k+3)-colourable.
-/

@[expose] public section

universe u

namespace R4Erdos1111

/-- A simple graph: symmetric, loopless adjacency. -/
structure Graph (V : Type u) where
  Adj : V → V → Prop
  symm : ∀ {a b : V}, Adj a b → Adj b a
  loopless : ∀ a : V, ¬ Adj a a

variable {V : Type u}

def TriangleFree (G : Graph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c → False

/-- The induced subgraph `G[S]` admits a proper colouring with colours `0..k-1`. -/
def ColorableOn (G : Graph V) (S : V → Prop) (k : Nat) : Prop :=
  ∃ f : V → Nat, (∀ u, S u → f u < k) ∧
    ∀ u w, S u → S w → G.Adj u w → f u ≠ f w

/-- `G` admits a proper colouring with colours `0..k-1`. -/
def Colorable (G : Graph V) (k : Nat) : Prop := ColorableOn G (fun _ => True) k

theorem nbhd_indep {G : Graph V} (htf : TriangleFree G) {x u w : V}
    (hu : G.Adj x u) (hw : G.Adj x w) : ¬ G.Adj u w :=
  fun huw => htf u w x huw (G.symm hw) (G.symm hu)

theorem colorableOn_congr {G : Graph V} {S T : V → Prop} {k : Nat}
    (hST : ∀ u, S u ↔ T u) : ColorableOn G S k → ColorableOn G T k := by
  intro ⟨f, hb, hp⟩
  exact ⟨f, fun u hu => hb u ((hST u).2 hu),
    fun u w hu hw huw => hp u w ((hST u).2 hu) ((hST w).2 hw) huw⟩

theorem colorable_mono {G : Graph V} {k m : Nat} (hkm : k ≤ m) :
    Colorable G k → Colorable G m := by
  intro ⟨f, hb, hp⟩
  exact ⟨f, fun u h => Nat.lt_of_lt_of_le (hb u h) hkm, hp⟩

/-! ## Three-neighbourhood colour extension -/

/-- Colour N(x) with `k`, N(y)\N(x) with `k+1`, N(z)\(N(x)∪N(y)) with `k+2`, rest by `f`. -/
def extColor (G : Graph V) [DecidableRel G.Adj] (x y z : V) (k : Nat) (f : V → Nat)
    (u : V) : Nat :=
  if G.Adj u x then k else if G.Adj u y then k + 1 else if G.Adj u z then k + 2 else f u

theorem extColor_cases (G : Graph V) [DecidableRel G.Adj] (x y z : V) (k : Nat)
    (f : V → Nat) (u : V) :
    (G.Adj u x ∧ extColor G x y z k f u = k) ∨
    (G.Adj u y ∧ extColor G x y z k f u = k + 1) ∨
    (G.Adj u z ∧ extColor G x y z k f u = k + 2) ∨
    ((¬ G.Adj u x ∧ ¬ G.Adj u y ∧ ¬ G.Adj u z) ∧ extColor G x y z k f u = f u) := by
  unfold extColor
  by_cases hx : G.Adj u x
  · exact Or.inl ⟨hx, ite_eq_left hx⟩
  · by_cases hy : G.Adj u y
    · exact Or.inr (Or.inl ⟨hy, by rw [ite_eq_right hx, ite_eq_left hy]⟩)
    · by_cases hz : G.Adj u z
      · exact Or.inr (Or.inr (Or.inl ⟨hz, by rw [ite_eq_right hx, ite_eq_right hy, ite_eq_left hz]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨hx, hy, hz⟩, by rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hz]⟩))

/-- **Three-neighbourhood extension.**  In a triangle-free graph, for ANY three vertices
`x y z`: if `G - (N(x) ∪ N(y) ∪ N(z))` is `k`-colourable then `G` is `(k+3)`-colourable. -/
theorem three_nbhd_extension {G : Graph V} [DecidableRel G.Adj] (htf : TriangleFree G)
    (x y z : V) (k : Nat)
    (h : ColorableOn G (fun u => ¬ G.Adj u x ∧ ¬ G.Adj u y ∧ ¬ G.Adj u z) k) :
    Colorable G (k + 3) := by
  obtain ⟨f, hfb, hfp⟩ := h
  refine ⟨extColor G x y z k f, ?_, ?_⟩
  · intro u _
    rcases extColor_cases G x y z k f u with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨hu, e⟩
    · omega
    · omega
    · omega
    · have := hfb u hu; omega
  · intro u w _ _ huw heq
    rcases extColor_cases G x y z k f u with ⟨hu, eu⟩ | ⟨hu, eu⟩ | ⟨hu, eu⟩ | ⟨hu, eu⟩ <;>
    rcases extColor_cases G x y z k f w with ⟨hw, ew⟩ | ⟨hw, ew⟩ | ⟨hw, ew⟩ | ⟨hw, ew⟩ <;>
    rw [eu, ew] at heq <;>
    first
      | omega
      | exact nbhd_indep htf (G.symm hu) (G.symm hw) huw
      | exact hfp u w hu hw huw heq
      | (have := hfb u hu; omega)
      | (have := hfb w hw; omega)

/-! ## Fin 5 index arithmetic (all checked by `decide`, no `native_decide`) -/

theorem fin5_add11 : ∀ i : Fin 5, i + 1 + 1 = i + 2 := by decide
theorem fin5_add21 : ∀ i : Fin 5, i + 2 + 1 = i + 3 := by decide
theorem fin5_add31 : ∀ i : Fin 5, i + 3 + 1 = i + 4 := by decide
theorem fin5_add41 : ∀ i : Fin 5, i + 4 + 1 = i := by decide
theorem fin5_cover : ∀ i j : Fin 5,
    j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by decide
theorem fin5_ne : ∀ i : Fin 5, i + 2 ≠ i ∧ i + 3 ≠ i ∧ i + 4 ≠ i ∧
    i + 2 ≠ i + 1 ∧ i + 3 ≠ i + 1 ∧ i + 4 ≠ i + 1 := by decide
theorem fin5_pair_cases : ∀ i j : Fin 5, i ≠ j →
    j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by decide
theorem fin5_three : ∀ a b d : Fin 5, a ≠ b → b ≠ d → a ≠ d →
    b = a + 1 ∨ a = b + 1 ∨ d = a + 1 ∨ a = d + 1 ∨ d = b + 1 ∨ b = d + 1 := by decide

/-! ## 5-cycles -/

/-- `c` is a closed 5-walk `c 0 ~ c 1 ~ c 2 ~ c 3 ~ c 4 ~ c 0`.
(In a triangle-free graph this is automatically an induced 5-cycle: see
`c5_injective`, `c5_induced`.) -/
def IsC5 (G : Graph V) (c : Fin 5 → V) : Prop := ∀ i : Fin 5, G.Adj (c i) (c (i + 1))

def OnCycle (c : Fin 5 → V) (u : V) : Prop := ∃ j : Fin 5, u = c j

/-- `R`: outside `C`, no neighbour on `C`. -/
def NonNb (G : Graph V) (c : Fin 5 → V) (u : V) : Prop :=
  ¬ OnCycle c u ∧ ∀ j, ¬ G.Adj u (c j)

/-- `P_j`: outside `C`, adjacent to `c j` and to no other cycle vertex. -/
def PrivNb (G : Graph V) (c : Fin 5 → V) (j : Fin 5) (u : V) : Prop :=
  ¬ OnCycle c u ∧ G.Adj u (c j) ∧ ∀ l, l ≠ j → ¬ G.Adj u (c l)

/-- `D`: outside `C`, adjacent to (at least) two distinct cycle vertices. -/
def DoubleNb (G : Graph V) (c : Fin 5 → V) (u : V) : Prop :=
  ¬ OnCycle c u ∧ ∃ a b : Fin 5, a ≠ b ∧ G.Adj u (c a) ∧ G.Adj u (c b)

/-- Vertex set of `H_{i,i+1} = G - N[c(i+2), c(i+3), c(i+4)]`
(open = closed neighbourhoods here, see `pairSet_not_onCycle`). -/
def PairSet (G : Graph V) (c : Fin 5 → V) (i : Fin 5) (u : V) : Prop :=
  ¬ G.Adj u (c (i + 2)) ∧ ¬ G.Adj u (c (i + 3)) ∧ ¬ G.Adj u (c (i + 4))

section C5
variable {G : Graph V} {c : Fin 5 → V}

theorem c5_adj12 (hc : IsC5 G c) (i : Fin 5) : G.Adj (c (i + 1)) (c (i + 2)) := by
  have h := hc (i + 1); rw [fin5_add11] at h; exact h
theorem c5_adj23 (hc : IsC5 G c) (i : Fin 5) : G.Adj (c (i + 2)) (c (i + 3)) := by
  have h := hc (i + 2); rw [fin5_add21] at h; exact h
theorem c5_adj34 (hc : IsC5 G c) (i : Fin 5) : G.Adj (c (i + 3)) (c (i + 4)) := by
  have h := hc (i + 3); rw [fin5_add31] at h; exact h
theorem c5_adj40 (hc : IsC5 G c) (i : Fin 5) : G.Adj (c (i + 4)) (c i) := by
  have h := hc (i + 4); rw [fin5_add41] at h; exact h

theorem c5_no_chord (htf : TriangleFree G) (hc : IsC5 G c) (i : Fin 5) :
    ¬ G.Adj (c i) (c (i + 2)) :=
  fun h => htf (c i) (c (i + 1)) (c (i + 2)) (hc i) (c5_adj12 hc i) h

theorem c5_ne_succ (hc : IsC5 G c) (i : Fin 5) : c i ≠ c (i + 1) := by
  intro h
  have a := hc i
  rw [← h] at a
  exact G.loopless _ a

theorem c5_ne_two (htf : TriangleFree G) (hc : IsC5 G c) (i : Fin 5) : c i ≠ c (i + 2) := by
  intro h
  have a := c5_adj40 hc i
  rw [h] at a
  exact htf (c (i + 2)) (c (i + 3)) (c (i + 4)) (c5_adj23 hc i) (c5_adj34 hc i) (G.symm a)

/-- The five cycle vertices are pairwise distinct. -/
theorem c5_injective (htf : TriangleFree G) (hc : IsC5 G c) :
    ∀ i j : Fin 5, i ≠ j → c i ≠ c j := by
  intro i j hij
  rcases fin5_pair_cases i j hij with h | h | h | h <;> subst h
  · exact c5_ne_succ hc i
  · exact fun e => c5_ne_succ hc j e.symm
  · exact c5_ne_two htf hc i
  · exact fun e => c5_ne_two htf hc j e.symm

/-- The 5-cycle is induced: the only adjacencies among cycle vertices are cycle edges. -/
theorem c5_induced (htf : TriangleFree G) (hc : IsC5 G c) :
    ∀ i j : Fin 5, G.Adj (c i) (c j) → j = i + 1 ∨ i = j + 1 := by
  intro i j hadj
  by_cases hij : i = j
  · subst hij; exact absurd hadj (G.loopless _)
  · rcases fin5_pair_cases i j hij with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst h; exact absurd hadj (c5_no_chord htf hc i)
    · subst h; exact absurd (G.symm hadj) (c5_no_chord htf hc j)

theorem no_consec (htf : TriangleFree G) (hc : IsC5 G c) {u : V} (a : Fin 5)
    (h1 : G.Adj u (c a)) (h2 : G.Adj u (c (a + 1))) : False :=
  htf u (c a) (c (a + 1)) h1 (hc a) h2

/-- Partition `V = C ∪ R ∪ ⋃_j P_j ∪ D`. -/
theorem c5_partition (G : Graph V) (c : Fin 5 → V) (u : V) :
    OnCycle c u ∨ NonNb G c u ∨ (∃ j, PrivNb G c j u) ∨ DoubleNb G c u := by
  by_cases hC : OnCycle c u
  · exact Or.inl hC
  · by_cases hD : ∃ a b : Fin 5, a ≠ b ∧ G.Adj u (c a) ∧ G.Adj u (c b)
    · exact Or.inr (Or.inr (Or.inr ⟨hC, hD⟩))
    · by_cases hN : ∃ j, G.Adj u (c j)
      · obtain ⟨j, hj⟩ := hN
        exact Or.inr (Or.inr (Or.inl ⟨j, hC, hj, fun l hl hul => hD ⟨l, j, hl, hul, hj⟩⟩))
      · exact Or.inr (Or.inl ⟨hC, fun j hj => hN ⟨j, hj⟩⟩)

/-- Any two cycle-neighbours of an outside vertex are non-adjacent, and their
indices are not consecutive (so they differ by exactly 2 mod 5 when distinct). -/
theorem doubleNb_nonadjacent (htf : TriangleFree G) (hc : IsC5 G c) {u : V} {a b : Fin 5}
    (ha : G.Adj u (c a)) (hb : G.Adj u (c b)) :
    ¬ G.Adj (c a) (c b) ∧ b ≠ a + 1 ∧ a ≠ b + 1 := by
  refine ⟨nbhd_indep htf ha hb, ?_, ?_⟩
  · intro h; subst h; exact no_consec htf hc a ha hb
  · intro h; subst h; exact no_consec htf hc b hb ha

/-- No vertex is adjacent to three distinct cycle vertices (so `D` = exactly two). -/
theorem at_most_two_cycle_nbrs (htf : TriangleFree G) (hc : IsC5 G c) {u : V}
    {a b d : Fin 5} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (ha : G.Adj u (c a)) (hb : G.Adj u (c b)) (hd : G.Adj u (c d)) : False := by
  rcases fin5_three a b d hab hbd had with h | h | h | h | h | h <;> subst h
  · exact no_consec htf hc a ha hb
  · exact no_consec htf hc b hb ha
  · exact no_consec htf hc a ha hd
  · exact no_consec htf hc d hd ha
  · exact no_consec htf hc b hb hd
  · exact no_consec htf hc d hd hb

/-- Every cycle vertex lies in `N(c(i+2)) ∪ N(c(i+3)) ∪ N(c(i+4))`. -/
theorem cycle_dominated (hc : IsC5 G c) (i j : Fin 5) :
    G.Adj (c j) (c (i + 2)) ∨ G.Adj (c j) (c (i + 3)) ∨ G.Adj (c j) (c (i + 4)) := by
  rcases fin5_cover i j with h | h | h | h | h <;> rw [h]
  · exact Or.inr (Or.inr (G.symm (c5_adj40 hc i)))
  · exact Or.inl (c5_adj12 hc i)
  · exact Or.inr (Or.inl (c5_adj23 hc i))
  · exact Or.inl (G.symm (c5_adj23 hc i))
  · exact Or.inr (Or.inl (G.symm (c5_adj34 hc i)))

theorem pairSet_not_onCycle (hc : IsC5 G c) (i : Fin 5) {u : V} (h : PairSet G c i u) :
    ¬ OnCycle c u := by
  intro ⟨j, hj⟩
  subst hj
  obtain ⟨h2, h3, h4⟩ := h
  rcases cycle_dominated hc i j with e | e | e
  · exact h2 e
  · exact h3 e
  · exact h4 e

theorem pairSet_nbr_index (i : Fin 5) {u : V} (h : PairSet G c i u) {j : Fin 5}
    (hj : G.Adj u (c j)) : j = i ∨ j = i + 1 := by
  obtain ⟨h2, h3, h4⟩ := h
  rcases fin5_cover i j with e | e | e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · rw [e] at hj; exact absurd hj h2
  · rw [e] at hj; exact absurd hj h3
  · rw [e] at hj; exact absurd hj h4

/-- **Domination of D.**  For every `i`, the three consecutive vertices
`c(i+2), c(i+3), c(i+4)` dominate every double neighbour.
(For `i = 0`: `{v2, v3, v4}` dominates all of `D`.) -/
theorem doubleNb_dominated (htf : TriangleFree G) (hc : IsC5 G c) (i : Fin 5) {u : V}
    (hD : DoubleNb G c u) :
    G.Adj u (c (i + 2)) ∨ G.Adj u (c (i + 3)) ∨ G.Adj u (c (i + 4)) := by
  obtain ⟨_, a, b, hab, ha, hb⟩ := hD
  apply Classical.byContradiction
  intro hn
  have hP : PairSet G c i u :=
    ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)),
     fun h => hn (Or.inr (Or.inr h))⟩
  rcases pairSet_nbr_index i hP ha with ea | ea <;>
  rcases pairSet_nbr_index i hP hb with eb | eb
  · exact hab (ea.trans eb.symm)
  · rw [ea] at ha; rw [eb] at hb; exact no_consec htf hc i ha hb
  · rw [ea] at ha; rw [eb] at hb; exact no_consec htf hc i hb ha
  · exact hab (ea.trans eb.symm)

/-- Private neighbours `P_{i+2}, P_{i+3}, P_{i+4}` are dominated too (trivially). -/
theorem privNb_dominated (i j : Fin 5) {u : V} (hP : PrivNb G c j u)
    (hj : j = i + 2 ∨ j = i + 3 ∨ j = i + 4) :
    G.Adj u (c (i + 2)) ∨ G.Adj u (c (i + 3)) ∨ G.Adj u (c (i + 4)) := by
  obtain ⟨_, hu, _⟩ := hP
  rcases hj with e | e | e <;> rw [e] at hu
  · exact Or.inl hu
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr hu)

/-- **Exact leftover set.**  `V(G) \ N[c(i+2), c(i+3), c(i+4)] = R ∪ P_i ∪ P_{i+1}`. -/
theorem pairSet_iff (htf : TriangleFree G) (hc : IsC5 G c) (i : Fin 5) (u : V) :
    PairSet G c i u ↔ NonNb G c u ∨ PrivNb G c i u ∨ PrivNb G c (i + 1) u := by
  constructor
  · intro h
    have hnc := pairSet_not_onCycle hc i h
    have hidx := fun (j : Fin 5) (hj : G.Adj u (c j)) => pairSet_nbr_index i h hj
    by_cases hi : G.Adj u (c i)
    · by_cases hi1 : G.Adj u (c (i + 1))
      · exact (no_consec htf hc i hi hi1).elim
      · refine Or.inr (Or.inl ⟨hnc, hi, fun l hl hul => ?_⟩)
        rcases hidx l hul with e | e
        · exact hl e
        · rw [e] at hul; exact hi1 hul
    · by_cases hi1 : G.Adj u (c (i + 1))
      · refine Or.inr (Or.inr ⟨hnc, hi1, fun l hl hul => ?_⟩)
        rcases hidx l hul with e | e
        · rw [e] at hul; exact hi hul
        · exact hl e
      · refine Or.inl ⟨hnc, fun j hj => ?_⟩
        rcases hidx j hj with e | e
        · rw [e] at hj; exact hi hj
        · rw [e] at hj; exact hi1 hj
  · intro h
    have hn := fin5_ne i
    rcases h with ⟨_, hR⟩ | ⟨_, _, hP⟩ | ⟨_, _, hP⟩
    · exact ⟨hR _, hR _, hR _⟩
    · exact ⟨hP _ hn.1, hP _ hn.2.1, hP _ hn.2.2.1⟩
    · exact ⟨hP _ hn.2.2.2.1, hP _ hn.2.2.2.2.1, hP _ hn.2.2.2.2.2⟩

/-- **C5 chromatic reduction (every rotation).**
`chi(G) <= 3 + chi(G[R ∪ P_i ∪ P_{i+1}])` for a triangle-free graph and any closed 5-walk. -/
theorem c5_pair_reduction [DecidableRel G.Adj] (htf : TriangleFree G) (hc : IsC5 G c)
    (i : Fin 5) (k : Nat)
    (h : ColorableOn G (fun u => NonNb G c u ∨ PrivNb G c i u ∨ PrivNb G c (i + 1) u) k) :
    Colorable G (k + 3) :=
  three_nbhd_extension htf (c (i + 2)) (c (i + 3)) (c (i + 4)) k
    (colorableOn_congr (fun u => (pairSet_iff htf hc i u).symm) h)

/-- **Erdős #1111 C5 reduction (i = 0).**  Keeping `{v2, v3, v4}`:
`chi(G) <= 3 + chi(G[R ∪ P_0 ∪ P_1])`. -/
theorem erdos1111_c5_reduction [DecidableRel G.Adj] (htf : TriangleFree G) (hc : IsC5 G c)
    (k : Nat)
    (h : ColorableOn G (fun u => NonNb G c u ∨ PrivNb G c 0 u ∨ PrivNb G c 1 u) k) :
    Colorable G (k + 3) :=
  c5_pair_reduction htf hc 0 k h

/-- `{v2, v3, v4}` dominates all of `D` (the i = 0 instance, stated with literal indices). -/
theorem erdos1111_D_dominated (htf : TriangleFree G) (hc : IsC5 G c) {u : V}
    (hD : DoubleNb G c u) : G.Adj u (c 2) ∨ G.Adj u (c 3) ∨ G.Adj u (c 4) :=
  doubleNb_dominated htf hc 0 hD

end C5

end R4Erdos1111

end
