module
public import R4Erdos1111.C5Reduction

/-
  R4Erdos1111.Mutations — hostile negative controls (zero-Mathlib, kernel `decide` only).

  M1. Drop triangle-freeness  ==> `three_nbhd_extension` is FALSE (K4 witness).
  M2. Shrink {v2,v3,v4} to two vertices {v3,v4} ==> D is NOT dominated
      (C5 + one double neighbour adjacent to v0, v2).  Three consecutive are needed.
-/

@[expose] public section


namespace R4Erdos1111

def mkGraph {n : Nat} (e : Fin n → Fin n → Bool) (hs : ∀ a b, e a b = e b a)
    (hl : ∀ a, e a a = false) : Graph (Fin n) where
  Adj a b := e a b = true
  symm := fun {a b} h => by rw [hs]; exact h
  loopless := fun a h => by rw [hl] at h; cases h

/-! ### M1: K4 -/

def k4Edge (a b : Fin 4) : Bool := decide (a ≠ b)

def K4 : Graph (Fin 4) := mkGraph k4Edge (by decide) (by decide)

instance : DecidableRel K4.Adj := fun a b => inferInstanceAs (Decidable (k4Edge a b = true))

theorem K4_not_triangleFree : ¬ TriangleFree K4 :=
  fun h => h 0 1 2 (by decide) (by decide) (by decide)

theorem K4_not_3colorable : ¬ Colorable K4 3 := by
  intro ⟨f, hb, hp⟩
  have a01 := hp 0 1 trivial trivial (by decide)
  have a02 := hp 0 2 trivial trivial (by decide)
  have a03 := hp 0 3 trivial trivial (by decide)
  have a12 := hp 1 2 trivial trivial (by decide)
  have a13 := hp 1 3 trivial trivial (by decide)
  have a23 := hp 2 3 trivial trivial (by decide)
  have b0 := hb 0 trivial
  have b1 := hb 1 trivial
  have b2 := hb 2 trivial
  have b3 := hb 3 trivial
  omega

/-- With x,y,z = 0,1,2 the leftover set of K4 is empty, so it is 0-colourable. -/
theorem K4_leftover_vacuous :
    ColorableOn K4 (fun u => ¬ K4.Adj u 0 ∧ ¬ K4.Adj u 1 ∧ ¬ K4.Adj u 2) 0 := by
  have hS : ∀ u : Fin 4, ¬ (¬ K4.Adj u 0 ∧ ¬ K4.Adj u 1 ∧ ¬ K4.Adj u 2) := by decide
  exact ⟨fun _ => 0, fun u hu => (hS u hu).elim, fun u _ hu _ _ => (hS u hu).elim⟩

/-- M1: the triangle-free hypothesis of `three_nbhd_extension` cannot be dropped. -/
theorem triangleFree_hypothesis_necessary :
    ¬ (ColorableOn K4 (fun u => ¬ K4.Adj u 0 ∧ ¬ K4.Adj u 1 ∧ ¬ K4.Adj u 2) 0 →
        Colorable K4 (0 + 3)) :=
  fun h => K4_not_3colorable (h K4_leftover_vacuous)

/-! ### M2: C5 + double neighbour 5 ~ {0, 2} -/

def c5pEdge (a b : Fin 6) : Bool :=
  let l : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(4,0),(5,0),(5,2)]
  l.contains (a.val, b.val) || l.contains (b.val, a.val)

def C5P : Graph (Fin 6) := mkGraph c5pEdge (by decide) (by decide)

instance : DecidableRel C5P.Adj := fun a b => inferInstanceAs (Decidable (c5pEdge a b = true))

def cyc : Fin 5 → Fin 6 := Fin.castSucc

theorem C5P_triangleFree : TriangleFree C5P := by unfold TriangleFree; decide

theorem C5P_isC5 : IsC5 C5P cyc := by unfold IsC5; decide

theorem C5P_double : DoubleNb C5P cyc 5 := by
  refine ⟨?_, 0, 2, by decide, by decide, by decide⟩
  unfold OnCycle; decide

/-- M2: the two consecutive vertices {v3, v4} miss a double neighbour. -/
theorem two_consecutive_insufficient :
    DoubleNb C5P cyc 5 ∧ ¬ C5P.Adj 5 (cyc 3) ∧ ¬ C5P.Adj 5 (cyc 4) :=
  ⟨C5P_double, by decide, by decide⟩

/-- Consistency: the main theorem's dominator v2 does catch it. -/
theorem C5P_caught_by_v2 : C5P.Adj 5 (cyc 2) := by decide

/-- Consistency: main domination theorem applied to the concrete witness. -/
theorem C5P_main_applies : C5P.Adj 5 (cyc 2) ∨ C5P.Adj 5 (cyc 3) ∨ C5P.Adj 5 (cyc 4) :=
  erdos1111_D_dominated C5P_triangleFree C5P_isC5 C5P_double

end R4Erdos1111

end
