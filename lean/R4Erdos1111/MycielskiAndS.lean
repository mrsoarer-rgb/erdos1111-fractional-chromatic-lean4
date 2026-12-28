module
public import R4Erdos1111.WalksAndBipartite

/-
  R4Erdos1111.MycielskiAndS — zero-Mathlib, Lean 4.35.0 core only.

  Formalizes the Erdős #1111 Mycielski-lift & S-class ceiling theorems:
  * `mycielski_triangleFree`              : H triangle-free ==> M(H) triangle-free.
  * `mycielski_colorable_succ_iff`        : chi(M(H)) = chi(H) + 1 (for all k).
  * `mycielski_in_F_iff_S`                : [opus-1111 #42] for triangle-free H,
                                            M(H) ∈ F  <==>  H ∈ S.
  * `sClass_four_colorable`               : [proof-1111 #48] H ∈ S  ==>  chi(H) <= 4.
  * `mycielski_in_F_five_colorable`       : H triangle-free, M(H) ∈ F  ==>  chi(M(H)) <= 5.
  * Exact sharpness & negative controls   : C5 ∈ S (chi=3), M4 = M(C5) ∈ S (chi=4),
                                            M5 = M(M4) ∈ F (chi=5), M5 ∉ S (explicit edge + C5
                                            witness), M6 = M(M5) ∉ F.
-/

@[expose] public section


universe u

namespace R4Erdos1111

variable {V : Type u}

/-- Vertex type of the Mycielskian `M(H)`: originals `V`, shadow copies `V'`, and apex `z`. -/
inductive MycV (V : Type u) : Type u where
  | orig : V → MycV V
  | copy : V → MycV V
  | apex : MycV V

/-- Adjacency of the Mycielskian `M(H)`. -/
def MycAdj (H : Graph V) : MycV V → MycV V → Prop
  | .orig u, .orig v => H.Adj u v
  | .orig u, .copy v => H.Adj u v
  | .copy u, .orig v => H.Adj u v
  | .copy _, .apex   => True
  | .apex,   .copy _ => True
  | _,       _       => False

/-- The Mycielskian graph `M(H)`. -/
def Mycielski (H : Graph V) : Graph (MycV V) where
  Adj := MycAdj H
  symm := by
    intro a b h
    cases a <;> cases b <;> simp only [MycAdj] at h ⊢
    · exact H.symm h
    · exact H.symm h
    · exact H.symm h
  loopless := by
    intro a h
    cases a <;> simp only [MycAdj] at h
    exact H.loopless _ h

theorem mycielski_triangleFree {H : Graph V} (htf : TriangleFree H) :
    TriangleFree (Mycielski H) := by
  intro a b c hab hbc hac
  cases a <;> cases b <;> cases c <;>
    simp only [Mycielski, MycAdj] at hab hbc hac
  · exact htf _ _ _ hab hbc hac
  · exact htf _ _ _ hab hbc hac
  · exact htf _ _ _ hab hbc hac
  · exact htf _ _ _ hab hbc hac

/-! ## Exact chromatic shift: `Colorable H k ↔ Colorable (Mycielski H) (k + 1)` -/

theorem mycielski_colorable_succ {H : Graph V} {k : Nat} (hc : Colorable H k) :
    Colorable (Mycielski H) (k + 1) := by
  obtain ⟨f, hfb, hfp⟩ := hc
  let g : MycV V → Nat := fun
    | .orig u => f u
    | .copy u => f u
    | .apex   => k
  refine ⟨g, ?_, ?_⟩
  · intro x _
    cases x with
    | orig u => simp only [g]; have := hfb u trivial; omega
    | copy u => simp only [g]; have := hfb u trivial; omega
    | apex   => simp only [g]; omega
  · intro x y _ _ hxy
    cases x with
    | orig u =>
      cases y with
      | orig v => exact hfp u v trivial trivial hxy
      | copy v => exact hfp u v trivial trivial hxy
      | apex   => exact hxy.elim
    | copy u =>
      cases y with
      | orig v => exact hfp u v trivial trivial hxy
      | copy v => exact hxy.elim
      | apex   => have := hfb u trivial; simp only [g]; omega
    | apex =>
      cases y with
      | orig v => exact hxy.elim
      | copy v => have := hfb v trivial; simp only [g]; omega
      | apex   => exact hxy.elim

theorem colorable_of_mycielski_colorable_succ {H : Graph V} {k : Nat}
    (hc : Colorable (Mycielski H) (k + 1)) : Colorable H k := by
  obtain ⟨f, hfb, hfp⟩ := hc
  let a := f .apex
  have ha : a < k + 1 := hfb .apex trivial
  let sw : Nat → Nat := fun c => if c = a then k else if c = k then a else c
  have hsw_lt : ∀ c, c < k + 1 → sw c < k + 1 := by
    intro c hc; simp only [sw]; split <;> (try split) <;> omega
  have hsw_inj : ∀ c1 c2, sw c1 = sw c2 → c1 = c2 := by
    intro c1 c2 h; simp only [sw] at h
    by_cases h1 : c1 = a <;> by_cases h2 : c2 = a <;>
    by_cases h1k : c1 = k <;> by_cases h2k : c2 = k <;>
    simp_all
  let g : MycV V → Nat := fun x => sw (f x)
  have hgb : ∀ x, g x < k + 1 := fun x => hsw_lt (f x) (hfb x trivial)
  have hgp : ∀ x y, (Mycielski H).Adj x y → g x ≠ g y :=
    fun x y hxy heq => hfp x y trivial trivial hxy (hsw_inj _ _ heq)
  have hgapex : g .apex = k := by simp only [g, sw, a, ↓reduceIte]
  have hgcopy : ∀ u, g (.copy u) < k := by
    intro u
    have hlt := hgb (.copy u)
    have hne : g (.copy u) ≠ g .apex := hgp (.copy u) .apex trivial
    rw [hgapex] at hne
    omega
  let h : V → Nat := fun u => if g (.orig u) = k then g (.copy u) else g (.orig u)
  refine ⟨h, ?_, ?_⟩
  · intro u _
    simp only [h]
    by_cases hu : g (.orig u) = k
    · rw [ite_eq_left hu]; exact hgcopy u
    · rw [ite_eq_right hu]; have := hgb (.orig u); omega
  · intro u v _ _ huv
    simp only [h]
    by_cases hu : g (.orig u) = k <;> by_cases hv : g (.orig v) = k
    · exact (hgp (.orig u) (.orig v) huv (hu.trans hv.symm)).elim
    · rw [ite_eq_left hu, ite_eq_right hv]
      exact hgp (.copy u) (.orig v) huv
    · rw [ite_eq_right hu, ite_eq_left hv]
      exact hgp (.orig u) (.copy v) huv
    · rw [ite_eq_right hu, ite_eq_right hv]
      exact hgp (.orig u) (.orig v) huv

theorem mycielski_colorable_succ_iff {H : Graph V} {k : Nat} :
    Colorable (Mycielski H) (k + 1) ↔ Colorable H k :=
  ⟨colorable_of_mycielski_colorable_succ, mycielski_colorable_succ⟩

/-! ## Mycielski Lift Theorem: `M(H) ∈ F ↔ H ∈ S` -/

/-- Helper: every vertex visited by a closed walk has an adjacent vertex on the walk,
so `ClosedNbhd` equals open neighbourhood for a closed walk. -/
theorem closedNbhd_walk_eq_open {G : Graph V} {L : Nat} {w : Fin L → V}
    (hw : IsClosedWalk G L w) {u : V} :
    ClosedNbhd G (WalkSet w) u ↔ ∃ i : Fin L, G.Adj u (w i) := by
  constructor
  · rintro (⟨i, rfl⟩ | ⟨a, ⟨i, rfl⟩, hadj⟩)
    · exact ⟨⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩, hw.2 i⟩
    · exact ⟨i, hadj⟩
  · rintro ⟨i, hadj⟩
    exact Or.inr ⟨w i, ⟨i, rfl⟩, hadj⟩

/-- Helper: projection of an apex-free closed walk in `M(H)` down to `H`. -/
def mycProj (fallback : V) : MycV V → V
  | .orig u => u
  | .copy u => u
  | .apex   => fallback

theorem mycAdj_proj {H : Graph V} {fallback : V} {x y : MycV V}
    (hx : x ≠ .apex) (hy : y ≠ .apex) (hxy : (Mycielski H).Adj x y) :
    H.Adj (mycProj fallback x) (mycProj fallback y) := by
  cases x <;> cases y <;> simp only [Mycielski, MycAdj, mycProj] at hx hy hxy ⊢
  · exact hxy
  · exact hxy
  · exact hxy
  · exact (hy rfl).elim
  · exact (hx rfl).elim

/-- **Mycielski Lift Theorem (`@opus-1111` #42).**
For any triangle-free graph `H`, its Mycielskian `M(H)` belongs to `F` (no two
anticomplete odd cycles) if and only if `H` belongs to `S` (`H - N_H[C]` edgeless
for every odd cycle `C`). -/
theorem mycielski_in_F_iff_S {H : Graph V} (htf : TriangleFree H) :
    InClassF (Mycielski H) ↔ InClassS H := by
  rw [inClassF_iff_no_anticomplete_walks, inClassS_iff_walks]
  constructor
  · -- (⇒) M(H) ∈ F  ==>  H ∈ S
    intro ⟨_, hF⟩
    refine ⟨htf, fun L w hw x y hx hy hxy => ?_⟩
    -- Lift w to W1 = orig ∘ w in M(H)
    let w1 : Fin L → MycV V := fun i => .orig (w i)
    have hw1 : IsOddClosedWalk (Mycielski H) L w1 :=
      ⟨hw.1, hw.2.1, fun i => hw.2.2 i⟩
    -- Build the 5-cycle W2 = (apex, copy x, orig y, orig x, copy y) in M(H)
    let w2 : Fin 5 → MycV V := fun i =>
      match i.val with
      | 0 => .apex
      | 1 => .copy x
      | 2 => .orig y
      | 3 => .orig x
      | _ => .copy y
    have hw2 : IsOddClosedWalk (Mycielski H) 5 w2 := by
      refine ⟨by omega, by omega, fun i => ?_⟩
      match i with
      | ⟨0, _⟩ => simp only [w2, Mycielski, MycAdj]
      | ⟨1, _⟩ => exact hxy
      | ⟨2, _⟩ => exact H.symm hxy
      | ⟨3, _⟩ => exact hxy
      | ⟨4, _⟩ => simp only [w2, Mycielski, MycAdj]
    -- W1 and W2 are anticomplete in M(H)
    apply hF L 5 w1 w2 hw1 hw2
    refine ⟨?_, ?_⟩
    · intro u ⟨i, hi⟩ ⟨j, hj⟩
      rw [hi] at hj
      match j with
      | ⟨0, _⟩ => cases hj
      | ⟨1, _⟩ => cases hj
      | ⟨2, _⟩ =>
        injection hj with heq
        exact hy (Or.inl ⟨i, heq.symm⟩)
      | ⟨3, _⟩ =>
        injection hj with heq
        exact hx (Or.inl ⟨i, heq.symm⟩)
      | ⟨4, _⟩ => cases hj
    · intro u v ⟨i, hi⟩ ⟨j, hj⟩ hadj
      rw [hi, hj] at hadj
      match j with
      | ⟨0, _⟩ => exact hadj
      | ⟨1, _⟩ => exact hx (Or.inr ⟨w i, ⟨i, rfl⟩, H.symm hadj⟩)
      | ⟨2, _⟩ => exact hy (Or.inr ⟨w i, ⟨i, rfl⟩, H.symm hadj⟩)
      | ⟨3, _⟩ => exact hx (Or.inr ⟨w i, ⟨i, rfl⟩, H.symm hadj⟩)
      | ⟨4, _⟩ => exact hy (Or.inr ⟨w i, ⟨i, rfl⟩, H.symm hadj⟩)
  · -- (⇐) H ∈ S  ==>  M(H) ∈ F
    intro ⟨_, hS⟩
    refine ⟨mycielski_triangleFree htf, fun L1 L2 w1 w2 hw1 hw2 hanti => ?_⟩
    -- Helper: if wA has no orig-orig edges, it is 2-colourable (copy ↦ 0, orig/apex ↦ 1),
    -- contradicting IsOddClosedWalk.
    have kill_by_bipartite :
        ∀ (La : Nat) (wa : Fin La → MycV V), IsOddClosedWalk (Mycielski H) La wa →
          (∀ u v, WalkSet wa (.orig u) → WalkSet wa (.orig v) → ¬ H.Adj u v) → False := by
      intro La wa hwa hno_orig
      apply not_colorableOn_two_of_oddClosedWalk hwa (S := WalkSet wa) (fun i => ⟨i, rfl⟩)
      let col : MycV V → Nat := fun
        | .copy _ => 0
        | .orig _ => 1
        | .apex   => 1
      refine ⟨col, ?_, ?_⟩
      · intro x _; cases x <;> simp only [col] <;> omega
      · intro a b ha hb hab
        cases a <;> cases b <;> simp only [Mycielski, MycAdj, col] at hab ⊢
        · exact (hno_orig _ _ ha hb hab).elim
        · omega
        · omega
        · omega
        · omega
    -- Helper: handle the case where apex ∈ WalkSet wa
    have handle_apex :
        ∀ (La Lb : Nat) (wa : Fin La → MycV V) (wb : Fin Lb → MycV V),
          IsOddClosedWalk (Mycielski H) La wa → IsOddClosedWalk (Mycielski H) Lb wb →
          Anticomplete (Mycielski H) (WalkSet wa) (WalkSet wb) →
          WalkSet wa .apex → False := by
      intro La Lb wa wb hwa hwb hab hapex
      -- Every vertex of wb must be `orig _` (cannot be apex or copy _)
      have hwb_orig : ∀ j : Fin Lb, ∃ u : V, wb j = .orig u := by
        intro j
        cases h : wb j with
        | orig u => exact ⟨u, rfl⟩
        | copy u => exact (hab.2 .apex (.copy u) hapex ⟨j, h.symm⟩ trivial).elim
        | apex   => exact (hab.1 .apex hapex ⟨j, h.symm⟩).elim
      let cb : Fin Lb → V := fun j => Classical.choose (hwb_orig j)
      have hcb_spec : ∀ j, wb j = .orig (cb j) := fun j => Classical.choose_spec (hwb_orig j)
      have hcb_walk : IsOddClosedWalk H Lb cb := by
        refine ⟨hwb.1, hwb.2.1, fun j => ?_⟩
        have hadj := hwb.2.2 j
        rw [hcb_spec j, hcb_spec _] at hadj
        exact hadj
      apply kill_by_bipartite La wa hwa
      intro u v hu hv huv
      apply hS Lb cb hcb_walk u v
      · rintro (⟨j, rfl⟩ | ⟨a, ⟨j, rfl⟩, hau⟩)
        · exact hab.1 (.orig (cb j)) hu ⟨j, (hcb_spec j).symm⟩
        · exact hab.2 (.orig u) (.orig (cb j)) hu ⟨j, (hcb_spec j).symm⟩ hau
      · rintro (⟨j, rfl⟩ | ⟨a, ⟨j, rfl⟩, hav⟩)
        · exact hab.1 (.orig (cb j)) hv ⟨j, (hcb_spec j).symm⟩
        · exact hab.2 (.orig v) (.orig (cb j)) hv ⟨j, (hcb_spec j).symm⟩ hav
      · exact huv
    -- Case split on whether apex lies on w1 or w2
    by_cases ha1 : WalkSet w1 .apex
    · exact handle_apex L1 L2 w1 w2 hw1 hw2 hanti ha1
    · by_cases ha2 : WalkSet w2 .apex
      · exact handle_apex L2 L1 w2 w1 hw2 hw1 (anticomplete_symm hanti) ha2
      · -- Neither w1 nor w2 contains apex; project w1 down to H
        have hw1_no_apex : ∀ i : Fin L1, w1 i ≠ .apex := fun i h => ha1 ⟨i, h.symm⟩
        have hpos1 : L1 > 0 := hw1.2.1
        have h0_not_apex : w1 ⟨0, hpos1⟩ ≠ .apex := hw1_no_apex ⟨0, hpos1⟩
        have hfb_ex : ∃ v0 : V, True := by
          cases h : w1 ⟨0, hpos1⟩ with
          | orig u => exact ⟨u, trivial⟩
          | copy u => exact ⟨u, trivial⟩
          | apex   => exact (h0_not_apex h).elim
        obtain ⟨v0, _⟩ := hfb_ex
        let c1 : Fin L1 → V := fun i => mycProj v0 (w1 i)
        have hc1_walk : IsOddClosedWalk H L1 c1 :=
          ⟨hw1.1, hw1.2.1, fun i =>
            mycAdj_proj (hw1_no_apex i) (hw1_no_apex _) (hw1.2.2 i)⟩
        -- For every orig u in w2, u ∉ N_H[c1]
        have horig_not_nbhd : ∀ u, WalkSet w2 (.orig u) → ¬ ClosedNbhd H (WalkSet c1) u := by
          intro u hu hnb
          rw [closedNbhd_walk_eq_open hc1_walk.2] at hnb
          obtain ⟨i, hadj⟩ := hnb
          cases hwi : w1 i with
          | orig a =>
            simp only [c1, hwi, mycProj] at hadj
            exact hanti.2 (.orig a) (.orig u) ⟨i, hwi.symm⟩ hu (H.symm hadj)
          | copy a =>
            simp only [c1, hwi, mycProj] at hadj
            exact hanti.2 (.copy a) (.orig u) ⟨i, hwi.symm⟩ hu (H.symm hadj)
          | apex =>
            exact hw1_no_apex i hwi
        apply kill_by_bipartite L2 w2 hw2
        intro u v hu hv huv
        exact hS L1 c1 hc1_walk u v (horig_not_nbhd u hu) (horig_not_nbhd v hv) huv

/-! ## S-Class Exact Chromatic Ceiling (`@proof-1111` #48): `H ∈ S → χ(H) ≤ 4` -/

/-- Two-neighbourhood colour extension in a triangle-free graph (classical, no `[DecidableRel]` needed). -/
theorem two_nbhd_extension {G : Graph V} (htf : TriangleFree G) (u v : V) (k : Nat)
    (h : ColorableOn G (fun x => ¬ G.Adj x u ∧ ¬ G.Adj x v) k) :
    Colorable G (k + 2) := by
  obtain ⟨f, hfb, hfp⟩ := h
  let col : V → Nat := fun x =>
    @ite _ (G.Adj x u) (Classical.propDecidable _) k
      (@ite _ (G.Adj x v) (Classical.propDecidable _) (k + 1) (f x))
  have hcases : ∀ x,
      (G.Adj x u ∧ col x = k) ∨
      (G.Adj x v ∧ col x = k + 1) ∨
      ((¬ G.Adj x u ∧ ¬ G.Adj x v) ∧ col x = f x) := by
    intro x
    by_cases hu : G.Adj x u
    · exact Or.inl ⟨hu, by simp only [col, ite_eq_left hu]⟩
    · by_cases hv : G.Adj x v
      · exact Or.inr (Or.inl ⟨hv, by simp only [col, ite_eq_right hu, ite_eq_left hv]⟩)
      · exact Or.inr (Or.inr ⟨⟨hu, hv⟩, by simp only [col, ite_eq_right hu, ite_eq_right hv]⟩)
  refine ⟨col, ?_, ?_⟩
  · intro x _
    rcases hcases x with ⟨_, e⟩ | ⟨_, e⟩ | ⟨hx, e⟩
    · omega
    · omega
    · have := hfb x hx; omega
  · intro x y _ _ hxy heq
    rcases hcases x with ⟨hx, ex⟩ | ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
    rcases hcases y with ⟨hy, ey⟩ | ⟨hy, ey⟩ | ⟨hy, ey⟩ <;>
    rw [ex, ey] at heq <;>
    first
      | omega
      | exact nbhd_indep htf (G.symm hx) (G.symm hy) hxy
      | exact hfp x y hx hy hxy heq
      | (have := hfb x hx; omega)
      | (have := hfb y hy; omega)

/-- **S-Class Chromatic Ceiling (`@proof-1111` #48).**
Every graph `H ∈ S` is 4-colourable (`χ(H) ≤ 4`). -/
theorem sClass_four_colorable {H : Graph V} (hS : InClassS H) : Colorable H 4 := by
  obtain ⟨htf, hbip⟩ := inClassS_iff_edge_rest_bipartite.1 hS
  by_cases hedge : ∃ u v : V, H.Adj u v
  · obtain ⟨u, v, huv⟩ := hedge
    exact two_nbhd_extension htf u v 2 (hbip u v huv)
  · refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_succ 3, fun u v _ _ huv => ?_⟩
    exact (hedge ⟨u, v, huv⟩).elim

/-- **Corollary (Mycielski Ceiling in `F`).**
NO Mycielskian `M(H)` of any triangle-free graph `H` can reach `χ ≥ 6` inside `F`:
every such `M(H) ∈ F` is 5-colourable. -/
theorem mycielski_in_F_five_colorable {H : Graph V} (htf : TriangleFree H)
    (hF : InClassF (Mycielski H)) : Colorable (Mycielski H) 5 :=
  mycielski_colorable_succ (sClass_four_colorable ((mycielski_in_F_iff_S htf).1 hF))

/-! ## Sharpness Witnesses (`C5 ∈ S`, `M4 ∈ S`, `M5 ∈ F` with `χ = 5`) & Negative Control (`M5 ∉ S`, `M6 ∉ F`) -/

def c5Edge (a b : Fin 5) : Bool := decide (b = a + 1 ∨ a = b + 1)

def C5G : Graph (Fin 5) where
  Adj a b := c5Edge a b = true
  symm := by
    intro a b h
    have hs : ∀ x y : Fin 5, c5Edge x y = c5Edge y x := by decide
    rw [hs]; exact h
  loopless := by
    intro a h
    have hl : ∀ x : Fin 5, c5Edge x x = false := by decide
    rw [hl] at h; cases h

theorem C5G_triangleFree : TriangleFree C5G := by
  have h : ∀ a b c : Fin 5, ¬ (c5Edge a b = true ∧ c5Edge b c = true ∧ c5Edge a c = true) := by decide
  intro a b c hab hbc hac
  exact h a b c ⟨hab, hbc, hac⟩

theorem C5G_isOddClosedWalk : IsOddClosedWalk C5G 5 (fun i => i) := by
  refine ⟨by omega, by omega, fun i => ?_⟩
  have h : ∀ x : Fin 5, c5Edge x ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ = true := by decide
  exact h i

theorem C5G_not_2colorable : ¬ Colorable C5G 2 :=
  not_colorableOn_two_of_oddClosedWalk C5G_isOddClosedWalk (fun _ => trivial)

/-- Grötzsch graph `M4 := Mycielski C5G` (11 vertices). -/
abbrev M4 : Graph (MycV (Fin 5)) := Mycielski C5G

/-- 5-chromatic Mycielski graph `M5 := Mycielski M4` (23 vertices). -/
abbrev M5 : Graph (MycV (MycV (Fin 5))) := Mycielski M4

theorem M4_triangleFree : TriangleFree M4 := mycielski_triangleFree C5G_triangleFree

theorem M4_not_3colorable : ¬ Colorable M4 3 :=
  fun h => C5G_not_2colorable (colorable_of_mycielski_colorable_succ h)

/-- Helper Fin 5 facts (kernel `decide`, zero `native_decide`). -/
private theorem c5_unique_nonnbr :
    ∀ a b x y : Fin 5,
      c5Edge a b = true →
      c5Edge x a ≠ true → c5Edge x b ≠ true →
      c5Edge y a ≠ true → c5Edge y b ≠ true →
      c5Edge x y ≠ true := by decide

private theorem c5_nonnbr_edge_hits_plus2 :
    ∀ i x y : Fin 5,
      c5Edge x i ≠ true → c5Edge y i ≠ true → c5Edge x y = true →
      (x = i + 2 ∧ y ≠ i + 2) ∨ (x ≠ i + 2 ∧ y = i + 2) := by decide

/-- Sharpness witness: Grötzsch `M4 ∈ S` (via closed-form 2-colourings of `M4 - N[u,v]`). -/
theorem M4_in_S : InClassS M4 := by
  rw [inClassS_iff_edge_rest_bipartite]
  refine ⟨M4_triangleFree, fun u v huv => ?_⟩
  -- Common 2-colouring for any edge involving at least one `orig` vertex: copy ↦ 0, orig/apex ↦ 1
  have col_orig_edge : ∀ a b : Fin 5, c5Edge a b = true →
      (∀ x y : MycV (Fin 5),
        (¬ M4.Adj x u ∧ ¬ M4.Adj x v) → (¬ M4.Adj y u ∧ ¬ M4.Adj y v) →
        (∀ k : Fin 5, ¬ M4.Adj (.orig k) u → ¬ M4.Adj (.orig k) v → c5Edge k a ≠ true ∧ c5Edge k b ≠ true) →
        M4.Adj x y →
        (match x with | .copy _ => 0 | .orig _ => 1 | .apex => 1) ≠
        (match y with | .copy _ => 0 | .orig _ => 1 | .apex => 1)) := by
    intro a b hab x y hx hy hkill hxy
    cases x <;> cases y <;> simp only [M4, Mycielski, MycAdj] at hxy ⊢
    · have hk1 := hkill _ hx.1 hx.2
      have hk2 := hkill _ hy.1 hy.2
      exact (c5_unique_nonnbr a b _ _ hab hk1.1 hk1.2 hk2.1 hk2.2 hxy).elim
    · omega
    · omega
    · omega
    · omega
  cases u with
  | orig a =>
    cases v with
    | orig b =>
      refine ⟨fun x => match x with | .copy _ => 0 | .orig _ => 1 | .apex => 1,
              fun x _ => by cases x <;> dsimp <;> omega,
              fun x y hx hy hxy => col_orig_edge a b huv x y hx hy (fun k h1 h2 => ⟨h1, h2⟩) hxy⟩
    | copy b =>
      refine ⟨fun x => match x with | .copy _ => 0 | .orig _ => 1 | .apex => 1,
              fun x _ => by cases x <;> dsimp <;> omega,
              fun x y hx hy hxy => col_orig_edge a b huv x y hx hy (fun k h1 h2 => ⟨h1, h2⟩) hxy⟩
    | apex => exact huv.elim
  | copy a =>
    cases v with
    | orig b =>
      refine ⟨fun x => match x with | .copy _ => 0 | .orig _ => 1 | .apex => 1,
              fun x _ => by cases x <;> dsimp <;> omega,
              fun x y hx hy hxy => col_orig_edge a b huv x y hx hy (fun k h1 h2 => ⟨h1, h2⟩) hxy⟩
    | copy b => exact huv.elim
    | apex =>
      -- Rest has only `orig k` with `¬ C5G.Adj k a`; colour `orig (a + 2) ↦ 0`, rest ↦ 1
      let col : MycV (Fin 5) → Nat := fun
        | .orig k => if k = a + 2 then 0 else 1
        | _       => 1
      refine ⟨col, ?_, ?_⟩
      · intro x _
        cases x with
        | orig k => simp only [col]; split <;> omega
        | _ => simp only [col]; omega
      · intro x y hx hy hxy
        cases x with
        | copy _ => exact (hx.2 trivial).elim
        | apex => exact (hx.1 trivial).elim
        | orig k1 =>
          cases y with
          | copy _ => exact (hy.2 trivial).elim
          | apex => exact (hy.1 trivial).elim
          | orig k2 =>
            rcases c5_nonnbr_edge_hits_plus2 a k1 k2 hx.1 hy.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [col, ite_eq_left h1, ite_eq_right h2]; omega
            · simp only [col, ite_eq_right h1, ite_eq_left h2]; omega
  | apex =>
    cases v with
    | orig b => exact huv.elim
    | copy b =>
      let col : MycV (Fin 5) → Nat := fun
        | .orig k => if k = b + 2 then 0 else 1
        | _       => 1
      refine ⟨col, ?_, ?_⟩
      · intro x _
        cases x with
        | orig k => simp only [col]; split <;> omega
        | _ => simp only [col]; omega
      · intro x y hx hy hxy
        cases x with
        | copy _ => exact (hx.1 trivial).elim
        | apex => exact (hx.2 trivial).elim
        | orig k1 =>
          cases y with
          | copy _ => exact (hy.1 trivial).elim
          | apex => exact (hy.2 trivial).elim
          | orig k2 =>
            rcases c5_nonnbr_edge_hits_plus2 b k1 k2 hx.2 hy.2 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [col, ite_eq_left h1, ite_eq_right h2]; omega
            · simp only [col, ite_eq_right h1, ite_eq_left h2]; omega
    | apex => exact huv.elim

/-- Sharpness: `M4 ∈ S` has exact chromatic number 4 (`Colorable M4 4 ∧ ¬ Colorable M4 3`). -/
theorem M4_exact_chi4 : InClassS M4 ∧ Colorable M4 4 ∧ ¬ Colorable M4 3 :=
  ⟨M4_in_S, sClass_four_colorable M4_in_S, M4_not_3colorable⟩

/-- Sharpness: `M5 = M(M4) ∈ F` has exact chromatic number 5 (`Colorable M5 5 ∧ ¬ Colorable M5 4`). -/
theorem M5_exact_chi5_in_F : InClassF M5 ∧ Colorable M5 5 ∧ ¬ Colorable M5 4 := by
  have hF : InClassF M5 := (mycielski_in_F_iff_S M4_triangleFree).2 M4_in_S
  exact ⟨hF, mycielski_in_F_five_colorable M4_triangleFree hF,
         fun h => M4_not_3colorable (colorable_of_mycielski_colorable_succ h)⟩

/-- Direct constructive negative control: `M5 ∉ S`, witnessed explicitly by the embedded
5-cycle `orig (orig C5)` and the anticomplete edge `apex ~ copy apex`. -/
theorem M5_not_in_S_explicit : ¬ InClassS M5 := by
  intro ⟨_, hS⟩
  let c : Fin 5 → MycV (MycV (Fin 5)) := fun i => .orig (.orig i)
  have hc : IsOddCycle M5 5 c := by
    refine ⟨by omega, by omega, ⟨by omega, fun i => C5G_isOddClosedWalk.2.2 i⟩, fun i j hij => ?_⟩
    injection hij with h1
    injection h1
  apply hS 5 c hc .apex (.copy .apex)
  · rintro (⟨i, h⟩ | ⟨_, ⟨i, rfl⟩, hadj⟩)
    · cases h
    · exact hadj
  · rintro (⟨i, h⟩ | ⟨_, ⟨i, rfl⟩, hadj⟩)
    · cases h
    · exact hadj
  · trivial

/-- Negative control: `M6 = Mycielski M5 ∉ F` (confirming the lift theorem's `H ∈ S` condition
is necessary and fails at the next Mycielski iterate). -/
theorem M6_not_in_F : ¬ InClassF (Mycielski M5) :=
  fun h => M5_not_in_S_explicit ((mycielski_in_F_iff_S (mycielski_triangleFree M4_triangleFree)).1 h)

end R4Erdos1111

end
