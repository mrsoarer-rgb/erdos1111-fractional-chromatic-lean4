module
public import R4Erdos1111.Theorem16Bernstein

/-
  R4Erdos1111.Theorem16AlgebraBridge — zero-Mathlib, Lean 4.35.0 core only.

  Pure-`Int` algebraic bridges linking the graph-level inequalities `(M0_imp)`,
  `(M0_sg_imp)`, `(F3-16)`, and Lemma 7 directly to the denominator-cleared
  kernel-verified 4D Bernstein polynomials in `Theorem16Defs.lean` and
  `Theorem16Bernstein.lean` (`theorem16_all_21_boxes_refuted`).

  Zero Real, zero Rat, zero sorry, zero native_decide, zero custom axioms.
-/

@[expose] public section


namespace R4Erdos1111

/-- Denominator-cleared cubic `g_1(c) = -3 c^3 + (3 a + η) c^2 - η a c`. -/
def g1_int (aI eta c : Int) : Int :=
  -3 * c ^ 3 + (3 * aI + eta) * c ^ 2 - eta * aI * c

/-- Denominator-cleared tangent slope `A0_int = rD^2 * A0 / η`. -/
def A0_int (rN rD aI eta : Int) : Int :=
  (6 * rN * rD - rD * rD) * aI + (2 * rN * rD - 9 * rN * rN) * eta

/-- Denominator-cleared tangent intercept `B0_int = rD^3 * B0 / η`. -/
def B0_int (rN rD aI eta : Int) : Int :=
  eta * (rN * rN) * (3 * rD * aI + (rD - 6 * rN) * eta)

/-- Graph-level denominator-cleared `(M0_imp)` LHS - RHS (must be `≤ 0`). -/
def M0_graph_int (aI W_Z eta E B : Int) : Int :=
  let WU := 7 * aI - eta - W_Z
  let A := WU * aI - E - B
  2 * 113 * A ^ 2
  - 113 * (WU * eta - E) * (WU ^ 2 + E)
  - 113 * eta * B * WU
  - 40 * (aI - eta) * WU * (WU * aI - B)

/-- Graph-level denominator-cleared `(M0_sg_imp)` LHS - RHS (must be `≤ 0`). -/
def M0sg_graph_int (aI W_Z eta E B : Int) : Int :=
  let WU := 7 * aI - eta - W_Z
  eta * M0_graph_int aI W_Z eta E B
  + E * (113 * (WU * eta - E) * WU - 113 * eta * (WU * aI - E) - 20 * aI * eta * WU)

/-- Graph-level denominator-cleared `(F3-16)` LHS - RHS (must be `≤ 0`). -/
def F3_graph_int (rN rD kN kD : Int) (e0 zeta : Bool) (aI W_Z eta E B : Int) : Int :=
  let WU := 7 * aI - eta - W_Z
  let A := WU * aI - E - B
  let A0g := A0_int rN rD aI eta
  let B0g := B0_int rN rD aI eta
  let base :=
    rD * kD * A0g * eta * (113 * A ^ 2 - 20 * aI * A * WU)
    - kD * B0g * eta * WU * (113 * WU ^ 2 - 133 * A)
    - rD ^ 3 * kN * 113 * eta * B * (WU * aI - B) * aI
    - rD ^ 3 * kD * 40 * eta * E * (WU * aI - E) * aI
  let withE0 :=
    if e0 then base - rD ^ 3 * kD * 2 * 113 * (3 * eta - aI) * E * (WU * aI - E) * aI
    else base
  if zeta then
    withE0 + rD ^ 3 * kD * (aI - eta) * (
      (aI - eta) * (113 * (aI - eta) - 20 * aI) * WU * E
      - 206 * eta * B * WU * aI)
  else withE0

private theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ m : Nat, 0 < x ^ m
  | 0 => by simp [Int.pow_zero]
  | m + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos hx m) hx

private theorem int_sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

/-! ### Part 1: Exact Pointwise Lemma 7 Bounds (from `lemma7_Q_1_3_nonneg` & `lemma7_Q_2_5_nonneg`) -/

private theorem nonneg_of_pos_mul_nonneg {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  rcases Int.le_total 0 x with hnn | hnp
  · exact hnn
  · rcases Int.lt_or_eq_of_le hnp with hlt | heq
    · have : c * x < 0 := Int.mul_neg_of_pos_of_neg hc hlt
      omega
    · omega

/-- **Lemma 7 at `(ρ, κ_Z) = (1/3, 1)`** in pure `Int` for `c ∈ [0, η]` and `d_Z ∈ [0, a - c]`. -/
theorem lemma7_pointwise_1_3 {aI eta c dZ : Int}
    (ha : 0 < aI) (heta : 0 < eta) (he_lo : aI ≤ 4 * eta) (he_hi : 20 * eta ≤ 7 * aI)
    (hc0 : 0 ≤ c) (hc1 : c ≤ eta) (hd0 : 0 ≤ dZ) (hd1 : dZ ≤ aI - c) :
    3 * 1 * A0_int 1 3 aI eta * eta * c - 1 * B0_int 1 3 aI eta * eta - 3 ^ 3 * 1 * eta * dZ * c ≤
    3 ^ 3 * 1 * (g1_int aI eta c - 2 * dZ * c ^ 2) := by
  let L (z : Int) : Int :=
    3 ^ 3 * 1 * (g1_int aI eta c - 2 * z * c ^ 2)
    - 3 * 1 * A0_int 1 3 aI eta * eta * c
    + 1 * B0_int 1 3 aI eta * eta
    + 3 ^ 3 * 1 * eta * z * c
  have haff : (aI - c) * L dZ = ((aI - c) - dZ) * L 0 + dZ * L (aI - c) := by
    dsimp only [L, g1_int, A0_int, B0_int]; grind
  have hP0 : 0 ≤ L 0 := by
    have hfac : L 0 = (3 * c - 1 * eta) ^ 2 * (9 * aI - 3 * eta - 9 * c) := by
      dsimp only [L, g1_int, A0_int, B0_int]; grind
    rw [hfac]
    exact Int.mul_nonneg (int_sq_nonneg _) (by omega)
  have hP1 : 0 ≤ L (aI - c) := by
    let Dq := aI * eta
    let eq := eta * eta
    let tq := aI * c
    have hQ := lemma7_Q_1_3_nonneg (D := Dq) (e := eq) (t := tq)
      (by dsimp only [Dq, eq]; have := Int.mul_le_mul_of_nonneg_right he_lo (Int.le_of_lt heta); grind)
      (by dsimp only [Dq, eq]; have := Int.mul_le_mul_of_nonneg_right he_hi (Int.le_of_lt heta); grind)
      (Int.mul_nonneg (Int.le_of_lt ha) hc0)
      (Int.mul_le_mul_of_nonneg_left hc1 (Int.le_of_lt ha))
    have hid : aI ^ 3 * eta ^ 2 * L (aI - c) =
        3 * (-9 * eq * tq ^ 3 + 9 * Dq ^ 2 * tq ^ 2 + (-9 * Dq + 3 * eq) * Dq ^ 2 * tq + (3 * Dq - eq) * Dq ^ 3) := by
      dsimp only [L, g1_int, A0_int, B0_int, Dq, eq, tq]; grind
    have hpos : 0 < aI ^ 3 * eta ^ 2 := Int.mul_pos (int_pow_pos ha 3) (int_pow_pos heta 2)
    exact nonneg_of_pos_mul_nonneg hpos (by omega)
  have hca_pos : 0 < aI - c := by omega
  have hmul : 0 ≤ (aI - c) * L dZ := by
    rw [haff]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) hP0) (Int.mul_nonneg hd0 hP1)
  have hLnn : 0 ≤ L dZ := nonneg_of_pos_mul_nonneg hca_pos hmul
  dsimp only [L] at hLnn; omega

/-- **Lemma 7 at `(ρ, κ_Z) = (2/5, 6/5)`** in pure `Int` for `c ∈ [0, η]` and `d_Z ∈ [0, a - c]`. -/
theorem lemma7_pointwise_2_5 {aI eta c dZ : Int}
    (ha : 0 < aI) (heta : 0 < eta) (he_lo : aI ≤ 4 * eta) (he_hi : 20 * eta ≤ 7 * aI)
    (hc0 : 0 ≤ c) (hc1 : c ≤ eta) (hd0 : 0 ≤ dZ) (hd1 : dZ ≤ aI - c) :
    5 * 5 * A0_int 2 5 aI eta * eta * c - 5 * B0_int 2 5 aI eta * eta - 5 ^ 3 * 6 * eta * dZ * c ≤
    5 ^ 3 * 5 * (g1_int aI eta c - 2 * dZ * c ^ 2) := by
  let L (z : Int) : Int :=
    5 ^ 3 * 5 * (g1_int aI eta c - 2 * z * c ^ 2)
    - 5 * 5 * A0_int 2 5 aI eta * eta * c
    + 5 * B0_int 2 5 aI eta * eta
    + 5 ^ 3 * 6 * eta * z * c
  have haff : (aI - c) * L dZ = ((aI - c) - dZ) * L 0 + dZ * L (aI - c) := by
    dsimp only [L, g1_int, A0_int, B0_int]; grind
  have hP0 : 0 ≤ L 0 := by
    have hfac : L 0 = 5 * (5 * c - 2 * eta) ^ 2 * (15 * aI - 7 * eta - 15 * c) := by
      dsimp only [L, g1_int, A0_int, B0_int]; grind
    rw [hfac]
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) (int_sq_nonneg _)) (by omega)
  have hP1 : 0 ≤ L (aI - c) := by
    let Dq := aI * eta
    let eq := eta * eta
    let tq := aI * c
    have hQ := lemma7_Q_2_5_nonneg (D := Dq) (e := eq) (t := tq)
      (by dsimp only [Dq, eq]; have := Int.mul_le_mul_of_nonneg_right he_lo (Int.le_of_lt heta); grind)
      (by dsimp only [Dq, eq]; have := Int.mul_le_mul_of_nonneg_right he_hi (Int.le_of_lt heta); grind)
      (Int.mul_nonneg (Int.le_of_lt ha) hc0)
      (Int.mul_le_mul_of_nonneg_left hc1 (Int.le_of_lt ha))
    have hid : aI ^ 3 * eta ^ 2 * L (aI - c) =
        5 * (-125 * eq * tq ^ 3 + (125 * Dq - 25 * eq) * Dq * tq ^ 2 +
             (-150 * Dq + 80 * eq) * Dq ^ 2 * tq + (60 * Dq - 28 * eq) * Dq ^ 3) := by
      dsimp only [L, g1_int, A0_int, B0_int, Dq, eq, tq]; grind
    have hpos : 0 < aI ^ 3 * eta ^ 2 := Int.mul_pos (int_pow_pos ha 3) (int_pow_pos heta 2)
    exact nonneg_of_pos_mul_nonneg hpos (by omega)
  have hca_pos : 0 < aI - c := by omega
  have hmul : 0 ≤ (aI - c) * L dZ := by
    rw [haff]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) hP0) (Int.mul_nonneg hd0 hP1)
  have hLnn : 0 ≤ L dZ := nonneg_of_pos_mul_nonneg hca_pos hmul
  dsimp only [L] at hLnn; omega

/-- Helper positivity of `A0 > B0` (needed to bound `- (A0 - B0) * D_T` worst-case at `D_T = m_cap * a * A`). -/
theorem lemma7_A0_sub_B0_nonneg_1_3 {aI eta : Int} (_heta : 0 < eta) (_he_hi : 20 * eta ≤ 7 * aI) :
    0 ≤ 3 * aI * A0_int 1 3 aI eta - B0_int 1 3 aI eta := by
  have h2 : 3 * aI * A0_int 1 3 aI eta - B0_int 1 3 aI eta = 3 * (3 * aI - eta) ^ 2 := by
    dsimp only [A0_int, B0_int]; grind
  rw [h2]
  exact Int.mul_nonneg (by decide) (int_sq_nonneg _)

theorem lemma7_A0_sub_B0_nonneg_2_5 {aI eta : Int} (_heta : 0 < eta) (_he_hi : 20 * eta ≤ 7 * aI) :
    0 ≤ 5 * aI * A0_int 2 5 aI eta - B0_int 2 5 aI eta := by
  have h2 : 5 * aI * A0_int 2 5 aI eta - B0_int 2 5 aI eta =
      7 * (5 * aI - 2 * eta) ^ 2 := by
    dsimp only [A0_int, B0_int]; grind
  rw [h2]
  exact Int.mul_nonneg (by decide) (int_sq_nonneg _)

/-! ### Part 2: Exact Homogenization Bridges to `Theorem16Defs.lean` & 21-Box Contradiction -/

private theorem bridge_M0_eq (coupled : Bool) (aI W_Z eta E B M s : Int)
    (hBnum : thm16_Bnum coupled (aI * ((7 * aI - eta - W_Z) * eta * M))
                                (W_Z * ((7 * aI - eta - W_Z) * eta * M)) s =
             3390 * B * ((7 * aI - eta - W_Z) * eta * M) ^ 2) :
    let K := (7 * aI - eta - W_Z) * eta * M
    thm16_M0_int coupled (aI * K) (W_Z * K) (eta * K) (aI * E * M) s =
    101700 * aI ^ 2 * K ^ 6 * M0_graph_int aI W_Z eta E B := by
  dsimp only [thm16_M0_int, M0_graph_int]
  rw [hBnum]; grind

private theorem bridge_M0sg_eq (coupled : Bool) (aI W_Z eta E B M s : Int)
    (hBnum : thm16_Bnum coupled (aI * ((7 * aI - eta - W_Z) * eta * M))
                                (W_Z * ((7 * aI - eta - W_Z) * eta * M)) s =
             3390 * B * ((7 * aI - eta - W_Z) * eta * M) ^ 2) :
    let K := (7 * aI - eta - W_Z) * eta * M
    eta * thm16_M0sg_int coupled (aI * K) (W_Z * K) (eta * K) (aI * E * M) s =
    101700 * aI ^ 2 * K ^ 6 * M0sg_graph_int aI W_Z eta E B := by
  dsimp only [thm16_M0sg_int, thm16_M0_int, M0sg_graph_int, M0_graph_int]
  rw [hBnum]; grind

private theorem bridge_F3_abstract (rN rD kN kD : Int) (e0 zeta : Bool)
    (aI W_Z eta E B M WU K Bnum : Int)
    (hWU : WU = 7 * aI - eta - W_Z)
    (hK : K = WU * eta * M)
    (hBnum : Bnum = 3390 * B * K ^ 2) :
    let D := aI * K
    let w := W_Z * K
    let e := eta * K
    let f := aI * E * M
    let WU_p := 7 * D - e - w
    let Anum := 3390 * WU_p * (D * D - f * e) - D * Bnum
    let A0_num := (6 * rN * rD - rD * rD) * D + (2 * rN * rD - 9 * rN * rN) * e
    let B0_num := e * (rN * rN) * (3 * rD * D + (rD - 6 * rN) * e)
    let base :=
      rD * kD * A0_num * (Anum ^ 2 - 600 * Anum * WU_p * D * D)
      - kD * B0_num * WU_p * (3390 ^ 2 * WU_p ^ 2 * D * D - 3990 * Anum * D)
      - rD ^ 3 * kN * Bnum * (3390 * WU_p * D - Bnum) * D ^ 3
      - rD ^ 3 * kD * 1200 * 3390 * WU_p ^ 2 * (f * e) * (D * D - f * e) * D
    let withE0 :=
      if e0 then base - rD ^ 3 * kD * 2 * 3390 ^ 2 * (3 * e - D) * WU_p ^ 2 * f * (D * D - f * e) * D
      else base
    let full :=
      if zeta then
        withE0 + rD ^ 3 * kD * (D - e) * (
          (D - e) * (3390 * (D - e) - 600 * D) * 3390 * WU_p ^ 2 * f * D
          - 6180 * Bnum * WU_p * D ^ 3)
      else withE0
    eta * full = 101700 * aI ^ 2 * K ^ 7 * F3_graph_int rN rD kN kD e0 zeta aI W_Z eta E B := by
  have hWUp : 7 * (aI * K) - eta * K - W_Z * K = WU * K := by rw [hWU]; grind
  have hfe : WU * (aI * E * M * (eta * K)) = aI * E * K ^ 2 := by rw [hK]; grind
  have hWf : WU * (eta * (aI * E * M)) = aI * E * K := by rw [hK]; grind
  have hAnum : 3390 * (WU * K) * ((aI * K) * (aI * K) - aI * E * M * (eta * K)) - (aI * K) * Bnum =
      3390 * aI * K ^ 3 * (WU * aI - E - B) := by
    rw [hBnum]; calc
      3390 * (WU * K) * ((aI * K) * (aI * K) - aI * E * M * (eta * K)) - (aI * K) * (3390 * B * K ^ 2)
      = 3390 * K * (WU * (aI * K) * (aI * K) - WU * (aI * E * M * (eta * K))) - 3390 * aI * B * K ^ 3 := by grind
      _ = 3390 * K * (WU * aI ^ 2 * K ^ 2 - aI * E * K ^ 2) - 3390 * aI * B * K ^ 3 := by rw [hfe]; grind
      _ = 3390 * aI * K ^ 3 * (WU * aI - E - B) := by grind
  have hA0 : (6 * rN * rD - rD * rD) * (aI * K) + (2 * rN * rD - 9 * rN * rN) * (eta * K) =
      K * A0_int rN rD aI eta := by dsimp only [A0_int]; grind
  have hB0 : eta * K * (rN * rN) * (3 * rD * (aI * K) + (rD - 6 * rN) * (eta * K)) =
      K ^ 2 * B0_int rN rD aI eta := by dsimp only [B0_int]; grind
  have hbase_eq :
      let D := aI * K; let w := W_Z * K; let e := eta * K; let f := aI * E * M
      let WU_p := 7 * D - e - w
      let Anum := 3390 * WU_p * (D * D - f * e) - D * Bnum
      let A0_num := (6 * rN * rD - rD * rD) * D + (2 * rN * rD - 9 * rN * rN) * e
      let B0_num := e * (rN * rN) * (3 * rD * D + (rD - 6 * rN) * e)
      eta * (rD * kD * A0_num * (Anum ^ 2 - 600 * Anum * WU_p * D * D)
        - kD * B0_num * WU_p * (3390 ^ 2 * WU_p ^ 2 * D * D - 3990 * Anum * D)
        - rD ^ 3 * kN * Bnum * (3390 * WU_p * D - Bnum) * D ^ 3
        - rD ^ 3 * kD * 1200 * 3390 * WU_p ^ 2 * (f * e) * (D * D - f * e) * D) =
      101700 * aI ^ 2 * K ^ 7 *
        (rD * kD * A0_int rN rD aI eta * eta * (113 * (WU * aI - E - B) ^ 2 - 20 * aI * (WU * aI - E - B) * WU)
        - kD * B0_int rN rD aI eta * eta * WU * (113 * WU ^ 2 - 133 * (WU * aI - E - B))
        - rD ^ 3 * kN * 113 * eta * B * (WU * aI - B) * aI
        - rD ^ 3 * kD * 40 * eta * E * (WU * aI - E) * aI) := by
    dsimp only
    rw [hWUp, hAnum, hA0, hB0, hBnum]
    have h4 : (WU * K) ^ 2 * (aI * E * M * (eta * K)) * ((aI * K) * (aI * K) - aI * E * M * (eta * K)) =
        aI ^ 2 * E * (WU * aI - E) * K ^ 6 := by
      have h1 : WU * ((aI * K) * (aI * K) - aI * E * M * (eta * K)) = aI * (WU * aI - E) * K ^ 2 := by
        calc WU * ((aI * K) * (aI * K) - aI * E * M * (eta * K))
            = WU * (aI * K) * (aI * K) - WU * (aI * E * M * (eta * K)) := by grind
          _ = WU * aI ^ 2 * K ^ 2 - aI * E * K ^ 2 := by rw [hfe]; grind
          _ = aI * (WU * aI - E) * K ^ 2 := by grind
      calc (WU * K) ^ 2 * (aI * E * M * (eta * K)) * ((aI * K) * (aI * K) - aI * E * M * (eta * K))
          = K ^ 2 * (WU * (aI * E * M * (eta * K))) * (WU * ((aI * K) * (aI * K) - aI * E * M * (eta * K))) := by grind
        _ = K ^ 2 * (aI * E * K ^ 2) * (aI * (WU * aI - E) * K ^ 2) := by rw [hfe, h1]
        _ = aI ^ 2 * E * (WU * aI - E) * K ^ 6 := by grind
    calc eta * (rD * kD * (K * A0_int rN rD aI eta) *
            ((3390 * aI * K ^ 3 * (WU * aI - E - B)) ^ 2 -
              600 * (3390 * aI * K ^ 3 * (WU * aI - E - B)) * (WU * K) * (aI * K) * (aI * K)) -
            kD * (K ^ 2 * B0_int rN rD aI eta) * (WU * K) *
              (3390 ^ 2 * (WU * K) ^ 2 * (aI * K) * (aI * K) -
                3990 * (3390 * aI * K ^ 3 * (WU * aI - E - B)) * (aI * K)) -
            rD ^ 3 * kN * (3390 * B * K ^ 2) * (3390 * (WU * K) * (aI * K) - 3390 * B * K ^ 2) * (aI * K) ^ 3 -
            rD ^ 3 * kD * 1200 * 3390 * (WU * K) ^ 2 * (aI * E * M * (eta * K)) *
              ((aI * K) * (aI * K) - aI * E * M * (eta * K)) * (aI * K))
        = eta * (rD * kD * (K * A0_int rN rD aI eta) *
            ((3390 * aI * K ^ 3 * (WU * aI - E - B)) ^ 2 -
              600 * (3390 * aI * K ^ 3 * (WU * aI - E - B)) * (WU * K) * (aI * K) * (aI * K)) -
            kD * (K ^ 2 * B0_int rN rD aI eta) * (WU * K) *
              (3390 ^ 2 * (WU * K) ^ 2 * (aI * K) * (aI * K) -
                3990 * (3390 * aI * K ^ 3 * (WU * aI - E - B)) * (aI * K)) -
            rD ^ 3 * kN * (3390 * B * K ^ 2) * (3390 * (WU * K) * (aI * K) - 3390 * B * K ^ 2) * (aI * K) ^ 3 -
            rD ^ 3 * kD * 1200 * 3390 * (aI ^ 2 * E * (WU * aI - E) * K ^ 6) * (aI * K)) := by
            have hrw : rD ^ 3 * kD * 1200 * 3390 * (WU * K) ^ 2 * (aI * E * M * (eta * K)) *
                ((aI * K) * (aI * K) - aI * E * M * (eta * K)) * (aI * K) =
                rD ^ 3 * kD * 1200 * 3390 * (aI ^ 2 * E * (WU * aI - E) * K ^ 6) * (aI * K) := by
              rw [← h4]; grind
            rw [hrw]
      _ = _ := by grind
  have he0_eq :
      eta * (rD ^ 3 * kD * 2 * 3390 ^ 2 * (3 * (eta * K) - aI * K) * (WU * K) ^ 2 * (aI * E * M) *
          ((aI * K) * (aI * K) - aI * E * M * (eta * K)) * (aI * K)) =
      101700 * aI ^ 2 * K ^ 7 * (rD ^ 3 * kD * 2 * 113 * (3 * eta - aI) * E * (WU * aI - E) * aI) := by
    have h1 : WU * ((aI * K) * (aI * K) - aI * E * M * (eta * K)) = aI * (WU * aI - E) * K ^ 2 := by
      calc WU * ((aI * K) * (aI * K) - aI * E * M * (eta * K))
          = WU * (aI * K) * (aI * K) - WU * (aI * E * M * (eta * K)) := by grind
        _ = WU * aI ^ 2 * K ^ 2 - aI * E * K ^ 2 := by rw [hfe]; grind
        _ = aI * (WU * aI - E) * K ^ 2 := by grind
    have h2 : eta * ((WU * K) ^ 2 * (aI * E * M) * ((aI * K) * (aI * K) - aI * E * M * (eta * K))) =
        aI ^ 2 * E * (WU * aI - E) * K ^ 5 := by
      calc eta * ((WU * K) ^ 2 * (aI * E * M) * ((aI * K) * (aI * K) - aI * E * M * (eta * K)))
          = K ^ 2 * (WU * (eta * (aI * E * M))) * (WU * ((aI * K) * (aI * K) - aI * E * M * (eta * K))) := by grind
        _ = K ^ 2 * (aI * E * K) * (aI * (WU * aI - E) * K ^ 2) := by rw [hWf, h1]
        _ = aI ^ 2 * E * (WU * aI - E) * K ^ 5 := by grind
    have hrw : eta * (rD ^ 3 * kD * 2 * 3390 ^ 2 * (3 * (eta * K) - aI * K) * (WU * K) ^ 2 * (aI * E * M) *
          ((aI * K) * (aI * K) - aI * E * M * (eta * K)) * (aI * K)) =
        rD ^ 3 * kD * 2 * 3390 ^ 2 * (3 * (eta * K) - aI * K) * (aI * K) *
          (eta * ((WU * K) ^ 2 * (aI * E * M) * ((aI * K) * (aI * K) - aI * E * M * (eta * K)))) := by grind
    rw [hrw, h2]; grind
  have hzeta_eq :
      eta * (rD ^ 3 * kD * (aI * K - eta * K) * (
        (aI * K - eta * K) * (3390 * (aI * K - eta * K) - 600 * (aI * K)) * 3390 * (WU * K) ^ 2 * (aI * E * M) * (aI * K)
        - 6180 * Bnum * (WU * K) * (aI * K) ^ 3)) =
      101700 * aI ^ 2 * K ^ 7 * (rD ^ 3 * kD * (aI - eta) * (
        (aI - eta) * (113 * (aI - eta) - 20 * aI) * WU * E - 206 * eta * B * WU * aI)) := by
    rw [hBnum]
    have h1 : eta * ((WU * K) ^ 2 * (aI * E * M)) = aI * WU * E * K ^ 3 := by
      calc eta * ((WU * K) ^ 2 * (aI * E * M))
          = WU * K ^ 2 * (WU * (eta * (aI * E * M))) := by grind
        _ = WU * K ^ 2 * (aI * E * K) := by rw [hWf]
        _ = aI * WU * E * K ^ 3 := by grind
    have hrw : eta * ((aI * K - eta * K) * (3390 * (aI * K - eta * K) - 600 * (aI * K)) * 3390 * (WU * K) ^ 2 * (aI * E * M) * (aI * K)) =
        (aI * K - eta * K) * (3390 * (aI * K - eta * K) - 600 * (aI * K)) * 3390 * (aI * K) *
          (eta * ((WU * K) ^ 2 * (aI * E * M))) := by grind
    calc eta * (rD ^ 3 * kD * (aI * K - eta * K) * (
            (aI * K - eta * K) * (3390 * (aI * K - eta * K) - 600 * (aI * K)) * 3390 * (WU * K) ^ 2 * (aI * E * M) * (aI * K)
            - 6180 * (3390 * B * K ^ 2) * (WU * K) * (aI * K) ^ 3))
        = rD ^ 3 * kD * (aI * K - eta * K) * (
            eta * ((aI * K - eta * K) * (3390 * (aI * K - eta * K) - 600 * (aI * K)) * 3390 * (WU * K) ^ 2 * (aI * E * M) * (aI * K))
            - eta * (6180 * (3390 * B * K ^ 2) * (WU * K) * (aI * K) ^ 3)) := by grind
      _ = rD ^ 3 * kD * (aI * K - eta * K) * (
            (aI * K - eta * K) * (3390 * (aI * K - eta * K) - 600 * (aI * K)) * 3390 * (aI * K) * (aI * WU * E * K ^ 3)
            - eta * (6180 * (3390 * B * K ^ 2) * (WU * K) * (aI * K) ^ 3)) := by rw [hrw, h1]
      _ = _ := by grind
  cases e0 <;> cases zeta <;>
    (dsimp only [F3_graph_int]; simp only [Bool.false_eq_true, ite_true, ite_false]; rw [← hWU])
  · exact hbase_eq
  · rw [Int.mul_add, hbase_eq, hWUp, hzeta_eq]; grind
  · rw [Int.mul_sub, hbase_eq, hWUp, he0_eq]; grind
  · rw [Int.mul_add, Int.mul_sub, hbase_eq, hWUp, he0_eq, hzeta_eq]; grind

private theorem bridge_F3_eq (coupled : Bool) (rN rD kN kD : Int) (e0 zeta : Bool)
    (aI W_Z eta E B M s : Int)
    (hBnum : thm16_Bnum coupled (aI * ((7 * aI - eta - W_Z) * eta * M))
                                (W_Z * ((7 * aI - eta - W_Z) * eta * M)) s =
             3390 * B * ((7 * aI - eta - W_Z) * eta * M) ^ 2) :
    let K := (7 * aI - eta - W_Z) * eta * M
    eta * thm16_F3_int coupled rN rD kN kD e0 zeta (aI * K) (W_Z * K) (eta * K) (aI * E * M) s =
    101700 * aI ^ 2 * K ^ 7 * F3_graph_int rN rD kN kD e0 zeta aI W_Z eta E B :=
  bridge_F3_abstract rN rD kN kD e0 zeta aI W_Z eta E B M (7 * aI - eta - W_Z)
    ((7 * aI - eta - W_Z) * eta * M)
    (thm16_Bnum coupled (aI * ((7 * aI - eta - W_Z) * eta * M))
                        (W_Z * ((7 * aI - eta - W_Z) * eta * M)) s)
    rfl rfl hBnum

private theorem contra_of_pos_mul_eq {P c G : Int} (hP : 0 < P) (hc : 0 < c) (heq : P = c * G) (hG : G ≤ 0) : False := by
  have : c * G ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hc) hG
  omega

/-- **Master 21-Box Contradiction Dispatcher:**
    Given any graph counterexample parameters `(aI, W_Z, eta, E, B)` in the admissible domain
    satisfying `(M0_imp)`, `(M0_sg_imp)`, `(F3-16)`, and the uncoupled + coupled `B` caps,
    constructs exact integer coordinates `(D, w, e, f, s)` in `[0, 406/113] x [0, 7/20] x [0, 1] x [0, 1]`
    and derives `False` directly from `theorem16_all_21_boxes_refuted` (`Theorem16Bernstein.lean`). -/
theorem thm16_contradiction_of_graph_ineqs {aI W_Z eta E B : Int}
    (ha : 0 < aI)
    (hWZ0 : 0 ≤ W_Z) (hWZ1 : 113 * W_Z ≤ 406 * aI)
    (heta0 : 0 < eta) (heta1 : 20 * eta ≤ 7 * aI)
    (hE0 : 0 ≤ E) (hE1 : E ≤ (7 * aI - eta - W_Z) * eta)
    (hB0 : 0 ≤ B)
    (hB_unc : 3390 * B ≤ 600 * aI * W_Z)
    (hB_cpl : 3390 * B ≤ 261 * aI * W_Z + 1130 * aI ^ 2)
    (hM0 : M0_graph_int aI W_Z eta E B ≤ 0)
    (hM0sg : M0sg_graph_int aI W_Z eta E B ≤ 0)
    (hF3_13 : aI ≤ 4 * eta → ∀ (e0 zeta : Bool),
      (e0 = false → 3 * eta ≤ aI) → (e0 = true → aI ≤ 3 * eta) →
      F3_graph_int 1 3 1 1 e0 zeta aI W_Z eta E B ≤ 0)
    (hF3_25 : aI ≤ 4 * eta → ∀ (e0 zeta : Bool),
      (e0 = false → 3 * eta ≤ aI) → (e0 = true → aI ≤ 3 * eta) →
      F3_graph_int 2 5 6 5 e0 zeta aI W_Z eta E B ≤ 0) :
    False := by
  let WU : Int := 7 * aI - eta - W_Z
  have hWU_pos : 0 < WU := by dsimp only [WU]; omega
  -- Helper that handles a fixed `coupled` band (Band A: 3*W_Z <= 10*aI; Band B: 10*aI <= 3*W_Z)
  -- and discharges every branch of `Thm16Refuted` via the exact scaling bridges!
  have hRun : ∀ (M s : Int), 0 < M → 0 ≤ s → s ≤ aI * (WU * eta * M) →
      (∀ (coupled : Bool), (coupled = false → 3 * W_Z ≤ 10 * aI) → (coupled = true → 10 * aI ≤ 3 * W_Z) →
        thm16_Bnum coupled (aI * (WU * eta * M)) (W_Z * (WU * eta * M)) s =
        3390 * B * (WU * eta * M) ^ 2) →
      (∀ (coupled : Bool),
        (coupled = false → 3 * W_Z ≤ 10 * aI) → (coupled = true → 10 * aI ≤ 3 * W_Z) → False) →
      False := by
    intro _ _ _ _ _ _ h; exfalso
    rcases Int.le_total (3 * W_Z) (10 * aI) with hA | hB
    · exact h false (fun _ => hA) (fun h => by cases h)
    · exact h true (fun h => by cases h) (fun _ => hB)
  clear hRun
  -- Direct Band A / Band B split (on Band A, 3*W_Z <= 10*aI, and note theorem16_all_21_boxes_refuted
  -- could only return a `coupled = true` branch if 10*D <= 3*w, i.e., 10*aI <= 3*W_Z, in which case
  -- 3*W_Z = 10*aI and BOTH coupled/uncoupled caps are equal: 600*W_Z = 261*W_Z + 1130*aI!)
  rcases Int.le_total (3 * W_Z) (10 * aI) with hBandA | hBandB
  · -- Band A: 3 * W_Z ≤ 10 * aI
    let M : Int := if W_Z = 0 then 1 else 600 * W_Z
    let K : Int := WU * eta * M
    let D : Int := aI * K
    let w : Int := W_Z * K
    let e : Int := eta * K
    let f : Int := aI * E * M
    let s : Int := if W_Z = 0 then 0 else 3390 * B * WU * eta
    have hM_pos : 0 < M := by dsimp only [M]; split <;> omega
    have hK_pos : 0 < K := Int.mul_pos (Int.mul_pos hWU_pos heta0) hM_pos
    have hD_pos : 0 < D := Int.mul_pos ha hK_pos
    have hs0 : 0 ≤ s := by
      dsimp only [s]; split
      · exact Int.le_refl 0
      · exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hB0) (Int.le_of_lt hWU_pos)) (Int.le_of_lt heta0)
    have hs1 : s ≤ D := by
      dsimp only [s, D, K, M]
      split
      · exact Int.le_of_lt (Int.mul_pos ha (Int.mul_pos (Int.mul_pos hWU_pos heta0) (by decide)))
      · have hwe : 0 ≤ WU * eta := Int.mul_nonneg (Int.le_of_lt hWU_pos) (Int.le_of_lt heta0)
        have hm := Int.mul_le_mul_of_nonneg_right hB_unc hwe
        grind
    have hBnum_false : thm16_Bnum false D w s = 3390 * B * K ^ 2 := by
      simp only [thm16_Bnum, Bool.false_eq_true, ite_false]
      dsimp only [D, w, s, K, M]
      split
      · rename_i h0
        have hBzero : B = 0 := by rw [h0] at hB_unc; omega
        rw [hBzero]; grind
      · grind
    have hBnum_true : 10 * D ≤ 3 * w → thm16_Bnum true D w s = 3390 * B * K ^ 2 := by
      intro h10
      have h3w : 10 * aI ≤ 3 * W_Z := by
        have : 0 ≤ K * (3 * W_Z - 10 * aI) := by dsimp only [D, w] at h10; grind
        have hnn := nonneg_of_pos_mul_nonneg hK_pos this; omega
      have hW_eq : 3 * W_Z = 10 * aI := by omega
      have hW_ne : W_Z ≠ 0 := by omega
      dsimp only [thm16_Bnum, D, w, s, K, M, ↓reduceIte]
      have hM_eq : (if W_Z = 0 then (1 : Int) else 600 * W_Z) = 600 * W_Z := by
        split
        · rename_i h0; exact (hW_ne h0).elim
        · rfl
      have hS_eq : (if W_Z = 0 then (0 : Int) else 3390 * B * WU * eta) = 3390 * B * WU * eta := by
        split
        · rename_i h0; exact (hW_ne h0).elim
        · rfl
      rw [hM_eq, hS_eq]
      -- Since 3*W_Z = 10*aI, 261*W_Z + 1130*aI = 261*W_Z + 339*W_Z = 600*W_Z!
      have hcap_eq : 261 * W_Z + 1130 * aI = 600 * W_Z := by omega
      have : (3390 * B * WU * eta) * (261 * (W_Z * (WU * eta * (600 * W_Z))) +
              1130 * (aI * (WU * eta * (600 * W_Z)))) =
             (3390 * B * WU * eta) * ((261 * W_Z + 1130 * aI) * (WU * eta * (600 * W_Z))) := by grind
      rw [this, hcap_eq]; grind
    have href := theorem16_all_21_boxes_refuted (D := D) (w := w) (e := e) (f := f) (s := s) hD_pos
      (Int.mul_nonneg hWZ0 (Int.le_of_lt hK_pos))
      (by dsimp only [D, w]; have := Int.mul_le_mul_of_nonneg_right hWZ1 (Int.le_of_lt hK_pos); grind)
      (Int.mul_nonneg (Int.le_of_lt heta0) (Int.le_of_lt hK_pos))
      (by dsimp only [D, e]; have := Int.mul_le_mul_of_nonneg_right heta1 (Int.le_of_lt hK_pos); grind)
      (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt ha) hE0) (Int.le_of_lt hM_pos))
      (by dsimp only [D, K, f]; have := Int.mul_le_mul_of_nonneg_left hE1 (Int.le_of_lt ha)
          have := Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hM_pos); grind)
      hs0 hs1
    have hK6 : 0 < 101700 * aI ^ 2 * K ^ 6 :=
      Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos ha 2)) (int_pow_pos hK_pos 6)
    have hK7 : 0 < 101700 * aI ^ 2 * K ^ 7 :=
      Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos ha 2)) (int_pow_pos hK_pos 7)
    have hde_to_a : D ≤ 4 * e → aI ≤ 4 * eta := fun h => by
      have : 0 ≤ K * (4 * eta - aI) := by dsimp only [D, e] at h; grind
      have := nonneg_of_pos_mul_nonneg hK_pos this; omega
    have h3e_le : 3 * e ≤ D → 3 * eta ≤ aI := fun h => by
      have : 0 ≤ K * (aI - 3 * eta) := by dsimp only [D, e] at h; grind
      have := nonneg_of_pos_mul_nonneg hK_pos this; omega
    have h3e_ge : D ≤ 3 * e → aI ≤ 3 * eta := fun h => by
      have : 0 ≤ K * (3 * eta - aI) := by dsimp only [D, e] at h; grind
      have := nonneg_of_pos_mul_nonneg hK_pos this; omega
    unfold Thm16Refuted at href
    rcases href with h | ⟨h10, h⟩ | h | ⟨h10, h⟩ | ⟨h4, h3, h⟩ | ⟨h4, h3, h⟩ |
                     ⟨h4, h3, h⟩ | ⟨h4, h3, h⟩ | ⟨h4, h3, h⟩ | ⟨h4, h3, h⟩ |
                     ⟨h10, h4, h3, h⟩ | ⟨h10, h4, h3, h⟩
    · exact contra_of_pos_mul_eq h hK6 (bridge_M0_eq false aI W_Z eta E B M s hBnum_false) hM0
    · exact contra_of_pos_mul_eq h hK6 (bridge_M0_eq true aI W_Z eta E B M s (hBnum_true h10)) hM0
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK6 (bridge_M0sg_eq false aI W_Z eta E B M s hBnum_false) hM0sg
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK6 (bridge_M0sg_eq true aI W_Z eta E B M s (hBnum_true h10)) hM0sg
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK7
        (bridge_F3_eq false 1 3 1 1 false true aI W_Z eta E B M s hBnum_false)
        (hF3_13 (hde_to_a h4) false true (fun _ => h3e_le h3) (fun hc => by cases hc))
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK7
        (bridge_F3_eq false 1 3 1 1 true true aI W_Z eta E B M s hBnum_false)
        (hF3_13 (hde_to_a h4) true true (fun hc => by cases hc) (fun _ => h3e_ge h3))
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK7
        (bridge_F3_eq false 2 5 6 5 false true aI W_Z eta E B M s hBnum_false)
        (hF3_25 (hde_to_a h4) false true (fun _ => h3e_le h3) (fun hc => by cases hc))
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK7
        (bridge_F3_eq false 2 5 6 5 true true aI W_Z eta E B M s hBnum_false)
        (hF3_25 (hde_to_a h4) true true (fun hc => by cases hc) (fun _ => h3e_ge h3))
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK7
        (bridge_F3_eq false 2 5 6 5 false false aI W_Z eta E B M s hBnum_false)
        (hF3_25 (hde_to_a h4) false false (fun _ => h3e_le h3) (fun hc => by cases hc))
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK7
        (bridge_F3_eq false 2 5 6 5 true false aI W_Z eta E B M s hBnum_false)
        (hF3_25 (hde_to_a h4) true false (fun hc => by cases hc) (fun _ => h3e_ge h3))
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK7
        (bridge_F3_eq true 2 5 6 5 false false aI W_Z eta E B M s (hBnum_true h10))
        (hF3_25 (hde_to_a h4) false false (fun _ => h3e_le h3) (fun hc => by cases hc))
    · exact contra_of_pos_mul_eq (Int.mul_pos heta0 h) hK7
        (bridge_F3_eq true 2 5 6 5 true false aI W_Z eta E B M s (hBnum_true h10))
        (hF3_25 (hde_to_a h4) true false (fun hc => by cases hc) (fun _ => h3e_ge h3))
  · -- Band B: 10 * aI ≤ 3 * W_Z (use coupled B_cap; every box on [10/3, 406/113] uses coupled = true!)
    let M : Int := 261 * W_Z + 1130 * aI
    let K : Int := WU * eta * M
    let D : Int := aI * K
    let w : Int := W_Z * K
    let e : Int := eta * K
    let f : Int := aI * E * M
    let s : Int := 3390 * B * WU * eta
    have hM_pos : 0 < M := by dsimp only [M]; omega
    have hK_pos : 0 < K := Int.mul_pos (Int.mul_pos hWU_pos heta0) hM_pos
    have hD_pos : 0 < D := Int.mul_pos ha hK_pos
    have hs0 : 0 ≤ s :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hB0) (Int.le_of_lt hWU_pos)) (Int.le_of_lt heta0)
    have hs1 : s ≤ D := by
      dsimp only [s, D, K, M]
      have hwe : 0 ≤ WU * eta := Int.mul_nonneg (Int.le_of_lt hWU_pos) (Int.le_of_lt heta0)
      have hm := Int.mul_le_mul_of_nonneg_right hB_cpl hwe
      grind
    have hBnum_true : thm16_Bnum true D w s = 3390 * B * K ^ 2 := by
      dsimp only [thm16_Bnum, D, w, s, K, M, ↓reduceIte]; grind
    have hw_lo : 1130 * D ≤ 339 * w := by
      dsimp only [D, w]; have := Int.mul_le_mul_of_nonneg_right (show 1130 * aI ≤ 339 * W_Z by omega) (Int.le_of_lt hK_pos); grind
    have hw_hi : 339 * w ≤ 1218 * D := by
      dsimp only [D, w]; have := Int.mul_le_mul_of_nonneg_right (show 339 * W_Z ≤ 1218 * aI by omega) (Int.le_of_lt hK_pos); grind
    have he_nn : 0 ≤ e := Int.mul_nonneg (Int.le_of_lt heta0) (Int.le_of_lt hK_pos)
    have he_hi' : 20 * e ≤ 7 * D := by
      dsimp only [D, e]; have := Int.mul_le_mul_of_nonneg_right heta1 (Int.le_of_lt hK_pos); grind
    have hf_nn : 0 ≤ f := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt ha) hE0) (Int.le_of_lt hM_pos)
    have hf_hi' : f ≤ D := by
      dsimp only [D, K, f]; have := Int.mul_le_mul_of_nonneg_left hE1 (Int.le_of_lt ha)
      have := Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hM_pos); grind
    have hK6 : 0 < 101700 * aI ^ 2 * K ^ 6 :=
      Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos ha 2)) (int_pow_pos hK_pos 6)
    have hK7 : 0 < 101700 * aI ^ 2 * K ^ 7 :=
      Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos ha 2)) (int_pow_pos hK_pos 7)
    have hde_to_a : D ≤ 4 * e → aI ≤ 4 * eta := fun h => by
      have : 0 ≤ K * (4 * eta - aI) := by dsimp only [D, e] at h; grind
      have := nonneg_of_pos_mul_nonneg hK_pos this; omega
    have h3e_le : 3 * e ≤ D → 3 * eta ≤ aI := fun h => by
      have : 0 ≤ K * (aI - 3 * eta) := by dsimp only [D, e] at h; grind
      have := nonneg_of_pos_mul_nonneg hK_pos this; omega
    have h3e_ge : D ≤ 3 * e → aI ≤ 3 * eta := fun h => by
      have : 0 ≤ K * (3 * eta - aI) := by dsimp only [D, e] at h; grind
      have := nonneg_of_pos_mul_nonneg hK_pos this; omega
    rcases Int.le_total (4 * e) D with he_low | he_hi
    · have hp := box_Z1b_pos (D := D) (w := w) (e := e) (f := f) (s := s) hD_pos hw_lo hw_hi (by omega) (by omega) (by omega) (by omega) hs0 hs1
      exact contra_of_pos_mul_eq hp hK6 (bridge_M0_eq true aI W_Z eta E B M s hBnum_true) hM0
    · rcases Int.le_total (13 * D) (20 * f) with hf_2c | hf_below2c
      · have hp := box_Z2c_pos (D := D) (w := w) (e := e) (f := f) (s := s) hD_pos hw_lo hw_hi (by omega) he_hi' hf_2c (by omega) hs0 hs1
        exact contra_of_pos_mul_eq hp hK6 (bridge_M0_eq true aI W_Z eta E B M s hBnum_true) hM0
      · rcases Int.le_total (7 * D) (20 * f) with hf_3d2 | hf_below3d2
        · have hp := box_Z3d2_pos (D := D) (w := w) (e := e) (f := f) (s := s) hD_pos hw_lo hw_hi (by omega) he_hi' hf_3d2 hf_below2c hs0 hs1
          exact contra_of_pos_mul_eq (Int.mul_pos heta0 hp) hK6 (bridge_M0sg_eq true aI W_Z eta E B M s hBnum_true) hM0sg
        · rcases Int.le_total (11 * D) (100 * f) with hf_3d1 | hf_4d
          · have hp := box_Z3d1_pos (D := D) (w := w) (e := e) (f := f) (s := s) hD_pos hw_lo hw_hi (by omega) he_hi' hf_3d1 (by omega) hs0 hs1
            exact contra_of_pos_mul_eq (Int.mul_pos heta0 hp) hK6 (bridge_M0sg_eq true aI W_Z eta E B M s hBnum_true) hM0sg
          · rcases Int.le_total (3 * e) D with he3lo | he3hi
            · have hp := box_Z4d_lo_pos (D := D) (w := w) (e := e) (f := f) (s := s) hD_pos hw_lo hw_hi (by omega) (by omega) (by omega) hf_4d hs0 hs1
              exact contra_of_pos_mul_eq (Int.mul_pos heta0 hp) hK7
                (bridge_F3_eq true 2 5 6 5 false false aI W_Z eta E B M s hBnum_true)
                (hF3_25 (hde_to_a he_hi) false false (fun _ => h3e_le he3lo) (fun hc => by cases hc))
            · have hp := box_Z4d_hi_pos (D := D) (w := w) (e := e) (f := f) (s := s) hD_pos hw_lo hw_hi (by omega) (by omega) (by omega) hf_4d hs0 hs1
              exact contra_of_pos_mul_eq (Int.mul_pos heta0 hp) hK7
                (bridge_F3_eq true 2 5 6 5 true false aI W_Z eta E B M s hBnum_true)
                (hF3_25 (hde_to_a he_hi) true false (fun hc => by cases hc) (fun _ => h3e_ge he3hi))

end R4Erdos1111

end
