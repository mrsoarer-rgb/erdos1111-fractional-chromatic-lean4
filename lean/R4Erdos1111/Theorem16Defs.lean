module
public import R4Erdos1111.Poly5Bernstein

/-
  R4Erdos1111.Theorem16Defs — zero-Mathlib, Lean 4.35.0 core only.

  Exact denominator-cleared integer definitions of the Theorem 16 contradiction
  polynomials (M0_imp), (M0_sg_imp), and (F3-16) at W1 = 133/20 (m_cap = 20/113),
  with B = (s / D) * B_cap(W_Z) left completely free over s in [0, D], their
  Poly5 reflections + soundness proofs, and all algebraic derivation identities
  from §§2-5 of the self-contained v7 proof (0 sorry, 0 native_decide, 0 axioms).
-/

@[expose] public section


namespace R4Erdos1111

/-! ### Part 1: Algebraic Derivation Identities (§§3-5) -/

/-- Lemma 16.1(4b) identity for (M0_imp) and (M0_sg_imp). -/
theorem lemma16_1_4b_id (D eta dZ : Int) :
    (D - eta) * (D - dZ) - D * (D - eta - dZ) = eta * dZ := by grind

/-- Lemma 14.2 (★) exact RHS identity. -/
theorem lemma14_2_star_id (D ez s c : Int) :
    ez * (2 * D - s - 2 * c) - (ez + s + c) * (D - s - c) =
    ez * (D - c) - c * (D - c) - s * (D - s - 2 * c) := by grind

/-- Lemma 16.1(4c) cubic assembly identity. -/
theorem lemma16_1_4c_cubic_id (D c e dZ : Int) :
    c ^ 2 * (D - c) + 2 * c ^ 2 * (D - dZ - c) - e * c * (D - c) =
    (-3 * c ^ 3 + (3 * D + e) * c ^ 2 - e * D * c) - 2 * dZ * c ^ 2 := by grind

/-- Lemma 16.1(4c) epsilon recombination identity. -/
theorem lemma16_1_4c_eps_id (D c e : Int) :
    2 * c * (D - e - c) - 2 * c ^ 2 = 2 * c * (D - e - 2 * c) := by grind

/-- Lemma 16.1(4c) zeta quadratic identity. -/
theorem lemma16_1_4c_zeta_id (D x0 y0 m : Int) :
    (x0 - y0) * (x0 - y0 - m) =
    x0 * (x0 - m) - (2 * D - m) * y0 + y0 ^ 2 + 2 * (D - x0) * y0 := by grind

/-- Lemma 16.3 factorization at d_Z = 0. -/
theorem lemma16_3_dZ0_factor (c e r : Int) :
    (-3 * c ^ 3 + (3 + e) * c ^ 2 - e * c) -
      (e * ((6 * r - 1) + (2 * r - 9 * r ^ 2) * e) * c - e ^ 2 * r ^ 2 * (3 + (1 - 6 * r) * e)) =
    (c - r * e) ^ 2 * (3 + e - 6 * r * e - 3 * c) := by grind

/-- Lemma 16.3 factorization at d_Z = 1 - c (c = t * e). -/
theorem lemma16_3_dZ1_factor (t e r kz : Int) :
    let c := t * e
    let g1 := -3 * c ^ 3 + (3 + e) * c ^ 2 - e * c
    let A0e := (6 * r - 1) + (2 * r - 9 * r ^ 2) * e
    let A0 := e * A0e
    let B0 := e ^ 2 * r ^ 2 * (3 + (1 - 6 * r) * e)
    let Q := -e * t ^ 3 + (1 + (1 - kz) * e) * t ^ 2 + (kz - 1 - A0e) * t + r ^ 2 * (3 + (1 - 6 * r) * e)
    g1 - 2 * (1 - c) * c ^ 2 - (A0 * c - B0 - kz * e * (1 - c) * c) = e ^ 2 * Q := by grind

/-! ### Part 2: Exact Denominator-Cleared Integer Polynomials for Theorem 16 -/

/-- B_num = 3390 * D^2 * B, where B = (s/D) * B_cap(w/D). -/
def thm16_Bnum (coupled : Bool) (D w s : Int) : Int :=
  if coupled then s * (261 * w + 1130 * D) else s * (600 * w)

/-- Exact (3390^2 * D^6) * P_{M0}(w/D, e/D, f/D, s/D). -/
def thm16_M0_int (coupled : Bool) (D w e f s : Int) : Int :=
  let WU := 7 * D - e - w
  let Bnum := thm16_Bnum coupled D w s
  let Anum := 3390 * WU * (D * D - f * e) - D * Bnum
  2 * Anum ^ 2
  - 3390 ^ 2 * WU ^ 2 * (e * D - f * e) * (WU * D + f * e)
  - 3390 * e * WU * Bnum * D ^ 2
  - 1200 * (D - e) * WU * (3390 * WU * D ^ 3 - D ^ 2 * Bnum)

/-- Exact (3390^2 * D^6) * P_{M0sg}(w/D, e/D, f/D, s/D). -/
def thm16_M0sg_int (coupled : Bool) (D w e f s : Int) : Int :=
  let WU := 7 * D - e - w
  thm16_M0_int coupled D w e f s
  + 3390 * WU ^ 2 * (f * e) * (3390 * (D - f) * WU - 3390 * (D * D - f * e) - 600 * D * D)

/-- Exact (rD^3 * kD * 3390^2 * D^7) * P_{F3}(w/D, e/D, f/D, s/D). -/
def thm16_F3_int (coupled : Bool) (rN rD kN kD : Int) (e0 zeta : Bool) (D w e f s : Int) : Int :=
  let WU := 7 * D - e - w
  let Bnum := thm16_Bnum coupled D w s
  let Anum := 3390 * WU * (D * D - f * e) - D * Bnum
  let A0_num := (6 * rN * rD - rD * rD) * D + (2 * rN * rD - 9 * rN * rN) * e
  let B0_num := e * (rN * rN) * (3 * rD * D + (rD - 6 * rN) * e)
  let base :=
    rD * kD * A0_num * (Anum ^ 2 - 600 * Anum * WU * D * D)
    - kD * B0_num * WU * (3390 ^ 2 * WU ^ 2 * D * D - 3990 * Anum * D)
    - rD ^ 3 * kN * Bnum * (3390 * WU * D - Bnum) * D ^ 3
    - rD ^ 3 * kD * 1200 * 3390 * WU ^ 2 * (f * e) * (D * D - f * e) * D
  let withE0 :=
    if e0 then
      base - rD ^ 3 * kD * 2 * 3390 ^ 2 * (3 * e - D) * WU ^ 2 * f * (D * D - f * e) * D
    else base
  if zeta then
    withE0 + rD ^ 3 * kD * (D - e) * (
      (D - e) * (3390 * (D - e) - 600 * D) * 3390 * WU ^ 2 * f * D
      - 6180 * Bnum * WU * D ^ 3)
  else withE0

/-! ### Part 3: Poly5 Reflections & Exact Evaluation Soundness -/

def pD : Poly5 := p5Var0
def pW : Poly5 := p5Var1
def pE : Poly5 := p5Var2
def pF : Poly5 := p5Var3
def pS : Poly5 := p5Var4

def pWU : Poly5 := p5Sub (p5Sub (p5Mul (p5Const 7) pD) pE) pW

def thm16_Bnum_p5 (coupled : Bool) : Poly5 :=
  if coupled then
    p5Mul pS (p5Add (p5Mul (p5Const 261) pW) (p5Mul (p5Const 1130) pD))
  else
    p5Mul pS (p5Mul (p5Const 600) pW)

def thm16_M0_p5 (coupled : Bool) : Poly5 :=
  let Bnum := thm16_Bnum_p5 coupled
  let D2 := p5Mul pD pD
  let fe := p5Mul pF pE
  let Anum := p5Sub (p5Mul (p5Mul (p5Const 3390) pWU) (p5Sub D2 fe)) (p5Mul pD Bnum)
  let t1 := p5Mul (p5Const 2) (p5Pow Anum 2)
  let t2 := p5Mul (p5Mul (p5Mul (p5Const (3390 ^ 2)) (p5Pow pWU 2)) (p5Sub (p5Mul pE pD) fe)) (p5Add (p5Mul pWU pD) fe)
  let t3 := p5Mul (p5Mul (p5Mul (p5Mul (p5Const 3390) pE) pWU) Bnum) (p5Pow pD 2)
  let t4 := p5Mul (p5Mul (p5Mul (p5Const 1200) (p5Sub pD pE)) pWU)
              (p5Sub (p5Mul (p5Mul (p5Const 3390) pWU) (p5Pow pD 3)) (p5Mul (p5Pow pD 2) Bnum))
  p5Sub (p5Sub (p5Sub t1 t2) t3) t4

def thm16_M0sg_p5 (coupled : Bool) : Poly5 :=
  let D2 := p5Mul pD pD
  let fe := p5Mul pF pE
  let extra := p5Mul (p5Mul (p5Mul (p5Const 3390) (p5Pow pWU 2)) fe)
    (p5Sub (p5Sub (p5Mul (p5Mul (p5Const 3390) (p5Sub pD pF)) pWU)
                  (p5Mul (p5Const 3390) (p5Sub D2 fe)))
           (p5Mul (p5Const 600) D2))
  p5Add (thm16_M0_p5 coupled) extra

def thm16_F3_p5 (coupled : Bool) (rN rD kN kD : Int) (e0 zeta : Bool) : Poly5 :=
  let Bnum := thm16_Bnum_p5 coupled
  let D2 := p5Mul pD pD
  let fe := p5Mul pF pE
  let Anum := p5Sub (p5Mul (p5Mul (p5Const 3390) pWU) (p5Sub D2 fe)) (p5Mul pD Bnum)
  let A0_num := p5Add (p5Mul (p5Const (6 * rN * rD - rD * rD)) pD)
                      (p5Mul (p5Const (2 * rN * rD - 9 * rN * rN)) pE)
  let B0_num := p5Mul (p5Mul pE (p5Const (rN * rN)))
                      (p5Add (p5Mul (p5Const (3 * rD)) pD) (p5Mul (p5Const (rD - 6 * rN)) pE))
  let t1 := p5Mul (p5Mul (p5Const (rD * kD)) A0_num)
              (p5Sub (p5Pow Anum 2) (p5Mul (p5Mul (p5Mul (p5Const 600) Anum) pWU) D2))
  let t2 := p5Mul (p5Mul (p5Mul (p5Const kD) B0_num) pWU)
              (p5Sub (p5Mul (p5Mul (p5Const (3390 ^ 2)) (p5Pow pWU 2)) D2)
                     (p5Mul (p5Mul (p5Const 3990) Anum) pD))
  let t3 := p5Mul (p5Mul (p5Mul (p5Const (rD ^ 3 * kN)) Bnum)
                     (p5Sub (p5Mul (p5Mul (p5Const 3390) pWU) pD) Bnum)) (p5Pow pD 3)
  let t4 := p5Mul (p5Mul (p5Mul (p5Mul (p5Mul (p5Const (rD ^ 3 * kD * 1200 * 3390)) (p5Pow pWU 2)) fe)
                     (p5Sub D2 fe)) pD) (p5Const 1)
  let base := p5Sub (p5Sub (p5Sub t1 t2) t3) t4
  let withE0 :=
    if e0 then
      let te := p5Mul (p5Mul (p5Mul (p5Mul (p5Mul (p5Mul (p5Const (rD ^ 3 * kD * 2 * 3390 ^ 2))
                  (p5Sub (p5Mul (p5Const 3) pE) pD)) (p5Pow pWU 2)) pF) (p5Sub D2 fe)) pD) (p5Const 1)
      p5Sub base te
    else base
  if zeta then
    let de := p5Sub pD pE
    let tz1 := p5Mul (p5Mul (p5Mul (p5Mul (p5Mul de (p5Sub (p5Mul (p5Const 3390) de) (p5Mul (p5Const 600) pD)))
                  (p5Const 3390)) (p5Pow pWU 2)) pF) pD
    let tz2 := p5Mul (p5Mul (p5Mul (p5Const 6180) Bnum) pWU) (p5Pow pD 3)
    p5Add withE0 (p5Mul (p5Mul (p5Const (rD ^ 3 * kD)) de) (p5Sub tz1 tz2))
  else withE0

private theorem eval5_pWU (D w e f s : Int) : eval5 pWU D w e f s = 7 * D - e - w := by
  simp only [pWU, pD, pW, pE, eval5_sub, eval5_mul, eval5_const, eval5_var0, eval5_var1, eval5_var2]

private theorem eval5_Bnum (coupled : Bool) (D w e f s : Int) :
    eval5 (thm16_Bnum_p5 coupled) D w e f s = thm16_Bnum coupled D w s := by
  cases coupled <;>
    simp only [thm16_Bnum_p5, thm16_Bnum, Bool.false_eq_true, ↓reduceIte,
      pD, pW, pS, eval5_mul, eval5_add, eval5_const, eval5_var0, eval5_var1, eval5_var4]

theorem eval5_M0_p5 (coupled : Bool) (D w e f s : Int) :
    eval5 (thm16_M0_p5 coupled) D w e f s = thm16_M0_int coupled D w e f s := by
  simp only [thm16_M0_p5, thm16_M0_int, pD, pE, pF,
    eval5_add, eval5_sub, eval5_mul, eval5_pow, eval5_const,
    eval5_var0, eval5_var2, eval5_var3, eval5_pWU, eval5_Bnum]

theorem eval5_M0sg_p5 (coupled : Bool) (D w e f s : Int) :
    eval5 (thm16_M0sg_p5 coupled) D w e f s = thm16_M0sg_int coupled D w e f s := by
  simp only [thm16_M0sg_p5, thm16_M0sg_int, pD, pE, pF,
    eval5_add, eval5_sub, eval5_mul, eval5_pow, eval5_const,
    eval5_var0, eval5_var2, eval5_var3, eval5_pWU, eval5_M0_p5, Int.mul_assoc]

theorem eval5_F3_p5 (coupled : Bool) (rN rD kN kD : Int) (e0 zeta : Bool) (D w e f s : Int) :
    eval5 (thm16_F3_p5 coupled rN rD kN kD e0 zeta) D w e f s =
    thm16_F3_int coupled rN rD kN kD e0 zeta D w e f s := by
  cases e0 <;> cases zeta <;>
    simp only [thm16_F3_p5, thm16_F3_int, Bool.false_eq_true, ↓reduceIte,
      pD, pE, pF, eval5_add, eval5_sub, eval5_mul, eval5_pow, eval5_const,
      eval5_var0, eval5_var2, eval5_var3, eval5_pWU, eval5_Bnum, Int.mul_one, Int.mul_assoc]

/-- Helper: if `k > 0`, `D > 0`, and `k * D^m * val > 0`, then `val > 0`. -/
theorem pos_of_scale_pow_mul_pos {k D val : Int} {m : Nat}
    (hk : 0 < k) (hD : 0 < D) (h : 0 < k * D ^ m * val) : 0 < val := by
  have hDm : ∀ n : Nat, 0 < D ^ n := by
    intro n
    induction n with
    | zero => simp [Int.pow_zero]
    | succ j ih => rw [Int.pow_succ]; exact Int.mul_pos ih hD
  have hkD : 0 < k * D ^ m := Int.mul_pos hk (hDm m)
  rcases Int.le_total val 0 with hnp | hnn
  · have : k * D ^ m * val ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hkD) hnp
    omega
  · rcases Int.lt_or_eq_of_le hnn with hp | h0
    · exact hp
    · rw [← h0, Int.mul_zero] at h; omega

/-- Lemma 7 (exact 2D Bernstein certificate 1/2): `9 * D^4 * Q_{1/3, 1}(e/D, t/D) ≥ 0`
    for all `e/D ∈ [1/4, 7/20]` and `t/D ∈ [0, 1]`. -/
theorem lemma7_Q_1_3_nonneg {D e t : Int}
    (he0 : 5 * D ≤ 20 * e) (he1 : 20 * e ≤ 7 * D) (ht0 : 0 ≤ t) (ht1 : t ≤ D) :
    0 ≤ -9 * e * t ^ 3 + 9 * D ^ 2 * t ^ 2 + (-9 * D + 3 * e) * D ^ 2 * t + (3 * D - e) * D ^ 3 := by
  have hid :
      40 * (-9 * e * t ^ 3 + 9 * D ^ 2 * t ^ 2 + (-9 * D + 3 * e) * D ^ 2 * t + (3 * D - e) * D ^ 3) =
      (7 * D - 20 * e) * (55 * (D - t) ^ 3 + 15 * t ^ 2 * (D - t) + 25 * t ^ 3) +
      (20 * e - 5 * D) * (53 * (D - t) ^ 3 + 21 * t ^ 2 * (D - t) + 11 * t ^ 3) := by grind
  have h1 : 0 ≤ 7 * D - 20 * e := by omega
  have h2 : 0 ≤ 20 * e - 5 * D := by omega
  have h3 : 0 ≤ D - t := by omega
  have ht2 : 0 ≤ t ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg ht0 ht0
  have ht3 : 0 ≤ t ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg ht2 ht0
  have hs2 : 0 ≤ (D - t) ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg h3 h3
  have hs3 : 0 ≤ (D - t) ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg hs2 h3
  have hts : 0 ≤ t ^ 2 * (D - t) := Int.mul_nonneg ht2 h3
  have hb1 : 0 ≤ 55 * (D - t) ^ 3 + 15 * t ^ 2 * (D - t) + 25 * t ^ 3 := by
    have : 0 ≤ 15 * t ^ 2 * (D - t) := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) hts
    omega
  have hb2 : 0 ≤ 53 * (D - t) ^ 3 + 21 * t ^ 2 * (D - t) + 11 * t ^ 3 := by
    have : 0 ≤ 21 * t ^ 2 * (D - t) := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) hts
    omega
  have hrhs : 0 ≤ (7 * D - 20 * e) * (55 * (D - t) ^ 3 + 15 * t ^ 2 * (D - t) + 25 * t ^ 3) +
      (20 * e - 5 * D) * (53 * (D - t) ^ 3 + 21 * t ^ 2 * (D - t) + 11 * t ^ 3) :=
    Int.add_nonneg (Int.mul_nonneg h1 hb1) (Int.mul_nonneg h2 hb2)
  omega

/-- Lemma 7 (exact 2D Bernstein certificate 2/2): `125 * D^4 * Q_{2/5, 6/5}(e/D, t/D) ≥ 0`
    for all `e/D ∈ [1/4, 7/20]` and `t/D ∈ [0, 1]`. -/
theorem lemma7_Q_2_5_nonneg {D e t : Int}
    (he0 : 5 * D ≤ 20 * e) (he1 : 20 * e ≤ 7 * D) (ht0 : 0 ≤ t) (ht1 : t ≤ D) :
    0 ≤ -125 * e * t ^ 3 + (125 * D - 25 * e) * D * t ^ 2 + (-150 * D + 80 * e) * D ^ 2 * t + (60 * D - 28 * e) * D ^ 3 := by
  have hid :
      40 * (-125 * e * t ^ 3 + (125 * D - 25 * e) * D * t ^ 2 + (-150 * D + 80 * e) * D ^ 2 * t + (60 * D - 28 * e) * D ^ 3) =
      (7 * D - 20 * e) * (1060 * (D - t) ^ 3 + 580 * t * (D - t) ^ 2 + 355 * t ^ 2 * (D - t) + 210 * t ^ 3) +
      (20 * e - 5 * D) * (1004 * (D - t) ^ 3 + 572 * t * (D - t) ^ 2 + 457 * t ^ 2 * (D - t) + 14 * t ^ 3) := by grind
  have h1 : 0 ≤ 7 * D - 20 * e := by omega
  have h2 : 0 ≤ 20 * e - 5 * D := by omega
  have h3 : 0 ≤ D - t := by omega
  have ht2 : 0 ≤ t ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg ht0 ht0
  have ht3 : 0 ≤ t ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg ht2 ht0
  have hs2 : 0 ≤ (D - t) ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact Int.mul_nonneg h3 h3
  have hs3 : 0 ≤ (D - t) ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg hs2 h3
  have hts : 0 ≤ t ^ 2 * (D - t) := Int.mul_nonneg ht2 h3
  have hst : 0 ≤ t * (D - t) ^ 2 := Int.mul_nonneg ht0 hs2
  have hb1 : 0 ≤ 1060 * (D - t) ^ 3 + 580 * t * (D - t) ^ 2 + 355 * t ^ 2 * (D - t) + 210 * t ^ 3 := by
    have ha : 0 ≤ 580 * t * (D - t) ^ 2 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) hst
    have hb : 0 ≤ 355 * t ^ 2 * (D - t) := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) hts
    omega
  have hb2 : 0 ≤ 1004 * (D - t) ^ 3 + 572 * t * (D - t) ^ 2 + 457 * t ^ 2 * (D - t) + 14 * t ^ 3 := by
    have ha : 0 ≤ 572 * t * (D - t) ^ 2 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) hst
    have hb : 0 ≤ 457 * t ^ 2 * (D - t) := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) hts
    omega
  have hrhs : 0 ≤ (7 * D - 20 * e) * (1060 * (D - t) ^ 3 + 580 * t * (D - t) ^ 2 + 355 * t ^ 2 * (D - t) + 210 * t ^ 3) +
      (20 * e - 5 * D) * (1004 * (D - t) ^ 3 + 572 * t * (D - t) ^ 2 + 457 * t ^ 2 * (D - t) + 14 * t ^ 3) :=
    Int.add_nonneg (Int.mul_nonneg h1 hb1) (Int.mul_nonneg h2 hb2)
  omega

end R4Erdos1111

end
