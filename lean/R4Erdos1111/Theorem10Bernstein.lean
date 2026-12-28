module

/-
  R4Erdos1111.Theorem10Bernstein — zero-Mathlib, Lean 4.35.0 core only.

  Exact positive integer bivariate Bernstein polynomial identities closing
  Erdős #1111 Theorem 10 at W_0 = 27/4 (delta = 1/4, m_cap = 4/23) with
  ZERO floats, ZERO Rat, ZERO Real, ZERO calculus, ZERO sorry, ZERO axioms.

  For a > 0, 0 <= wz <= 4*a, 0 < 4*eta < a, wu = 7*a - eta - wz:
    L46(a, wz, eta)    = 23 * wu * (wu - eta) - 4 * a * (23 * wu - 4 * wz)
    P0_529(a, wz, eta) = 2 * a^2 * (23*wu - 4*wz)^2 - 529 * eta * wu^3
                         - 92 * eta * wz * a * wu - 184 * (a - eta) * a * wu^2
    Q2116(a, wz, eta)  = 12 * P0_529(a, wz, eta) - L46(a, wz, eta)^2
-/

@[expose] public section

namespace R4Erdos1111

def L46 (a wz eta : Int) : Int :=
  let wu := 7 * a - eta - wz
  23 * wu * (wu - eta) - 4 * a * (23 * wu - 4 * wz)

def P0_529 (a wz eta : Int) : Int :=
  let wu := 7 * a - eta - wz
  2 * a^2 * (23 * wu - 4 * wz)^2
  - 529 * eta * wu^3
  - 92 * eta * wz * a * wu
  - 184 * (a - eta) * a * wu^2

def Q2116 (a wz eta : Int) : Int :=
  12 * P0_529 a wz eta - (L46 a wz eta)^2

def bernL_lo (u v t s : Int) : Int :=
  7728 * v^2 * s^2 +
  13892 * v^2 * t * s +
  6210 * v^2 * t^2 +
  5184 * u * v * s^2 +
  8068 * u * v * t * s +
  2976 * u * v * t^2 +
  768 * u^2 * s^2 +
  800 * u^2 * t * s +
  78 * u^2 * t^2

def bernP0 (u v t s : Int) : Int :=
  98671104 * v^3 * s^4 +
  288316224 * v^3 * t * s^3 +
  283874832 * v^3 * t^2 * s^2 +
  97092108 * v^3 * t^3 * s +
  2867157 * v^3 * t^4 +
  159505920 * u * v^2 * s^4 +
  495541440 * u * v^2 * t * s^3 +
  549914544 * u * v^2 * t^2 * s^2 +
  250277076 * u * v^2 * t^3 * s +
  36412335 * u * v^2 * t^4 +
  69963264 * u^2 * v * s^4 +
  214156224 * u^2 * v * t * s^3 +
  234138672 * u^2 * v * t^2 * s^2 +
  104938884 * u^2 * v * t^3 * s +
  15007455 * u^2 * v * t^4 +
  9128448 * u^3 * s^4 +
  26432064 * u^3 * t * s^3 +
  26602128 * u^3 * t^2 * s^2 +
  10257084 * u^3 * t^3 * s +
  963333 * u^3 * t^4

def bernQ_hi (u v t s : Int) : Int :=
  133595136 * v^4 * s^4 +
  408471552 * v^4 * t * s^3 +
  442748736 * v^4 * t^2 * s^2 +
  193436640 * v^4 * t^3 * s +
  25583364 * v^4 * t^4 +
  443695104 * u * v^3 * s^4 +
  1350844416 * u * v^3 * t * s^3 +
  1457741952 * u * v^3 * t^2 * s^2 +
  633852720 * u * v^3 * t^3 * s +
  83336256 * u * v^3 * t^4 +
  537928704 * u^2 * v^2 * s^4 +
  1619834112 * u^2 * v^2 * t * s^3 +
  1721514744 * u^2 * v^2 * t^2 * s^2 +
  729767232 * u^2 * v^2 * t^3 * s +
  90272160 * u^2 * v^2 * t^4 +
  283180032 * u^3 * v * s^4 +
  838044864 * u^3 * v * t * s^3 +
  867705264 * u^3 * v * t^2 * s^2 +
  350574768 * u^3 * v * t^3 * s +
  37810512 * u^3 * v * t^4 +
  54741888 * u^4 * s^4 +
  158145984 * u^4 * t * s^3 +
  157527288 * u^4 * t^2 * s^2 +
  58785984 * u^4 * t^3 * s +
  4681836 * u^4 * t^4

private theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ k : Nat, 0 ≤ x ^ k
  | 0 => by rw [Int.pow_zero]; decide
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg hx k) hx

private theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by rw [Int.pow_zero]; decide
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos hx k) hx

/-- Exact polynomial identity 1: `144 * a^2 * L46 = bernL_lo(wz, 3a - wz, 4*eta, a - 4*eta)`. -/
theorem L46_eq_bernL_lo (a wz eta : Int) :
    144 * a^2 * L46 a wz eta = bernL_lo wz (3 * a - wz) (4 * eta) (a - 4 * eta) := by
  unfold L46 bernL_lo; grind

/-- Exact polynomial identity 2: `147456 * a^3 * P0_529 = bernP0(wz, 4a - wz, 4*eta, a - 4*eta)`. -/
theorem P0_529_eq_bernP0 (a wz eta : Int) :
    147456 * a^3 * P0_529 a wz eta = bernP0 wz (4 * a - wz) (4 * eta) (a - 4 * eta) := by
  unfold P0_529 bernP0; grind

/-- Exact polynomial identity 3: `1152 * a^4 * Q2116 = bernQ_hi(wz - 3a, 4a - wz, 4*eta, a - 4*eta)`. -/
theorem Q2116_eq_bernQ_hi (a wz eta : Int) :
    1152 * a^4 * Q2116 a wz eta = bernQ_hi (wz - 3 * a) (4 * a - wz) (4 * eta) (a - 4 * eta) := by
  unfold Q2116 P0_529 L46 bernQ_hi; grind

/-- Nonnegativity of `bernL_lo` on `u, v, t, s ≥ 0`. -/
theorem bernL_lo_nonneg {u v t s : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 ≤ bernL_lo u v t s := by
  unfold bernL_lo
  repeat (first
    | apply Int.add_nonneg
    | apply Int.mul_nonneg
    | exact int_pow_nonneg hu _
    | exact int_pow_nonneg hv _
    | exact int_pow_nonneg ht _
    | exact int_pow_nonneg hs _
    | assumption
    | decide)

/-- Strict positivity of `bernP0` on `u, v ≥ 0`, `u + v > 0`, `t > 0, s > 0`. -/
theorem bernP0_pos {u v t s : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v)
    (ht : 0 < t) (hs : 0 < s) :
    0 < bernP0 u v t s := by
  have ht0 : 0 ≤ t := by omega
  have hs0 : 0 ≤ s := by omega
  have hss : 0 < s^4 := int_pow_pos hs 4
  have hcorner : 0 < 98671104 * v^3 * s^4 + 9128448 * u^3 * s^4 := by
    by_cases hvpos : 0 < v
    · have hp1 : 0 < 98671104 * v^3 * s^4 := Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos hvpos 3)) hss
      have hp2 : 0 ≤ 9128448 * u^3 * s^4 := Int.mul_nonneg (Int.mul_nonneg (by decide) (int_pow_nonneg hu 3)) (int_pow_nonneg hs0 4)
      omega
    · have hupos : 0 < u := by omega
      have hp1 : 0 ≤ 98671104 * v^3 * s^4 := Int.mul_nonneg (Int.mul_nonneg (by decide) (int_pow_nonneg hv 3)) (int_pow_nonneg hs0 4)
      have hp2 : 0 < 9128448 * u^3 * s^4 := Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos hupos 3)) hss
      omega
  have hnn : 0 ≤ bernP0 u v t s - (98671104 * v^3 * s^4 + 9128448 * u^3 * s^4) := by
    unfold bernP0
    have hsplit :
        (98671104 * v^3 * s^4 +
  288316224 * v^3 * t * s^3 +
  283874832 * v^3 * t^2 * s^2 +
  97092108 * v^3 * t^3 * s +
  2867157 * v^3 * t^4 +
  159505920 * u * v^2 * s^4 +
  495541440 * u * v^2 * t * s^3 +
  549914544 * u * v^2 * t^2 * s^2 +
  250277076 * u * v^2 * t^3 * s +
  36412335 * u * v^2 * t^4 +
  69963264 * u^2 * v * s^4 +
  214156224 * u^2 * v * t * s^3 +
  234138672 * u^2 * v * t^2 * s^2 +
  104938884 * u^2 * v * t^3 * s +
  15007455 * u^2 * v * t^4 +
  9128448 * u^3 * s^4 +
  26432064 * u^3 * t * s^3 +
  26602128 * u^3 * t^2 * s^2 +
  10257084 * u^3 * t^3 * s +
  963333 * u^3 * t^4) - (98671104 * v^3 * s^4 + 9128448 * u^3 * s^4) =
        288316224 * v^3 * t * s^3 + 283874832 * v^3 * t^2 * s^2 + 97092108 * v^3 * t^3 * s + 2867157 * v^3 * t^4 + 159505920 * u * v^2 * s^4 + 495541440 * u * v^2 * t * s^3 + 549914544 * u * v^2 * t^2 * s^2 + 250277076 * u * v^2 * t^3 * s + 36412335 * u * v^2 * t^4 + 69963264 * u^2 * v * s^4 + 214156224 * u^2 * v * t * s^3 + 234138672 * u^2 * v * t^2 * s^2 + 104938884 * u^2 * v * t^3 * s + 15007455 * u^2 * v * t^4 + 26432064 * u^3 * t * s^3 + 26602128 * u^3 * t^2 * s^2 + 10257084 * u^3 * t^3 * s + 963333 * u^3 * t^4 := by
      omega
    rw [hsplit]
    repeat (first
      | apply Int.add_nonneg
      | apply Int.mul_nonneg
      | exact int_pow_nonneg hu _
      | exact int_pow_nonneg hv _
      | exact int_pow_nonneg ht0 _
      | exact int_pow_nonneg hs0 _
      | exact hu | exact hv | exact ht0 | exact hs0
      | decide)
  omega

/-- Strict positivity of `bernQ_hi` on `u, v ≥ 0`, `u + v > 0`, `t > 0, s > 0`. -/
theorem bernQ_hi_pos {u v t s : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v)
    (ht : 0 < t) (hs : 0 < s) :
    0 < bernQ_hi u v t s := by
  have ht0 : 0 ≤ t := by omega
  have hs0 : 0 ≤ s := by omega
  have hss : 0 < s^4 := int_pow_pos hs 4
  have hcorner : 0 < 133595136 * v^4 * s^4 + 54741888 * u^4 * s^4 := by
    by_cases hvpos : 0 < v
    · have hp1 : 0 < 133595136 * v^4 * s^4 := Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos hvpos 4)) hss
      have hp2 : 0 ≤ 54741888 * u^4 * s^4 := Int.mul_nonneg (Int.mul_nonneg (by decide) (int_pow_nonneg hu 4)) (int_pow_nonneg hs0 4)
      omega
    · have hupos : 0 < u := by omega
      have hp1 : 0 ≤ 133595136 * v^4 * s^4 := Int.mul_nonneg (Int.mul_nonneg (by decide) (int_pow_nonneg hv 4)) (int_pow_nonneg hs0 4)
      have hp2 : 0 < 54741888 * u^4 * s^4 := Int.mul_pos (Int.mul_pos (by decide) (int_pow_pos hupos 4)) hss
      omega
  have hnn : 0 ≤ bernQ_hi u v t s - (133595136 * v^4 * s^4 + 54741888 * u^4 * s^4) := by
    unfold bernQ_hi
    have hsplit :
        (133595136 * v^4 * s^4 +
  408471552 * v^4 * t * s^3 +
  442748736 * v^4 * t^2 * s^2 +
  193436640 * v^4 * t^3 * s +
  25583364 * v^4 * t^4 +
  443695104 * u * v^3 * s^4 +
  1350844416 * u * v^3 * t * s^3 +
  1457741952 * u * v^3 * t^2 * s^2 +
  633852720 * u * v^3 * t^3 * s +
  83336256 * u * v^3 * t^4 +
  537928704 * u^2 * v^2 * s^4 +
  1619834112 * u^2 * v^2 * t * s^3 +
  1721514744 * u^2 * v^2 * t^2 * s^2 +
  729767232 * u^2 * v^2 * t^3 * s +
  90272160 * u^2 * v^2 * t^4 +
  283180032 * u^3 * v * s^4 +
  838044864 * u^3 * v * t * s^3 +
  867705264 * u^3 * v * t^2 * s^2 +
  350574768 * u^3 * v * t^3 * s +
  37810512 * u^3 * v * t^4 +
  54741888 * u^4 * s^4 +
  158145984 * u^4 * t * s^3 +
  157527288 * u^4 * t^2 * s^2 +
  58785984 * u^4 * t^3 * s +
  4681836 * u^4 * t^4) - (133595136 * v^4 * s^4 + 54741888 * u^4 * s^4) =
        408471552 * v^4 * t * s^3 + 442748736 * v^4 * t^2 * s^2 + 193436640 * v^4 * t^3 * s + 25583364 * v^4 * t^4 + 443695104 * u * v^3 * s^4 + 1350844416 * u * v^3 * t * s^3 + 1457741952 * u * v^3 * t^2 * s^2 + 633852720 * u * v^3 * t^3 * s + 83336256 * u * v^3 * t^4 + 537928704 * u^2 * v^2 * s^4 + 1619834112 * u^2 * v^2 * t * s^3 + 1721514744 * u^2 * v^2 * t^2 * s^2 + 729767232 * u^2 * v^2 * t^3 * s + 90272160 * u^2 * v^2 * t^4 + 283180032 * u^3 * v * s^4 + 838044864 * u^3 * v * t * s^3 + 867705264 * u^3 * v * t^2 * s^2 + 350574768 * u^3 * v * t^3 * s + 37810512 * u^3 * v * t^4 + 158145984 * u^4 * t * s^3 + 157527288 * u^4 * t^2 * s^2 + 58785984 * u^4 * t^3 * s + 4681836 * u^4 * t^4 := by
      omega
    rw [hsplit]
    repeat (first
      | apply Int.add_nonneg
      | apply Int.mul_nonneg
      | exact int_pow_nonneg hu _
      | exact int_pow_nonneg hv _
      | exact int_pow_nonneg ht0 _
      | exact int_pow_nonneg hs0 _
      | exact hu | exact hv | exact ht0 | exact hs0
      | decide)
  omega

/-- **Master Pure-`Int` Contradiction for Theorem 10 (`W_0 = 27/4`):**
For ALL integers `a > 0`, `0 ≤ wz ≤ 4 * a`, `0 < eta`, `4 * eta < a`, `0 ≤ E`:
  `0 < 3 * (46 * E)^2 + 2 * (46 * E) * L46 a wz eta + 4 * P0_529 a wz eta`. -/
theorem theorem10_poly_strict_pos {a wz eta E : Int}
    (ha : 0 < a) (hwz0 : 0 ≤ wz) (hwz4 : wz ≤ 4 * a)
    (heta0 : 0 < eta) (heta4 : 4 * eta < a) (hE : 0 ≤ E) :
    0 < 3 * (46 * E)^2 + 2 * (46 * E) * L46 a wz eta + 4 * P0_529 a wz eta := by
  by_cases hcase : wz ≤ 3 * a
  · have hL_scaled : 0 ≤ 144 * a^2 * L46 a wz eta := by
      rw [L46_eq_bernL_lo]
      exact bernL_lo_nonneg hwz0 (by omega) (by omega) (by omega)
    have hL : 0 ≤ L46 a wz eta := by
      have ha2 : 0 < 144 * a^2 := Int.mul_pos (by decide) (int_pow_pos ha 2)
      by_cases h : 0 ≤ L46 a wz eta
      · exact h
      · have hneg : 144 * a^2 * L46 a wz eta < 0 := Int.mul_neg_of_pos_of_neg ha2 (by omega)
        omega
    have hP_scaled : 0 < 147456 * a^3 * P0_529 a wz eta := by
      rw [P0_529_eq_bernP0]
      exact bernP0_pos hwz0 (by omega) (by omega) (by omega) (by omega)
    have hP : 0 < P0_529 a wz eta := by
      have ha3 : 0 < 147456 * a^3 := Int.mul_pos (by decide) (int_pow_pos ha 3)
      by_cases h : 0 < P0_529 a wz eta
      · exact h
      · have hle : 147456 * a^3 * P0_529 a wz eta ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
    have h1 : 0 ≤ 3 * (46 * E)^2 := Int.mul_nonneg (by decide) (int_pow_nonneg (by omega) 2)
    have h2 : 0 ≤ 2 * (46 * E) * L46 a wz eta := Int.mul_nonneg (by omega) hL
    omega
  · have hQ_scaled : 0 < 1152 * a^4 * Q2116 a wz eta := by
      rw [Q2116_eq_bernQ_hi]
      exact bernQ_hi_pos (by omega) (by omega) (by omega) (by omega) (by omega)
    have hQ : 0 < Q2116 a wz eta := by
      have ha4 : 0 < 1152 * a^4 := Int.mul_pos (by decide) (int_pow_pos ha 4)
      by_cases h : 0 < Q2116 a wz eta
      · exact h
      · have hle : 1152 * a^4 * Q2116 a wz eta ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
    have hcs : 3 * (3 * (46 * E)^2 + 2 * (46 * E) * L46 a wz eta + 4 * P0_529 a wz eta) =
        (3 * (46 * E) + L46 a wz eta)^2 + Q2116 a wz eta := by
      unfold Q2116; grind
    have hsq : 0 ≤ (3 * (46 * E) + L46 a wz eta)^2 := by
      have hself : ∀ x : Int, 0 ≤ x * x := fun x => by
        by_cases hx : 0 ≤ x
        · exact Int.mul_nonneg hx hx
        · have hneg : 0 ≤ -x := by omega
          have hm := Int.mul_nonneg hneg hneg
          simpa [Int.neg_mul_neg] using hm
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      exact hself _
    omega

end R4Erdos1111

end
