/-
  Hadamard51/PrimeTowers.lean: Exact Prime-Tower Squeeze, Ehlich/CW12 Non-Square
  Obstructions, and Hoffman-Singleton PSD+1 Cap for `n = 51` (Zero Mathlib, Pure Kernel).

  Headline theorems:
  - `tower_c2_empty`: ZERO multiples of `2^48 * 3^29` exist in `(D1_kgrey, D_barba]`.
  - `tower_c1_ehlich_classification`: Multiples `m * (2^48 * 3^24)` in `(D1_kgrey, D_ehlich]`
    are EXACTLY the 9 integers `246 ≤ m ≤ 254`.
  - `ehlich_s6_ub_cert` & `barba_ub_cert`: Exact integer floor certificates for `D_ehlich` & `D_barba`.
  - `ehlich_E4_not_square` .. `ehlich_E7_not_square` & `cw12_target1..4_not_square`:
    ALL 8 ideal Ehlich / CW12 block-clique determinants are strictly non-square.
  - `hosi_psd_lt_incumbent`: `51 * 30 * 40^21 * 60^28 < (D1_kgrey * 2^50)^2`.
-/
import Hadamard51.Statements

namespace Hadamard51.PrimeTowers

open Hadamard51

/-- If `r^2 < g < (r + 1)^2`, then `g` is not a perfect square. -/
theorem not_square_of_between {g r : Nat} (hlo : r * r < g) (hhi : g < (r + 1) * (r + 1)) :
    ¬ IsPerfectSquare g := by
  rintro ⟨k, hk⟩
  by_cases hle : k ≤ r
  · have hmul : k * k ≤ r * r := Nat.mul_le_mul hle hle
    omega
  · have hge : r + 1 ≤ k := by omega
    have hmul : (r + 1) * (r + 1) ≤ k * k := Nat.mul_le_mul hge hge
    omega

/-! ## 1. Exact Prime-Tower Squeeze (`C2` Empty up to Barba, `C1` = Exact 9 Integers up to Ehlich) -/

theorem tower_c2_empty :
    ∀ m : Nat, ¬ (D1_kgrey < m * towerC2Base ∧ m * towerC2Base ≤ D_barba) := by
  intro m ⟨hlo, hhi⟩
  have h1 : 1 * towerC2Base ≤ D1_kgrey := by decide
  have h2 : D_barba < 2 * towerC2Base := by decide
  by_cases hm : m ≤ 1
  · have hmul : m * towerC2Base ≤ 1 * towerC2Base := Nat.mul_le_mul_right towerC2Base hm
    omega
  · have hm2 : 2 ≤ m := by omega
    have hmul2 : 2 * towerC2Base ≤ m * towerC2Base := Nat.mul_le_mul_right towerC2Base hm2
    omega

theorem tower_c1_ehlich_classification :
    ∀ m : Nat, (D1_kgrey < m * towerC1Base ∧ m * towerC1Base ≤ D_ehlich) ↔ (246 ≤ m ∧ m ≤ 254) := by
  intro m
  have h245 : 245 * towerC1Base ≤ D1_kgrey := by decide
  have h246 : D1_kgrey < 246 * towerC1Base := by decide
  have h254 : 254 * towerC1Base ≤ D_ehlich := by decide
  have h255 : D_ehlich < 255 * towerC1Base := by decide
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · by_cases hlt : m ≤ 245
      · have hmul : m * towerC1Base ≤ 245 * towerC1Base := Nat.mul_le_mul_right towerC1Base hlt
        omega
      · omega
    · by_cases hgt : 255 ≤ m
      · have hmul : 255 * towerC1Base ≤ m * towerC1Base := Nat.mul_le_mul_right towerC1Base hgt
        omega
      · omega
  · rintro ⟨hm_lo, hm_hi⟩
    constructor
    · have hmul : 246 * towerC1Base ≤ m * towerC1Base := Nat.mul_le_mul_right towerC1Base hm_lo
      omega
    · have hmul : m * towerC1Base ≤ 254 * towerC1Base := Nat.mul_le_mul_right towerC1Base hm_hi
      omega

/-! ## 2. Exact Integer Certificates for `D_ehlich`, `D_barba`, and `Hoffman-Singleton` -/

theorem ehlich_s6_ub_cert :
    (D_ehlich * 2 ^ 50) ^ 2 ≤ ehlichGramDet [9, 9, 9, 8, 8, 8] ∧
    ehlichGramDet [9, 9, 9, 8, 8, 8] < ((D_ehlich + 1) * 2 ^ 50) ^ 2 := by
  decide

theorem barba_ub_cert :
    (D_barba * 2 ^ 50) ^ 2 ≤ barbaDetSq51 ∧
    barbaDetSq51 < ((D_barba + 1) * 2 ^ 50) ^ 2 := by
  decide

theorem hosi_psd_lt_incumbent :
    hosiPsdBound < (D1_kgrey * 2 ^ 50) ^ 2 := by
  decide

/-! ## 3. All 8 Ideal Ehlich (`s=4..7`) & `CW12` Non-Square Determinant Obstructions -/

theorem ehlich_E4_not_square : ¬ IsPerfectSquare (ehlichGramDet [13, 13, 13, 12]) :=
  not_square_of_between (r := 22038171791588238265946887187384652528069956) (by decide) (by decide)

theorem ehlich_E5_not_square : ¬ IsPerfectSquare (ehlichGramDet [11, 10, 10, 10, 10]) :=
  not_square_of_between (r := 22597276332187345626220739573799832487583015) (by decide) (by decide)

theorem ehlich_E6_not_square : ¬ IsPerfectSquare (ehlichGramDet [9, 9, 9, 8, 8, 8]) :=
  not_square_of_between (r := 22806343830173251616247316870051808106056692) (by decide) (by decide)

theorem ehlich_E7_not_square : ¬ IsPerfectSquare (ehlichGramDet [8, 8, 7, 7, 7, 7, 7]) :=
  not_square_of_between (r := 22794719207644824038945380997530683042365815) (by decide) (by decide)

theorem cw12_target1_not_square : ¬ IsPerfectSquare (ehlichGramDet [10, 9, 9, 9, 7, 7]) :=
  not_square_of_between (r := 22788048385890675423826360732790329870337493) (by decide) (by decide)

theorem cw12_target2_not_square : ¬ IsPerfectSquare (ehlichGramDet [13, 13, 10, 9, 6]) :=
  not_square_of_between (r := 22453438992801908616872204101205483524612974) (by decide) (by decide)

theorem cw12_target3_not_square : ¬ IsPerfectSquare (ehlichGramDet [16, 13, 12, 10]) :=
  not_square_of_between (r := 21957870162001791257499589227084695601206961) (by decide) (by decide)

theorem cw12_target4_not_square : ¬ IsPerfectSquare (ehlichGramDet [15, 13, 13, 10]) :=
  not_square_of_between (r := 21983576732185573420164881549644778924721254) (by decide) (by decide)

end Hadamard51.PrimeTowers
