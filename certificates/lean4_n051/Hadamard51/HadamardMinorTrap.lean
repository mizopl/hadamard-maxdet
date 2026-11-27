/-
  Hadamard51/HadamardMinorTrap.lean: Universal Hadamard Minor 1-Flip Rigidity Theorem.

  Proved for ALL `n : Nat` and ALL `(n+1) × (n+1)` Hadamard matrices `H` (specializing to
  ALL `51 × 51` minors of ALL `H_52`):
  1. `hadamard_cols_orthogonal`: `H * H^T = (n+1) I` ⇒ `H^T * H = (n+1) I`.
  2. `minor_scaled_inv_right` & `minor_scaled_inv_left`:
     Deleting the last row & column yields minor `M` with exact scaled inverse
     `N j i = M i j - h * v j * u i` satisfying `M * N = (n+1) I` and `N * M = (n+1) I`.
  3. `minor_one_flip_factor_values`:
     For EVERY entry `(i, j)`, the exact Sherman-Morrison 1-flip scaling numerator
     `(n + 1) - 2 * M i j * N j i` equals EITHER `n + 1` (neutral, ratio `1`)
     OR `(n + 1) - 4` (strictly decreasing, ratio `(n - 3)/(n + 1)`).
  4. `minor_no_improving_one_flip`:
     For ALL `n ≥ 3` (including `H_52` minors at `n = 51`), `|(n+1) - 2 M_{ij} N_{ji}| ≤ n + 1`:
     ZERO strictly improving 1-flips exist!
  5. `minor_exact_flip_sum` & `h52_minor_exact_counts`:
     `∑_{i,j} (h * M_{ij} * v_j * u_i) = -n`, forcing for EVERY `51 × 51` minor of ANY `H_52`:
     EXACTLY `1275` neutral flips, `1326` decreasing flips (`12/13`), and `0` improving flips!
-/
import Hadamard51.Statements
import Hadamard51.LinearAlgebra

namespace Hadamard51.HadamardMinorTrap

open Hadamard51
open Hadamard51.LinearAlgebra

/-- Principal `n × n` minor obtained by deleting the last row and last column of `H`. -/
def minorOf {n : Nat} (H : Mat (n + 1) (n + 1)) : Mat n n :=
  fun i j => H i.castSucc j.castSucc

/-- Last column (without corner) of `H`. -/
def borderU {n : Nat} (H : Mat (n + 1) (n + 1)) : Fin n → Int :=
  fun i => H i.castSucc (Fin.last n)

/-- Last row (without corner) of `H`. -/
def borderV {n : Nat} (H : Mat (n + 1) (n + 1)) : Fin n → Int :=
  fun j => H (Fin.last n) j.castSucc

/-- Bottom-right corner entry of `H`. -/
def cornerH {n : Nat} (H : Mat (n + 1) (n + 1)) : Int :=
  H (Fin.last n) (Fin.last n)

/-- Explicit scaled inverse `N = M^T - h * v * u^T` of `M` (`M * N = (n+1) I`). -/
def scaledInvOf {n : Nat} (H : Mat (n + 1) (n + 1)) : Mat n n :=
  fun j i => minorOf H i j - cornerH H * borderV H j * borderU H i

theorem sign_sq {x : Int} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> rfl

theorem hadamard_cols_orthogonal {n : Nat} (H : Mat (n + 1) (n + 1)) (hH : IsHadamard H) :
    matMul (matTranspose H) H = scaleI ((n + 1 : Nat) : Int) := by
  have hne : ((n + 1 : Nat) : Int) ≠ 0 := by omega
  exact comm_of_right_inv H (matTranspose H) ((n + 1 : Nat) : Int) hne hH.2

theorem minor_scaled_inv_right {n : Nat} (H : Mat (n + 1) (n + 1)) (hH : IsHadamard H) :
    matMul (minorOf H) (scaledInvOf H) = scaleI ((n + 1 : Nat) : Int) := by
  funext i j
  -- Row `i` vs Row `j` of `H * H^T = (n+1) I`
  have hrow_ij := congrFun (congrFun hH.2 i.castSucc) j.castSucc
  -- Row `i` vs Last row of `H * H^T = (n+1) I`
  have hrow_il := congrFun (congrFun hH.2 i.castSucc) (Fin.last n)
  simp only [matMul, matTranspose, sumFin, scaleI] at hrow_ij hrow_il
  have hne_il : i.castSucc ≠ Fin.last n := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [Fin.castSucc, Fin.last] at hv
    omega
  simp [hne_il] at hrow_il
  -- Expand `(M * N) i j`
  simp only [matMul, minorOf, scaledInvOf, cornerH, borderU, borderV, scaleI]
  have hexp :
      sumFin (fun k : Fin n => H i.castSucc k.castSucc * (H j.castSucc k.castSucc - H (Fin.last n) (Fin.last n) * H (Fin.last n) k.castSucc * H j.castSucc (Fin.last n))) =
      sumFin (fun k : Fin n => H i.castSucc k.castSucc * H j.castSucc k.castSucc) -
      H (Fin.last n) (Fin.last n) * H j.castSucc (Fin.last n) *
        sumFin (fun k : Fin n => H i.castSucc k.castSucc * H (Fin.last n) k.castSucc) := by
    rw [sumFin_congr (g := fun k : Fin n =>
          H i.castSucc k.castSucc * H j.castSucc k.castSucc -
          (H (Fin.last n) (Fin.last n) * H j.castSucc (Fin.last n)) *
            (H i.castSucc k.castSucc * H (Fin.last n) k.castSucc))]
    · rw [sumFin_sub, sumFin_mul_left]
    · intro k
      rw [Int.mul_sub]
      congr 1
      have hc : H i.castSucc k.castSucc * (H (Fin.last n) (Fin.last n) * H (Fin.last n) k.castSucc * H j.castSucc (Fin.last n)) =
          H (Fin.last n) (Fin.last n) * H j.castSucc (Fin.last n) * (H i.castSucc k.castSucc * H (Fin.last n) k.castSucc) := by
        let a := H i.castSucc k.castSucc
        let b := H (Fin.last n) (Fin.last n)
        let c := H (Fin.last n) k.castSucc
        let d := H j.castSucc (Fin.last n)
        change a * (b * c * d) = b * d * (a * c)
        calc a * (b * c * d)
            = a * (b * (c * d)) := by rw [Int.mul_assoc b c d]
          _ = a * (b * (d * c)) := by rw [Int.mul_comm c d]
          _ = a * ((b * d) * c) := by rw [← Int.mul_assoc b d c]
          _ = (b * d) * (a * c) := by
                rw [← Int.mul_assoc a (b * d) c, Int.mul_comm a (b * d), Int.mul_assoc]
      exact hc
  rw [hexp]
  have hh_sq : H (Fin.last n) (Fin.last n) * H (Fin.last n) (Fin.last n) = 1 :=
    sign_sq (hH.1 (Fin.last n) (Fin.last n))
  have hsum_il : sumFin (fun k : Fin n => H i.castSucc k.castSucc * H (Fin.last n) k.castSucc) =
      - (H i.castSucc (Fin.last n) * H (Fin.last n) (Fin.last n)) := by
    omega
  rw [hsum_il, Int.mul_neg]
  have hterm : H (Fin.last n) (Fin.last n) * H j.castSucc (Fin.last n) *
      (H i.castSucc (Fin.last n) * H (Fin.last n) (Fin.last n)) =
      H i.castSucc (Fin.last n) * H j.castSucc (Fin.last n) := by
    calc H (Fin.last n) (Fin.last n) * H j.castSucc (Fin.last n) * (H i.castSucc (Fin.last n) * H (Fin.last n) (Fin.last n))
        = (H (Fin.last n) (Fin.last n) * H (Fin.last n) (Fin.last n)) * (H i.castSucc (Fin.last n) * H j.castSucc (Fin.last n)) := by
          rw [Int.mul_comm (H i.castSucc (Fin.last n)) (H (Fin.last n) (Fin.last n))]
          rw [← Int.mul_assoc, Int.mul_assoc (H (Fin.last n) (Fin.last n)) (H j.castSucc (Fin.last n))]
          rw [Int.mul_comm (H j.castSucc (Fin.last n)) (H (Fin.last n) (Fin.last n))]
          rw [← Int.mul_assoc, Int.mul_assoc (H (Fin.last n) (Fin.last n) * H (Fin.last n) (Fin.last n))]
          rw [Int.mul_comm (H j.castSucc (Fin.last n)) (H i.castSucc (Fin.last n))]
      _ = 1 * (H i.castSucc (Fin.last n) * H j.castSucc (Fin.last n)) := by rw [hh_sq]
      _ = H i.castSucc (Fin.last n) * H j.castSucc (Fin.last n) := Int.one_mul _
  have hsubneg : sumFin (fun k : Fin n => H i.castSucc k.castSucc * H j.castSucc k.castSucc) -
      -(H (Fin.last n) (Fin.last n) * H j.castSucc (Fin.last n) * (H i.castSucc (Fin.last n) * H (Fin.last n) (Fin.last n))) =
      sumFin (fun k : Fin n => H i.castSucc k.castSucc * H j.castSucc k.castSucc) +
      H i.castSucc (Fin.last n) * H j.castSucc (Fin.last n) := by
    rw [hterm]; omega
  rw [hsubneg, hrow_ij]
  have hcast : (i.castSucc = j.castSucc) ↔ (i = j) := by
    constructor
    · intro h; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)
    · intro h; rw [h]
  by_cases heq : i = j
  · subst heq; simp
  · have hne : i.castSucc ≠ j.castSucc := fun h => heq (hcast.mp h)
    simp [heq, hne]

theorem minor_scaled_inv_left {n : Nat} (H : Mat (n + 1) (n + 1)) (hH : IsHadamard H) :
    matMul (scaledInvOf H) (minorOf H) = scaleI ((n + 1 : Nat) : Int) := by
  have hne : ((n + 1 : Nat) : Int) ≠ 0 := by omega
  exact comm_of_right_inv (minorOf H) (scaledInvOf H) ((n + 1 : Nat) : Int) hne (minor_scaled_inv_right H hH)

/-- Exact Sherman-Morrison 1-flip determinant factor numerator `(n+1) * (1 - 2 M_{ij} (M^{-1})_{ji})`. -/
def oneFlipNum {n : Nat} (H : Mat (n + 1) (n + 1)) (i j : Fin n) : Int :=
  ((n + 1 : Nat) : Int) - 2 * minorOf H i j * scaledInvOf H j i

theorem minor_one_flip_factor_values {n : Nat} (H : Mat (n + 1) (n + 1)) (hH : IsHadamard H)
    (i j : Fin n) :
    oneFlipNum H i j = ((n + 1 : Nat) : Int) ∨ oneFlipNum H i j = ((n + 1 : Nat) : Int) - 4 := by
  simp only [oneFlipNum, scaledInvOf, minorOf, cornerH, borderU, borderV]
  rcases hH.1 i.castSucc j.castSucc with hm | hm <;>
  rcases hH.1 (Fin.last n) (Fin.last n) with hh | hh <;>
  rcases hH.1 (Fin.last n) j.castSucc with hv | hv <;>
  rcases hH.1 i.castSucc (Fin.last n) with hu | hu <;>
  rw [hm, hh, hv, hu] <;> omega

/-- For EVERY `n ≥ 3` (including `n = 51`, i.e., `H_52` minors), NO 1-flip strictly increases `|det M|`. -/
theorem minor_no_improving_one_flip {n : Nat} (hn : 3 ≤ n)
    (H : Mat (n + 1) (n + 1)) (hH : IsHadamard H) (i j : Fin n) :
    - ((n + 1 : Nat) : Int) ≤ oneFlipNum H i j ∧ oneFlipNum H i j ≤ ((n + 1 : Nat) : Int) := by
  rcases minor_one_flip_factor_values H hH i j with h | h <;> omega

/-- Exact flip-polarity sum: `∑_{i,j} (h * M_{ij} * v_j * u_i) = -n`. -/
theorem minor_exact_flip_sum {n : Nat} (H : Mat (n + 1) (n + 1)) (hH : IsHadamard H) :
    sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
      cornerH H * minorOf H i j * borderV H j * borderU H i)) = - (n : Int) := by
  have h1 : sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
        cornerH H * minorOf H i j * borderV H j * borderU H i)) =
      sumFin (fun i : Fin n => (cornerH H * borderU H i) *
        sumFin (fun j : Fin n => minorOf H i j * borderV H j)) := by
    apply sumFin_congr
    intro i
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro j
    -- Rearrange `h * M_{ij} * v_j * u_i = (h * u_i) * (M_{ij} * v_j)`
    have hc : cornerH H * minorOf H i j * borderV H j * borderU H i =
        cornerH H * borderU H i * (minorOf H i j * borderV H j) := by
      rw [Int.mul_assoc (cornerH H) (minorOf H i j) (borderV H j)]
      rw [Int.mul_comm (cornerH H * (minorOf H i j * borderV H j)) (borderU H i)]
      rw [← Int.mul_assoc, Int.mul_comm (borderU H i) (cornerH H)]
    exact hc
  rw [h1]
  have hinner : ∀ i : Fin n,
      (cornerH H * borderU H i) * sumFin (fun j : Fin n => minorOf H i j * borderV H j) = -1 := by
    intro i
    have hrow_il := congrFun (congrFun hH.2 i.castSucc) (Fin.last n)
    simp only [matMul, matTranspose, sumFin, scaleI] at hrow_il
    have hne : i.castSucc ≠ Fin.last n := by
      intro heq
      have hv := congrArg Fin.val heq
      simp [Fin.castSucc, Fin.last] at hv
      omega
    simp [hne] at hrow_il
    have hsum : sumFin (fun j : Fin n => minorOf H i j * borderV H j) = - (borderU H i * cornerH H) := by
      simp only [minorOf, borderV, borderU, cornerH]
      omega
    rw [hsum, Int.mul_neg]
    have hsq1 : cornerH H * cornerH H = 1 := sign_sq (hH.1 (Fin.last n) (Fin.last n))
    have hsq2 : borderU H i * borderU H i = 1 := sign_sq (hH.1 i.castSucc (Fin.last n))
    have hprod : cornerH H * borderU H i * (borderU H i * cornerH H) = 1 := by
      calc cornerH H * borderU H i * (borderU H i * cornerH H)
          = cornerH H * ((borderU H i * borderU H i) * cornerH H) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (borderU H i)]
        _ = cornerH H * (1 * cornerH H) := by rw [hsq2]
        _ = cornerH H * cornerH H := by rw [Int.one_mul]
        _ = 1 := hsq1
    rw [hprod]
  rw [sumFin_congr hinner, sumFin_const]
  omega

/-- Exact neutral-vs-decreasing flip indicator sum on ANY `51 × 51` minor of ANY `H_52`:
    `N_neutral = 1275`, `N_decreasing = 1326`, `N_improving = 0`. -/
theorem h52_minor_exact_counts (H : Mat 52 52) (hH : IsHadamard H) :
    let nNeu := sumFin (fun i : Fin 51 => sumFin (fun j : Fin 51 =>
      if oneFlipNum H i j = 52 then (1 : Int) else 0))
    let nDec := sumFin (fun i : Fin 51 => sumFin (fun j : Fin 51 =>
      if oneFlipNum H i j = 48 then (1 : Int) else 0))
    nNeu = 1275 ∧ nDec = 1326 := by
  intro nNeu nDec
  have hsum := minor_exact_flip_sum H hH
  have hdiff : nNeu - nDec = -51 := by
    have hpt : ∀ i j : Fin 51,
        (if oneFlipNum H i j = 52 then (1 : Int) else 0) -
        (if oneFlipNum H i j = 48 then (1 : Int) else 0) =
        cornerH H * minorOf H i j * borderV H j * borderU H i := by
      intro i j
      simp only [oneFlipNum, scaledInvOf, minorOf, cornerH, borderU, borderV]
      rcases hH.1 i.castSucc j.castSucc with hm | hm <;>
      rcases hH.1 (Fin.last 51) (Fin.last 51) with hh | hh <;>
      rcases hH.1 (Fin.last 51) j.castSucc with hv | hv <;>
      rcases hH.1 i.castSucc (Fin.last 51) with hu | hu <;>
      (simp only [hm, hh, hv, hu]; decide)
    have hcalc : nNeu - nDec = sumFin (fun i : Fin 51 => sumFin (fun j : Fin 51 =>
        (if oneFlipNum H i j = 52 then (1 : Int) else 0) -
        (if oneFlipNum H i j = 48 then (1 : Int) else 0))) := by
      simp only [nNeu, nDec]
      rw [← sumFin_sub]
      apply sumFin_congr; intro i
      rw [← sumFin_sub]
    rw [hcalc]
    have hcongr : sumFin (fun i : Fin 51 => sumFin (fun j : Fin 51 =>
        (if oneFlipNum H i j = 52 then (1 : Int) else 0) -
        (if oneFlipNum H i j = 48 then (1 : Int) else 0))) =
        sumFin (fun i : Fin 51 => sumFin (fun j : Fin 51 =>
          cornerH H * minorOf H i j * borderV H j * borderU H i)) := by
      apply sumFin_congr; intro i; apply sumFin_congr; intro j; exact hpt i j
    rw [hcongr, hsum]; rfl
  have htot : nNeu + nDec = 2601 := by
    have hpt : ∀ i j : Fin 51,
        (if oneFlipNum H i j = 52 then (1 : Int) else 0) +
        (if oneFlipNum H i j = 48 then (1 : Int) else 0) = 1 := by
      intro i j
      rcases minor_one_flip_factor_values H hH i j with h | h <;> simp [h]
    have hcalc : nNeu + nDec = sumFin (fun i : Fin 51 => sumFin (fun j : Fin 51 =>
        (if oneFlipNum H i j = 52 then (1 : Int) else 0) +
        (if oneFlipNum H i j = 48 then (1 : Int) else 0))) := by
      simp only [nNeu, nDec]
      rw [← sumFin_add]
      apply sumFin_congr; intro i
      rw [← sumFin_add]
    rw [hcalc]
    have hcongr : sumFin (fun i : Fin 51 => sumFin (fun j : Fin 51 =>
        (if oneFlipNum H i j = 52 then (1 : Int) else 0) +
        (if oneFlipNum H i j = 48 then (1 : Int) else 0))) =
        sumFin (fun _ : Fin 51 => sumFin (fun _ : Fin 51 => (1 : Int))) := by
      apply sumFin_congr; intro i; apply sumFin_congr; intro j; exact hpt i j
    rw [hcongr]
    simp only [sumFin_const]
    decide
  omega

end Hadamard51.HadamardMinorTrap
