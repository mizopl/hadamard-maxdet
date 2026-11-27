/-
  Hadamard51/LinearAlgebra.lean: Pure-kernel zero-Mathlib integer matrix algebra.

  Key universal theorems (all `n : Nat`, ZERO Mathlib):
  1. `no_tall_right_inv`: No `(m+1) × m` integer matrix has a scaled right inverse `A * C = D * I` (`D ≠ 0`).
  2. `inj_of_right_inv` & `comm_of_right_inv`: `A * C = D * I` (`D ≠ 0`) ⇒ `C * A = D * I`.
  3. `column_adj_eq_det` & `column_quadForm_eq_det`:
     If `A * A^T = G` and `G * Adj = D * I` (`D ≠ 0`), then `A^T * Adj * A = D * I`
     and every column `c_j` of `A` satisfies `c_j^T * Adj * c_j = D`.
  4. `skew_quadForm_zero`: For any skew-symmetric matrix `S`, `v^T * S * v = 0`.
-/
import Hadamard51.Statements

namespace Hadamard51.LinearAlgebra

open Hadamard51

/-! ## 1. `sumFin` Algebraic Laws -/

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin (fun i => - f i) = - sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_delta_right {n : Nat} (f : Fin n → Int) (j : Fin n) :
    sumFin (fun i => f i * (if i = j then (1 : Int) else 0)) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ k ih =>
    simp only [sumFin]
    by_cases hj : j = Fin.last k
    · subst hj
      have h0 : sumFin (fun i : Fin k => f i.castSucc * (if i.castSucc = Fin.last k then (1 : Int) else 0)) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero
        · intro i
          have hne : i.castSucc ≠ Fin.last k := by
            intro heq
            have hv := congrArg Fin.val heq
            simp [Fin.castSucc, Fin.last] at hv
            omega
          simp [hne]
      simp [h0]
    · have hlt : j.val < k := by
        have h1 := j.isLt
        have h2 : j.val ≠ k := fun hv => hj (Fin.ext hv)
        omega
      let j' : Fin k := ⟨j.val, hlt⟩
      have hjeq : j = j'.castSucc := Fin.ext rfl
      have hlast : Fin.last k ≠ j := fun h => hj h.symm
      have h1 : sumFin (fun i : Fin k => f i.castSucc * (if i.castSucc = j then (1 : Int) else 0)) = f j'.castSucc := by
        rw [sumFin_congr (g := fun i : Fin k => f i.castSucc * (if i = j' then (1 : Int) else 0))]
        · exact ih (fun i => f i.castSucc) j'
        · intro i
          by_cases hij : i = j'
          · subst hij; simp [hjeq]
          · have hne : i.castSucc ≠ j := by
              intro heq
              apply hij
              apply Fin.ext
              have hv := congrArg Fin.val heq
              rw [hjeq] at hv
              simpa [Fin.castSucc] using hv
            simp [hij, hne]
      simp [hlast, h1, ← hjeq]

theorem sumFin_delta_left {n : Nat} (f : Fin n → Int) (i : Fin n) :
    sumFin (fun j => (if i = j then (1 : Int) else 0) * f j) = f i := by
  have h := sumFin_delta_right f i
  rw [← h]
  apply sumFin_congr
  intro j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji]

theorem sumFin_const {n : Nat} (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk, Int.add_mul, Int.one_mul]

theorem dvd_sumFin {n : Nat} (p : Int) (f : Fin n → Int) (h : ∀ i, p ∣ f i) :
    p ∣ sumFin f := by
  induction n with
  | zero => exact ⟨0, by simp [sumFin]⟩
  | succ k ih =>
    simp only [sumFin]
    exact Int.dvd_add (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h (Fin.last k))

/-- Swap two indices `a` and `b` in `Fin n` (an involution). -/
def swapFin {n : Nat} (a b : Fin n) (x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem swapFin_invol {n : Nat} (a b x : Fin n) : swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : b = x
    · subst hab; simp
    · simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

theorem swapFin_eq_iff {n : Nat} (a b x y : Fin n) :
    swapFin a b x = swapFin a b y ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg (swapFin a b) h
    rw [swapFin_invol, swapFin_invol] at h2
    exact h2
  · intro h; rw [h]

theorem sumFin_eq_add_sub {n : Nat} (f : Fin n → Int) (k : Fin n) :
    sumFin f = f k + sumFin (fun i => if i = k then 0 else f i) := by
  have h : sumFin f = sumFin (fun i => (if i = k then f i else 0) + (if i = k then 0 else f i)) := by
    apply sumFin_congr
    intro i
    by_cases hik : i = k <;> simp [hik]
  rw [h, sumFin_add]
  have h1 : sumFin (fun i => if i = k then f i else 0) = f k := by
    have hd := sumFin_delta_right f k
    rw [← hd]
    apply sumFin_congr
    intro i
    by_cases hik : i = k <;> simp [hik]
  rw [h1]

theorem sumFin_swap {n : Nat} (a b : Fin n) (f : Fin n → Int) :
    sumFin (fun i => f (swapFin a b i)) = sumFin f := by
  by_cases hab : a = b
  · subst hab
    apply sumFin_congr
    intro i
    unfold swapFin
    by_cases hia : i = a <;> simp [hia]
  · have h1 := sumFin_eq_add_sub (fun i => f (swapFin a b i)) a
    have h2 := sumFin_eq_add_sub f b
    -- Split out both `a` and `b` from each sum
    let rest (i : Fin n) : Int := if i = a ∨ i = b then 0 else f i
    have hL : sumFin (fun i => f (swapFin a b i)) = f b + f a + sumFin rest := by
      have hs : sumFin (fun i => f (swapFin a b i)) =
          sumFin (fun i => (if i = a then f b else 0) + ((if i = b then f a else 0) + rest i)) := by
        apply sumFin_congr
        intro i
        unfold swapFin rest
        by_cases hia : i = a
        · subst hia; simp [hab]
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · simp [hia, hib]
      rw [hs, sumFin_add, sumFin_add]
      have ha : sumFin (fun i : Fin n => if i = a then f b else 0) = f b := by
        rw [sumFin_congr (g := fun i : Fin n => f b * (if i = a then (1 : Int) else 0))]
        · exact sumFin_delta_right (fun _ : Fin n => f b) a
        · intro i; by_cases hi : i = a <;> simp [hi]
      have hb : sumFin (fun i : Fin n => if i = b then f a else 0) = f a := by
        rw [sumFin_congr (g := fun i : Fin n => f a * (if i = b then (1 : Int) else 0))]
        · exact sumFin_delta_right (fun _ : Fin n => f a) b
        · intro i; by_cases hi : i = b <;> simp [hi]
      rw [ha, hb]; omega
    have hR : sumFin f = f a + f b + sumFin rest := by
      have hs : sumFin f =
          sumFin (fun i => (if i = a then f a else 0) + ((if i = b then f b else 0) + rest i)) := by
        apply sumFin_congr
        intro i
        unfold rest
        by_cases hia : i = a
        · subst hia; simp [hab]
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · simp [hia, hib]
      rw [hs, sumFin_add, sumFin_add]
      have ha : sumFin (fun i : Fin n => if i = a then f a else 0) = f a := by
        rw [sumFin_congr (g := fun i : Fin n => f a * (if i = a then (1 : Int) else 0))]
        · exact sumFin_delta_right (fun _ : Fin n => f a) a
        · intro i; by_cases hi : i = a <;> simp [hi]
      have hb : sumFin (fun i : Fin n => if i = b then f b else 0) = f b := by
        rw [sumFin_congr (g := fun i : Fin n => f b * (if i = b then (1 : Int) else 0))]
        · exact sumFin_delta_right (fun _ : Fin n => f b) b
        · intro i; by_cases hi : i = b <;> simp [hi]
      rw [ha, hb]; omega
    omega

/-! ## 2. Matrix Algebra Laws -/

theorem matMul_assoc {m k p n : Nat} (A : Mat m k) (B : Mat k p) (C : Mat p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 : sumFin (fun t => sumFin (fun s => A i s * B s t) * C t j) =
      sumFin (fun t => sumFin (fun s => A i s * (B s t * C t j))) := by
    apply sumFin_congr
    intro t
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro s
    exact Int.mul_assoc (A i s) (B s t) (C t j)
  rw [h1, sumFin_comm]
  apply sumFin_congr
  intro s
  exact sumFin_mul_left (A i s) (fun t => B s t * C t j)

theorem matMul_scaleI_right {m n : Nat} (A : Mat m n) (d : Int) :
    matMul A (scaleI d) = fun i j => d * A i j := by
  funext i j
  simp only [matMul, scaleI]
  have h1 : sumFin (fun t => A i t * (if t = j then d else 0)) =
      sumFin (fun t => (d * A i t) * (if t = j then (1 : Int) else 0)) := by
    apply sumFin_congr
    intro t
    by_cases htj : t = j
    · subst htj; simp [Int.mul_comm]
    · simp [htj]
  rw [h1, sumFin_delta_right]

theorem matMul_scaleI_left {m n : Nat} (d : Int) (A : Mat m n) :
    matMul (scaleI d) A = fun i j => d * A i j := by
  funext i j
  simp only [matMul, scaleI]
  have h1 : sumFin (fun t => (if i = t then d else 0) * A t j) =
      sumFin (fun t => (if i = t then (1 : Int) else 0) * (d * A t j)) := by
    apply sumFin_congr
    intro t
    by_cases hit : i = t
    · subst hit; simp
    · simp [hit]
  rw [h1, sumFin_delta_left]

/-! ## 3. Universal Right-Inverse ⇒ Left-Inverse (`comm_of_right_inv`) -/

/-- No `(m + 1) × m` integer matrix has a scaled right inverse `A * C = D * I` with `D ≠ 0`. -/
theorem no_tall_right_inv :
    ∀ (m : Nat) (A : Mat (m + 1) m) (C : Mat m (m + 1)) (D : Int),
      D ≠ 0 → matMul A C = scaleI D → False := by
  intro m
  induction m with
  | zero =>
    intro A C D hD hAC
    have h00 := congrFun (congrFun hAC ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [matMul, sumFin, scaleI] at h00
    exact hD h00.symm
  | succ k ih =>
    intro A C D hD hAC
    -- Case split: is the last column `Fin.last k` of `A` identically zero?
    by_cases hall : ∀ i : Fin (k + 2), A i (Fin.last k) = 0
    · -- Drop last column of A, last row of C, last row of A, last col of C
      let A' : Mat (k + 1) k := fun i t => A i.castSucc t.castSucc
      let C' : Mat k (k + 1) := fun t j => C t.castSucc j.castSucc
      apply ih A' C' D hD
      funext i j
      have hij := congrFun (congrFun hAC i.castSucc) j.castSucc
      simp only [matMul, sumFin, scaleI] at hij ⊢
      have hlast : A i.castSucc (Fin.last k) = 0 := hall i.castSucc
      rw [hlast, Int.zero_mul, Int.add_zero] at hij
      have hcast : (i.castSucc = j.castSucc) ↔ (i = j) := by
        constructor
        · intro h; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)
        · intro h; rw [h]
      by_cases heq : i = j
      · subst heq; simp at hij ⊢; exact hij
      · have hne : i.castSucc ≠ j.castSucc := fun h => heq (hcast.mp h)
        simp [heq, hne] at hij ⊢; exact hij
    · -- Pick a row `r` where `A r (Fin.last k) ≠ 0`
      have hex : ∃ r : Fin (k + 2), A r (Fin.last k) ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro i
        apply Classical.byContradiction
        intro hne
        exact hno ⟨i, hne⟩
      rcases hex with ⟨r, hr⟩
      -- Swap row `r` with `Fin.last (k + 1)` in `A`, and col `r` with `Fin.last (k + 1)` in `C`
      let lastRow : Fin (k + 2) := Fin.last (k + 1)
      let sw := swapFin r lastRow
      let As : Mat (k + 2) (k + 1) := fun i t => A (sw i) t
      let Cs : Mat (k + 1) (k + 2) := fun t j => C t (sw j)
      have hAsCs : matMul As Cs = scaleI D := by
        funext i j
        have hij := congrFun (congrFun hAC (sw i)) (sw j)
        simp only [matMul, scaleI, As, Cs] at hij ⊢
        by_cases heq : i = j
        · subst heq; simp at hij ⊢; exact hij
        · have hne : sw i ≠ sw j := fun h => heq ((swapFin_eq_iff r lastRow i j).mp h)
          simp [heq, hne] at hij ⊢; exact hij
      have ha : As lastRow (Fin.last k) ≠ 0 := by
        have hsw : sw lastRow = r := by
          unfold sw swapFin
          by_cases hrl : lastRow = r
          · simp [hrl]
          · simp [hrl]
        simp only [As, hsw]
        exact hr
      let a : Int := As lastRow (Fin.last k)
      -- Eliminate last column `Fin.last k` from rows `0..k` using `lastRow`
      let A' : Mat (k + 1) k := fun i t =>
        a * As i.castSucc t.castSucc - As i.castSucc (Fin.last k) * As lastRow t.castSucc
      let C' : Mat k (k + 1) := fun t j => Cs t.castSucc j.castSucc
      have haD : a * D ≠ 0 := Int.mul_ne_zero ha hD
      apply ih A' C' (a * D) haD
      funext i j
      have h1 := congrFun (congrFun hAsCs i.castSucc) j.castSucc
      have h2 := congrFun (congrFun hAsCs lastRow) j.castSucc
      simp only [matMul, sumFin, scaleI] at h1 h2
      have hlj : lastRow ≠ j.castSucc := by
        intro heq
        have hv := congrArg Fin.val heq
        simp [lastRow, Fin.last, Fin.castSucc] at hv
        omega
      simp [hlj] at h2
      -- Compute `(matMul A' C') i j`
      simp only [matMul, A', C', scaleI]
      have hexp :
          sumFin (fun t : Fin k => (a * As i.castSucc t.castSucc - As i.castSucc (Fin.last k) * As lastRow t.castSucc) * Cs t.castSucc j.castSucc) =
          a * sumFin (fun t : Fin k => As i.castSucc t.castSucc * Cs t.castSucc j.castSucc) -
          As i.castSucc (Fin.last k) * sumFin (fun t : Fin k => As lastRow t.castSucc * Cs t.castSucc j.castSucc) := by
        rw [sumFin_congr (g := fun t : Fin k =>
              a * (As i.castSucc t.castSucc * Cs t.castSucc j.castSucc) -
              As i.castSucc (Fin.last k) * (As lastRow t.castSucc * Cs t.castSucc j.castSucc))]
        · rw [sumFin_sub, sumFin_mul_left, sumFin_mul_left]
        · intro t
          rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
      rw [hexp]
      -- Use `h1` and `h2`: the `Fin.last k` terms cancel identically since `a = As lastRow (Fin.last k)`!
      have h1' : sumFin (fun t : Fin k => As i.castSucc t.castSucc * Cs t.castSucc j.castSucc) =
          (if i.castSucc = j.castSucc then D else 0) - As i.castSucc (Fin.last k) * Cs (Fin.last k) j.castSucc := by
        omega
      have h2' : sumFin (fun t : Fin k => As lastRow t.castSucc * Cs t.castSucc j.castSucc) =
          - (a * Cs (Fin.last k) j.castSucc) := by
        have h2a : sumFin (fun t : Fin k => As lastRow t.castSucc * Cs t.castSucc j.castSucc) + a * Cs (Fin.last k) j.castSucc = 0 := h2
        omega
      rw [h1', h2']
      have hcast : (i.castSucc = j.castSucc) ↔ (i = j) := by
        constructor
        · intro h; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)
        · intro h; rw [h]
      by_cases heq : i = j
      · subst heq
        simp only [↓reduceIte]
        have hcomm : a * (As i.castSucc (Fin.last k) * Cs (Fin.last k) i.castSucc) =
            As i.castSucc (Fin.last k) * (a * Cs (Fin.last k) i.castSucc) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm a]
        rw [Int.mul_sub, Int.mul_neg, hcomm]
        omega
      · have hne : i.castSucc ≠ j.castSucc := fun h => heq (hcast.mp h)
        simp only [hne, heq, ↓reduceIte]
        have hcomm : a * (As i.castSucc (Fin.last k) * Cs (Fin.last k) j.castSucc) =
            As i.castSucc (Fin.last k) * (a * Cs (Fin.last k) j.castSucc) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm a]
        rw [Int.zero_sub, Int.mul_neg, Int.mul_neg, hcomm]
        omega

/-- If `A * C = D * I` with `D ≠ 0`, then `A * v = 0 → v = 0`. -/
theorem inj_of_right_inv {n : Nat} (A C : Mat n n) (D : Int)
    (hD : D ≠ 0) (hAC : matMul A C = scaleI D)
    (v : Fin n → Int) (hAv : matVec A v = fun _ => 0) :
    ∀ k : Fin n, v k = 0 := by
  cases n with
  | zero => intro k; exact k.elim0
  | succ m =>
    intro k0
    apply Classical.byContradiction
    intro hvk
    -- Swap column `k0` with `Fin.last m` in `A`, row `k0` with `Fin.last m` in `C`, and `k0` with `Fin.last m` in `v`
    let lastC : Fin (m + 1) := Fin.last m
    let sw := swapFin k0 lastC
    let As : Mat (m + 1) (m + 1) := fun i t => A i (sw t)
    let Cs : Mat (m + 1) (m + 1) := fun t j => C (sw t) j
    let vs : Fin (m + 1) → Int := fun t => v (sw t)
    have hAsCs : matMul As Cs = scaleI D := by
      funext i j
      simp only [matMul, As, Cs]
      rw [sumFin_swap k0 lastC (fun t => A i t * C t j)]
      exact congrFun (congrFun hAC i) j
    have hAsvs : ∀ i : Fin (m + 1), sumFin (fun t => As i t * vs t) = 0 := by
      intro i
      simp only [As, vs]
      rw [sumFin_swap k0 lastC (fun t => A i t * v t)]
      exact congrFun hAv i
    have hvlast : vs lastC ≠ 0 := by
      have hsw : sw lastC = k0 := by
        unfold sw swapFin
        by_cases h : lastC = k0
        · simp [h]
        · simp [h]
      simp only [vs, hsw]; exact hvk
    let v0 : Int := vs lastC
    -- Eliminate column `lastC` of `As` using `v0 * As i lastC = - sum_{t < m} As i t * vs t`
    let A' : Mat (m + 1) m := fun i t => As i t.castSucc
    let C' : Mat m (m + 1) := fun t j => v0 * Cs t.castSucc j - vs t.castSucc * Cs lastC j
    have hvD : v0 * D ≠ 0 := Int.mul_ne_zero hvlast hD
    apply no_tall_right_inv m A' C' (v0 * D) hvD
    funext i j
    have hij := congrFun (congrFun hAsCs i) j
    have hvi := hAsvs i
    simp only [matMul, sumFin, scaleI] at hij hvi ⊢
    simp only [A', C']
    have hexp :
        sumFin (fun t : Fin m => As i t.castSucc * (v0 * Cs t.castSucc j - vs t.castSucc * Cs lastC j)) =
        v0 * sumFin (fun t : Fin m => As i t.castSucc * Cs t.castSucc j) -
        sumFin (fun t : Fin m => As i t.castSucc * vs t.castSucc) * Cs lastC j := by
      rw [sumFin_congr (g := fun t : Fin m =>
            v0 * (As i t.castSucc * Cs t.castSucc j) -
            (As i t.castSucc * vs t.castSucc) * Cs lastC j)]
      · rw [sumFin_sub, sumFin_mul_left, sumFin_mul_right]
      · intro t
        rw [Int.mul_sub]
        have ha1 : As i t.castSucc * (v0 * Cs t.castSucc j) = v0 * (As i t.castSucc * Cs t.castSucc j) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (As i t.castSucc) v0]
        have ha2 : As i t.castSucc * (vs t.castSucc * Cs lastC j) = (As i t.castSucc * vs t.castSucc) * Cs lastC j := by
          rw [Int.mul_assoc]
        rw [ha1, ha2]
    rw [hexp]
    have hvi' : sumFin (fun t : Fin m => As i t.castSucc * vs t.castSucc) = - (As i lastC * v0) := by
      have h : sumFin (fun t : Fin m => As i t.castSucc * vs t.castSucc) + As i lastC * v0 = 0 := hvi
      omega
    rw [hvi', Int.neg_mul]
    have hcomm : (As i lastC * v0) * Cs lastC j = v0 * (As i lastC * Cs lastC j) := by
      rw [Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (As i lastC) v0, Int.mul_assoc]
    have hadd : v0 * sumFin (fun t : Fin m => As i t.castSucc * Cs t.castSucc j) -
        -(As i lastC * v0 * Cs lastC j) =
        v0 * (sumFin (fun t : Fin m => As i t.castSucc * Cs t.castSucc j) + As i lastC * Cs lastC j) := by
      rw [Int.mul_add, ← hcomm]; omega
    rw [hadd, hij]
    by_cases heq : i = j <;> simp [heq]

/-- Universal square matrix inverse commutativity: `A * C = D * I` (`D ≠ 0`) ⇒ `C * A = D * I`. -/
theorem comm_of_right_inv {n : Nat} (A C : Mat n n) (D : Int)
    (hD : D ≠ 0) (hAC : matMul A C = scaleI D) :
    matMul C A = scaleI D := by
  funext i j
  -- Show column `j` of `C * A - D * I` lies in `ker(A)`
  let v : Fin n → Int := fun k => matMul C A k j - scaleI D k j
  have hAv : matVec A v = fun _ => 0 := by
    funext r
    simp only [matVec, v]
    have h1 : sumFin (fun k => A r k * (matMul C A k j - scaleI D k j)) =
        matMul A (matMul C A) r j - matMul A (scaleI D) r j := by
      rw [sumFin_congr (g := fun k => A r k * matMul C A k j - A r k * scaleI D k j)]
      · rw [sumFin_sub]; rfl
      · intro k; exact Int.mul_sub (A r k) (matMul C A k j) (scaleI D k j)
    rw [h1, ← matMul_assoc, hAC, matMul_scaleI_left, matMul_scaleI_right]
    omega
  have hv0 := inj_of_right_inv A C D hD hAC v hAv i
  simp only [v] at hv0
  omega

/-! ## 4. Universal `p`-adic Column Integrality Foundation & Skew Identity -/

/-- If `A * A^T = G` and `G * Adj = D * I` (`D ≠ 0`), then `A^T * Adj * A = D * I`. -/
theorem column_adj_eq_det {n : Nat} (A G Adj : Mat n n) (D : Int)
    (hD : D ≠ 0) (hG : matMul A (matTranspose A) = G) (hAdj : matMul G Adj = scaleI D) :
    matMul (matTranspose A) (matMul Adj A) = scaleI D := by
  have hRight : matMul A (matMul (matTranspose A) Adj) = scaleI D := by
    rw [← matMul_assoc, hG, hAdj]
  have hLeft := comm_of_right_inv A (matMul (matTranspose A) Adj) D hD hRight
  rw [matMul_assoc] at hLeft
  exact hLeft

/-- Every column `c_j` of `A` satisfies `c_j^T * Adj * c_j = D`. -/
theorem column_quadForm_eq_det {n : Nat} (A G Adj : Mat n n) (D : Int)
    (hD : D ≠ 0) (hG : matMul A (matTranspose A) = G) (hAdj : matMul G Adj = scaleI D)
    (j : Fin n) :
    quadForm Adj (fun i => A i j) = D := by
  have hM := column_adj_eq_det A G Adj D hD hG hAdj
  have hjj := congrFun (congrFun hM j) j
  simp only [matMul, matTranspose, scaleI, ↓reduceIte] at hjj
  unfold quadForm
  rw [← hjj]
  apply sumFin_congr
  intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro k
  rw [Int.mul_assoc]

/-- For ANY skew-symmetric matrix `S` (`S^T = -S`), `v^T * S * v = 0` for all `v`. -/
theorem skew_quadForm_zero {n : Nat} (S : Mat n n) (hS : IsSkewSym S) (v : Fin n → Int) :
    quadForm S v = 0 := by
  have hneg : quadForm S v = - quadForm S v := by
    calc quadForm S v
        = sumFin (fun j => sumFin (fun i => v i * S i j * v j)) := sumFin_comm _
      _ = sumFin (fun i => sumFin (fun j => v j * S j i * v i)) := rfl
      _ = sumFin (fun i => sumFin (fun j => - (v i * S i j * v j))) := by
          apply sumFin_congr; intro i
          apply sumFin_congr; intro j
          rw [hS j i, Int.mul_neg, Int.neg_mul]
          congr 1
          calc v j * S i j * v i = (v j * v i) * S i j := by
                rw [Int.mul_assoc, Int.mul_comm (S i j) (v i), ← Int.mul_assoc]
            _ = (v i * v j) * S i j := by rw [Int.mul_comm (v j) (v i)]
            _ = v i * S i j * v j := by
                rw [Int.mul_assoc, Int.mul_comm (v j) (S i j), ← Int.mul_assoc]
      _ = - quadForm S v := by
          unfold quadForm
          rw [← sumFin_neg]
          apply sumFin_congr; intro i
          exact sumFin_neg _
  omega

end Hadamard51.LinearAlgebra
