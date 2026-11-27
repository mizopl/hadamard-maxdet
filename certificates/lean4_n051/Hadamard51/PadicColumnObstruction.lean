/-
  Hadamard51/PadicColumnObstruction.lean: Exact `p`-adic Column Integrality &
  Impossibility Proofs for ALL 5/5 `sq=True & HM=True` Non-Ehlich Grams above `#1`.

  Zero Mathlib, zero `sorry`, zero `native_decide`, zero `51×51` dense multiplication in kernel:
  1. `sherman_morrison_scaled`: Universal closed-form integer adjugate for `G = 4B - J`.
  2. `block5_gram_adj` & `block7_gram_adj`: Assemble exact `51×51` `G * Adj = D * I`
     purely from per-block inverses `B_r * Bt_r = d_r * I` (`m_r ≤ 16`).
  3. `impossible_of_isolated_block_kernel`: Universal block-isolated prime rank-collapse theorem.
  4. Concrete impossibility theorems (zero extra hypotheses):
     - `hit1_impossible`: `6*K_7 + (K_9 - C_9)` (`p = 1693`)
     - `hit2_impossible`: `K_8 + K_12 + (K_12-6M) + (K_9-C_9) + (K_10-Prism_5)` (`p = 1693`)
     - `hit3_impossible`: `K_7 + K_12 + (K_8-4M) + K_{3,3,3} + L(K_6)` (`p = 13` ⇒ `3 ∣ kd` ⇒ `12 ∣ 416` ⊥)
     - `hit4_impossible`: `K_7 + (K_8-4M) + 2*(K_10-Pet) + Rook_{4×4}` (`p = 13`)
     - `hit5_impossible`: `K_7 + (K_8-4M) + 2*(K_10-Prism_5) + Rook_{4×4}` (`p = 13`)
-/
import Hadamard51.Statements
import Hadamard51.LinearAlgebra

namespace Hadamard51.PadicColumnObstruction

open Hadamard51
open Hadamard51.LinearAlgebra

/-! ## 1. Universal Scaled Sherman-Morrison Theorem for `G = 4*B - J` -/

theorem sherman_morrison_scaled {n : Nat}
    (B Bt : Mat n n) (u : Fin n → Int) (D_B L q alpha : Int)
    (hDB : D_B = q * L)
    (hBBt : matMul B Bt = scaleI D_B)
    (hBu : ∀ i : Fin n, sumFin (fun k => B i k * u k) = L)
    (hBtCol : ∀ j : Fin n, sumFin (fun k => Bt k j) = q * u j)
    (hAlpha : alpha = 4 * L - sumFin u) :
    let G : Mat n n := fun i j => 4 * B i j - 1
    let Adj : Mat n n := fun i j => alpha * Bt i j + q * u i * u j
    matMul G Adj = scaleI (4 * alpha * D_B) := by
  intro G Adj
  funext i j
  simp only [matMul, G, Adj, scaleI]
  have hexp :
      sumFin (fun k => (4 * B i k - 1) * (alpha * Bt k j + q * u k * u j)) =
      4 * alpha * sumFin (fun k => B i k * Bt k j) +
      4 * q * u j * sumFin (fun k => B i k * u k) -
      alpha * sumFin (fun k => Bt k j) -
      q * u j * sumFin u := by
    rw [sumFin_congr (g := fun k =>
          (4 * alpha * (B i k * Bt k j) + (4 * q * u j) * (B i k * u k)) -
          alpha * Bt k j - (q * u j) * u k)]
    · rw [sumFin_sub, sumFin_sub, sumFin_add,
          sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
    · intro k
      rw [Int.sub_mul, Int.one_mul, Int.mul_add]
      have t1 : 4 * B i k * (alpha * Bt k j) = 4 * alpha * (B i k * Bt k j) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (B i k), Int.mul_comm (B i k) alpha,
            Int.mul_assoc alpha (B i k), ← Int.mul_assoc]
      have t2 : 4 * B i k * (q * u k * u j) = 4 * q * u j * (B i k * u k) := by
        calc 4 * B i k * (q * u k * u j)
            = 4 * (B i k * ((q * u j) * u k)) := by
              rw [Int.mul_assoc 4 (B i k), Int.mul_assoc q (u k) (u j),
                  Int.mul_comm (u k) (u j), ← Int.mul_assoc q (u j) (u k)]
          _ = 4 * ((q * u j) * (B i k * u k)) := by
              rw [← Int.mul_assoc (B i k), Int.mul_comm (B i k) (q * u j), Int.mul_assoc]
          _ = 4 * q * u j * (B i k * u k) := by
              rw [← Int.mul_assoc 4 (q * u j) (B i k * u k), ← Int.mul_assoc 4 q (u j)]
      have t3 : q * u k * u j = q * u j * u k := by
        rw [Int.mul_assoc, Int.mul_comm (u k) (u j), ← Int.mul_assoc]
      rw [t1, t2, t3]; omega
  rw [hexp]
  have hBBt_ij := congrFun (congrFun hBBt i) j
  simp only [matMul, scaleI] at hBBt_ij
  rw [hBBt_ij, hBu i, hBtCol j]
  have hsu : sumFin u = 4 * L - alpha := by omega
  rw [hsu]
  have hc1 : 4 * q * u j * L - alpha * (q * u j) - q * u j * (4 * L - alpha) = 0 := by
    rw [Int.mul_sub]
    have e1 : 4 * q * u j * L = q * u j * (4 * L) := by
      calc 4 * q * u j * L = (4 * L) * (q * u j) := by
            rw [Int.mul_assoc 4 q (u j), Int.mul_assoc 4 (q * u j) L,
                Int.mul_comm (q * u j) L, ← Int.mul_assoc]
        _ = q * u j * (4 * L) := Int.mul_comm _ _
    have e2 : alpha * (q * u j) = q * u j * alpha := Int.mul_comm _ _
    rw [e1, e2]; omega
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; omega
  · simp only [hij, ↓reduceIte, Int.mul_zero]; omega

/-! ## 2. Slice Helpers & Block-Diagonal Matrix Plumbing -/

def sumSlice {n : Nat} (lo : Nat) (m : Nat) (hm : lo + m ≤ n) (f : Fin n → Int) : Int :=
  sumFin (fun i : Fin m => f ⟨lo + i.val, by omega⟩)

theorem sumSlice_zero {n : Nat} (lo : Nat) (h : lo + 0 ≤ n) (f : Fin n → Int) :
    sumSlice lo 0 h f = 0 := rfl

theorem sumSlice_congr_m {n : Nat} (lo m1 m2 : Nat) (hm : m1 = m2)
    (h1 : lo + m1 ≤ n) (h2 : lo + m2 ≤ n) (f : Fin n → Int) :
    sumSlice lo m1 h1 f = sumSlice lo m2 h2 f := by
  subst hm; rfl

theorem sumSlice_add {n : Nat} (lo m1 m2 : Nat) (h : lo + (m1 + m2) ≤ n) (f : Fin n → Int) :
    sumSlice lo (m1 + m2) h f =
    sumSlice lo m1 (by omega) f + sumSlice (lo + m1) m2 (by omega) f := by
  induction m2 with
  | zero =>
    simp only [Nat.add_zero, sumSlice_zero, Int.add_zero]
  | succ k ih =>
    unfold sumSlice
    simp only [sumFin]
    have h1 : sumFin (fun i : Fin (m1 + k) => f ⟨lo + i.val, by omega⟩) =
        sumSlice lo m1 (by omega) f + sumSlice (lo + m1) k (by omega) f :=
      ih (by omega)
    have h2 : (⟨lo + (Fin.last (m1 + k)).val, by omega⟩ : Fin n) =
        ⟨lo + m1 + (Fin.last k).val, by omega⟩ := by
      apply Fin.ext; simp [Fin.last]; omega
    change sumFin (fun i : Fin (m1 + k) => f ⟨lo + i.val, by omega⟩) +
           f ⟨lo + (Fin.last (m1 + k)).val, by omega⟩ =
           sumSlice lo m1 (by omega) f +
           (sumFin (fun i : Fin k => f ⟨lo + m1 + i.val, by omega⟩) +
            f ⟨lo + m1 + (Fin.last k).val, by omega⟩)
    rw [h1, h2]
    unfold sumSlice
    omega

theorem sumSlice_full {n : Nat} (f : Fin n → Int) :
    sumSlice 0 n (by omega) f = sumFin f := by
  unfold sumSlice
  apply sumFin_congr
  intro i
  congr 1
  apply Fin.ext; simp

theorem sumSlice_congr_zero {n : Nat} (lo m : Nat) (hm : lo + m ≤ n) (f : Fin n → Int)
    (hz : ∀ k : Fin n, lo ≤ k.val ∧ k.val < lo + m → f k = 0) :
    sumSlice lo m hm f = 0 := by
  unfold sumSlice
  rw [sumFin_congr (g := fun _ => 0)]
  · exact sumFin_zero
  · intro i
    exact hz ⟨lo + i.val, by omega⟩ ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩

theorem onBlock_in {m : Nat} (lo : Nat) (A : Mat m m) (i j : Fin 51)
    (hi : lo ≤ i.val ∧ i.val < lo + m) (hj : lo ≤ j.val ∧ j.val < lo + m) :
    onBlock lo A i j = A ⟨i.val - lo, by omega⟩ ⟨j.val - lo, by omega⟩ := by
  unfold onBlock; simp [hi, hj]

theorem onBlock_out_l {m : Nat} (lo : Nat) (A : Mat m m) (i j : Fin 51)
    (hi : ¬ (lo ≤ i.val ∧ i.val < lo + m)) :
    onBlock lo A i j = 0 := by
  unfold onBlock; simp [hi]

theorem onBlock_out_r {m : Nat} (lo : Nat) (A : Mat m m) (i j : Fin 51)
    (hj : ¬ (lo ≤ j.val ∧ j.val < lo + m)) :
    onBlock lo A i j = 0 := by
  unfold onBlock
  by_cases hi : lo ≤ i.val ∧ i.val < lo + m
  · simp [hi, hj]
  · simp [hi]

theorem sumFin_split5 (m1 m2 m3 m4 m5 : Nat)
    (hsum : m1 + m2 + m3 + m4 + m5 = 51) (f : Fin 51 → Int) :
    sumFin f =
      sumSlice 0 m1 (by omega) f +
      sumSlice m1 m2 (by omega) f +
      sumSlice (m1 + m2) m3 (by omega) f +
      sumSlice (m1 + m2 + m3) m4 (by omega) f +
      sumSlice (m1 + m2 + m3 + m4) m5 (by omega) f := by
  have hf := (sumSlice_full f).symm
  have h0 : sumSlice 0 51 (by omega) f = sumSlice 0 (m1 + m2 + m3 + m4 + m5) (by omega) f :=
    sumSlice_congr_m 0 51 (m1 + m2 + m3 + m4 + m5) hsum.symm (by omega) (by omega) f
  rw [hf, h0,
      sumSlice_add 0 (m1 + m2 + m3 + m4) m5 (by omega),
      sumSlice_add 0 (m1 + m2 + m3) m4 (by omega),
      sumSlice_add 0 (m1 + m2) m3 (by omega),
      sumSlice_add 0 m1 m2 (by omega)]
  simp only [Nat.zero_add]

theorem sumFin_eq_sumSlice_of_support {n : Nat} (lo m : Nat) (hm : lo + m ≤ n)
    (f : Fin n → Int) (hzero : ∀ i : Fin n, ¬ (lo ≤ i.val ∧ i.val < lo + m) → f i = 0) :
    sumFin f = sumSlice lo m hm f := by
  have h1 := (sumSlice_full f).symm
  have h2 : sumSlice 0 n (by omega) f =
      sumSlice 0 lo (by omega) f +
      sumSlice lo m hm f +
      sumSlice (lo + m) (n - (lo + m)) (by omega) f := by
    have hstep : sumSlice 0 n (by omega) f = sumSlice 0 (lo + m + (n - (lo + m))) (by omega) f :=
      sumSlice_congr_m 0 n (lo + m + (n - (lo + m))) (by omega) (by omega) (by omega) f
    rw [hstep,
        sumSlice_add 0 (lo + m) (n - (lo + m)) (by omega),
        sumSlice_add 0 lo m (by omega)]
    simp only [Nat.zero_add]
  have hz1 : sumSlice 0 lo (by omega) f = 0 :=
    sumSlice_congr_zero 0 lo (by omega) f (fun k hk => hzero k (by omega))
  have hz2 : sumSlice (lo + m) (n - (lo + m)) (by omega) f = 0 :=
    sumSlice_congr_zero (lo + m) (n - (lo + m)) (by omega) f (fun k hk => hzero k (by omega))
  rw [h1, h2, hz1, hz2]; omega

/-! ## 3. Universal Block-Isolated Prime Kernel Obstruction Theorem -/

theorem impossible_of_isolated_block_kernel {n m : Nat}
    (G Adj : Mat n n) (D p : Int) (lo : Nat) (hm : lo + m ≤ n)
    (w : Fin m → Int) (hw_nz : ∃ r : Fin m, w r ≠ 0)
    (hD : D ≠ 0) (hpD : p ∣ D) (hAdj : matMul G Adj = scaleI D)
    (hOut : ∀ i j : Fin n, ¬ (lo ≤ i.val ∧ i.val < lo + m ∧ lo ≤ j.val ∧ j.val < lo + m) →
            p ∣ Adj i j)
    (hKern : ∀ y : Fin m → Int, IsSignVec y →
            p ∣ quadForm (fun a b : Fin m => Adj ⟨lo + a.val, by omega⟩ ⟨lo + b.val, by omega⟩) y →
            vecDot w y = 0) :
    ¬ ∃ A : Mat n n, IsSignMat A ∧ matMul A (matTranspose A) = G := by
  rintro ⟨A, hSign, hG⟩
  let wExt : Fin n → Int := fun i =>
    if h : lo ≤ i.val ∧ i.val < lo + m then w ⟨i.val - lo, by omega⟩ else 0
  have hwA : ∀ j : Fin n, sumFin (fun i : Fin n => wExt i * A i j) = 0 := by
    intro j
    let y : Fin m → Int := fun a => A ⟨lo + a.val, by omega⟩ j
    have hySign : IsSignVec y := fun a => hSign ⟨lo + a.val, by omega⟩ j
    have hqf : quadForm Adj (fun i => A i j) = D :=
      column_quadForm_eq_det A G Adj D hD hG hAdj j
    have hp_full : p ∣ quadForm Adj (fun i => A i j) := by rw [hqf]; exact hpD
    let inBlk (i : Fin n) : Prop := lo ≤ i.val ∧ i.val < lo + m
    have hdiff_dvd : p ∣ (quadForm Adj (fun i => A i j) -
        quadForm (fun a b : Fin m => Adj ⟨lo + a.val, by omega⟩ ⟨lo + b.val, by omega⟩) y) := by
      have hblk_eq :
          quadForm (fun a b : Fin m => Adj ⟨lo + a.val, by omega⟩ ⟨lo + b.val, by omega⟩) y =
          sumFin (fun i : Fin n => sumFin (fun k : Fin n =>
            if inBlk i ∧ inBlk k then A i j * Adj i k * A k j else 0)) := by
        rw [sumFin_eq_sumSlice_of_support lo m hm _ (fun i hi => by
          rw [sumFin_congr (g := fun _ => 0)]
          · exact sumFin_zero
          · intro k; simp [inBlk, hi])]
        unfold sumSlice quadForm
        apply sumFin_congr; intro a
        dsimp only
        have ha : inBlk ⟨lo + a.val, by omega⟩ := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        rw [sumFin_eq_sumSlice_of_support lo m hm _ (fun k hk => by simp [inBlk, hk])]
        unfold sumSlice
        apply sumFin_congr; intro b
        dsimp only
        have hb : inBlk ⟨lo + b.val, by omega⟩ := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        simp [ha, hb, y]
      rw [hblk_eq]
      unfold quadForm
      rw [← sumFin_sub]
      apply dvd_sumFin; intro i
      rw [← sumFin_sub]
      apply dvd_sumFin; intro k
      by_cases hik : inBlk i ∧ inBlk k
      · simp [hik]
      · simp only [hik, ↓reduceIte, Int.sub_zero]
        have hpA : p ∣ Adj i k := hOut i k (by unfold inBlk at hik; intro h; exact hik ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩)
        rcases hpA with ⟨c, hc⟩
        refine ⟨A i j * c * A k j, ?_⟩
        rw [hc]
        calc A i j * (p * c) * A k j = (A i j * p) * (c * A k j) := by rw [← Int.mul_assoc, Int.mul_assoc]
          _ = (p * A i j) * (c * A k j) := by rw [Int.mul_comm (A i j) p]
          _ = p * (A i j * (c * A k j)) := Int.mul_assoc _ _ _
          _ = p * (A i j * c * A k j) := by rw [Int.mul_assoc]
    have hp_blk : p ∣ quadForm (fun a b : Fin m => Adj ⟨lo + a.val, by omega⟩ ⟨lo + b.val, by omega⟩) y := by
      have heq : quadForm (fun a b : Fin m => Adj ⟨lo + a.val, by omega⟩ ⟨lo + b.val, by omega⟩) y =
          quadForm Adj (fun i => A i j) -
          (quadForm Adj (fun i => A i j) -
           quadForm (fun a b : Fin m => Adj ⟨lo + a.val, by omega⟩ ⟨lo + b.val, by omega⟩) y) := by omega
      rw [heq]
      exact Int.dvd_sub hp_full hdiff_dvd
    have hwy : vecDot w y = 0 := hKern y hySign hp_blk
    rw [sumFin_eq_sumSlice_of_support lo m hm _ (fun k hk => by simp [wExt, hk])]
    unfold sumSlice
    have hmatch : sumFin (fun a : Fin m => wExt ⟨lo + a.val, by omega⟩ * A ⟨lo + a.val, by omega⟩ j) =
        vecDot w y := by
      unfold vecDot
      apply sumFin_congr; intro a
      have ha : lo ≤ lo + a.val ∧ lo + a.val < lo + m := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hw_eq : wExt ⟨lo + a.val, by omega⟩ = w a := by
        dsimp only [wExt]
        split
        · congr 1; apply Fin.ext; try dsimp; omega
        · contradiction
      rw [hw_eq]
    rw [hmatch, hwy]
  have hwG : ∀ k : Fin n, sumFin (fun i : Fin n => wExt i * G i k) = 0 := by
    intro k
    rw [← hG]
    simp only [matMul, matTranspose]
    have hswap : sumFin (fun i : Fin n => wExt i * sumFin (fun j : Fin n => A i j * A k j)) =
        sumFin (fun j : Fin n => A k j * sumFin (fun i : Fin n => wExt i * A i j)) := by
      rw [sumFin_congr (g := fun i => sumFin (fun j => A k j * (wExt i * A i j)))]
      · rw [sumFin_comm]
        apply sumFin_congr; intro j
        exact sumFin_mul_left (A k j) (fun i => wExt i * A i j)
      · intro i
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j
        rw [Int.mul_comm (A k j), Int.mul_assoc]
    rw [hswap]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero
    · intro j; rw [hwA j, Int.mul_zero]
  rcases hw_nz with ⟨r0, hr0⟩
  let idx0 : Fin n := ⟨lo + r0.val, by omega⟩
  have hDw : D * wExt idx0 = 0 := by
    have hcalc : sumFin (fun i : Fin n => wExt i * matMul G Adj i idx0) = D * wExt idx0 := by
      rw [hAdj]; simp only [scaleI]
      have h1 : sumFin (fun i : Fin n => wExt i * (if i = idx0 then D else 0)) =
          sumFin (fun i : Fin n => (D * wExt i) * (if i = idx0 then (1 : Int) else 0)) := by
        apply sumFin_congr; intro i
        by_cases hi : i = idx0
        · subst hi; simp [Int.mul_comm]
        · simp [hi]
      rw [h1, sumFin_delta_right]
    rw [← hcalc]; simp only [matMul]
    have hswap : sumFin (fun i : Fin n => wExt i * sumFin (fun k : Fin n => G i k * Adj k idx0)) =
        sumFin (fun k : Fin n => Adj k idx0 * sumFin (fun i : Fin n => wExt i * G i k)) := by
      rw [sumFin_congr (g := fun i => sumFin (fun k => Adj k idx0 * (wExt i * G i k)))]
      · rw [sumFin_comm]
        apply sumFin_congr; intro k
        exact sumFin_mul_left (Adj k idx0) (fun i => wExt i * G i k)
      · intro i
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro k
        rw [Int.mul_comm (Adj k idx0), Int.mul_assoc]
    rw [hswap]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero
    · intro k; rw [hwG k, Int.mul_zero]
  have hwIdx : wExt idx0 = w r0 := by
    have hIn : lo ≤ idx0.val ∧ idx0.val < lo + m := ⟨by (try dsimp [idx0]); omega, by (try dsimp [idx0]); omega⟩
    dsimp only [wExt]
    split
    · congr 1; apply Fin.ext; dsimp [idx0]; omega
    · contradiction
  rw [hwIdx] at hDw
  exact Int.mul_ne_zero hD hr0 hDw

/-! ## 4. Exact Integer Block Inverses (`m ≤ 16`): Verified in Pure Kernel -/

def B_of {m : Nat} (A : Mat m m) : Mat m m :=
  fun i j => (if i = j then 13 else 0) + A i j

def Bt_K (m : Nat) : Mat m m :=
  fun i j => if i = j then ((11 + m : Nat) : Int) else -1

def Bt_Cocktail (m : Nat) : Mat m m :=
  fun i j =>
    if i = j then ((12 * (11 + m) - 13 : Nat) : Int)
    else if i.val / 2 = j.val / 2 then ((11 + m : Nat) : Int) - 13
    else -13

def Bt_K333 : Mat 9 9 :=
  fun i j =>
    if i = j then 196
    else if i.val / 3 = j.val / 3 then 6
    else -13

def Bt_K9C9 : Mat 9 9 :=
  fun i j =>
    let d1 := (i.val + 9 - j.val) % 9
    let d2 := (j.val + 9 - i.val) % 9
    match min d1 d2 with
    | 0 => 33141
    | 1 => 765
    | 2 => -1952
    | 3 => -2180
    | _ => -2199

def Bt_K10Pet : Mat 10 10 :=
  fun i j =>
    if i = j then 232
    else if adjK10MinusPet i j = 1 then -15
    else 4

def Bt_K10Prism5 : Mat 10 10 :=
  fun i j =>
    let same := i.val / 5 = j.val / 5
    let d1 := (i.val % 5 + 5 - j.val % 5) % 5
    let d2 := (j.val % 5 + 5 - i.val % 5) % 5
    let d := min d1 d2
    if same then
      match d with
      | 0 => 392993
      | 1 => 6970
      | _ => -25634
    else
      match d with
      | 0 => 7198
      | 1 => -22898
      | _ => -28123

def Bt_LK6 : Mat 15 15 :=
  fun i j =>
    if i = j then 277
    else if adjLK6 i j = 1 then -17
    else 4

def Bt_Rook4x4 : Mat 16 16 :=
  fun i j =>
    if i = j then 249
    else if adjRook4x4 i j = 1 then -17
    else 2

theorem check_K7_inv  : ∀ i j : Fin 7,  matMul (B_of adjComplete) (Bt_K 7) i j = scaleI 228 i j := by decide
theorem check_K7_row  : ∀ i : Fin 7,    sumFin (fun k => B_of adjComplete i k) = 19 := by decide
theorem check_K7_col  : ∀ j : Fin 7,    sumFin (fun k => Bt_K 7 k j) = 12 := by decide

theorem check_K8_inv  : ∀ i j : Fin 8,  matMul (B_of adjComplete) (Bt_K 8) i j = scaleI 240 i j := by decide
theorem check_K8_row  : ∀ i : Fin 8,    sumFin (fun k => B_of adjComplete i k) = 20 := by decide
theorem check_K8_col  : ∀ j : Fin 8,    sumFin (fun k => Bt_K 8 k j) = 12 := by decide

theorem check_K12_inv : ∀ i j : Fin 12, matMul (B_of adjComplete) (Bt_K 12) i j = scaleI 288 i j := by decide
theorem check_K12_row : ∀ i : Fin 12,   sumFin (fun k => B_of adjComplete i k) = 24 := by decide
theorem check_K12_col : ∀ j : Fin 12,   sumFin (fun k => Bt_K 12 k j) = 12 := by decide

theorem check_K8_4M_inv  : ∀ i j : Fin 8,  matMul (B_of adjCocktail) (Bt_Cocktail 8) i j = scaleI 2717 i j := by decide
theorem check_K8_4M_row  : ∀ i : Fin 8,    sumFin (fun k => B_of adjCocktail i k) = 19 := by decide
theorem check_K8_4M_col  : ∀ j : Fin 8,    sumFin (fun k => Bt_Cocktail 8 k j) = 143 := by decide

theorem check_K12_6M_inv : ∀ i j : Fin 12, matMul (B_of adjCocktail) (Bt_Cocktail 12) i j = scaleI 3289 i j := by decide
theorem check_K12_6M_row : ∀ i : Fin 12,   sumFin (fun k => B_of adjCocktail i k) = 23 := by decide
theorem check_K12_6M_col : ∀ j : Fin 12,   sumFin (fun k => Bt_Cocktail 12 k j) = 143 := by decide

theorem check_K333_inv   : ∀ i j : Fin 9,  matMul (B_of adjK333) Bt_K333 i j = scaleI 2470 i j := by decide
theorem check_K333_row   : ∀ i : Fin 9,    sumFin (fun k => B_of adjK333 i k) = 19 := by decide
theorem check_K333_col   : ∀ j : Fin 9,    sumFin (fun k => Bt_K333 k j) = 130 := by decide

theorem check_K9C9_inv   : ∀ i j : Fin 9,  matMul (B_of adjK9MinusC9) Bt_K9C9 i j = scaleI 418171 i j := by decide
theorem check_K9C9_row   : ∀ i : Fin 9,    sumFin (fun k => B_of adjK9MinusC9 i k) = 19 := by decide
theorem check_K9C9_col   : ∀ j : Fin 9,    sumFin (fun k => Bt_K9C9 k j) = 22009 := by decide

theorem check_K10Pet_inv : ∀ i j : Fin 10, matMul (B_of adjK10MinusPet) Bt_K10Pet i j = scaleI 2926 i j := by decide
theorem check_K10Pet_row : ∀ i : Fin 10,   sumFin (fun k => B_of adjK10MinusPet i k) = 19 := by decide
theorem check_K10Pet_col : ∀ j : Fin 10,   sumFin (fun k => Bt_K10Pet k j) = 154 := by decide

theorem check_K10Pr_inv  : ∀ i j : Fin 10, matMul (B_of adjK10MinusPrism5) Bt_K10Prism5 i j = scaleI 4955599 i j := by decide
theorem check_K10Pr_row  : ∀ i : Fin 10,   sumFin (fun k => B_of adjK10MinusPrism5 i k) = 19 := by decide
theorem check_K10Pr_col  : ∀ j : Fin 10,   sumFin (fun k => Bt_K10Prism5 k j) = 260821 := by decide

theorem check_LK6_inv    : ∀ i j : Fin 15, matMul (B_of adjLK6) Bt_LK6 i j = scaleI 3465 i j := by decide
theorem check_LK6_row    : ∀ i : Fin 15,   sumFin (fun k => B_of adjLK6 i k) = 21 := by decide
theorem check_LK6_col    : ∀ j : Fin 15,   sumFin (fun k => Bt_LK6 k j) = 165 := by decide

theorem check_Rook_inv   : ∀ i j : Fin 16, matMul (B_of adjRook4x4) Bt_Rook4x4 i j = scaleI 3135 i j := by decide
theorem check_Rook_row   : ∀ i : Fin 16,   sumFin (fun k => B_of adjRook4x4 i k) = 19 := by decide
theorem check_Rook_col   : ∀ j : Fin 16,   sumFin (fun k => Bt_Rook4x4 k j) = 165 := by decide

/-! ## 5. Generic 5-Block & 7-Block Assembly for `51 × 51` `G * Adj = D * I` -/

/-- Helper: `onBlock lo (B_of A)` decomposes `13*I + A` on `[lo, lo + m)`. -/
def block5Mat {m1 m2 m3 m4 m5 : Nat}
    (M1 : Mat m1 m1) (M2 : Mat m2 m2) (M3 : Mat m3 m3) (M4 : Mat m4 m4) (M5 : Mat m5 m5)
    (i j : Fin 51) : Int :=
  onBlock 0 M1 i j +
  onBlock m1 M2 i j +
  onBlock (m1 + m2) M3 i j +
  onBlock (m1 + m2 + m3) M4 i j +
  onBlock (m1 + m2 + m3 + m4) M5 i j

def block5Scaled {m1 m2 m3 m4 m5 : Nat}
    (s1 : Int) (M1 : Mat m1 m1) (s2 : Int) (M2 : Mat m2 m2) (s3 : Int) (M3 : Mat m3 m3)
    (s4 : Int) (M4 : Mat m4 m4) (s5 : Int) (M5 : Mat m5 m5)
    (i j : Fin 51) : Int :=
  s1 * onBlock 0 M1 i j +
  s2 * onBlock m1 M2 i j +
  s3 * onBlock (m1 + m2) M3 i j +
  s4 * onBlock (m1 + m2 + m3) M4 i j +
  s5 * onBlock (m1 + m2 + m3 + m4) M5 i j

def block5Vec (m1 m2 m3 m4 m5 : Nat) (u1 u2 u3 u4 u5 : Int) (i : Fin 51) : Int :=
  if i.val < m1 then u1
  else if i.val < m1 + m2 then u2
  else if i.val < m1 + m2 + m3 then u3
  else if i.val < m1 + m2 + m3 + m4 then u4
  else u5

/-- For any single block `(lo, m)` of a block-diagonal product, evaluate slice `[lo, lo+m)`. -/
theorem block_slice_mul {m : Nat} (lo : Nat) (hm : lo + m ≤ 51)
    (B Bt : Mat m m) (s d D_B : Int) (hsd : s * d = D_B)
    (hInv : ∀ a b : Fin m, matMul B Bt a b = scaleI d a b)
    (i j : Fin 51) (hi : lo ≤ i.val ∧ i.val < lo + m) :
    sumSlice lo m hm (fun k => onBlock lo B i k * (s * onBlock lo Bt k j)) = scaleI D_B i j := by
  by_cases hj : lo ≤ j.val ∧ j.val < lo + m
  · unfold sumSlice
    have h1 : sumFin (fun t : Fin m =>
          onBlock lo B i ⟨lo + t.val, by omega⟩ * (s * onBlock lo Bt ⟨lo + t.val, by omega⟩ j)) =
        s * matMul B Bt ⟨i.val - lo, by omega⟩ ⟨j.val - lo, by omega⟩ := by
      simp only [matMul]
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro t
      have ht : lo ≤ lo + t.val ∧ lo + t.val < lo + m := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      rw [onBlock_in lo B i _ hi ht, onBlock_in lo Bt _ j ht hj]
      have hidx : (⟨lo + t.val - lo, by omega⟩ : Fin m) = t := by apply Fin.ext; simp
      rw [hidx]
      rw [← Int.mul_assoc, Int.mul_comm (B _ t) s, Int.mul_assoc]
    rw [h1, hInv]
    simp only [scaleI]
    by_cases hij : i = j
    · subst hij; simp [hsd]
    · have hne : (⟨i.val - lo, by omega⟩ : Fin m) ≠ ⟨j.val - lo, by omega⟩ := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        apply hij; apply Fin.ext; omega
      simp only [hij, hne, ↓reduceIte, Int.mul_zero]
  · have hzero : sumSlice lo m hm (fun k => onBlock lo B i k * (s * onBlock lo Bt k j)) = 0 :=
      sumSlice_congr_zero lo m hm _ (fun k _ => by rw [onBlock_out_r lo Bt k j hj]; simp)
    rw [hzero]
    have hne : i ≠ j := by intro heq; subst heq; exact hj hi
    simp [scaleI, hne]

/-- Assemble exact `51×51` `G * Adj = D * I` for any 5-block regular-graph Gram `G = 52*I - J + 4*A`. -/
theorem block5_gram_adj {m1 m2 m3 m4 m5 : Nat} (hsum : m1 + m2 + m3 + m4 + m5 = 51)
    (A1 : Mat m1 m1) (A2 : Mat m2 m2) (A3 : Mat m3 m3) (A4 : Mat m4 m4) (A5 : Mat m5 m5)
    (Bt1 : Mat m1 m1) (Bt2 : Mat m2 m2) (Bt3 : Mat m3 m3) (Bt4 : Mat m4 m4) (Bt5 : Mat m5 m5)
    (d1 d2 d3 d4 d5 lam1 lam2 lam3 lam4 lam5 col1 col2 col3 col4 col5 : Int)
    (s1 s2 s3 s4 s5 u1 u2 u3 u4 u5 D_B L q alpha : Int)
    (hDB : D_B = q * L)
    (hs1 : s1 * d1 = D_B) (hs2 : s2 * d2 = D_B) (hs3 : s3 * d3 = D_B) (hs4 : s4 * d4 = D_B) (hs5 : s5 * d5 = D_B)
    (hl1 : lam1 * u1 = L) (hl2 : lam2 * u2 = L) (hl3 : lam3 * u3 = L) (hl4 : lam4 * u4 = L) (hl5 : lam5 * u5 = L)
    (hc1 : s1 * col1 = q * u1) (hc2 : s2 * col2 = q * u2) (hc3 : s3 * col3 = q * u3)
    (hc4 : s4 * col4 = q * u4) (hc5 : s5 * col5 = q * u5)
    (hAlpha : alpha = 4 * L - ((m1 : Int) * u1 + (m2 : Int) * u2 + (m3 : Int) * u3 + (m4 : Int) * u4 + (m5 : Int) * u5))
    (hInv1 : ∀ a b : Fin m1, matMul (B_of A1) Bt1 a b = scaleI d1 a b)
    (hInv2 : ∀ a b : Fin m2, matMul (B_of A2) Bt2 a b = scaleI d2 a b)
    (hInv3 : ∀ a b : Fin m3, matMul (B_of A3) Bt3 a b = scaleI d3 a b)
    (hInv4 : ∀ a b : Fin m4, matMul (B_of A4) Bt4 a b = scaleI d4 a b)
    (hInv5 : ∀ a b : Fin m5, matMul (B_of A5) Bt5 a b = scaleI d5 a b)
    (hRow1 : ∀ a : Fin m1, sumFin (fun k => B_of A1 a k) = lam1)
    (hRow2 : ∀ a : Fin m2, sumFin (fun k => B_of A2 a k) = lam2)
    (hRow3 : ∀ a : Fin m3, sumFin (fun k => B_of A3 a k) = lam3)
    (hRow4 : ∀ a : Fin m4, sumFin (fun k => B_of A4 a k) = lam4)
    (hRow5 : ∀ a : Fin m5, sumFin (fun k => B_of A5 a k) = lam5)
    (hCol1 : ∀ b : Fin m1, sumFin (fun k => Bt1 k b) = col1)
    (hCol2 : ∀ b : Fin m2, sumFin (fun k => Bt2 k b) = col2)
    (hCol3 : ∀ b : Fin m3, sumFin (fun k => Bt3 k b) = col3)
    (hCol4 : ∀ b : Fin m4, sumFin (fun k => Bt4 k b) = col4)
    (hCol5 : ∀ b : Fin m5, sumFin (fun k => Bt5 k b) = col5) :
    let Afull := block5Mat A1 A2 A3 A4 A5
    let Btfull := block5Scaled s1 Bt1 s2 Bt2 s3 Bt3 s4 Bt4 s5 Bt5
    let u := block5Vec m1 m2 m3 m4 m5 u1 u2 u3 u4 u5
    let Adj : Mat 51 51 := fun i j => alpha * Btfull i j + q * u i * u j
    matMul (gramFromAdj Afull) Adj = scaleI (4 * alpha * D_B) := by
  intro Afull Btfull u Adj
  let Bfull := block5Mat (B_of A1) (B_of A2) (B_of A3) (B_of A4) (B_of A5)
  have hGeq : gramFromAdj Afull = fun i j => 4 * Bfull i j - 1 := by
    funext i j
    simp only [gramFromAdj, Afull, Bfull, block5Mat]
    have hdiag : (if i = j then (13 : Int) else 0) +
        (onBlock 0 A1 i j + onBlock m1 A2 i j + onBlock (m1 + m2) A3 i j +
         onBlock (m1 + m2 + m3) A4 i j + onBlock (m1 + m2 + m3 + m4) A5 i j) =
        onBlock 0 (B_of A1) i j + onBlock m1 (B_of A2) i j + onBlock (m1 + m2) (B_of A3) i j +
        onBlock (m1 + m2 + m3) (B_of A4) i j + onBlock (m1 + m2 + m3 + m4) (B_of A5) i j := by
      have hi51 := i.isLt
      by_cases h1 : i.val < m1
      · have hi1 : 0 ≤ i.val ∧ i.val < 0 + m1 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        simp only [onBlock_out_l (m := m2) m1 _ i j (by omega),
          onBlock_out_l (m := m3) (m1 + m2) _ i j (by omega),
          onBlock_out_l (m := m4) (m1 + m2 + m3) _ i j (by omega),
          onBlock_out_l (m := m5) (m1 + m2 + m3 + m4) _ i j (by omega), Int.add_zero]
        by_cases hj1 : j.val < m1
        · have hj1' : 0 ≤ j.val ∧ j.val < 0 + m1 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          rw [onBlock_in 0 A1 i j hi1 hj1', onBlock_in 0 (B_of A1) i j hi1 hj1']
          simp only [B_of]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.val - 0, by omega⟩ : Fin m1) ≠ ⟨j.val - 0, by omega⟩ := by
              intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
            simp only [hij, hne, ↓reduceIte, Int.zero_add]
        · have hne : i ≠ j := by intro h; subst h; exact hj1 h1
          rw [onBlock_out_r 0 A1 i j (by omega), onBlock_out_r 0 (B_of A1) i j (by omega)]
          simp [hne]
      · by_cases h2 : i.val < m1 + m2
        · have hi2 : m1 ≤ i.val ∧ i.val < m1 + m2 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          simp only [onBlock_out_l (m := m1) 0 _ i j (by omega),
            onBlock_out_l (m := m3) (m1 + m2) _ i j (by omega),
            onBlock_out_l (m := m4) (m1 + m2 + m3) _ i j (by omega),
            onBlock_out_l (m := m5) (m1 + m2 + m3 + m4) _ i j (by omega), Int.zero_add, Int.add_zero]
          by_cases hj2 : m1 ≤ j.val ∧ j.val < m1 + m2
          · rw [onBlock_in m1 A2 i j hi2 hj2, onBlock_in m1 (B_of A2) i j hi2 hj2]
            simp only [B_of]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i.val - m1, by omega⟩ : Fin m2) ≠ ⟨j.val - m1, by omega⟩ := by
                intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
              simp only [hij, hne, ↓reduceIte, Int.zero_add]
          · have hne : i ≠ j := by intro h; subst h; exact hj2 hi2
            rw [onBlock_out_r m1 A2 i j hj2, onBlock_out_r m1 (B_of A2) i j hj2]
            simp [hne]
        · by_cases h3 : i.val < m1 + m2 + m3
          · have hi3 : m1 + m2 ≤ i.val ∧ i.val < m1 + m2 + m3 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            simp only [onBlock_out_l (m := m1) 0 _ i j (by omega),
              onBlock_out_l (m := m2) m1 _ i j (by omega),
              onBlock_out_l (m := m4) (m1 + m2 + m3) _ i j (by omega),
              onBlock_out_l (m := m5) (m1 + m2 + m3 + m4) _ i j (by omega), Int.zero_add, Int.add_zero]
            by_cases hj3 : m1 + m2 ≤ j.val ∧ j.val < m1 + m2 + m3
            · rw [onBlock_in (m1 + m2) A3 i j hi3 hj3, onBlock_in (m1 + m2) (B_of A3) i j hi3 hj3]
              simp only [B_of]
              by_cases hij : i = j
              · subst hij; simp
              · have hne : (⟨i.val - (m1 + m2), by omega⟩ : Fin m3) ≠ ⟨j.val - (m1 + m2), by omega⟩ := by
                  intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
                simp only [hij, hne, ↓reduceIte, Int.zero_add]
            · have hne : i ≠ j := by intro h; subst h; exact hj3 hi3
              rw [onBlock_out_r (m1 + m2) A3 i j hj3, onBlock_out_r (m1 + m2) (B_of A3) i j hj3]
              simp [hne]
          · by_cases h4 : i.val < m1 + m2 + m3 + m4
            · have hi4 : m1 + m2 + m3 ≤ i.val ∧ i.val < m1 + m2 + m3 + m4 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
              simp only [onBlock_out_l (m := m1) 0 _ i j (by omega),
                onBlock_out_l (m := m2) m1 _ i j (by omega),
                onBlock_out_l (m := m3) (m1 + m2) _ i j (by omega),
                onBlock_out_l (m := m5) (m1 + m2 + m3 + m4) _ i j (by omega), Int.zero_add, Int.add_zero]
              by_cases hj4 : m1 + m2 + m3 ≤ j.val ∧ j.val < m1 + m2 + m3 + m4
              · rw [onBlock_in (m1 + m2 + m3) A4 i j hi4 hj4, onBlock_in (m1 + m2 + m3) (B_of A4) i j hi4 hj4]
                simp only [B_of]
                by_cases hij : i = j
                · subst hij; simp
                · have hne : (⟨i.val - (m1 + m2 + m3), by omega⟩ : Fin m4) ≠ ⟨j.val - (m1 + m2 + m3), by omega⟩ := by
                    intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
                  simp only [hij, hne, ↓reduceIte, Int.zero_add]
              · have hne : i ≠ j := by intro h; subst h; exact hj4 hi4
                rw [onBlock_out_r (m1 + m2 + m3) A4 i j hj4, onBlock_out_r (m1 + m2 + m3) (B_of A4) i j hj4]
                simp [hne]
            · have hi5 : m1 + m2 + m3 + m4 ≤ i.val ∧ i.val < m1 + m2 + m3 + m4 + m5 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
              simp only [onBlock_out_l (m := m1) 0 _ i j (by omega),
                onBlock_out_l (m := m2) m1 _ i j (by omega),
                onBlock_out_l (m := m3) (m1 + m2) _ i j (by omega),
                onBlock_out_l (m := m4) (m1 + m2 + m3) _ i j (by omega), Int.zero_add]
              by_cases hj5 : m1 + m2 + m3 + m4 ≤ j.val ∧ j.val < m1 + m2 + m3 + m4 + m5
              · rw [onBlock_in (m1 + m2 + m3 + m4) A5 i j hi5 hj5, onBlock_in (m1 + m2 + m3 + m4) (B_of A5) i j hi5 hj5]
                simp only [B_of]
                by_cases hij : i = j
                · subst hij; simp
                · have hne : (⟨i.val - (m1 + m2 + m3 + m4), by omega⟩ : Fin m5) ≠ ⟨j.val - (m1 + m2 + m3 + m4), by omega⟩ := by
                    intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
                  simp only [hij, hne, ↓reduceIte, Int.zero_add]
              · have hne : i ≠ j := by intro h; subst h; exact hj5 hi5
                rw [onBlock_out_r (m1 + m2 + m3 + m4) A5 i j hj5, onBlock_out_r (m1 + m2 + m3 + m4) (B_of A5) i j hj5]
                simp [hne]
    by_cases hij : i = j <;> simp [hij] at hdiag ⊢ <;> omega
  rw [hGeq]
  apply sherman_morrison_scaled Bfull Btfull u D_B L q alpha hDB
  · -- `matMul Bfull Btfull = scaleI D_B`
    funext i j
    simp only [matMul]
    rw [sumFin_split5 m1 m2 m3 m4 m5 hsum]
    have hi51 := i.isLt
    by_cases h1 : i.val < m1
    · have hi1 : 0 ≤ i.val ∧ i.val < 0 + m1 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hs_main : sumSlice 0 m1 (by omega) (fun k => Bfull i k * Btfull k j) = scaleI D_B i j := by
        rw [← block_slice_mul 0 (by omega) (B_of A1) Bt1 s1 d1 D_B hs1 hInv1 i j hi1]
        unfold sumSlice; apply sumFin_congr; intro t
        simp only [Bfull, Btfull, block5Mat, block5Scaled]
        have ht : 0 ≤ 0 + t.val ∧ 0 + t.val < 0 + m1 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        simp only [onBlock_out_l (m := m2) m1 _ i _ (by omega), onBlock_out_l (m := m3) (m1+m2) _ i _ (by omega),
          onBlock_out_l (m := m4) (m1+m2+m3) _ i _ (by omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i _ (by omega),
          onBlock_out_l (m := m2) m1 _ ⟨0+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m3) (m1+m2) _ ⟨0+t.val, by omega⟩ j (by (try dsimp only); omega),
          onBlock_out_l (m := m4) (m1+m2+m3) _ ⟨0+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ ⟨0+t.val, by omega⟩ j (by (try dsimp only); omega),
          Int.mul_zero, Int.add_zero]
      have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
        simp only [Bfull, block5Mat, onBlock_out_r (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
          onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
          onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
      have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
        simp only [Bfull, block5Mat, onBlock_out_r (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
          onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
          onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
      have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
        simp only [Bfull, block5Mat, onBlock_out_r (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
          onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
          onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
      have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
        simp only [Bfull, block5Mat, onBlock_out_r (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
          onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
          onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
      rw [hs_main, hz2, hz3, hz4, hz5]; omega
    · by_cases h2 : i.val < m1 + m2
      · have hi2 : m1 ≤ i.val ∧ i.val < m1 + m2 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hs_main : sumSlice m1 m2 (by omega) (fun k => Bfull i k * Btfull k j) = scaleI D_B i j := by
          rw [← block_slice_mul m1 (by omega) (B_of A2) Bt2 s2 d2 D_B hs2 hInv2 i j hi2]
          unfold sumSlice; apply sumFin_congr; intro t
          simp only [Bfull, Btfull, block5Mat, block5Scaled]
          simp only [onBlock_out_l (m := m1) 0 _ i _ (by omega), onBlock_out_l (m := m3) (m1+m2) _ i _ (by omega),
            onBlock_out_l (m := m4) (m1+m2+m3) _ i _ (by omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i _ (by omega),
            onBlock_out_l (m := m1) 0 _ ⟨m1+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m3) (m1+m2) _ ⟨m1+t.val, by omega⟩ j (by (try dsimp only); omega),
            onBlock_out_l (m := m4) (m1+m2+m3) _ ⟨m1+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ ⟨m1+t.val, by omega⟩ j (by (try dsimp only); omega),
            Int.mul_zero, Int.zero_add, Int.add_zero]
        have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
          simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_r (m := m2) m1 _ i k (by omega),
            onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
            onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
        have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
          simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_r (m := m2) m1 _ i k (by omega),
            onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
            onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
        have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
          simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_r (m := m2) m1 _ i k (by omega),
            onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
            onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
        have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
          simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_r (m := m2) m1 _ i k (by omega),
            onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
            onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
        rw [hz1, hs_main, hz3, hz4, hz5]; omega
      · by_cases h3 : i.val < m1 + m2 + m3
        · have hi3 : m1 + m2 ≤ i.val ∧ i.val < m1 + m2 + m3 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          have hs_main : sumSlice (m1+m2) m3 (by omega) (fun k => Bfull i k * Btfull k j) = scaleI D_B i j := by
            rw [← block_slice_mul (m1+m2) (by omega) (B_of A3) Bt3 s3 d3 D_B hs3 hInv3 i j hi3]
            unfold sumSlice; apply sumFin_congr; intro t
            simp only [Bfull, Btfull, block5Mat, block5Scaled]
            simp only [onBlock_out_l (m := m1) 0 _ i _ (by omega), onBlock_out_l (m := m2) m1 _ i _ (by omega),
              onBlock_out_l (m := m4) (m1+m2+m3) _ i _ (by omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i _ (by omega),
              onBlock_out_l (m := m1) 0 _ ⟨m1+m2+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m2) m1 _ ⟨m1+m2+t.val, by omega⟩ j (by (try dsimp only); omega),
              onBlock_out_l (m := m4) (m1+m2+m3) _ ⟨m1+m2+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ ⟨m1+m2+t.val, by omega⟩ j (by (try dsimp only); omega),
              Int.mul_zero, Int.zero_add, Int.add_zero]
          have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
            simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
              onBlock_out_r (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
              onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
          have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
            simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
              onBlock_out_r (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
              onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
          have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
            simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
              onBlock_out_r (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
              onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
          have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
            simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
              onBlock_out_r (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
              onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
          rw [hz1, hz2, hs_main, hz4, hz5]; omega
        · by_cases h4 : i.val < m1 + m2 + m3 + m4
          · have hi4 : m1 + m2 + m3 ≤ i.val ∧ i.val < m1 + m2 + m3 + m4 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            have hs_main : sumSlice (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * Btfull k j) = scaleI D_B i j := by
              rw [← block_slice_mul (m1+m2+m3) (by omega) (B_of A4) Bt4 s4 d4 D_B hs4 hInv4 i j hi4]
              unfold sumSlice; apply sumFin_congr; intro t
              simp only [Bfull, Btfull, block5Mat, block5Scaled]
              simp only [onBlock_out_l (m := m1) 0 _ i _ (by omega), onBlock_out_l (m := m2) m1 _ i _ (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i _ (by omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i _ (by omega),
                onBlock_out_l (m := m1) 0 _ ⟨m1+m2+m3+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m2) m1 _ ⟨m1+m2+m3+t.val, by omega⟩ j (by (try dsimp only); omega),
                onBlock_out_l (m := m3) (m1+m2) _ ⟨m1+m2+m3+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ ⟨m1+m2+m3+t.val, by omega⟩ j (by (try dsimp only); omega),
                Int.mul_zero, Int.zero_add, Int.add_zero]
            have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            rw [hz1, hz2, hz3, hs_main, hz5]; omega
          · have hi5 : m1 + m2 + m3 + m4 ≤ i.val ∧ i.val < m1 + m2 + m3 + m4 + m5 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            have hs_main : sumSlice (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * Btfull k j) = scaleI D_B i j := by
              rw [← block_slice_mul (m1+m2+m3+m4) (by omega) (B_of A5) Bt5 s5 d5 D_B hs5 hInv5 i j hi5]
              unfold sumSlice; apply sumFin_congr; intro t
              simp only [Bfull, Btfull, block5Mat, block5Scaled]
              simp only [onBlock_out_l (m := m1) 0 _ i _ (by omega), onBlock_out_l (m := m2) m1 _ i _ (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i _ (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i _ (by omega),
                onBlock_out_l (m := m1) 0 _ ⟨m1+m2+m3+m4+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m2) m1 _ ⟨m1+m2+m3+m4+t.val, by omega⟩ j (by (try dsimp only); omega),
                onBlock_out_l (m := m3) (m1+m2) _ ⟨m1+m2+m3+m4+t.val, by omega⟩ j (by (try dsimp only); omega), onBlock_out_l (m := m4) (m1+m2+m3) _ ⟨m1+m2+m3+m4+t.val, by omega⟩ j (by (try dsimp only); omega),
                Int.mul_zero, Int.zero_add]
            have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            rw [hz1, hz2, hz3, hz4, hs_main]; omega
  · -- `∀ i, sumFin (fun k => Bfull i k * u k) = L`
    intro i
    rw [sumFin_split5 m1 m2 m3 m4 m5 hsum]
    have hi51 := i.isLt
    by_cases h1 : i.val < m1
    · have hi1 : 0 ≤ i.val ∧ i.val < 0 + m1 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hm1 : sumSlice 0 m1 (by omega) (fun k => Bfull i k * u k) = L := by
        unfold sumSlice
        have hc : sumFin (fun t : Fin m1 => Bfull i ⟨0+t.val, by omega⟩ * u ⟨0+t.val, by omega⟩) =
            sumFin (fun t : Fin m1 => B_of A1 ⟨i.val - 0, by omega⟩ t) * u1 := by
          rw [← sumFin_mul_right]; apply sumFin_congr; intro t
          have ht : 0 ≤ 0 + t.val ∧ 0 + t.val < 0 + m1 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          simp only [Bfull, block5Mat, u, block5Vec, onBlock_in 0 (B_of A1) i ⟨0+t.val, by omega⟩ hi1 ht,
            onBlock_out_l (m := m2) m1 _ i _ (by omega), onBlock_out_l (m := m3) (m1+m2) _ i _ (by omega),
            onBlock_out_l (m := m4) (m1+m2+m3) _ i _ (by omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i _ (by omega),
            Int.add_zero]
          have hlt : 0 + t.val < m1 := by omega
          simp only [hlt, ↓reduceIte]
          congr 2; apply Fin.ext; dsimp only; omega
        rw [hc, hRow1, hl1]
      have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
        simp only [Bfull, block5Mat, onBlock_out_r (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
          onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
          onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
      have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
        simp only [Bfull, block5Mat, onBlock_out_r (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
          onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
          onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
      have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
        simp only [Bfull, block5Mat, onBlock_out_r (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
          onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
          onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
      have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
        simp only [Bfull, block5Mat, onBlock_out_r (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
          onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
          onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
      rw [hm1, hz2, hz3, hz4, hz5]; omega
    · by_cases h2 : i.val < m1 + m2
      · have hi2 : m1 ≤ i.val ∧ i.val < m1 + m2 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hm2 : sumSlice m1 m2 (by omega) (fun k => Bfull i k * u k) = L := by
          unfold sumSlice
          have hc : sumFin (fun t : Fin m2 => Bfull i ⟨m1+t.val, by omega⟩ * u ⟨m1+t.val, by omega⟩) =
              sumFin (fun t : Fin m2 => B_of A2 ⟨i.val - m1, by omega⟩ t) * u2 := by
            rw [← sumFin_mul_right]; apply sumFin_congr; intro t
            have ht : m1 ≤ m1 + t.val ∧ m1 + t.val < m1 + m2 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            simp only [Bfull, block5Mat, u, block5Vec, onBlock_in m1 (B_of A2) i ⟨m1+t.val, by omega⟩ hi2 ht,
              onBlock_out_l (m := m1) 0 _ i _ (by omega), onBlock_out_l (m := m3) (m1+m2) _ i _ (by omega),
              onBlock_out_l (m := m4) (m1+m2+m3) _ i _ (by omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i _ (by omega),
              Int.zero_add, Int.add_zero]
            have h1f : ¬ (m1 + t.val < m1) := by omega
            have h2t : m1 + t.val < m1 + m2 := by omega
            simp only [h1f, h2t, ↓reduceIte]
            congr 2; apply Fin.ext; dsimp only; omega
          rw [hc, hRow2, hl2]
        have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
          simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_r (m := m2) m1 _ i k (by omega),
            onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
            onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
        have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
          simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_r (m := m2) m1 _ i k (by omega),
            onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
            onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
        have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
          simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_r (m := m2) m1 _ i k (by omega),
            onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
            onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
        have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
          simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_r (m := m2) m1 _ i k (by omega),
            onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
            onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
        rw [hz1, hm2, hz3, hz4, hz5]; omega
      · by_cases h3 : i.val < m1 + m2 + m3
        · have hi3 : m1 + m2 ≤ i.val ∧ i.val < m1 + m2 + m3 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          have hm3 : sumSlice (m1+m2) m3 (by omega) (fun k => Bfull i k * u k) = L := by
            unfold sumSlice
            have hc : sumFin (fun t : Fin m3 => Bfull i ⟨m1+m2+t.val, by omega⟩ * u ⟨m1+m2+t.val, by omega⟩) =
                sumFin (fun t : Fin m3 => B_of A3 ⟨i.val - (m1+m2), by omega⟩ t) * u3 := by
              rw [← sumFin_mul_right]; apply sumFin_congr; intro t
              have ht : m1+m2 ≤ m1+m2 + t.val ∧ m1+m2 + t.val < m1+m2 + m3 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
              simp only [Bfull, block5Mat, u, block5Vec, onBlock_in (m1+m2) (B_of A3) i ⟨m1+m2+t.val, by omega⟩ hi3 ht,
                onBlock_out_l (m := m1) 0 _ i _ (by omega), onBlock_out_l (m := m2) m1 _ i _ (by omega),
                onBlock_out_l (m := m4) (m1+m2+m3) _ i _ (by omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i _ (by omega),
                Int.zero_add, Int.add_zero]
              have h1f : ¬ (m1+m2+t.val < m1) := by omega
              have h2f : ¬ (m1+m2+t.val < m1+m2) := by omega
              have h3t : m1+m2+t.val < m1+m2+m3 := by omega
              simp only [h1f, h2f, h3t, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; omega
            rw [hc, hRow3, hl3]
          have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
            simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
              onBlock_out_r (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
              onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
          have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
            simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
              onBlock_out_r (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
              onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
          have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
            simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
              onBlock_out_r (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
              onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
          have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
            simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
              onBlock_out_r (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
              onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
          rw [hz1, hz2, hm3, hz4, hz5]; omega
        · by_cases h4 : i.val < m1 + m2 + m3 + m4
          · have hi4 : m1+m2+m3 ≤ i.val ∧ i.val < m1+m2+m3+m4 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            have hm4 : sumSlice (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * u k) = L := by
              unfold sumSlice
              have hc : sumFin (fun t : Fin m4 => Bfull i ⟨m1+m2+m3+t.val, by omega⟩ * u ⟨m1+m2+m3+t.val, by omega⟩) =
                  sumFin (fun t : Fin m4 => B_of A4 ⟨i.val - (m1+m2+m3), by omega⟩ t) * u4 := by
                rw [← sumFin_mul_right]; apply sumFin_congr; intro t
                have ht : m1+m2+m3 ≤ m1+m2+m3+t.val ∧ m1+m2+m3+t.val < m1+m2+m3+m4 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
                simp only [Bfull, block5Mat, u, block5Vec, onBlock_in (m1+m2+m3) (B_of A4) i ⟨m1+m2+m3+t.val, by omega⟩ hi4 ht,
                  onBlock_out_l (m := m1) 0 _ i _ (by omega), onBlock_out_l (m := m2) m1 _ i _ (by omega),
                  onBlock_out_l (m := m3) (m1+m2) _ i _ (by omega), onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i _ (by omega),
                  Int.zero_add, Int.add_zero]
                have h1f : ¬ (m1+m2+m3+t.val < m1) := by omega
                have h2f : ¬ (m1+m2+m3+t.val < m1+m2) := by omega
                have h3f : ¬ (m1+m2+m3+t.val < m1+m2+m3) := by omega
                have h4t : m1+m2+m3+t.val < m1+m2+m3+m4 := by omega
                simp only [h1f, h2f, h3f, h4t, ↓reduceIte]
                congr 2; apply Fin.ext; dsimp only; omega
              rw [hc, hRow4, hl4]
            have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            rw [hz1, hz2, hz3, hm4, hz5]; omega
          · have hi5 : m1+m2+m3+m4 ≤ i.val ∧ i.val < m1+m2+m3+m4+m5 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            have hm5 : sumSlice (m1+m2+m3+m4) m5 (by omega) (fun k => Bfull i k * u k) = L := by
              unfold sumSlice
              have hc : sumFin (fun t : Fin m5 => Bfull i ⟨m1+m2+m3+m4+t.val, by omega⟩ * u ⟨m1+m2+m3+m4+t.val, by omega⟩) =
                  sumFin (fun t : Fin m5 => B_of A5 ⟨i.val - (m1+m2+m3+m4), by omega⟩ t) * u5 := by
                rw [← sumFin_mul_right]; apply sumFin_congr; intro t
                have ht : m1+m2+m3+m4 ≤ m1+m2+m3+m4+t.val ∧ m1+m2+m3+m4+t.val < m1+m2+m3+m4+m5 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
                simp only [Bfull, block5Mat, u, block5Vec, onBlock_in (m1+m2+m3+m4) (B_of A5) i ⟨m1+m2+m3+m4+t.val, by omega⟩ hi5 ht,
                  onBlock_out_l (m := m1) 0 _ i _ (by omega), onBlock_out_l (m := m2) m1 _ i _ (by omega),
                  onBlock_out_l (m := m3) (m1+m2) _ i _ (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i _ (by omega),
                  Int.zero_add]
                have h1f : ¬ (m1+m2+m3+m4+t.val < m1) := by omega
                have h2f : ¬ (m1+m2+m3+m4+t.val < m1+m2) := by omega
                have h3f : ¬ (m1+m2+m3+m4+t.val < m1+m2+m3) := by omega
                have h4f : ¬ (m1+m2+m3+m4+t.val < m1+m2+m3+m4) := by omega
                simp only [h1f, h2f, h3f, h4f, ↓reduceIte]
                congr 2; apply Fin.ext; dsimp only; omega
              rw [hc, hRow5, hl5]
            have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
              simp only [Bfull, block5Mat, onBlock_out_l (m := m1) 0 _ i k (by omega), onBlock_out_l (m := m2) m1 _ i k (by omega),
                onBlock_out_l (m := m3) (m1+m2) _ i k (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ i k (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ i k (by omega)]; simp)
            rw [hz1, hz2, hz3, hz4, hm5]; omega
  · -- `∀ j, sumFin (fun k => Btfull k j) = q * u j`
    intro j
    rw [sumFin_split5 m1 m2 m3 m4 m5 hsum]
    have hj51 := j.isLt
    by_cases h1 : j.val < m1
    · have hj1 : 0 ≤ j.val ∧ j.val < 0 + m1 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hm1 : sumSlice 0 m1 (by omega) (fun k => Btfull k j) = q * u j := by
        unfold sumSlice
        have hc : sumFin (fun t : Fin m1 => Btfull ⟨0+t.val, by omega⟩ j) =
            s1 * sumFin (fun t : Fin m1 => Bt1 t ⟨j.val - 0, by omega⟩) := by
          rw [← sumFin_mul_left]; apply sumFin_congr; intro t
          have ht : 0 ≤ 0 + t.val ∧ 0 + t.val < 0 + m1 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          simp only [Btfull, block5Scaled, onBlock_in 0 Bt1 ⟨0+t.val, by omega⟩ j ht hj1,
            onBlock_out_r (m := m2) m1 _ _ j (by omega), onBlock_out_r (m := m3) (m1+m2) _ _ j (by omega),
            onBlock_out_r (m := m4) (m1+m2+m3) _ _ j (by omega), onBlock_out_r (m := m5) (m1+m2+m3+m4) _ _ j (by omega),
            Int.mul_zero, Int.add_zero]
          congr 2; apply Fin.ext; dsimp only; omega
        rw [hc, hCol1, hc1]; simp [u, block5Vec, h1]
      have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Btfull k j) (fun k hk => by
        simp only [Btfull, block5Scaled, onBlock_out_l (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
          onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
          onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
      have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Btfull k j) (fun k hk => by
        simp only [Btfull, block5Scaled, onBlock_out_l (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
          onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
          onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
      have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Btfull k j) (fun k hk => by
        simp only [Btfull, block5Scaled, onBlock_out_l (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
          onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
          onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
      have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Btfull k j) (fun k hk => by
        simp only [Btfull, block5Scaled, onBlock_out_l (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
          onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
          onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
      rw [hm1, hz2, hz3, hz4, hz5]; omega
    · by_cases h2 : j.val < m1 + m2
      · have hj2 : m1 ≤ j.val ∧ j.val < m1 + m2 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hm2 : sumSlice m1 m2 (by omega) (fun k => Btfull k j) = q * u j := by
          unfold sumSlice
          have hc : sumFin (fun t : Fin m2 => Btfull ⟨m1+t.val, by omega⟩ j) =
              s2 * sumFin (fun t : Fin m2 => Bt2 t ⟨j.val - m1, by omega⟩) := by
            rw [← sumFin_mul_left]; apply sumFin_congr; intro t
            have ht : m1 ≤ m1 + t.val ∧ m1 + t.val < m1 + m2 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            simp only [Btfull, block5Scaled, onBlock_in m1 Bt2 ⟨m1+t.val, by omega⟩ j ht hj2,
              onBlock_out_r (m := m1) 0 _ _ j (by omega), onBlock_out_r (m := m3) (m1+m2) _ _ j (by omega),
              onBlock_out_r (m := m4) (m1+m2+m3) _ _ j (by omega), onBlock_out_r (m := m5) (m1+m2+m3+m4) _ _ j (by omega),
              Int.mul_zero, Int.zero_add, Int.add_zero]
            congr 2; apply Fin.ext; dsimp only; omega
          rw [hc, hCol2, hc2]; simp [u, block5Vec, h1, h2]
        have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Btfull k j) (fun k hk => by
          simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_l (m := m2) m1 _ k j (by omega),
            onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
            onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
        have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Btfull k j) (fun k hk => by
          simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_l (m := m2) m1 _ k j (by omega),
            onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
            onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
        have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Btfull k j) (fun k hk => by
          simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_l (m := m2) m1 _ k j (by omega),
            onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
            onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
        have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Btfull k j) (fun k hk => by
          simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_l (m := m2) m1 _ k j (by omega),
            onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
            onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
        rw [hz1, hm2, hz3, hz4, hz5]; omega
      · by_cases h3 : j.val < m1 + m2 + m3
        · have hj3 : m1+m2 ≤ j.val ∧ j.val < m1+m2+m3 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
          have hm3 : sumSlice (m1+m2) m3 (by omega) (fun k => Btfull k j) = q * u j := by
            unfold sumSlice
            have hc : sumFin (fun t : Fin m3 => Btfull ⟨m1+m2+t.val, by omega⟩ j) =
                s3 * sumFin (fun t : Fin m3 => Bt3 t ⟨j.val - (m1+m2), by omega⟩) := by
              rw [← sumFin_mul_left]; apply sumFin_congr; intro t
              have ht : m1+m2 ≤ m1+m2+t.val ∧ m1+m2+t.val < m1+m2+m3 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
              simp only [Btfull, block5Scaled, onBlock_in (m1+m2) Bt3 ⟨m1+m2+t.val, by omega⟩ j ht hj3,
                onBlock_out_r (m := m1) 0 _ _ j (by omega), onBlock_out_r (m := m2) m1 _ _ j (by omega),
                onBlock_out_r (m := m4) (m1+m2+m3) _ _ j (by omega), onBlock_out_r (m := m5) (m1+m2+m3+m4) _ _ j (by omega),
                Int.mul_zero, Int.zero_add, Int.add_zero]
              congr 2; apply Fin.ext; dsimp only; omega
            rw [hc, hCol3, hc3]; simp [u, block5Vec, h1, h2, h3]
          have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Btfull k j) (fun k hk => by
            simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
              onBlock_out_l (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
              onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
          have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Btfull k j) (fun k hk => by
            simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
              onBlock_out_l (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
              onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
          have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Btfull k j) (fun k hk => by
            simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
              onBlock_out_l (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
              onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
          have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Btfull k j) (fun k hk => by
            simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
              onBlock_out_l (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
              onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
          rw [hz1, hz2, hm3, hz4, hz5]; omega
        · by_cases h4 : j.val < m1 + m2 + m3 + m4
          · have hj4 : m1+m2+m3 ≤ j.val ∧ j.val < m1+m2+m3+m4 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            have hm4 : sumSlice (m1+m2+m3) m4 (by omega) (fun k => Btfull k j) = q * u j := by
              unfold sumSlice
              have hc : sumFin (fun t : Fin m4 => Btfull ⟨m1+m2+m3+t.val, by omega⟩ j) =
                  s4 * sumFin (fun t : Fin m4 => Bt4 t ⟨j.val - (m1+m2+m3), by omega⟩) := by
                rw [← sumFin_mul_left]; apply sumFin_congr; intro t
                have ht : m1+m2+m3 ≤ m1+m2+m3+t.val ∧ m1+m2+m3+t.val < m1+m2+m3+m4 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
                simp only [Btfull, block5Scaled, onBlock_in (m1+m2+m3) Bt4 ⟨m1+m2+m3+t.val, by omega⟩ j ht hj4,
                  onBlock_out_r (m := m1) 0 _ _ j (by omega), onBlock_out_r (m := m2) m1 _ _ j (by omega),
                  onBlock_out_r (m := m3) (m1+m2) _ _ j (by omega), onBlock_out_r (m := m5) (m1+m2+m3+m4) _ _ j (by omega),
                  Int.mul_zero, Int.zero_add, Int.add_zero]
                congr 2; apply Fin.ext; dsimp only; omega
              rw [hc, hCol4, hc4]; simp [u, block5Vec, h1, h2, h3, h4]
            have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Btfull k j) (fun k hk => by
              simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
                onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ k j (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
            have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Btfull k j) (fun k hk => by
              simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
                onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ k j (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
            have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Btfull k j) (fun k hk => by
              simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
                onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ k j (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
            have hz5 := sumSlice_congr_zero (m1+m2+m3+m4) m5 (by omega) (fun k => Btfull k j) (fun k hk => by
              simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
                onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_l (m := m4) (m1+m2+m3) _ k j (by omega),
                onBlock_out_r (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
            rw [hz1, hz2, hz3, hm4, hz5]; omega
          · have hj5 : m1+m2+m3+m4 ≤ j.val ∧ j.val < m1+m2+m3+m4+m5 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            have hm5 : sumSlice (m1+m2+m3+m4) m5 (by omega) (fun k => Btfull k j) = q * u j := by
              unfold sumSlice
              have hc : sumFin (fun t : Fin m5 => Btfull ⟨m1+m2+m3+m4+t.val, by omega⟩ j) =
                  s5 * sumFin (fun t : Fin m5 => Bt5 t ⟨j.val - (m1+m2+m3+m4), by omega⟩) := by
                rw [← sumFin_mul_left]; apply sumFin_congr; intro t
                have ht : m1+m2+m3+m4 ≤ m1+m2+m3+m4+t.val ∧ m1+m2+m3+m4+t.val < m1+m2+m3+m4+m5 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
                simp only [Btfull, block5Scaled, onBlock_in (m1+m2+m3+m4) Bt5 ⟨m1+m2+m3+m4+t.val, by omega⟩ j ht hj5,
                  onBlock_out_r (m := m1) 0 _ _ j (by omega), onBlock_out_r (m := m2) m1 _ _ j (by omega),
                  onBlock_out_r (m := m3) (m1+m2) _ _ j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ _ j (by omega),
                  Int.mul_zero, Int.zero_add]
                congr 2; apply Fin.ext; dsimp only; omega
              rw [hc, hCol5, hc5]; simp [u, block5Vec, h1, h2, h3, h4]
            have hz1 := sumSlice_congr_zero 0 m1 (by omega) (fun k => Btfull k j) (fun k hk => by
              simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
                onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
            have hz2 := sumSlice_congr_zero m1 m2 (by omega) (fun k => Btfull k j) (fun k hk => by
              simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
                onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
            have hz3 := sumSlice_congr_zero (m1+m2) m3 (by omega) (fun k => Btfull k j) (fun k hk => by
              simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
                onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
            have hz4 := sumSlice_congr_zero (m1+m2+m3) m4 (by omega) (fun k => Btfull k j) (fun k hk => by
              simp only [Btfull, block5Scaled, onBlock_out_r (m := m1) 0 _ k j (by omega), onBlock_out_r (m := m2) m1 _ k j (by omega),
                onBlock_out_r (m := m3) (m1+m2) _ k j (by omega), onBlock_out_r (m := m4) (m1+m2+m3) _ k j (by omega),
                onBlock_out_l (m := m5) (m1+m2+m3+m4) _ k j (by omega)]; simp)
            rw [hz1, hz2, hz3, hz4, hm5]; omega
  · -- `alpha = 4 * L - sumFin u`
    rw [hAlpha]
    congr 1
    rw [sumFin_split5 m1 m2 m3 m4 m5 hsum]
    have s1_eq : sumSlice 0 m1 (by omega) u = (m1 : Int) * u1 := by
      unfold sumSlice
      rw [sumFin_congr (g := fun _ : Fin m1 => u1)]
      · exact sumFin_const u1
      · intro t; dsimp only [u, block5Vec]
        have h : 0 + t.val < m1 := by omega
        simp [h]
    have s2_eq : sumSlice m1 m2 (by omega) u = (m2 : Int) * u2 := by
      unfold sumSlice
      rw [sumFin_congr (g := fun _ : Fin m2 => u2)]
      · exact sumFin_const u2
      · intro t; dsimp only [u, block5Vec]
        have h1 : ¬ (m1 + t.val < m1) := by omega
        have h2 : m1 + t.val < m1 + m2 := by omega
        simp [h1, h2]
    have s3_eq : sumSlice (m1+m2) m3 (by omega) u = (m3 : Int) * u3 := by
      unfold sumSlice
      rw [sumFin_congr (g := fun _ : Fin m3 => u3)]
      · exact sumFin_const u3
      · intro t; dsimp only [u, block5Vec]
        have h1 : ¬ (m1+m2+t.val < m1) := by omega
        have h2 : ¬ (m1+m2+t.val < m1+m2) := by omega
        have h3 : m1+m2+t.val < m1+m2+m3 := by omega
        simp [h1, h2, h3]
    have s4_eq : sumSlice (m1+m2+m3) m4 (by omega) u = (m4 : Int) * u4 := by
      unfold sumSlice
      rw [sumFin_congr (g := fun _ : Fin m4 => u4)]
      · exact sumFin_const u4
      · intro t; dsimp only [u, block5Vec]
        have h1 : ¬ (m1+m2+m3+t.val < m1) := by omega
        have h2 : ¬ (m1+m2+m3+t.val < m1+m2) := by omega
        have h3 : ¬ (m1+m2+m3+t.val < m1+m2+m3) := by omega
        have h4 : m1+m2+m3+t.val < m1+m2+m3+m4 := by omega
        simp [h1, h2, h3, h4]
    have s5_eq : sumSlice (m1+m2+m3+m4) m5 (by omega) u = (m5 : Int) * u5 := by
      unfold sumSlice
      rw [sumFin_congr (g := fun _ : Fin m5 => u5)]
      · exact sumFin_const u5
      · intro t; dsimp only [u, block5Vec]
        have h1 : ¬ (m1+m2+m3+m4+t.val < m1) := by omega
        have h2 : ¬ (m1+m2+m3+m4+t.val < m1+m2) := by omega
        have h3 : ¬ (m1+m2+m3+m4+t.val < m1+m2+m3) := by omega
        have h4 : ¬ (m1+m2+m3+m4+t.val < m1+m2+m3+m4) := by omega
        simp [h1, h2, h3, h4]
    rw [s1_eq, s2_eq, s3_eq, s4_eq, s5_eq]

/-- Helper for Hit #1 (`6*K_7 + (K_9-C_9)`): notice `6*K_7` can be viewed as one `42×42` block! -/
def adjSixK7 (i j : Fin 42) : Int :=
  if i ≠ j ∧ i.val / 7 = j.val / 7 then 1 else 0

def Bt_SixK7 (i j : Fin 42) : Int :=
  if i = j then 18 else if i.val / 7 = j.val / 7 then -1 else 0

theorem A_hit1_eq_2block :
    A_hit1 = fun i j => onBlock 0 adjSixK7 i j + onBlock 42 adjK9MinusC9 i j := by
  funext i j
  revert i j
  decide

/-- Prove `B_of adjSixK7 * Bt_SixK7 = 228 * I` algebraically from `check_K7_inv` (NO 42^3 decide!). -/
theorem check_SixK7_inv (i j : Fin 42) :
    matMul (B_of adjSixK7) Bt_SixK7 i j = scaleI 228 i j := by
  let b := i.val / 7
  have hb : b < 6 := by omega
  have hlo : 7 * b + 7 ≤ 42 := by omega
  have hsup : ∀ k : Fin 42, ¬ (7 * b ≤ k.val ∧ k.val < 7 * b + 7) →
      B_of adjSixK7 i k * Bt_SixK7 k j = 0 := by
    intro k hk
    have hdiv : i.val / 7 ≠ k.val / 7 := by omega
    have hne : i ≠ k := by intro h; subst h; exact hdiv rfl
    simp [B_of, adjSixK7, hne, hdiv]
  simp only [matMul]
  rw [sumFin_eq_sumSlice_of_support (7 * b) 7 hlo _ hsup]
  by_cases hjb : j.val / 7 = b
  · unfold sumSlice
    have hmatch : sumFin (fun t : Fin 7 =>
          B_of adjSixK7 i ⟨7 * b + t.val, by omega⟩ * Bt_SixK7 ⟨7 * b + t.val, by omega⟩ j) =
        matMul (B_of adjComplete) (Bt_K 7) ⟨i.val - 7 * b, by omega⟩ ⟨j.val - 7 * b, by omega⟩ := by
      simp only [matMul]
      apply sumFin_congr; intro t
      have hkt : (7 * b + t.val) / 7 = b := by omega
      simp only [B_of, adjSixK7, Bt_SixK7, adjComplete, Bt_K, hkt]
      have hib : i.val / 7 = b := rfl
      rw [hib]
      have h1 : (i = ⟨7 * b + t.val, by omega⟩) ↔ ((⟨i.val - 7 * b, by omega⟩ : Fin 7) = t) := by
        constructor
        · intro h; apply Fin.ext; dsimp only; have hv := congrArg Fin.val h; dsimp only at hv; omega
        · intro h; apply Fin.ext; dsimp only; have hv := congrArg Fin.val h; dsimp only at hv; omega
      have h2 : ((⟨7 * b + t.val, by omega⟩ : Fin 42) = j) ↔ (t = ⟨j.val - 7 * b, by omega⟩) := by
        constructor
        · intro h; apply Fin.ext; dsimp only; have hv := congrArg Fin.val h; dsimp only at hv; omega
        · intro h; apply Fin.ext; dsimp only; have hv := congrArg Fin.val h; dsimp only at hv; omega
      by_cases c1 : (⟨i.val - 7 * b, by omega⟩ : Fin 7) = t
      · have e1 := h1.mpr c1
        by_cases c2 : t = (⟨j.val - 7 * b, by omega⟩ : Fin 7)
        · have e2 := h2.mpr c2
          rw [if_pos e1, if_neg (fun h => h.1 e1), if_pos e2, if_pos c1, if_neg (fun h => h c1), if_pos c2]; decide
        · have nc2 : (⟨7 * b + t.val, by omega⟩ : Fin 42) ≠ j := fun h => c2 (h2.mp h)
          rw [if_pos e1, if_neg (fun h => h.1 e1), if_neg nc2, if_pos hjb.symm, if_pos c1, if_neg (fun h => h c1), if_neg c2]
      · have nc1 : i ≠ ⟨7 * b + t.val, by omega⟩ := fun h => c1 (h1.mp h)
        by_cases c2 : t = (⟨j.val - 7 * b, by omega⟩ : Fin 7)
        · have e2 := h2.mpr c2
          rw [if_neg nc1, if_pos ⟨nc1, rfl⟩, if_pos e2, if_neg c1, if_pos c1, if_pos c2]; decide
        · have nc2 : (⟨7 * b + t.val, by omega⟩ : Fin 42) ≠ j := fun h => c2 (h2.mp h)
          rw [if_neg nc1, if_pos ⟨nc1, rfl⟩, if_neg nc2, if_pos hjb.symm, if_neg c1, if_pos c1, if_neg c2]
    rw [hmatch, check_K7_inv]
    simp only [scaleI]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val - 7 * b, by omega⟩ : Fin 7) ≠ ⟨j.val - 7 * b, by omega⟩ := by
        intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
      simp only [hij, hne, ↓reduceIte, Int.zero_add]
  · have hzero := sumSlice_congr_zero (7 * b) 7 hlo
      (fun k => B_of adjSixK7 i k * Bt_SixK7 k j) (fun k hk => by
        have hkd : k.val / 7 = b := by omega
        have hne : k ≠ j := by intro h; subst h; exact hjb hkd
        simp [Bt_SixK7, hne, hkd, Ne.symm hjb])
    rw [hzero]
    have hne : i ≠ j := by intro h; subst h; exact hjb rfl
    simp [scaleI, hne]

theorem check_SixK7_row (i : Fin 42) : sumFin (fun k => B_of adjSixK7 i k) = 19 := by
  let b := i.val / 7
  have hlo : 7 * b + 7 ≤ 42 := by omega
  rw [sumFin_eq_sumSlice_of_support (7 * b) 7 hlo _ (fun k hk => by
    have hdiv : i.val / 7 ≠ k.val / 7 := by omega
    have hne : i ≠ k := by intro h; subst h; exact hdiv rfl
    simp [B_of, adjSixK7, hne, hdiv])]
  unfold sumSlice
  have hc : sumFin (fun t : Fin 7 => B_of adjSixK7 i ⟨7 * b + t.val, by omega⟩) =
      sumFin (fun t : Fin 7 => B_of adjComplete ⟨i.val - 7 * b, by omega⟩ t) := by
    apply sumFin_congr; intro t
    have hkt : (7 * b + t.val) / 7 = b := by omega
    have hib : i.val / 7 = b := rfl
    simp only [B_of, adjSixK7, adjComplete, hkt, hib]
    by_cases c : (⟨i.val - 7 * b, by omega⟩ : Fin 7) = t
    · have h1 : i = ⟨7 * b + t.val, by omega⟩ := by
        apply Fin.ext; dsimp only; have hv := congrArg Fin.val c; dsimp only at hv; omega
      simp [c, h1]
    · have h1 : i ≠ ⟨7 * b + t.val, by omega⟩ := by
        intro h; apply c; apply Fin.ext; dsimp only; have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp [c, h1]
  rw [hc, check_K7_row]

theorem check_SixK7_col (j : Fin 42) : sumFin (fun k => Bt_SixK7 k j) = 12 := by
  let b := j.val / 7
  have hlo : 7 * b + 7 ≤ 42 := by omega
  rw [sumFin_eq_sumSlice_of_support (7 * b) 7 hlo _ (fun k hk => by
    have hdiv : k.val / 7 ≠ j.val / 7 := by omega
    have hne : k ≠ j := by intro h; subst h; exact hdiv rfl
    simp [Bt_SixK7, hne, hdiv])]
  unfold sumSlice
  have hc : sumFin (fun t : Fin 7 => Bt_SixK7 ⟨7 * b + t.val, by omega⟩ j) =
      sumFin (fun t : Fin 7 => Bt_K 7 t ⟨j.val - 7 * b, by omega⟩) := by
    apply sumFin_congr; intro t
    have hkt : (7 * b + t.val) / 7 = b := by omega
    have hjb : j.val / 7 = b := rfl
    simp only [Bt_SixK7, Bt_K, hkt, hjb]
    by_cases c : t = (⟨j.val - 7 * b, by omega⟩ : Fin 7)
    · have h1 : (⟨7 * b + t.val, by omega⟩ : Fin 42) = j := by
        apply Fin.ext; dsimp only; have hv := congrArg Fin.val c; dsimp only at hv; omega
      simp only [h1, ↓reduceIte]; simp only [c, ↓reduceIte]; decide
    · have h1 : (⟨7 * b + t.val, by omega⟩ : Fin 42) ≠ j := by
        intro h; apply c; apply Fin.ext; dsimp only; have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp [h1, c]
  rw [hc, check_K7_col]

/-! ## 6. Modular Quadratic-Form Obstructions (`K_8 - 4M`, `K_9 - C_9`, `K_{3,3,3}`) -/

/-- Exact mod-13 matrix of `Bt_Cocktail 8`: block-diagonal `2×2` blocks `[[7,6],[6,7]]`. -/
def Bt_Cocktail8_mod13 (i j : Fin 8) : Int :=
  if i = j then 7 else if i.val / 2 = j.val / 2 then 6 else 0

theorem check_cocktail8_mod13 : ∀ i j : Fin 8, (13 : Int) ∣ (Bt_Cocktail 8 i j - Bt_Cocktail8_mod13 i j) := by
  decide

/-- Number of opposite matching pairs in `y ∈ {±1}^8`. -/
def pairDiffCount (y : Fin 8 → Int) : Int :=
  (if y 0 = y 1 then 0 else 1) +
  (if y 2 = y 3 then 0 else 1) +
  (if y 4 = y 5 then 0 else 1) +
  (if y 6 = y 7 then 0 else 1)

theorem pair_quad_mod13 (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (13 : Int) ∣ ((a * 7 * a + a * 6 * b + b * 6 * a + b * 7 * b) - 2 * (if a = b then (0 : Int) else 1)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem dvd_of_mul_dvd_of_inv {p c inv x : Int} (hinv : p ∣ (inv * c - 1)) (h : p ∣ c * x) :
    p ∣ x := by
  rcases hinv with ⟨k, hk⟩
  rcases h with ⟨m, hm⟩
  refine ⟨inv * m - k * x, ?_⟩
  have h1 : inv * (c * x) = (inv * c - 1) * x + x := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]; omega
  rw [hm, hk] at h1
  have h2 : inv * (p * m) = p * (inv * m) := by
    rw [← Int.mul_assoc, Int.mul_comm inv p, Int.mul_assoc]
  have h3 : p * k * x = p * (k * x) := Int.mul_assoc p k x
  rw [h2, h3] at h1
  rw [Int.mul_sub]
  omega

/-- Exact `8`-element sum decomposition into 4 pairs. -/
theorem sumFin8_eq (f : Fin 8 → Int) :
    sumFin f = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7) := by
  simp only [sumFin, Fin.last, Fin.castSucc]
  change (((((((0 + f 0) + f 1) + f 2) + f 3) + f 4) + f 5) + f 6) + f 7 =
         (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7)
  omega

/-- Exact `9`-element sum decomposition into 3 triples. -/
theorem sumFin9_eq (f : Fin 9 → Int) :
    sumFin f = (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) := by
  simp only [sumFin, Fin.last, Fin.castSucc]
  change ((((((((0 + f 0) + f 1) + f 2) + f 3) + f 4) + f 5) + f 6) + f 7) + f 8 =
         (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8)
  omega

theorem quadForm_congr_mod {m : Nat} (M1 M2 : Mat m m) (p : Int)
    (h : ∀ i j : Fin m, p ∣ (M1 i j - M2 i j)) (y : Fin m → Int) :
    p ∣ (quadForm M1 y - quadForm M2 y) := by
  unfold quadForm
  rw [← sumFin_sub]; apply dvd_sumFin; intro i
  rw [← sumFin_sub]; apply dvd_sumFin; intro j
  rcases h i j with ⟨c, hc⟩
  refine ⟨y i * c * y j, ?_⟩
  have hsub : y i * M1 i j * y j - y i * M2 i j * y j = y i * (M1 i j - M2 i j) * y j := by
    rw [Int.mul_sub, Int.sub_mul]
  rw [hsub, hc]
  calc y i * (p * c) * y j = (y i * p) * (c * y j) := by rw [← Int.mul_assoc, Int.mul_assoc]
    _ = (p * y i) * (c * y j) := by rw [Int.mul_comm (y i) p]
    _ = p * (y i * (c * y j)) := Int.mul_assoc _ _ _
    _ = p * (y i * c * y j) := by rw [Int.mul_assoc]

theorem fin8_vals :
    (0 : Fin 8).val = 0 ∧ (1 : Fin 8).val = 1 ∧ (2 : Fin 8).val = 2 ∧ (3 : Fin 8).val = 3 ∧
    (4 : Fin 8).val = 4 ∧ (5 : Fin 8).val = 5 ∧ (6 : Fin 8).val = 6 ∧ (7 : Fin 8).val = 7 := by
  decide

theorem fin9_vals :
    (0 : Fin 9).val = 0 ∧ (1 : Fin 9).val = 1 ∧ (2 : Fin 9).val = 2 ∧ (3 : Fin 9).val = 3 ∧
    (4 : Fin 9).val = 4 ∧ (5 : Fin 9).val = 5 ∧ (6 : Fin 9).val = 6 ∧ (7 : Fin 9).val = 7 ∧
    (8 : Fin 9).val = 8 := by
  decide

theorem cocktail8_mod13_row (y : Fin 8 → Int) (i : Fin 8) :
    sumFin (fun j : Fin 8 => y i * Bt_Cocktail8_mod13 i j * y j) =
    match i.val with
    | 0 => y 0 * 7 * y 0 + y 0 * 6 * y 1
    | 1 => y 1 * 6 * y 0 + y 1 * 7 * y 1
    | 2 => y 2 * 7 * y 2 + y 2 * 6 * y 3
    | 3 => y 3 * 6 * y 2 + y 3 * 7 * y 3
    | 4 => y 4 * 7 * y 4 + y 4 * 6 * y 5
    | 5 => y 5 * 6 * y 4 + y 5 * 7 * y 5
    | 6 => y 6 * 7 * y 6 + y 6 * 6 * y 7
    | _ => y 7 * 6 * y 6 + y 7 * 7 * y 7 := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => rw [sumFin8_eq]; simp [Bt_Cocktail8_mod13, fin8_vals]; try omega
  | 1 => rw [sumFin8_eq]; simp [Bt_Cocktail8_mod13, fin8_vals]; try omega
  | 2 => rw [sumFin8_eq]; simp [Bt_Cocktail8_mod13, fin8_vals]; try omega
  | 3 => rw [sumFin8_eq]; simp [Bt_Cocktail8_mod13, fin8_vals]; try omega
  | 4 => rw [sumFin8_eq]; simp [Bt_Cocktail8_mod13, fin8_vals]; try omega
  | 5 => rw [sumFin8_eq]; simp [Bt_Cocktail8_mod13, fin8_vals]; try omega
  | 6 => rw [sumFin8_eq]; simp [Bt_Cocktail8_mod13, fin8_vals]; try omega
  | 7 => rw [sumFin8_eq]; simp [Bt_Cocktail8_mod13, fin8_vals]; try omega

theorem cocktail8_quadForm_mod13 (y : Fin 8 → Int) (hy : IsSignVec y) :
    (13 : Int) ∣ (quadForm (Bt_Cocktail 8) y - 2 * pairDiffCount y) := by
  have h1 : (13 : Int) ∣ (quadForm (Bt_Cocktail 8) y - quadForm Bt_Cocktail8_mod13 y) :=
    quadForm_congr_mod (Bt_Cocktail 8) Bt_Cocktail8_mod13 13 check_cocktail8_mod13 y
  have h2 : (13 : Int) ∣ (quadForm Bt_Cocktail8_mod13 y - 2 * pairDiffCount y) := by
    have hdecomp : quadForm Bt_Cocktail8_mod13 y =
        (y 0 * 7 * y 0 + y 0 * 6 * y 1 + y 1 * 6 * y 0 + y 1 * 7 * y 1) +
        (y 2 * 7 * y 2 + y 2 * 6 * y 3 + y 3 * 6 * y 2 + y 3 * 7 * y 3) +
        (y 4 * 7 * y 4 + y 4 * 6 * y 5 + y 5 * 6 * y 4 + y 5 * 7 * y 5) +
        (y 6 * 7 * y 6 + y 6 * 6 * y 7 + y 7 * 6 * y 6 + y 7 * 7 * y 7) := by
      unfold quadForm
      rw [sumFin8_eq]
      simp only [cocktail8_mod13_row, fin8_vals]
      omega
    have hp0 := pair_quad_mod13 (y 0) (y 1) (hy 0) (hy 1)
    have hp1 := pair_quad_mod13 (y 2) (y 3) (hy 2) (hy 3)
    have hp2 := pair_quad_mod13 (y 4) (y 5) (hy 4) (hy 5)
    have hp3 := pair_quad_mod13 (y 6) (y 7) (hy 6) (hy 7)
    have hsum := Int.dvd_add (Int.dvd_add (Int.dvd_add hp0 hp1) hp2) hp3
    have heq : quadForm Bt_Cocktail8_mod13 y - 2 * pairDiffCount y =
        ((y 0 * 7 * y 0 + y 0 * 6 * y 1 + y 1 * 6 * y 0 + y 1 * 7 * y 1) - 2 * (if y 0 = y 1 then 0 else 1)) +
        ((y 2 * 7 * y 2 + y 2 * 6 * y 3 + y 3 * 6 * y 2 + y 3 * 7 * y 3) - 2 * (if y 2 = y 3 then 0 else 1)) +
        ((y 4 * 7 * y 4 + y 4 * 6 * y 5 + y 5 * 6 * y 4 + y 5 * 7 * y 5) - 2 * (if y 4 = y 5 then 0 else 1)) +
        ((y 6 * 7 * y 6 + y 6 * 6 * y 7 + y 7 * 6 * y 6 + y 7 * 7 * y 7) - 2 * (if y 6 = y 7 then 0 else 1)) := by
      rw [hdecomp]; unfold pairDiffCount; omega
    rw [heq]; exact hsum
  have hcomb : quadForm (Bt_Cocktail 8) y - 2 * pairDiffCount y =
      (quadForm (Bt_Cocktail 8) y - quadForm Bt_Cocktail8_mod13 y) +
      (quadForm Bt_Cocktail8_mod13 y - 2 * pairDiffCount y) := by omega
  rw [hcomb]
  exact Int.dvd_add h1 h2

theorem cocktail8_kernel_y0_eq_y1 (y : Fin 8 → Int) (hy : IsSignVec y)
    (h13 : (13 : Int) ∣ quadForm (Bt_Cocktail 8) y) :
    y 0 = y 1 := by
  have hm := cocktail8_quadForm_mod13 y hy
  have hdvd2 : (13 : Int) ∣ (2 * pairDiffCount y) := by
    have heq : 2 * pairDiffCount y = quadForm (Bt_Cocktail 8) y - (quadForm (Bt_Cocktail 8) y - 2 * pairDiffCount y) := by omega
    rw [heq]; exact Int.dvd_sub h13 hm
  have hlo : 0 ≤ pairDiffCount y := by unfold pairDiffCount; split <;> split <;> split <;> split <;> omega
  have hhi : pairDiffCount y ≤ 4 := by unfold pairDiffCount; split <;> split <;> split <;> split <;> omega
  rcases hdvd2 with ⟨k, hk⟩
  have hzero : pairDiffCount y = 0 := by omega
  unfold pairDiffCount at hzero
  by_cases h01 : y 0 = y 1
  · exact h01
  · simp only [h01, ↓reduceIte] at hzero
    split at hzero <;> split at hzero <;> split at hzero <;> omega

def Bt_K333_mod13 (i j : Fin 9) : Int :=
  if i = j then 1 else if i.val / 3 = j.val / 3 then 6 else 0

theorem check_k333_mod13 : ∀ i j : Fin 9, (13 : Int) ∣ (Bt_K333 i j - Bt_K333_mod13 i j) := by
  decide

def tripleMixedCount (y : Fin 9 → Int) : Int :=
  (if y 0 = y 1 ∧ y 1 = y 2 then 0 else 1) +
  (if y 3 = y 4 ∧ y 4 = y 5 then 0 else 1) +
  (if y 6 = y 7 ∧ y 7 = y 8 then 0 else 1)

theorem triple_quad_mod13 (a b c : Int)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    (13 : Int) ∣
      ((a * 1 * a + a * 6 * b + a * 6 * c +
        b * 6 * a + b * 1 * b + b * 6 * c +
        c * 6 * a + c * 6 * b + c * 1 * c) -
       4 * (if a = b ∧ b = c then (0 : Int) else 1)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

theorem k333_mod13_row (y : Fin 9 → Int) (i : Fin 9) :
    sumFin (fun j : Fin 9 => y i * Bt_K333_mod13 i j * y j) =
    match i.val with
    | 0 => y 0 * 1 * y 0 + y 0 * 6 * y 1 + y 0 * 6 * y 2
    | 1 => y 1 * 6 * y 0 + y 1 * 1 * y 1 + y 1 * 6 * y 2
    | 2 => y 2 * 6 * y 0 + y 2 * 6 * y 1 + y 2 * 1 * y 2
    | 3 => y 3 * 1 * y 3 + y 3 * 6 * y 4 + y 3 * 6 * y 5
    | 4 => y 4 * 6 * y 3 + y 4 * 1 * y 4 + y 4 * 6 * y 5
    | 5 => y 5 * 6 * y 3 + y 5 * 6 * y 4 + y 5 * 1 * y 5
    | 6 => y 6 * 1 * y 6 + y 6 * 6 * y 7 + y 6 * 6 * y 8
    | 7 => y 7 * 6 * y 6 + y 7 * 1 * y 7 + y 7 * 6 * y 8
    | _ => y 8 * 6 * y 6 + y 8 * 6 * y 7 + y 8 * 1 * y 8 := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => rw [sumFin9_eq]; simp [Bt_K333_mod13, fin9_vals]; try omega
  | 1 => rw [sumFin9_eq]; simp [Bt_K333_mod13, fin9_vals]; try omega
  | 2 => rw [sumFin9_eq]; simp [Bt_K333_mod13, fin9_vals]; try omega
  | 3 => rw [sumFin9_eq]; simp [Bt_K333_mod13, fin9_vals]; try omega
  | 4 => rw [sumFin9_eq]; simp [Bt_K333_mod13, fin9_vals]; try omega
  | 5 => rw [sumFin9_eq]; simp [Bt_K333_mod13, fin9_vals]; try omega
  | 6 => rw [sumFin9_eq]; simp [Bt_K333_mod13, fin9_vals]; try omega
  | 7 => rw [sumFin9_eq]; simp [Bt_K333_mod13, fin9_vals]; try omega
  | 8 => rw [sumFin9_eq]; simp [Bt_K333_mod13, fin9_vals]; try omega

theorem k333_quadForm_mod13 (y : Fin 9 → Int) (hy : IsSignVec y) :
    (13 : Int) ∣ (quadForm Bt_K333 y - 4 * tripleMixedCount y) := by
  have h1 : (13 : Int) ∣ (quadForm Bt_K333 y - quadForm Bt_K333_mod13 y) :=
    quadForm_congr_mod Bt_K333 Bt_K333_mod13 13 check_k333_mod13 y
  have h2 : (13 : Int) ∣ (quadForm Bt_K333_mod13 y - 4 * tripleMixedCount y) := by
    have hdecomp : quadForm Bt_K333_mod13 y =
        (y 0 * 1 * y 0 + y 0 * 6 * y 1 + y 0 * 6 * y 2 +
         y 1 * 6 * y 0 + y 1 * 1 * y 1 + y 1 * 6 * y 2 +
         y 2 * 6 * y 0 + y 2 * 6 * y 1 + y 2 * 1 * y 2) +
        (y 3 * 1 * y 3 + y 3 * 6 * y 4 + y 3 * 6 * y 5 +
         y 4 * 6 * y 3 + y 4 * 1 * y 4 + y 4 * 6 * y 5 +
         y 5 * 6 * y 3 + y 5 * 6 * y 4 + y 5 * 1 * y 5) +
        (y 6 * 1 * y 6 + y 6 * 6 * y 7 + y 6 * 6 * y 8 +
         y 7 * 6 * y 6 + y 7 * 1 * y 7 + y 7 * 6 * y 8 +
         y 8 * 6 * y 6 + y 8 * 6 * y 7 + y 8 * 1 * y 8) := by
      unfold quadForm
      rw [sumFin9_eq]
      simp only [k333_mod13_row, fin9_vals]
      omega
    have ht0 := triple_quad_mod13 (y 0) (y 1) (y 2) (hy 0) (hy 1) (hy 2)
    have ht1 := triple_quad_mod13 (y 3) (y 4) (y 5) (hy 3) (hy 4) (hy 5)
    have ht2 := triple_quad_mod13 (y 6) (y 7) (y 8) (hy 6) (hy 7) (hy 8)
    have hsum := Int.dvd_add (Int.dvd_add ht0 ht1) ht2
    have heq : quadForm Bt_K333_mod13 y - 4 * tripleMixedCount y =
        ((y 0 * 1 * y 0 + y 0 * 6 * y 1 + y 0 * 6 * y 2 +
          y 1 * 6 * y 0 + y 1 * 1 * y 1 + y 1 * 6 * y 2 +
          y 2 * 6 * y 0 + y 2 * 6 * y 1 + y 2 * 1 * y 2) - 4 * (if y 0 = y 1 ∧ y 1 = y 2 then 0 else 1)) +
        ((y 3 * 1 * y 3 + y 3 * 6 * y 4 + y 3 * 6 * y 5 +
          y 4 * 6 * y 3 + y 4 * 1 * y 4 + y 4 * 6 * y 5 +
          y 5 * 6 * y 3 + y 5 * 6 * y 4 + y 5 * 1 * y 5) - 4 * (if y 3 = y 4 ∧ y 4 = y 5 then 0 else 1)) +
        ((y 6 * 1 * y 6 + y 6 * 6 * y 7 + y 6 * 6 * y 8 +
          y 7 * 6 * y 6 + y 7 * 1 * y 7 + y 7 * 6 * y 8 +
          y 8 * 6 * y 6 + y 8 * 6 * y 7 + y 8 * 1 * y 8) - 4 * (if y 6 = y 7 ∧ y 7 = y 8 then 0 else 1)) := by
      rw [hdecomp]; unfold tripleMixedCount; omega
    rw [heq]; exact hsum
  have hcomb : quadForm Bt_K333 y - 4 * tripleMixedCount y =
      (quadForm Bt_K333 y - quadForm Bt_K333_mod13 y) +
      (quadForm Bt_K333_mod13 y - 4 * tripleMixedCount y) := by omega
  rw [hcomb]
  exact Int.dvd_add h1 h2

/-! ### `K_9 - C_9` Mod-`1693` Kernel Lemma (`8/512` surviving vectors, all `y 0 = y 3`) -/

def sgn (b : Bool) : Int := if b then 1 else -1

/-- Fast reduced circulant quadratic form for `Bt_K9C9` mod `1693` (exact `5` distance sums). -/
def k9c9Fast (y : Fin 9 → Int) : Int :=
  9 * 974 +
  2 * 765  * (y 0*y 1 + y 1*y 2 + y 2*y 3 + y 3*y 4 + y 4*y 5 + y 5*y 6 + y 6*y 7 + y 7*y 8 + y 8*y 0) +
  2 * 1434 * (y 0*y 2 + y 1*y 3 + y 2*y 4 + y 3*y 5 + y 4*y 6 + y 5*y 7 + y 6*y 8 + y 7*y 0 + y 8*y 1) +
  2 * 1206 * (y 0*y 3 + y 1*y 4 + y 2*y 5 + y 3*y 6 + y 4*y 7 + y 5*y 8 + y 6*y 0 + y 7*y 1 + y 8*y 2) +
  2 * 1187 * (y 0*y 4 + y 1*y 5 + y 2*y 6 + y 3*y 7 + y 4*y 8 + y 5*y 0 + y 6*y 1 + y 7*y 2 + y 8*y 3)

def k9c9FastBool (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Int :=
  let x0 := sgn b0; let x1 := sgn b1; let x2 := sgn b2
  let x3 := sgn b3; let x4 := sgn b4; let x5 := sgn b5
  let x6 := sgn b6; let x7 := sgn b7; let x8 := sgn b8
  9 * 974 +
  2 * 765  * (x0*x1 + x1*x2 + x2*x3 + x3*x4 + x4*x5 + x5*x6 + x6*x7 + x7*x8 + x8*x0) +
  2 * 1434 * (x0*x2 + x1*x3 + x2*x4 + x3*x5 + x4*x6 + x5*x7 + x6*x8 + x7*x0 + x8*x1) +
  2 * 1206 * (x0*x3 + x1*x4 + x2*x5 + x3*x6 + x4*x7 + x5*x8 + x6*x0 + x7*x1 + x8*x2) +
  2 * 1187 * (x0*x4 + x1*x5 + x2*x6 + x3*x7 + x4*x8 + x5*x0 + x6*x1 + x7*x2 + x8*x3)

def Bt_K9C9_mod1693 (i j : Fin 9) : Int :=
  let d1 := (i.val + 9 - j.val) % 9
  let d2 := (j.val + 9 - i.val) % 9
  match min d1 d2 with
  | 0 => 974
  | 1 => 765
  | 2 => 1434
  | 3 => 1206
  | _ => 1187

theorem check_k9c9_mod1693 : ∀ i j : Fin 9, (1693 : Int) ∣ (Bt_K9C9 i j - Bt_K9C9_mod1693 i j) := by
  decide

/-- Pure-kernel exhaustive verification over ALL `2^9 = 512` sign vectors (`9` Booleans, depth `9`):
    `1693 ∣ y^T Bt_K9C9_mod1693 y ⇒ y 0 = y 3` (only `8 / 512` period-3 vectors survive!). -/
theorem k9c9_bool_kernel :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      k9c9FastBool b0 b1 b2 b3 b4 b5 b6 b7 b8 % 1693 = 0 → b0 = b3 := by
  decide

/-- Verify `quadForm Bt_K9C9_mod1693 (vec9OfMask m) = k9c9Fast (vec9OfMask m)` across all 512 masks?
    Even faster: prove it algebraically in 15 lines for ALL `IsSignVec y`! -/
theorem k9c9_mod1693_row (y : Fin 9 → Int) (i : Fin 9) :
    sumFin (fun j : Fin 9 => y i * Bt_K9C9_mod1693 i j * y j) =
    match i.val with
    | 0 => y 0*974*y 0 + y 0*765*y 1 + y 0*1434*y 2 + y 0*1206*y 3 + y 0*1187*y 4 + y 0*1187*y 5 + y 0*1206*y 6 + y 0*1434*y 7 + y 0*765*y 8
    | 1 => y 1*765*y 0 + y 1*974*y 1 + y 1*765*y 2 + y 1*1434*y 3 + y 1*1206*y 4 + y 1*1187*y 5 + y 1*1187*y 6 + y 1*1206*y 7 + y 1*1434*y 8
    | 2 => y 2*1434*y 0 + y 2*765*y 1 + y 2*974*y 2 + y 2*765*y 3 + y 2*1434*y 4 + y 2*1206*y 5 + y 2*1187*y 6 + y 2*1187*y 7 + y 2*1206*y 8
    | 3 => y 3*1206*y 0 + y 3*1434*y 1 + y 3*765*y 2 + y 3*974*y 3 + y 3*765*y 4 + y 3*1434*y 5 + y 3*1206*y 6 + y 3*1187*y 7 + y 3*1187*y 8
    | 4 => y 4*1187*y 0 + y 4*1206*y 1 + y 4*1434*y 2 + y 4*765*y 3 + y 4*974*y 4 + y 4*765*y 5 + y 4*1434*y 6 + y 4*1206*y 7 + y 4*1187*y 8
    | 5 => y 5*1187*y 0 + y 5*1187*y 1 + y 5*1206*y 2 + y 5*1434*y 3 + y 5*765*y 4 + y 5*974*y 5 + y 5*765*y 6 + y 5*1434*y 7 + y 5*1206*y 8
    | 6 => y 6*1206*y 0 + y 6*1187*y 1 + y 6*1187*y 2 + y 6*1206*y 3 + y 6*1434*y 4 + y 6*765*y 5 + y 6*974*y 6 + y 6*765*y 7 + y 6*1434*y 8
    | 7 => y 7*1434*y 0 + y 7*1206*y 1 + y 7*1187*y 2 + y 7*1187*y 3 + y 7*1206*y 4 + y 7*1434*y 5 + y 7*765*y 6 + y 7*974*y 7 + y 7*765*y 8
    | _ => y 8*765*y 0 + y 8*1434*y 1 + y 8*1206*y 2 + y 8*1187*y 3 + y 8*1187*y 4 + y 8*1206*y 5 + y 8*1434*y 6 + y 8*765*y 7 + y 8*974*y 8 := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => rw [sumFin9_eq]; simp [Bt_K9C9_mod1693, fin9_vals]; try omega
  | 1 => rw [sumFin9_eq]; simp [Bt_K9C9_mod1693, fin9_vals]; try omega
  | 2 => rw [sumFin9_eq]; simp [Bt_K9C9_mod1693, fin9_vals]; try omega
  | 3 => rw [sumFin9_eq]; simp [Bt_K9C9_mod1693, fin9_vals]; try omega
  | 4 => rw [sumFin9_eq]; simp [Bt_K9C9_mod1693, fin9_vals]; try omega
  | 5 => rw [sumFin9_eq]; simp [Bt_K9C9_mod1693, fin9_vals]; try omega
  | 6 => rw [sumFin9_eq]; simp [Bt_K9C9_mod1693, fin9_vals]; try omega
  | 7 => rw [sumFin9_eq]; simp [Bt_K9C9_mod1693, fin9_vals]; try omega
  | 8 => rw [sumFin9_eq]; simp [Bt_K9C9_mod1693, fin9_vals]; try omega

theorem mul_mid_sym (a c b : Int) : a * c * b = c * (a * b) := by
  rw [Int.mul_comm a c, Int.mul_assoc]

theorem mul_mid_swap (a c b : Int) : b * c * a = c * (a * b) := by
  rw [Int.mul_comm b c, Int.mul_assoc, Int.mul_comm b a]

theorem sign_diag_term {x c : Int} (hx : x = 1 ∨ x = -1) : x * c * x = c := by
  rcases hx with rfl | rfl <;> omega

theorem k9c9_quadForm_eq_fast (y : Fin 9 → Int) (hy : IsSignVec y) :
    quadForm Bt_K9C9_mod1693 y = k9c9Fast y := by
  unfold quadForm k9c9Fast
  rw [sumFin9_eq]
  simp only [k9c9_mod1693_row, fin9_vals]
  rw [sign_diag_term (hy 0), sign_diag_term (hy 1), sign_diag_term (hy 2),
      sign_diag_term (hy 3), sign_diag_term (hy 4), sign_diag_term (hy 5),
      sign_diag_term (hy 6), sign_diag_term (hy 7), sign_diag_term (hy 8)]
  -- Rewrite every off-diagonal pair `y a * c * y b` and `y b * c * y a` to `c * (y a * y b)`
  simp only [
    mul_mid_sym (y 0) 765 (y 1),  mul_mid_swap (y 0) 765 (y 1),
    mul_mid_sym (y 1) 765 (y 2),  mul_mid_swap (y 1) 765 (y 2),
    mul_mid_sym (y 2) 765 (y 3),  mul_mid_swap (y 2) 765 (y 3),
    mul_mid_sym (y 3) 765 (y 4),  mul_mid_swap (y 3) 765 (y 4),
    mul_mid_sym (y 4) 765 (y 5),  mul_mid_swap (y 4) 765 (y 5),
    mul_mid_sym (y 5) 765 (y 6),  mul_mid_swap (y 5) 765 (y 6),
    mul_mid_sym (y 6) 765 (y 7),  mul_mid_swap (y 6) 765 (y 7),
    mul_mid_sym (y 7) 765 (y 8),  mul_mid_swap (y 7) 765 (y 8),
    mul_mid_sym (y 8) 765 (y 0),  mul_mid_swap (y 8) 765 (y 0),
    mul_mid_sym (y 0) 1434 (y 2), mul_mid_swap (y 0) 1434 (y 2),
    mul_mid_sym (y 1) 1434 (y 3), mul_mid_swap (y 1) 1434 (y 3),
    mul_mid_sym (y 2) 1434 (y 4), mul_mid_swap (y 2) 1434 (y 4),
    mul_mid_sym (y 3) 1434 (y 5), mul_mid_swap (y 3) 1434 (y 5),
    mul_mid_sym (y 4) 1434 (y 6), mul_mid_swap (y 4) 1434 (y 6),
    mul_mid_sym (y 5) 1434 (y 7), mul_mid_swap (y 5) 1434 (y 7),
    mul_mid_sym (y 6) 1434 (y 8), mul_mid_swap (y 6) 1434 (y 8),
    mul_mid_sym (y 7) 1434 (y 0), mul_mid_swap (y 7) 1434 (y 0),
    mul_mid_sym (y 8) 1434 (y 1), mul_mid_swap (y 8) 1434 (y 1),
    mul_mid_sym (y 0) 1206 (y 3), mul_mid_swap (y 0) 1206 (y 3),
    mul_mid_sym (y 1) 1206 (y 4), mul_mid_swap (y 1) 1206 (y 4),
    mul_mid_sym (y 2) 1206 (y 5), mul_mid_swap (y 2) 1206 (y 5),
    mul_mid_sym (y 3) 1206 (y 6), mul_mid_swap (y 3) 1206 (y 6),
    mul_mid_sym (y 4) 1206 (y 7), mul_mid_swap (y 4) 1206 (y 7),
    mul_mid_sym (y 5) 1206 (y 8), mul_mid_swap (y 5) 1206 (y 8),
    mul_mid_sym (y 6) 1206 (y 0), mul_mid_swap (y 6) 1206 (y 0),
    mul_mid_sym (y 7) 1206 (y 1), mul_mid_swap (y 7) 1206 (y 1),
    mul_mid_sym (y 8) 1206 (y 2), mul_mid_swap (y 8) 1206 (y 2),
    mul_mid_sym (y 0) 1187 (y 4), mul_mid_swap (y 0) 1187 (y 4),
    mul_mid_sym (y 1) 1187 (y 5), mul_mid_swap (y 1) 1187 (y 5),
    mul_mid_sym (y 2) 1187 (y 6), mul_mid_swap (y 2) 1187 (y 6),
    mul_mid_sym (y 3) 1187 (y 7), mul_mid_swap (y 3) 1187 (y 7),
    mul_mid_sym (y 4) 1187 (y 8), mul_mid_swap (y 4) 1187 (y 8),
    mul_mid_sym (y 5) 1187 (y 0), mul_mid_swap (y 5) 1187 (y 0),
    mul_mid_sym (y 6) 1187 (y 1), mul_mid_swap (y 6) 1187 (y 1),
    mul_mid_sym (y 7) 1187 (y 2), mul_mid_swap (y 7) 1187 (y 2),
    mul_mid_sym (y 8) 1187 (y 3), mul_mid_swap (y 8) 1187 (y 3)]
  omega

theorem k9c9_kernel_y0_eq_y3 (y : Fin 9 → Int) (hy : IsSignVec y)
    (h1693 : (1693 : Int) ∣ quadForm Bt_K9C9 y) :
    y 0 = y 3 := by
  have hmod := quadForm_congr_mod Bt_K9C9 Bt_K9C9_mod1693 1693 check_k9c9_mod1693 y
  have hdvd : (1693 : Int) ∣ k9c9Fast y := by
    rw [← k9c9_quadForm_eq_fast y hy]
    have heq : quadForm Bt_K9C9_mod1693 y = quadForm Bt_K9C9 y - (quadForm Bt_K9C9 y - quadForm Bt_K9C9_mod1693 y) := by omega
    rw [heq]; exact Int.dvd_sub h1693 hmod
  let b (k : Fin 9) : Bool := decide (y k = 1)
  have hb : ∀ k : Fin 9, sgn (b k) = y k := fun k => by
    rcases hy k with h | h <;> simp [b, sgn, h]
  have hfeq : k9c9FastBool (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) = k9c9Fast y := by
    unfold k9c9FastBool k9c9Fast
    simp only [hb 0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7, hb 8]
  rw [← hfeq] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hrem : k9c9FastBool (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) % 1693 = 0 := by omega
  have heq03 := k9c9_bool_kernel (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) hrem
  rw [← hb 0, ← hb 3, heq03]

/-! ## 7. Headline Impossibility Theorems for ALL 5/5 Non-Ehlich Perturbed-Clique Grams -/

/-- Exact `2`-block assembly for Hit #1 (`[42, 9]`: `6*K_7 + (K_9 - C_9)`). -/
theorem hit1_gram_adj :
    let Btfull : Mat 51 51 := fun i j =>
      22009 * onBlock 0 Bt_SixK7 i j + 12 * onBlock 42 Bt_K9C9 i j
    let Adj : Mat 51 51 := fun i j => 25 * Btfull i j + 264108
    matMul G_hit1 Adj = scaleI 501805200 := by
  intro Btfull Adj
  let Bfull : Mat 51 51 := fun i j =>
    onBlock 0 (B_of adjSixK7) i j + onBlock 42 (B_of adjK9MinusC9) i j
  let u : Fin 51 → Int := fun _ => 1
  have hGeq : G_hit1 = fun i j => 4 * Bfull i j - 1 := by
    funext i j
    simp only [G_hit1, gramFromAdj, A_hit1_eq_2block, Bfull]
    have hi51 := i.isLt
    by_cases h1 : i.val < 42
    · have hi1 : 0 ≤ i.val ∧ i.val < 0 + 42 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      simp only [onBlock_out_l (m := 9) 42 _ i j (by omega), Int.add_zero]
      by_cases hj1 : j.val < 42
      · have hj1' : 0 ≤ j.val ∧ j.val < 0 + 42 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        rw [onBlock_in 0 adjSixK7 i j hi1 hj1', onBlock_in 0 (B_of adjSixK7) i j hi1 hj1']
        simp only [B_of]
        by_cases hij : i = j
        · subst hij; simp; omega
        · have hne : (⟨i.val - 0, by omega⟩ : Fin 42) ≠ ⟨j.val - 0, by omega⟩ := by
            intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
          simp only [hij, hne, ↓reduceIte, Int.zero_add]; omega
      · have hne : i ≠ j := by intro h; subst h; exact hj1 h1
        rw [onBlock_out_r 0 adjSixK7 i j (by omega), onBlock_out_r 0 (B_of adjSixK7) i j (by omega)]
        simp [hne]
    · have hi2 : 42 ≤ i.val ∧ i.val < 42 + 9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      simp only [onBlock_out_l (m := 42) 0 _ i j (by omega), Int.zero_add]
      by_cases hj2 : 42 ≤ j.val ∧ j.val < 42 + 9
      · rw [onBlock_in 42 adjK9MinusC9 i j hi2 hj2, onBlock_in 42 (B_of adjK9MinusC9) i j hi2 hj2]
        simp only [B_of]
        by_cases hij : i = j
        · subst hij; simp; omega
        · have hne : (⟨i.val - 42, by omega⟩ : Fin 9) ≠ ⟨j.val - 42, by omega⟩ := by
            intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
          simp only [hij, hne, ↓reduceIte, Int.zero_add]; omega
      · have hne : i ≠ j := by intro h; subst h; exact hj2 hi2
        rw [onBlock_out_r 42 adjK9MinusC9 i j hj2, onBlock_out_r 42 (B_of adjK9MinusC9) i j hj2]
        simp [hne]
  have hAdjEq : Adj = fun i j => 25 * Btfull i j + 264108 * u i * u j := by
    funext i j; simp [Adj, u]
  rw [hGeq, hAdjEq]
  have hmain := sherman_morrison_scaled Bfull Btfull u 5018052 19 264108 25 (by decide)
    (by
      funext i j; simp only [matMul]
      have hsp := (sumSlice_full (fun k : Fin 51 => Bfull i k * Btfull k j)).symm
      rw [hsp, show sumSlice 0 51 (by omega) (fun k => Bfull i k * Btfull k j) =
               sumSlice 0 42 (by omega) (fun k => Bfull i k * Btfull k j) +
               sumSlice 42 9 (by omega) (fun k => Bfull i k * Btfull k j) from
               sumSlice_add 0 42 9 (by omega) _]
      have hi51 := i.isLt
      by_cases h1 : i.val < 42
      · have hi1 : 0 ≤ i.val ∧ i.val < 0 + 42 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hm : sumSlice 0 42 (by omega) (fun k => Bfull i k * Btfull k j) = scaleI 5018052 i j := by
          rw [← block_slice_mul 0 (by omega) (B_of adjSixK7) Bt_SixK7 22009 228 5018052 (by decide) check_SixK7_inv i j hi1]
          unfold sumSlice; apply sumFin_congr; intro t
          simp only [Bfull, Btfull, onBlock_out_l (m := 9) 42 _ i _ (by omega),
            onBlock_out_l (m := 9) 42 _ ⟨0+t.val, by omega⟩ j (by (try dsimp only); omega), Int.mul_zero, Int.add_zero]
        have hz := sumSlice_congr_zero 42 9 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
          simp only [Bfull, onBlock_out_r (m := 42) 0 _ i k (by omega), onBlock_out_l (m := 9) 42 _ i k (by omega)]; simp)
        rw [hm, hz]; omega
      · have hi2 : 42 ≤ i.val ∧ i.val < 42 + 9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hm : sumSlice 42 9 (by omega) (fun k => Bfull i k * Btfull k j) = scaleI 5018052 i j := by
          rw [← block_slice_mul 42 (by omega) (B_of adjK9MinusC9) Bt_K9C9 12 418171 5018052 (by decide) check_K9C9_inv i j hi2]
          unfold sumSlice; apply sumFin_congr; intro t
          simp only [Bfull, Btfull, onBlock_out_l (m := 42) 0 _ i _ (by omega),
            onBlock_out_l (m := 42) 0 _ ⟨42+t.val, by omega⟩ j (by (try dsimp only); omega), Int.mul_zero, Int.zero_add]
        have hz := sumSlice_congr_zero 0 42 (by omega) (fun k => Bfull i k * Btfull k j) (fun k hk => by
          simp only [Bfull, onBlock_out_l (m := 42) 0 _ i k (by omega), onBlock_out_r (m := 9) 42 _ i k (by omega)]; simp)
        rw [hz, hm]; omega)
    (by
      intro i
      have hsp := (sumSlice_full (fun k : Fin 51 => Bfull i k * u k)).symm
      rw [hsp, show sumSlice 0 51 (by omega) (fun k => Bfull i k * u k) =
               sumSlice 0 42 (by omega) (fun k => Bfull i k * u k) +
               sumSlice 42 9 (by omega) (fun k => Bfull i k * u k) from
               sumSlice_add 0 42 9 (by omega) _]
      have hi51 := i.isLt
      by_cases h1 : i.val < 42
      · have hi1 : 0 ≤ i.val ∧ i.val < 0 + 42 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hm : sumSlice 0 42 (by omega) (fun k => Bfull i k * u k) = 19 := by
          unfold sumSlice
          rw [sumFin_congr (g := fun t : Fin 42 => B_of adjSixK7 ⟨i.val - 0, by omega⟩ t)]
          · exact check_SixK7_row _
          · intro t; have ht : 0 ≤ 0+t.val ∧ 0+t.val < 0+42 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            simp only [Bfull, u, Int.mul_one, onBlock_in 0 (B_of adjSixK7) i ⟨0+t.val, by omega⟩ hi1 ht,
              onBlock_out_l (m := 9) 42 _ i _ (by omega), Int.add_zero]
            congr 1; apply Fin.ext; simp
        have hz := sumSlice_congr_zero 42 9 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
          simp only [Bfull, onBlock_out_r (m := 42) 0 _ i k (by omega), onBlock_out_l (m := 9) 42 _ i k (by omega)]; simp)
        rw [hm, hz]; omega
      · have hi2 : 42 ≤ i.val ∧ i.val < 42 + 9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hm : sumSlice 42 9 (by omega) (fun k => Bfull i k * u k) = 19 := by
          unfold sumSlice
          rw [sumFin_congr (g := fun t : Fin 9 => B_of adjK9MinusC9 ⟨i.val - 42, by omega⟩ t)]
          · exact check_K9C9_row _
          · intro t; have ht : 42 ≤ 42+t.val ∧ 42+t.val < 42+9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            simp only [Bfull, u, Int.mul_one, onBlock_in 42 (B_of adjK9MinusC9) i ⟨42+t.val, by omega⟩ hi2 ht,
              onBlock_out_l (m := 42) 0 _ i _ (by omega), Int.zero_add]
            congr 1; apply Fin.ext; simp
        have hz := sumSlice_congr_zero 0 42 (by omega) (fun k => Bfull i k * u k) (fun k hk => by
          simp only [Bfull, onBlock_out_l (m := 42) 0 _ i k (by omega), onBlock_out_r (m := 9) 42 _ i k (by omega)]; simp)
        rw [hz, hm]; omega)
    (by
      intro j
      have hsp := (sumSlice_full (fun k : Fin 51 => Btfull k j)).symm
      rw [hsp, show sumSlice 0 51 (by omega) (fun k => Btfull k j) =
               sumSlice 0 42 (by omega) (fun k => Btfull k j) +
               sumSlice 42 9 (by omega) (fun k => Btfull k j) from
               sumSlice_add 0 42 9 (by omega) _]
      have hj51 := j.isLt
      by_cases h1 : j.val < 42
      · have hj1 : 0 ≤ j.val ∧ j.val < 0 + 42 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hm : sumSlice 0 42 (by omega) (fun k => Btfull k j) = 264108 * u j := by
          unfold sumSlice
          have hc : sumFin (fun t : Fin 42 => Btfull ⟨0+t.val, by omega⟩ j) =
              22009 * sumFin (fun t : Fin 42 => Bt_SixK7 t ⟨j.val - 0, by omega⟩) := by
            rw [← sumFin_mul_left]; apply sumFin_congr; intro t
            have ht : 0 ≤ 0+t.val ∧ 0+t.val < 0+42 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            simp only [Btfull, onBlock_in 0 Bt_SixK7 ⟨0+t.val, by omega⟩ j ht hj1,
              onBlock_out_r (m := 9) 42 _ _ j (by omega), Int.mul_zero, Int.add_zero]
            congr 2; apply Fin.ext; dsimp only; omega
          rw [hc, check_SixK7_col]; simp [u]
        have hz := sumSlice_congr_zero 42 9 (by omega) (fun k => Btfull k j) (fun k hk => by
          simp only [Btfull, onBlock_out_l (m := 42) 0 _ k j (by omega), onBlock_out_r (m := 9) 42 _ k j (by omega)]; simp)
        rw [hm, hz]; omega
      · have hj2 : 42 ≤ j.val ∧ j.val < 42 + 9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
        have hm : sumSlice 42 9 (by omega) (fun k => Btfull k j) = 264108 * u j := by
          unfold sumSlice
          have hc : sumFin (fun t : Fin 9 => Btfull ⟨42+t.val, by omega⟩ j) =
              12 * sumFin (fun t : Fin 9 => Bt_K9C9 t ⟨j.val - 42, by omega⟩) := by
            rw [← sumFin_mul_left]; apply sumFin_congr; intro t
            have ht : 42 ≤ 42+t.val ∧ 42+t.val < 42+9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
            simp only [Btfull, onBlock_in 42 Bt_K9C9 ⟨42+t.val, by omega⟩ j ht hj2,
              onBlock_out_r (m := 42) 0 _ _ j (by omega), Int.mul_zero, Int.zero_add]
            congr 2; apply Fin.ext; dsimp only; omega
          rw [hc, check_K9C9_col]; simp [u]
        have hz := sumSlice_congr_zero 0 42 (by omega) (fun k => Btfull k j) (fun k hk => by
          simp only [Btfull, onBlock_out_r (m := 42) 0 _ k j (by omega), onBlock_out_l (m := 9) 42 _ k j (by omega)]; simp)
        rw [hz, hm]; omega)
    (by simp only [u, sumFin_const]; decide)
  exact hmain

/-- **Hit #1 (`6*K_7 + (K_9 - C_9)`) is IMPOSSIBLE** (`p = 1693` isolated in `K_9 - C_9`). -/
theorem hit1_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit1 := by
  let Btfull : Mat 51 51 := fun i j =>
    22009 * onBlock 0 Bt_SixK7 i j + 12 * onBlock 42 Bt_K9C9 i j
  let Adj : Mat 51 51 := fun i j => 25 * Btfull i j + 264108
  let w : Fin 9 → Int := fun r => if r = 0 then -1 else if r = 3 then 1 else 0
  apply impossible_of_isolated_block_kernel G_hit1 Adj 501805200 1693 42 (by omega) w
    ⟨0, by decide⟩ (by decide) (by decide) hit1_gram_adj
  · intro i j hout
    have hnot9 : ¬ (42 ≤ i.val ∧ i.val < 42 + 9 ∧ 42 ≤ j.val ∧ j.val < 42 + 9) := hout
    have hblk9 : onBlock 42 Bt_K9C9 i j = 0 := by
      unfold onBlock
      split
      · rename_i hi; split
        · rename_i hj; exact False.elim (hnot9 ⟨hi.1, hi.2, hj.1, hj.2⟩)
        · rfl
      · rfl
    simp only [Adj, Btfull, hblk9, Int.mul_zero, Int.add_zero]
    refine ⟨25 * 13 * onBlock 0 Bt_SixK7 i j + 156, ?_⟩
    omega
  · intro y hy h1693
    -- On block `[42, 51)`, `Adj` equals `300 * Bt_K9C9 + 264108`
    have hblk_eq : quadForm (fun a b : Fin 9 => Adj ⟨42 + a.val, by omega⟩ ⟨42 + b.val, by omega⟩) y =
        300 * quadForm Bt_K9C9 y + 264108 * quadForm (fun _ _ : Fin 9 => 1) y := by
      unfold quadForm
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro a
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro b
      have ha : 42 ≤ 42 + a.val ∧ 42 + a.val < 42 + 9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hb : 42 ≤ 42 + b.val ∧ 42 + b.val < 42 + 9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      simp only [Adj, Btfull, onBlock_out_l (m := 42) 0 _ ⟨42+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_in 42 Bt_K9C9 ⟨42+a.val, by omega⟩ ⟨42+b.val, by omega⟩ ha hb, Int.mul_zero, Int.zero_add]
      have hae : (⟨42 + a.val - 42, by omega⟩ : Fin 9) = a := by apply Fin.ext; simp
      have hbe : (⟨42 + b.val - 42, by omega⟩ : Fin 9) = b := by apply Fin.ext; simp
      rw [hae, hbe]
      rw [Int.mul_add, Int.add_mul]
      have t1 : y a * (25 * (12 * Bt_K9C9 a b)) * y b = 300 * (y a * Bt_K9C9 a b * y b) := by
        have h300 : (25 : Int) * (12 * Bt_K9C9 a b) = 300 * Bt_K9C9 a b := by omega
        rw [h300, ← Int.mul_assoc (y a) 300, Int.mul_comm (y a) 300, Int.mul_assoc 300, Int.mul_assoc 300]
      have t2 : y a * 264108 * y b = 264108 * (y a * 1 * y b) := by
        rw [Int.mul_one, Int.mul_comm (y a) 264108, Int.mul_assoc]
      rw [t1, t2]
    rw [hblk_eq] at h1693
    have hq2 : (1693 : Int) ∣ (264108 * quadForm (fun _ _ : Fin 9 => 1) y) :=
      ⟨156 * quadForm (fun _ _ : Fin 9 => 1) y, by omega⟩
    have h300 : (1693 : Int) ∣ (300 * quadForm Bt_K9C9 y) := by
      have heq : 300 * quadForm Bt_K9C9 y =
          (300 * quadForm Bt_K9C9 y + 264108 * quadForm (fun _ _ : Fin 9 => 1) y) -
          264108 * quadForm (fun _ _ : Fin 9 => 1) y := by omega
      rw [heq]; exact Int.dvd_sub h1693 hq2
    have hBt : (1693 : Int) ∣ quadForm Bt_K9C9 y :=
      dvd_of_mul_dvd_of_inv (inv := 807) (by decide) h300
    have hy03 := k9c9_kernel_y0_eq_y3 y hy hBt
    unfold vecDot
    rw [sumFin9_eq]
    simp [w]; omega

/-- **Hit #2 (`K_8 + K_12 + (K_12-6M) + (K_9-C_9) + (K_10-Prism_5)`) is IMPOSSIBLE** (`p = 1693` in `K_9 - C_9`). -/
theorem hit2_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit2 := by
  have hAdj := block5_gram_adj (m1 := 8) (m2 := 12) (m3 := 12) (m4 := 9) (m5 := 10) (by decide)
    adjComplete adjComplete adjCocktail adjK9MinusC9 adjK10MinusPrism5
    (Bt_K 8) (Bt_K 12) (Bt_Cocktail 12) Bt_K9C9 Bt_K10Prism5
    240 288 3289 418171 4955599
    20 24 23 19 19
    12 12 143 22009 260821
    15051353417958 12542794514965 1098304901280 8638391520 728938080
    2622 2185 2280 2760 2760
    3612324820309920 52440 68884912668 82764
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    check_K8_inv check_K12_inv check_K12_6M_inv check_K9C9_inv check_K10Pr_inv
    check_K8_row check_K12_row check_K12_6M_row check_K9C9_row check_K10Pr_row
    check_K8_col check_K12_col check_K12_6M_col check_K9C9_col check_K10Pr_col
  let Btfull := block5Scaled (m1 := 8) (m2 := 12) (m3 := 12) (m4 := 9) (m5 := 10)
    15051353417958 (Bt_K 8) 12542794514965 (Bt_K 12) 1098304901280 (Bt_Cocktail 12)
    8638391520 Bt_K9C9 728938080 Bt_K10Prism5
  let u := block5Vec 8 12 12 9 10 2622 2185 2280 2760 2760
  let Adj : Mat 51 51 := fun i j => 82764 * Btfull i j + 68884912668 * u i * u j
  have hGeq : G_hit2 = gramFromAdj (block5Mat (m1 := 8) (m2 := 12) (m3 := 12) (m4 := 9) (m5 := 10)
      adjComplete adjComplete adjCocktail adjK9MinusC9 adjK10MinusPrism5) := rfl
  rw [hGeq]
  let w : Fin 9 → Int := fun r => if r = 0 then -1 else if r = 3 then 1 else 0
  apply impossible_of_isolated_block_kernel _ Adj (4 * 82764 * 3612324820309920) 1693 32 (by omega) w
    ⟨0, by decide⟩ (by decide) (by decide) hAdj
  · intro i j hout
    have hblk4 : onBlock 32 Bt_K9C9 i j = 0 := by
      unfold onBlock
      split
      · rename_i hi; split
        · rename_i hj; exact False.elim (hout ⟨hi.1, hi.2, hj.1, hj.2⟩)
        · rfl
      · rfl
    simp only [Adj, Btfull, block5Scaled, Nat.reduceAdd, hblk4, Int.mul_zero, Int.add_zero]
    refine ⟨82764 * (8890344606 * onBlock 0 (Bt_K 8) i j +
                     7408620505 * onBlock 8 (Bt_K 12) i j +
                     648732960 * onBlock 20 (Bt_Cocktail 12) i j +
                     430560 * onBlock 41 Bt_K10Prism5 i j) +
            40688076 * (u i * u j), ?_⟩
    rw [Int.mul_assoc 68884912668 (u i) (u j)]
    omega
  · intro y hy h1693
    have hblk_eq : quadForm (fun a b : Fin 9 => Adj ⟨32 + a.val, by omega⟩ ⟨32 + b.val, by omega⟩) y =
        (82764 * 8638391520) * quadForm Bt_K9C9 y +
        (68884912668 * 2760 * 2760) * quadForm (fun _ _ : Fin 9 => 1) y := by
      unfold quadForm
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro a
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro b
      have ha : 32 ≤ 32 + a.val ∧ 32 + a.val < 32 + 9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hb : 32 ≤ 32 + b.val ∧ 32 + b.val < 32 + 9 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hu_a : u ⟨32 + a.val, by omega⟩ = 2760 := by
        simp only [u, block5Vec]
        have f1 : ¬ (32 + a.val < 8) := by omega
        have f2 : ¬ (32 + a.val < 20) := by omega
        have f3 : ¬ (32 + a.val < 32) := by omega
        have t4 : 32 + a.val < 41 := by omega
        simp [f1, f2, f3, t4]
      have hu_b : u ⟨32 + b.val, by omega⟩ = 2760 := by
        simp only [u, block5Vec]
        have f1 : ¬ (32 + b.val < 8) := by omega
        have f2 : ¬ (32 + b.val < 20) := by omega
        have f3 : ¬ (32 + b.val < 32) := by omega
        have t4 : 32 + b.val < 41 := by omega
        simp [f1, f2, f3, t4]
      simp only [Adj, Btfull, block5Scaled, hu_a, hu_b,
        onBlock_out_l (m := 8) 0 _ ⟨32+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_out_l (m := 12) 8 _ ⟨32+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_out_l (m := 12) 20 _ ⟨32+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_out_l (m := 10) 41 _ ⟨32+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_in 32 Bt_K9C9 ⟨32+a.val, by omega⟩ ⟨32+b.val, by omega⟩ ha hb, Int.mul_zero, Int.zero_add, Int.add_zero]
      have hae : (⟨32 + a.val - 32, by omega⟩ : Fin 9) = a := by apply Fin.ext; simp
      have hbe : (⟨32 + b.val - 32, by omega⟩ : Fin 9) = b := by apply Fin.ext; simp
      rw [hae, hbe]
      rw [Int.mul_add, Int.add_mul]
      have t1 : y a * (82764 * (8638391520 * Bt_K9C9 a b)) * y b =
          82764 * 8638391520 * (y a * Bt_K9C9 a b * y b) := by
        rw [← Int.mul_assoc 82764 8638391520, ← Int.mul_assoc (y a), Int.mul_comm (y a) (82764 * 8638391520),
            Int.mul_assoc (82764 * 8638391520), Int.mul_assoc (82764 * 8638391520)]
      have t2 : y a * (68884912668 * 2760 * 2760) * y b =
          68884912668 * 2760 * 2760 * (y a * 1 * y b) := by
        rw [Int.mul_one, Int.mul_comm (y a) (68884912668 * 2760 * 2760), Int.mul_assoc]
      rw [t1, t2]
    rw [hblk_eq] at h1693
    have hq2 : (1693 : Int) ∣ ((68884912668 * 2760 * 2760) * quadForm (fun _ _ : Fin 9 => 1) y) :=
      ⟨40688076 * 2760 * 2760 * quadForm (fun _ _ : Fin 9 => 1) y, by omega⟩
    have hc : (1693 : Int) ∣ ((82764 * 8638391520) * quadForm Bt_K9C9 y) := by
      have heq : (82764 * 8638391520) * quadForm Bt_K9C9 y =
          ((82764 * 8638391520) * quadForm Bt_K9C9 y +
           (68884912668 * 2760 * 2760) * quadForm (fun _ _ : Fin 9 => 1) y) -
          (68884912668 * 2760 * 2760) * quadForm (fun _ _ : Fin 9 => 1) y := by omega
      rw [heq]; exact Int.dvd_sub h1693 hq2
    have hBt : (1693 : Int) ∣ quadForm Bt_K9C9 y :=
      dvd_of_mul_dvd_of_inv (inv := 1534) (by decide) hc
    have hy03 := k9c9_kernel_y0_eq_y3 y hy hBt
    unfold vecDot
    rw [sumFin9_eq]
    simp [w]; omega

/-- **Hit #4 (`K_7 + (K_8-4M) + 2*(K_10-Pet) + Rook_{4×4}`) is IMPOSSIBLE** (`p = 13` in `K_8 - 4M`). -/
theorem hit4_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit4 := by
  have hAdj := block5_gram_adj (m1 := 7) (m2 := 8) (m3 := 10) (m4 := 10) (m5 := 16) (by decide)
    adjComplete adjCocktail adjK10MinusPet adjK10MinusPet adjRook4x4
    (Bt_K 7) (Bt_Cocktail 8) Bt_K10Pet Bt_K10Pet Bt_Rook4x4
    228 2717 2926 2926 3135
    19 19 19 19 19
    12 143 154 154 165
    5005 420 390 390 364
    1 1 1 1 1
    1141140 19 60060 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    check_K7_inv check_K8_4M_inv check_K10Pet_inv check_K10Pet_inv check_Rook_inv
    check_K7_row check_K8_4M_row check_K10Pet_row check_K10Pet_row check_Rook_row
    check_K7_col check_K8_4M_col check_K10Pet_col check_K10Pet_col check_Rook_col
  let Btfull := block5Scaled (m1 := 7) (m2 := 8) (m3 := 10) (m4 := 10) (m5 := 16)
    5005 (Bt_K 7) 420 (Bt_Cocktail 8) 390 Bt_K10Pet 390 Bt_K10Pet 364 Bt_Rook4x4
  let u := block5Vec 7 8 10 10 16 1 1 1 1 1
  let Adj : Mat 51 51 := fun i j => 25 * Btfull i j + 60060 * u i * u j
  have hGeq : G_hit4 = gramFromAdj (block5Mat (m1 := 7) (m2 := 8) (m3 := 10) (m4 := 10) (m5 := 16)
      adjComplete adjCocktail adjK10MinusPet adjK10MinusPet adjRook4x4) := rfl
  rw [hGeq]
  let w : Fin 8 → Int := fun r => if r = 0 then -1 else if r = 1 then 1 else 0
  apply impossible_of_isolated_block_kernel _ Adj (4 * 25 * 1141140) 13 7 (by omega) w
    ⟨0, by decide⟩ (by decide) (by decide) hAdj
  · intro i j hout
    have hblk2 : onBlock 7 (Bt_Cocktail 8) i j = 0 := by
      unfold onBlock
      split
      · rename_i hi; split
        · rename_i hj; exact False.elim (hout ⟨hi.1, hi.2, hj.1, hj.2⟩)
        · rfl
      · rfl
    simp only [Adj, Btfull, block5Scaled, Nat.reduceAdd, hblk2, Int.mul_zero, Int.add_zero]
    refine ⟨25 * (385 * onBlock 0 (Bt_K 7) i j +
                  30 * onBlock 15 Bt_K10Pet i j +
                  30 * onBlock 25 Bt_K10Pet i j +
                  28 * onBlock 35 Bt_Rook4x4 i j) +
            4620 * (u i * u j), ?_⟩
    rw [Int.mul_assoc 60060 (u i) (u j)]
    omega
  · intro y hy h13
    have hblk_eq : quadForm (fun a b : Fin 8 => Adj ⟨7 + a.val, by omega⟩ ⟨7 + b.val, by omega⟩) y =
        (25 * 420) * quadForm (Bt_Cocktail 8) y + 60060 * quadForm (fun _ _ : Fin 8 => 1) y := by
      unfold quadForm
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro a
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro b
      have ha : 7 ≤ 7 + a.val ∧ 7 + a.val < 7 + 8 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hb : 7 ≤ 7 + b.val ∧ 7 + b.val < 7 + 8 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hua : u ⟨7 + a.val, by omega⟩ = 1 := by simp [u, block5Vec]
      have hub : u ⟨7 + b.val, by omega⟩ = 1 := by simp [u, block5Vec]
      simp only [Adj, Btfull, block5Scaled, hua, hub,
        onBlock_out_l (m := 7) 0 _ ⟨7+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_out_l (m := 10) 15 _ ⟨7+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_out_l (m := 10) 25 _ ⟨7+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_out_l (m := 16) 35 _ ⟨7+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_in 7 (Bt_Cocktail 8) ⟨7+a.val, by omega⟩ ⟨7+b.val, by omega⟩ ha hb, Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one]
      have hae : (⟨7 + a.val - 7, by omega⟩ : Fin 8) = a := by apply Fin.ext; simp
      have hbe : (⟨7 + b.val - 7, by omega⟩ : Fin 8) = b := by apply Fin.ext; simp
      rw [hae, hbe, Int.mul_add, Int.add_mul]
      have t1 : y a * (25 * (420 * Bt_Cocktail 8 a b)) * y b =
          25 * 420 * (y a * Bt_Cocktail 8 a b * y b) := by
        rw [← Int.mul_assoc 25 420, ← Int.mul_assoc (y a), Int.mul_comm (y a) (25 * 420),
            Int.mul_assoc (25 * 420), Int.mul_assoc (25 * 420)]
      have t2 : y a * 60060 * y b = 60060 * (y a * y b) := by
        rw [Int.mul_comm (y a) 60060, Int.mul_assoc]
      rw [t1, t2]
    rw [hblk_eq] at h13
    have hq2 : (13 : Int) ∣ (60060 * quadForm (fun _ _ : Fin 8 => 1) y) :=
      ⟨4620 * quadForm (fun _ _ : Fin 8 => 1) y, by omega⟩
    have hc : (13 : Int) ∣ ((25 * 420) * quadForm (Bt_Cocktail 8) y) := by
      have heq : (25 * 420) * quadForm (Bt_Cocktail 8) y =
          ((25 * 420) * quadForm (Bt_Cocktail 8) y + 60060 * quadForm (fun _ _ : Fin 8 => 1) y) -
          60060 * quadForm (fun _ _ : Fin 8 => 1) y := by omega
      rw [heq]; exact Int.dvd_sub h13 hq2
    have hBt : (13 : Int) ∣ quadForm (Bt_Cocktail 8) y :=
      dvd_of_mul_dvd_of_inv (inv := 3) (by decide) hc
    have hy01 := cocktail8_kernel_y0_eq_y1 y hy hBt
    unfold vecDot
    rw [sumFin8_eq]
    simp [w]; omega

/-- **Hit #5 (`K_7 + (K_8-4M) + 2*(K_10-Prism_5) + Rook_{4×4}`) is IMPOSSIBLE** (`p = 13` in `K_8 - 4M`). -/
theorem hit5_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit5 := by
  have hAdj := block5_gram_adj (m1 := 7) (m2 := 8) (m3 := 10) (m4 := 10) (m5 := 16) (by decide)
    adjComplete adjCocktail adjK10MinusPrism5 adjK10MinusPrism5 adjRook4x4
    (Bt_K 7) (Bt_Cocktail 8) Bt_K10Prism5 Bt_K10Prism5 Bt_Rook4x4
    228 2717 4955599 4955599 3135
    19 19 19 19 19
    12 143 260821 260821 165
    16953365 1422660 780 780 1232972
    1 1 1 1 1
    3865367220 19 203440380 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    check_K7_inv check_K8_4M_inv check_K10Pr_inv check_K10Pr_inv check_Rook_inv
    check_K7_row check_K8_4M_row check_K10Pr_row check_K10Pr_row check_Rook_row
    check_K7_col check_K8_4M_col check_K10Pr_col check_K10Pr_col check_Rook_col
  let Btfull := block5Scaled (m1 := 7) (m2 := 8) (m3 := 10) (m4 := 10) (m5 := 16)
    16953365 (Bt_K 7) 1422660 (Bt_Cocktail 8) 780 Bt_K10Prism5 780 Bt_K10Prism5 1232972 Bt_Rook4x4
  let u := block5Vec 7 8 10 10 16 1 1 1 1 1
  let Adj : Mat 51 51 := fun i j => 25 * Btfull i j + 203440380 * u i * u j
  have hGeq : G_hit5 = gramFromAdj (block5Mat (m1 := 7) (m2 := 8) (m3 := 10) (m4 := 10) (m5 := 16)
      adjComplete adjCocktail adjK10MinusPrism5 adjK10MinusPrism5 adjRook4x4) := rfl
  rw [hGeq]
  let w : Fin 8 → Int := fun r => if r = 0 then -1 else if r = 1 then 1 else 0
  apply impossible_of_isolated_block_kernel _ Adj (4 * 25 * 3865367220) 13 7 (by omega) w
    ⟨0, by decide⟩ (by decide) (by decide) hAdj
  · intro i j hout
    have hblk2 : onBlock 7 (Bt_Cocktail 8) i j = 0 := by
      unfold onBlock
      split
      · rename_i hi; split
        · rename_i hj; exact False.elim (hout ⟨hi.1, hi.2, hj.1, hj.2⟩)
        · rfl
      · rfl
    simp only [Adj, Btfull, block5Scaled, Nat.reduceAdd, hblk2, Int.mul_zero, Int.add_zero]
    refine ⟨25 * (1304105 * onBlock 0 (Bt_K 7) i j +
                  60 * onBlock 15 Bt_K10Prism5 i j +
                  60 * onBlock 25 Bt_K10Prism5 i j +
                  94844 * onBlock 35 Bt_Rook4x4 i j) +
            15649260 * (u i * u j), ?_⟩
    rw [Int.mul_assoc 203440380 (u i) (u j)]
    omega
  · intro y hy h13
    have hblk_eq : quadForm (fun a b : Fin 8 => Adj ⟨7 + a.val, by omega⟩ ⟨7 + b.val, by omega⟩) y =
        (25 * 1422660) * quadForm (Bt_Cocktail 8) y + 203440380 * quadForm (fun _ _ : Fin 8 => 1) y := by
      unfold quadForm
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro a
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro b
      have ha : 7 ≤ 7 + a.val ∧ 7 + a.val < 7 + 8 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hb : 7 ≤ 7 + b.val ∧ 7 + b.val < 7 + 8 := ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
      have hua : u ⟨7 + a.val, by omega⟩ = 1 := by simp [u, block5Vec]
      have hub : u ⟨7 + b.val, by omega⟩ = 1 := by simp [u, block5Vec]
      simp only [Adj, Btfull, block5Scaled, hua, hub,
        onBlock_out_l (m := 7) 0 _ ⟨7+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_out_l (m := 10) 15 _ ⟨7+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_out_l (m := 10) 25 _ ⟨7+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_out_l (m := 16) 35 _ ⟨7+a.val, by omega⟩ _ (by (try dsimp only); omega),
        onBlock_in 7 (Bt_Cocktail 8) ⟨7+a.val, by omega⟩ ⟨7+b.val, by omega⟩ ha hb, Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one]
      have hae : (⟨7 + a.val - 7, by omega⟩ : Fin 8) = a := by apply Fin.ext; simp
      have hbe : (⟨7 + b.val - 7, by omega⟩ : Fin 8) = b := by apply Fin.ext; simp
      rw [hae, hbe, Int.mul_add, Int.add_mul]
      have t1 : y a * (25 * (1422660 * Bt_Cocktail 8 a b)) * y b =
          25 * 1422660 * (y a * Bt_Cocktail 8 a b * y b) := by
        rw [← Int.mul_assoc 25 1422660, ← Int.mul_assoc (y a), Int.mul_comm (y a) (25 * 1422660),
            Int.mul_assoc (25 * 1422660), Int.mul_assoc (25 * 1422660)]
      have t2 : y a * 203440380 * y b = 203440380 * (y a * y b) := by
        rw [Int.mul_comm (y a) 203440380, Int.mul_assoc]
      rw [t1, t2]
    rw [hblk_eq] at h13
    have hq2 : (13 : Int) ∣ (203440380 * quadForm (fun _ _ : Fin 8 => 1) y) :=
      ⟨15649260 * quadForm (fun _ _ : Fin 8 => 1) y, by omega⟩
    have hc : (13 : Int) ∣ ((25 * 1422660) * quadForm (Bt_Cocktail 8) y) := by
      have heq : (25 * 1422660) * quadForm (Bt_Cocktail 8) y =
          ((25 * 1422660) * quadForm (Bt_Cocktail 8) y + 203440380 * quadForm (fun _ _ : Fin 8 => 1) y) -
          203440380 * quadForm (fun _ _ : Fin 8 => 1) y := by omega
      rw [heq]; exact Int.dvd_sub h13 hq2
    have hBt : (13 : Int) ∣ quadForm (Bt_Cocktail 8) y :=
      dvd_of_mul_dvd_of_inv (inv := 5) (by decide) hc
    have hy01 := cocktail8_kernel_y0_eq_y1 y hy hBt
    unfold vecDot
    rw [sumFin8_eq]
    simp [w]; omega

/-- Helper: `(a - b) * (a - b) = 4 * (if a = b then 0 else 1)` for `a, b ∈ {±1}`. -/
theorem sign_diff_sq (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (a - b) * (a - b) = 4 * (if a = b then (0 : Int) else 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Pure linear-arithmetic mod-13 step for Hit #3 (avoids unfolding `quadForm` in `omega`). -/
theorem hit3_mod13_arith (Q3 Q4 kd t q3 q4 qt : Int)
    (h1 : Q3 - 2 * kd = 13 * q3)
    (h2 : Q4 - 4 * t = 13 * q4)
    (h3 : 4860 * 10080 * Q3 + 4860 * 11088 * Q4 = 13 * qt)
    (hk1 : 0 ≤ kd) (hk2 : kd ≤ 4) (ht1 : 0 ≤ t) (ht2 : t ≤ 3) :
    (3 : Int) ∣ kd := by
  have hQ3 : Q3 = 13 * q3 + 2 * kd := by omega
  have hQ4 : Q4 = 13 * q4 + 4 * t := by omega
  have hk_ex : ∃ k : Int, 6 * kd + 8 * t = 13 * k := by
    refine ⟨qt - 48988800 * q3 - 53887680 * q4 - 7536738 * kd - 16580824 * t, ?_⟩
    rw [hQ3, hQ4] at h3
    have c1 : (4860 : Int) * 10080 = 48988800 := rfl
    have c2 : (4860 : Int) * 11088 = 53887680 := rfl
    rw [c1, c2, Int.mul_add, Int.mul_add] at h3
    have e1 : 48988800 * (2 * kd) = 13 * (7536738 * kd) + 6 * kd := by
      have h : (48988800 : Int) * 2 = 13 * 7536738 + 6 := rfl
      rw [← Int.mul_assoc, h, Int.add_mul, Int.mul_assoc]
    have e2 : 53887680 * (4 * t) = 13 * (16580824 * t) + 8 * t := by
      have h : (53887680 : Int) * 4 = 13 * 16580824 + 8 := rfl
      rw [← Int.mul_assoc, h, Int.add_mul, Int.mul_assoc]
    have e3 : 48988800 * (13 * q3) = 13 * (48988800 * q3) := by
      rw [← Int.mul_assoc, Int.mul_comm 48988800 13, Int.mul_assoc]
    have e4 : 53887680 * (13 * q4) = 13 * (53887680 * q4) := by
      rw [← Int.mul_assoc, Int.mul_comm 53887680 13, Int.mul_assoc]
    rw [e1, e2, e3, e4] at h3
    have hdist : 13 * (qt - 48988800 * q3 - 53887680 * q4 - 7536738 * kd - 16580824 * t) =
        13 * qt - 13 * (48988800 * q3) - 13 * (53887680 * q4) - 13 * (7536738 * kd) - 13 * (16580824 * t) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    rw [hdist]
    clear h1 h2 hQ3 hQ4 c1 c2 e1 e2 e3 e4 hdist
    generalize 13 * qt = A at h3 ⊢
    generalize 13 * (48988800 * q3) = B at h3 ⊢
    generalize 13 * (53887680 * q4) = C at h3 ⊢
    generalize 13 * (7536738 * kd) = D at h3 ⊢
    generalize 13 * (16580824 * t) = E at h3 ⊢
    omega
  clear h1 h2 h3 hQ3 hQ4
  rcases hk_ex with ⟨k, h68⟩
  have hkd_cases : kd = 0 ∨ kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 := by omega
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  have hkd_03 : kd = 0 ∨ kd = 3 := by
    rcases hkd_cases with rfl | rfl | rfl | rfl | rfl <;>
    rcases ht_cases with rfl | rfl | rfl | rfl <;> omega
  rcases hkd_03 with h0 | h3'
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

theorem mul_sub_add_lin (a b x y z : Int) :
    a * x * b - (a * y * b + a * z * b) = a * (x - (y + z)) * b := by
  rw [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]

/-- **Hit #3 (`K_7 + K_12 + (K_8-4M) + K_{3,3,3} + L(K_6)`) is IMPOSSIBLE**
    (`p = 13` coupled across `K_8-4M` & `K_{3,3,3}` forces `6*kd + 8*t ≡ 0 (mod 13)`
    ⇒ `kd ∈ {0, 3}` ⇒ `12 ∣ ∑_{j=0}^{50} 4*kd(j) = 416`, contradicting `416 % 12 = 8`). -/
theorem hit3_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit3 := by
  have hAdj := block5_gram_adj (m1 := 7) (m2 := 12) (m3 := 8) (m4 := 9) (m5 := 15) (by decide)
    adjComplete adjComplete adjCocktail adjK333 adjLK6
    (Bt_K 7) (Bt_K 12) (Bt_Cocktail 8) Bt_K333 Bt_LK6
    228 288 2717 2470 3465
    19 24 19 19 21
    12 12 143 130 165
    120120 95095 10080 11088 7904
    168 133 168 168 152
    27387360 3192 8580 4860
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    check_K7_inv check_K12_inv check_K8_4M_inv check_K333_inv check_LK6_inv
    check_K7_row check_K12_row check_K8_4M_row check_K333_row check_LK6_row
    check_K7_col check_K12_col check_K8_4M_col check_K333_col check_LK6_col
  let Btfull := block5Scaled (m1 := 7) (m2 := 12) (m3 := 8) (m4 := 9) (m5 := 15)
    120120 (Bt_K 7) 95095 (Bt_K 12) 10080 (Bt_Cocktail 8) 11088 Bt_K333 7904 Bt_LK6
  let u := block5Vec 7 12 8 9 15 168 133 168 168 152
  let Adj : Mat 51 51 := fun i j => 4860 * Btfull i j + 8580 * u i * u j
  rintro ⟨A, hSign, hG⟩
  -- Step 1: For EVERY column `j`, `3 ∣ pairDiffCount (col_j|_{[19,27)})`
  have hcol_dvd3 : ∀ j : Fin 51,
      (3 : Int) ∣ pairDiffCount (fun a : Fin 8 => A ⟨19 + a.val, by omega⟩ j) := by
    intro j
    let y3 : Fin 8 → Int := fun a => A ⟨19 + a.val, by omega⟩ j
    let y4 : Fin 9 → Int := fun a => A ⟨27 + a.val, by omega⟩ j
    have hy3 : IsSignVec y3 := fun a => hSign ⟨19 + a.val, by omega⟩ j
    have hy4 : IsSignVec y4 := fun a => hSign ⟨27 + a.val, by omega⟩ j
    have hqf : quadForm Adj (fun i => A i j) = 4 * 4860 * 27387360 :=
      column_quadForm_eq_det A G_hit3 Adj (4 * 4860 * 27387360) (by decide) hG hAdj j
    have h13_full : (13 : Int) ∣ quadForm Adj (fun i => A i j) := by
      rw [hqf]; decide
    -- Split `quadForm Adj (col j)` mod 13: ONLY block 3 (`[19,27)`) and block 4 (`[27,36)`) survive!
    let inB3 (i : Fin 51) : Prop := 19 ≤ i.val ∧ i.val < 27
    let inB4 (i : Fin 51) : Prop := 27 ≤ i.val ∧ i.val < 36
    have h13_diff : (13 : Int) ∣
        (quadForm Adj (fun i => A i j) -
         (4860 * 10080 * quadForm (Bt_Cocktail 8) y3 + 4860 * 11088 * quadForm Bt_K333 y4)) := by
      -- Express the two block quadratic forms as indicator sums over `Fin 51 × Fin 51`
      have h3_ind : sumFin (fun i : Fin 51 => sumFin (fun k : Fin 51 =>
            A i j * (4860 * (10080 * onBlock 19 (Bt_Cocktail 8) i k)) * A k j)) =
          4860 * 10080 * quadForm (Bt_Cocktail 8) y3 := by
        rw [sumFin_eq_sumSlice_of_support 19 8 (by omega) _ (fun i hi => by
          rw [sumFin_congr (g := fun _ => 0)]
          · exact sumFin_zero
          · intro k; rw [onBlock_out_l 19 (Bt_Cocktail 8) i k hi]; simp)]
        unfold sumSlice quadForm
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro a
        dsimp only
        have ha : 19 ≤ 19 + a.val ∧ 19 + a.val < 19 + 8 := ⟨by omega, by omega⟩
        rw [sumFin_eq_sumSlice_of_support 19 8 (by omega) _ (fun k hk => by
          rw [onBlock_out_r 19 (Bt_Cocktail 8) ⟨19 + a.val, by omega⟩ k hk]; simp)]
        unfold sumSlice
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro b
        dsimp only
        have hb : 19 ≤ 19 + b.val ∧ 19 + b.val < 19 + 8 := ⟨by omega, by omega⟩
        rw [onBlock_in 19 (Bt_Cocktail 8) ⟨19 + a.val, by omega⟩ ⟨19 + b.val, by omega⟩ ha hb]
        have hae : (⟨19 + a.val - 19, by omega⟩ : Fin 8) = a := by apply Fin.ext; simp
        have hbe : (⟨19 + b.val - 19, by omega⟩ : Fin 8) = b := by apply Fin.ext; simp
        rw [hae, hbe]
        change y3 a * (4860 * (10080 * Bt_Cocktail 8 a b)) * y3 b =
               4860 * 10080 * (y3 a * Bt_Cocktail 8 a b * y3 b)
        rw [← Int.mul_assoc 4860 10080, ← Int.mul_assoc (y3 a), Int.mul_comm (y3 a) (4860 * 10080),
            Int.mul_assoc (4860 * 10080), Int.mul_assoc (4860 * 10080)]
      have h4_ind : sumFin (fun i : Fin 51 => sumFin (fun k : Fin 51 =>
            A i j * (4860 * (11088 * onBlock 27 Bt_K333 i k)) * A k j)) =
          4860 * 11088 * quadForm Bt_K333 y4 := by
        rw [sumFin_eq_sumSlice_of_support 27 9 (by omega) _ (fun i hi => by
          rw [sumFin_congr (g := fun _ => 0)]
          · exact sumFin_zero
          · intro k; rw [onBlock_out_l 27 Bt_K333 i k hi]; simp)]
        unfold sumSlice quadForm
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro a
        dsimp only
        have ha : 27 ≤ 27 + a.val ∧ 27 + a.val < 27 + 9 := ⟨by omega, by omega⟩
        rw [sumFin_eq_sumSlice_of_support 27 9 (by omega) _ (fun k hk => by
          rw [onBlock_out_r 27 Bt_K333 ⟨27 + a.val, by omega⟩ k hk]; simp)]
        unfold sumSlice
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro b
        dsimp only
        have hb : 27 ≤ 27 + b.val ∧ 27 + b.val < 27 + 9 := ⟨by omega, by omega⟩
        rw [onBlock_in 27 Bt_K333 ⟨27 + a.val, by omega⟩ ⟨27 + b.val, by omega⟩ ha hb]
        have hae : (⟨27 + a.val - 27, by omega⟩ : Fin 9) = a := by apply Fin.ext; simp
        have hbe : (⟨27 + b.val - 27, by omega⟩ : Fin 9) = b := by apply Fin.ext; simp
        rw [hae, hbe]
        change y4 a * (4860 * (11088 * Bt_K333 a b)) * y4 b =
               4860 * 11088 * (y4 a * Bt_K333 a b * y4 b)
        rw [← Int.mul_assoc 4860 11088, ← Int.mul_assoc (y4 a), Int.mul_comm (y4 a) (4860 * 11088),
            Int.mul_assoc (4860 * 11088), Int.mul_assoc (4860 * 11088)]
      rw [← h3_ind, ← h4_ind]
      unfold quadForm
      rw [← sumFin_add, ← sumFin_sub]; apply dvd_sumFin; intro i
      rw [← sumFin_add, ← sumFin_sub]; apply dvd_sumFin; intro k
      have hterm : (13 : Int) ∣ (Adj i k - (4860 * (10080 * onBlock 19 (Bt_Cocktail 8) i k) +
                                             4860 * (11088 * onBlock 27 Bt_K333 i k))) := by
        simp only [Adj, Btfull, block5Scaled, Nat.reduceAdd]
        refine ⟨4860 * (9240 * onBlock 0 (Bt_K 7) i k +
                        7315 * onBlock 7 (Bt_K 12) i k +
                        608 * onBlock 36 Bt_LK6 i k) +
                660 * (u i * u k), ?_⟩
        rw [Int.mul_assoc 8580 (u i) (u k)]
        omega
      rcases hterm with ⟨c, hc⟩
      refine ⟨A i j * c * A k j, ?_⟩
      rw [mul_sub_add_lin (A i j) (A k j) (Adj i k)
            (4860 * (10080 * onBlock 19 (Bt_Cocktail 8) i k))
            (4860 * (11088 * onBlock 27 Bt_K333 i k)), hc]
      calc A i j * (13 * c) * A k j = (A i j * 13) * (c * A k j) := by rw [← Int.mul_assoc, Int.mul_assoc]
        _ = (13 * A i j) * (c * A k j) := by rw [Int.mul_comm (A i j) 13]
        _ = 13 * (A i j * (c * A k j)) := Int.mul_assoc _ _ _
        _ = 13 * (A i j * c * A k j) := by rw [Int.mul_assoc]
    have h13_sum : (13 : Int) ∣ (4860 * 10080 * quadForm (Bt_Cocktail 8) y3 +
                                 4860 * 11088 * quadForm Bt_K333 y4) := by
      have heq : 4860 * 10080 * quadForm (Bt_Cocktail 8) y3 + 4860 * 11088 * quadForm Bt_K333 y4 =
          quadForm Adj (fun i => A i j) -
          (quadForm Adj (fun i => A i j) -
           (4860 * 10080 * quadForm (Bt_Cocktail 8) y3 + 4860 * 11088 * quadForm Bt_K333 y4)) := by omega
      rw [heq]; exact Int.dvd_sub h13_full h13_diff
    rcases cocktail8_quadForm_mod13 y3 hy3 with ⟨q3, hq3⟩
    rcases k333_quadForm_mod13 y4 hy4 with ⟨q4, hq4⟩
    rcases h13_sum with ⟨qt, hqt⟩
    have hkd_lo : 0 ≤ pairDiffCount y3 := by unfold pairDiffCount; split <;> split <;> split <;> split <;> omega
    have hkd_hi : pairDiffCount y3 ≤ 4 := by unfold pairDiffCount; split <;> split <;> split <;> split <;> omega
    have ht_lo : 0 ≤ tripleMixedCount y4 := by unfold tripleMixedCount; split <;> split <;> split <;> omega
    have ht_hi : tripleMixedCount y4 ≤ 3 := by unfold tripleMixedCount; split <;> split <;> split <;> omega
    exact hit3_mod13_arith (quadForm (Bt_Cocktail 8) y3) (quadForm Bt_K333 y4)
      (pairDiffCount y3) (tripleMixedCount y4) q3 q4 qt hq3 hq4 hqt hkd_lo hkd_hi ht_lo ht_hi
  -- Step 2: Sum `4 * pairDiffCount(col j)` over all `51` columns!
  -- On one hand it is divisible by `12`; on the other hand, expanding via `A * A^T = G_hit3`, it equals `416`!
  have h12_dvd : (12 : Int) ∣ sumFin (fun j : Fin 51 =>
      4 * pairDiffCount (fun a : Fin 8 => A ⟨19 + a.val, by omega⟩ j)) := by
    apply dvd_sumFin; intro j
    rcases hcol_dvd3 j with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hsum_eq_416 : sumFin (fun j : Fin 51 =>
      4 * pairDiffCount (fun a : Fin 8 => A ⟨19 + a.val, by omega⟩ j)) = 416 := by
    -- Rewrite `4 * pairDiffCount` as sum of 4 pair squared differences
    have hcol_sq : ∀ j : Fin 51,
        4 * pairDiffCount (fun a : Fin 8 => A ⟨19 + a.val, by omega⟩ j) =
        (A 19 j - A 20 j) * (A 19 j - A 20 j) +
        (A 21 j - A 22 j) * (A 21 j - A 22 j) +
        (A 23 j - A 24 j) * (A 23 j - A 24 j) +
        (A 25 j - A 26 j) * (A 25 j - A 26 j) := by
      intro j
      unfold pairDiffCount
      have s0 := sign_diff_sq (A 19 j) (A 20 j) (hSign 19 j) (hSign 20 j)
      have s1 := sign_diff_sq (A 21 j) (A 22 j) (hSign 21 j) (hSign 22 j)
      have s2 := sign_diff_sq (A 23 j) (A 24 j) (hSign 23 j) (hSign 24 j)
      have s3 := sign_diff_sq (A 25 j) (A 26 j) (hSign 25 j) (hSign 26 j)
      change 4 * ((if A 19 j = A 20 j then 0 else 1) + (if A 21 j = A 22 j then 0 else 1) +
                  (if A 23 j = A 24 j then 0 else 1) + (if A 25 j = A 26 j then 0 else 1)) = _
      omega
    rw [sumFin_congr hcol_sq, sumFin_add, sumFin_add, sumFin_add]
    have hpair : ∀ (r1 r2 : Fin 51),
        G_hit3 r1 r1 = 51 → G_hit3 r2 r2 = 51 → G_hit3 r1 r2 = -1 →
        sumFin (fun j : Fin 51 => (A r1 j - A r2 j) * (A r1 j - A r2 j)) = 104 := by
      intro r1 r2 hg1 hg2 hg12
      have hexp : sumFin (fun j : Fin 51 => (A r1 j - A r2 j) * (A r1 j - A r2 j)) =
          matMul A (matTranspose A) r1 r1 - 2 * matMul A (matTranspose A) r1 r2 +
          matMul A (matTranspose A) r2 r2 := by
        simp only [matMul, matTranspose]
        rw [← sumFin_mul_left, ← sumFin_sub, ← sumFin_add]
        apply sumFin_congr; intro j
        have h1 : (A r1 j - A r2 j) * (A r1 j - A r2 j) =
            A r1 j * A r1 j - 2 * (A r1 j * A r2 j) + A r2 j * A r2 j := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have hc : A r2 j * A r1 j = A r1 j * A r2 j := Int.mul_comm _ _
          omega
        exact h1
      rw [hexp, hG, hg1, hg2, hg12]; omega
    rw [hpair 19 20 (by decide) (by decide) (by decide),
        hpair 21 22 (by decide) (by decide) (by decide),
        hpair 23 24 (by decide) (by decide) (by decide),
        hpair 25 26 (by decide) (by decide) (by decide)]
    rfl
  rw [hsum_eq_416] at h12_dvd
  rcases h12_dvd with ⟨k, hk⟩
  omega

end Hadamard51.PadicColumnObstruction

