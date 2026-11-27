/-
  Challenge.lean: Explicit Comparator / TCB signature check against `Hadamard51.Statements`.
  Verifies that every headline theorem in `Hadamard51` has the exact type declared in terms of
  the minimal TCB definitions in `Hadamard51.Statements` (ZERO internal imports).
-/
import Hadamard51

namespace Challenge

open Hadamard51

-- 1. Prime-Tower Squeeze & Ehlich/Barba/HoSi Bounds
theorem check_tower_c2_empty :
    ∀ m : Nat, ¬ (D1_kgrey < m * towerC2Base ∧ m * towerC2Base ≤ D_barba) :=
  Hadamard51.PrimeTowers.tower_c2_empty

theorem check_tower_c1_ehlich_classification :
    ∀ m : Nat, (D1_kgrey < m * towerC1Base ∧ m * towerC1Base ≤ D_ehlich) ↔ (246 ≤ m ∧ m ≤ 254) :=
  Hadamard51.PrimeTowers.tower_c1_ehlich_classification

theorem check_ehlich_s6_ub_cert :
    (D_ehlich * 2 ^ 50) ^ 2 ≤ ehlichGramDet [9, 9, 9, 8, 8, 8] ∧
    ehlichGramDet [9, 9, 9, 8, 8, 8] < ((D_ehlich + 1) * 2 ^ 50) ^ 2 :=
  Hadamard51.PrimeTowers.ehlich_s6_ub_cert

theorem check_barba_ub_cert :
    (D_barba * 2 ^ 50) ^ 2 ≤ barbaDetSq51 ∧
    barbaDetSq51 < ((D_barba + 1) * 2 ^ 50) ^ 2 :=
  Hadamard51.PrimeTowers.barba_ub_cert

theorem check_ehlich_E4_not_square : ¬ IsPerfectSquare (ehlichGramDet [13, 13, 13, 12]) :=
  Hadamard51.PrimeTowers.ehlich_E4_not_square

theorem check_ehlich_E5_not_square : ¬ IsPerfectSquare (ehlichGramDet [11, 10, 10, 10, 10]) :=
  Hadamard51.PrimeTowers.ehlich_E5_not_square

theorem check_ehlich_E6_not_square : ¬ IsPerfectSquare (ehlichGramDet [9, 9, 9, 8, 8, 8]) :=
  Hadamard51.PrimeTowers.ehlich_E6_not_square

theorem check_ehlich_E7_not_square : ¬ IsPerfectSquare (ehlichGramDet [8, 8, 7, 7, 7, 7, 7]) :=
  Hadamard51.PrimeTowers.ehlich_E7_not_square

theorem check_cw12_target1_not_square : ¬ IsPerfectSquare (ehlichGramDet [10, 9, 9, 9, 7, 7]) :=
  Hadamard51.PrimeTowers.cw12_target1_not_square

theorem check_cw12_target2_not_square : ¬ IsPerfectSquare (ehlichGramDet [13, 13, 10, 9, 6]) :=
  Hadamard51.PrimeTowers.cw12_target2_not_square

theorem check_cw12_target3_not_square : ¬ IsPerfectSquare (ehlichGramDet [16, 13, 12, 10]) :=
  Hadamard51.PrimeTowers.cw12_target3_not_square

theorem check_cw12_target4_not_square : ¬ IsPerfectSquare (ehlichGramDet [15, 13, 13, 10]) :=
  Hadamard51.PrimeTowers.cw12_target4_not_square

theorem check_hosi_psd_lt_incumbent : hosiPsdBound < (D1_kgrey * 2 ^ 50) ^ 2 :=
  Hadamard51.PrimeTowers.hosi_psd_lt_incumbent

-- 2. Universal Matrix & Hadamard Minor Rigidity Theorems
theorem check_comm_of_right_inv {n : Nat} (A C : Mat n n) (D : Int)
    (hD : D ≠ 0) (hAC : matMul A C = scaleI D) : matMul C A = scaleI D :=
  Hadamard51.LinearAlgebra.comm_of_right_inv A C D hD hAC

theorem check_column_adj_eq_det {n : Nat} (A G Adj : Mat n n) (D : Int)
    (hD : D ≠ 0) (hG : matMul A (matTranspose A) = G) (hAdj : matMul G Adj = scaleI D) :
    matMul (matTranspose A) (matMul Adj A) = scaleI D :=
  Hadamard51.LinearAlgebra.column_adj_eq_det A G Adj D hD hG hAdj

theorem check_skew_quadForm_zero {n : Nat} (S : Mat n n) (hS : IsSkewSym S) (v : Fin n → Int) :
    quadForm S v = 0 :=
  Hadamard51.LinearAlgebra.skew_quadForm_zero S hS v

theorem check_minor_no_improving_one_flip {n : Nat} (hn : 3 ≤ n)
    (H : Mat (n + 1) (n + 1)) (hH : IsHadamard H) (i j : Fin n) :
    - ((n + 1 : Nat) : Int) ≤ Hadamard51.HadamardMinorTrap.oneFlipNum H i j ∧
    Hadamard51.HadamardMinorTrap.oneFlipNum H i j ≤ ((n + 1 : Nat) : Int) :=
  Hadamard51.HadamardMinorTrap.minor_no_improving_one_flip hn H hH i j

theorem check_h52_minor_exact_counts (H : Mat 52 52) (hH : IsHadamard H) :
    let nNeu := sumFin (fun i : Fin 51 => sumFin (fun j : Fin 51 =>
      if Hadamard51.HadamardMinorTrap.oneFlipNum H i j = 52 then (1 : Int) else 0))
    let nDec := sumFin (fun i : Fin 51 => sumFin (fun j : Fin 51 =>
      if Hadamard51.HadamardMinorTrap.oneFlipNum H i j = 48 then (1 : Int) else 0))
    nNeu = 1275 ∧ nDec = 1326 :=
  Hadamard51.HadamardMinorTrap.h52_minor_exact_counts H hH

-- 3. All 5/5 `sq=True & HM=True` Non-Ehlich Perturbed-Clique Impossibility Proofs
theorem check_hit1_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit1 :=
  Hadamard51.PadicColumnObstruction.hit1_impossible

theorem check_hit2_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit2 :=
  Hadamard51.PadicColumnObstruction.hit2_impossible

theorem check_hit3_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit3 :=
  Hadamard51.PadicColumnObstruction.hit3_impossible

theorem check_hit4_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit4 :=
  Hadamard51.PadicColumnObstruction.hit4_impossible

theorem check_hit5_impossible :
    ¬ ∃ A : Mat 51 51, IsSignMat A ∧ matMul A (matTranspose A) = G_hit5 :=
  Hadamard51.PadicColumnObstruction.hit5_impossible

end Challenge
