/-
  AuditAxioms.lean: Machine-checkable axiom audit for EVERY headline theorem in Hadamard51.
  Every theorem must depend ONLY on standard Lean 4 axioms (subset of [propext, Classical.choice, Quot.sound]):
  ZERO sorryAx, ZERO native_decide, ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler!
-/
import Hadamard51
import Challenge

#print axioms Hadamard51.PrimeTowers.tower_c2_empty
#print axioms Hadamard51.PrimeTowers.tower_c1_ehlich_classification
#print axioms Hadamard51.PrimeTowers.ehlich_s6_ub_cert
#print axioms Hadamard51.PrimeTowers.barba_ub_cert
#print axioms Hadamard51.PrimeTowers.ehlich_E4_not_square
#print axioms Hadamard51.PrimeTowers.ehlich_E5_not_square
#print axioms Hadamard51.PrimeTowers.ehlich_E6_not_square
#print axioms Hadamard51.PrimeTowers.ehlich_E7_not_square
#print axioms Hadamard51.PrimeTowers.cw12_target1_not_square
#print axioms Hadamard51.PrimeTowers.cw12_target2_not_square
#print axioms Hadamard51.PrimeTowers.cw12_target3_not_square
#print axioms Hadamard51.PrimeTowers.cw12_target4_not_square
#print axioms Hadamard51.PrimeTowers.hosi_psd_lt_incumbent
#print axioms Hadamard51.LinearAlgebra.comm_of_right_inv
#print axioms Hadamard51.LinearAlgebra.column_adj_eq_det
#print axioms Hadamard51.LinearAlgebra.skew_quadForm_zero
#print axioms Hadamard51.HadamardMinorTrap.hadamard_cols_orthogonal
#print axioms Hadamard51.HadamardMinorTrap.minor_scaled_inv_right
#print axioms Hadamard51.HadamardMinorTrap.minor_scaled_inv_left
#print axioms Hadamard51.HadamardMinorTrap.minor_one_flip_factor_values
#print axioms Hadamard51.HadamardMinorTrap.minor_no_improving_one_flip
#print axioms Hadamard51.HadamardMinorTrap.minor_exact_flip_sum
#print axioms Hadamard51.HadamardMinorTrap.h52_minor_exact_counts
#print axioms Hadamard51.PadicColumnObstruction.hit1_impossible
#print axioms Hadamard51.PadicColumnObstruction.hit2_impossible
#print axioms Hadamard51.PadicColumnObstruction.hit3_impossible
#print axioms Hadamard51.PadicColumnObstruction.hit4_impossible
#print axioms Hadamard51.PadicColumnObstruction.hit5_impossible
