import AllSpin

/-!
# AllSpin.Audit — Manuscript Readback & Axiom Audit Entrypoint (L4 FULL CANDIDATE)

Independent audit entry checking actual elaborated types and `#print axioms` for:
1. Complete unconditional physical Theorem 1 (`theorem1_physical`, necessity + sufficiency for all
   five families I–V on `V_S^{\otimes 3}`, all `n = 2S ≥ 1`);
2. Physical representation bridges & external dependency closures (`R01`, `E01-XXX`, `E01-V`);
3. Appendix B & Hokkyo `arXiv:2508.20713v5` (`E02-Hboost`: `endpoint_comm_injective_left/right`,
   `two_site_constraint_physical`, `hokkyo_theorem1_physical`, `hokkyo_corollary2_physical`);
4. Corollary 2 & Hokkyo `arXiv:2501.18400v3` (`E02-Htest`: `hokkyo_prop12_descent_step`,
   `hokkyo_descent_to_range3`, `ring_conserved_charge_implies_inFiveFamilies`,
   `corollary2_physical_ring`, `infinite_conserved_charge_implies_inFiveFamilies`,
   `corollary2_physical_infinite`).
-/

open AllSpin

-- 1. Unconditional Physical Theorem 1 (All 5 Families I-V, all n >= 1)
#check @AllSpin.theorem1_physical
#print axioms AllSpin.theorem1_physical

#check @AllSpin.theorem1_physical_necessity
#print axioms AllSpin.theorem1_physical_necessity

#check @AllSpin.theorem1_physical_sufficiency_I_to_IV
#print axioms AllSpin.theorem1_physical_sufficiency_I_to_IV

#check @AllSpin.physicalRC_familyV
#print axioms AllSpin.physicalRC_familyV

-- 2. Physical Bridges & External Dependency Closures (R01, E01-XXX, E01-V)
#check @AllSpin.F_phys_eq_recouplingF
#print axioms AllSpin.F_phys_eq_recouplingF

#check @AllSpin.hXXX_res_physical
#print axioms AllSpin.hXXX_res_physical

#check @AllSpin.R_xxx_ybe_pos
#print axioms AllSpin.R_xxx_ybe_pos

#check @AllSpin.physicalRC_familyIII
#print axioms AllSpin.physicalRC_familyIII

#check @AllSpin.F_n4_J1_phys_diag
#print axioms AllSpin.F_n4_J1_phys_diag

#check @AllSpin.physicalSpinRecouplingData
#print axioms AllSpin.physicalSpinRecouplingData

-- 3. Appendix B & E02-Hboost (arXiv:2508.20713v5 Thm 1, Cor 2, Prop 10)
#check @AllSpin.endpoint_comm_injective_left
#print axioms AllSpin.endpoint_comm_injective_left

#check @AllSpin.endpoint_comm_injective_right
#print axioms AllSpin.endpoint_comm_injective_right

#check @AllSpin.two_site_constraint_physical
#print axioms AllSpin.two_site_constraint_physical

#check @AllSpin.hokkyo_theorem1_physical
#print axioms AllSpin.hokkyo_theorem1_physical

#check @AllSpin.hokkyo_corollary2_physical
#print axioms AllSpin.hokkyo_corollary2_physical

-- 4. Corollary 2 & E02-Htest (arXiv:2501.18400v3 Thms 1-3: Periodic Rings & Infinite Chain Z)
#check @AllSpin.hokkyo_prop12_descent_step
#print axioms AllSpin.hokkyo_prop12_descent_step

#check @AllSpin.hokkyo_descent_to_range3
#print axioms AllSpin.hokkyo_descent_to_range3

#check @AllSpin.ring_conserved_charge_implies_inFiveFamilies
#print axioms AllSpin.ring_conserved_charge_implies_inFiveFamilies

#check @AllSpin.corollary2_physical_ring
#print axioms AllSpin.corollary2_physical_ring

#check @AllSpin.infinite_conserved_charge_implies_inFiveFamilies
#print axioms AllSpin.infinite_conserved_charge_implies_inFiveFamilies

#check @AllSpin.corollary2_physical_infinite
#print axioms AllSpin.corollary2_physical_infinite

-- 5. Operator-Level Theorem 1 & Literal Exact-Range Corollary 2 (D1 & D2 Closures)
#check @AllSpin.su2_invariant2_hermitian_spectral_decomp
#print axioms AllSpin.su2_invariant2_hermitian_spectral_decomp

#check @AllSpin.theorem1_physical_operator
#print axioms AllSpin.theorem1_physical_operator

#check @AllSpin.ring_canonical_decomp
#print axioms AllSpin.ring_canonical_decomp

#check @AllSpin.corollary2_physical_ring_operator
#print axioms AllSpin.corollary2_physical_ring_operator

#check @AllSpin.corollary2_physical_infinite_operator
#print axioms AllSpin.corollary2_physical_infinite_operator
