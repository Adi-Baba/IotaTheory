import Chowla

/-! Run with lake env lean Audit.lean after lake build.
Check hypotheses separately from kernel axioms. -/

#print Chowla.TwoPointChowla
#print Chowla.HasDiscreteIota
#print Chowla.Paper11.BandLower
#print Chowla.DivisorFamily.varianceBudget
#print Chowla.Paper11.OnBoxes
#print Chowla.Paper11.MajorEstimate
#print Chowla.Paper11.MinorEstimate
#print Chowla.Paper11.arcKernel
#print Chowla.Paper11.arcSum
#print Chowla.Paper11.BoxEstimate
#print Chowla.Paper11.ExtractedEstimate
#print Chowla.Paper11.UniformRows
#print Chowla.Paper11.rowMass
#check Chowla.twoPointChowla_of_estimates
#check Chowla.twoPointChowla_of_budget
#check Chowla.Paper11.twoPointChowla

#check Chowla.Paper11.twoPointChowla_of_extracted
#check Chowla.Paper11.twoPointChowla_of_boxes
#check Chowla.Paper11.twoPointChowla_of_comparison
#check Chowla.Paper11.twoPointChowla_of_arcs
#print axioms Chowla.Paper11.twoPointChowla_of_arcs
#print axioms Chowla.Paper11.eventual_arc_separation
#print axioms Chowla.Paper11.delta_scaled
#print axioms Chowla.Paper11.delta_swap
#print axioms Chowla.Paper11.delta_off_lattice
#print axioms Chowla.Paper11.arcKernel_controlled
#print axioms Chowla.Paper11.small_correction
#print axioms Chowla.Paper11.extracted_of_boxes
#print axioms Chowla.Paper11.cofactor_of_extracted
#print axioms Chowla.Extraction.variance_error
#print axioms Chowla.Paper11.twoPointChowla
#print axioms Chowla.Paper11.bandLower
#print axioms Chowla.Paper11.band_mass_bounds
#check Chowla.Paper11.budget_tendsTo_zero
#print axioms Chowla.Paper11.budget_tendsTo_zero
#print axioms Chowla.Paper11.family_overlap
#print axioms Chowla.DivisorFamily.variance_bound
#print axioms Chowla.Extraction.replacement_sq
#print axioms Chowla.Root.line_probability
#print axioms Chowla.Path.prescribed_lines
#print axioms Chowla.Operator.split_energy
#print axioms Chowla.Operator.weighted_schur
#print axioms Chowla.Operator.restricted_trace
#print axioms Chowla.Analysis.major_energy_split
#print axioms Chowla.Analysis.compare_square

-- Inspect every declaration in the imported Chowla modules, including
-- helpers that do not yet feed into the conditional theorem.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Chowla).isPrefixOf name then
      modules := modules + 1
      for decl in data.constNames do
        let axs ← collectAxioms decl
        for ax in axs do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {decl}"
        checked := checked + 1
  if checked == 0 then throwError "No project declarations were inspected"
  logInfo m!"Audited {checked} declarations from {modules} project modules."
