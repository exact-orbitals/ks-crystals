import ThermalCrystals.Ground.PhysicalConormalFamily

/-! # Physical complex pairings on the normalized supported conormal chart -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
open private reference_pair_real_smul from ThermalCrystals.Ground.PhysicalConormalTransverseMove
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "S" => Λ.supercell l hl
local notation "μ" => (volume : Measure Phys)

/-- Scaling the Hilbert evaluation by √α identifies α times the full reference
matrix element with the actual shifted physical form on the two evaluated columns. -/
theorem conormal_reference_pair {α : ℝ} (ha : 0≤α) (u v : Q.Carrier) (x y : Phys) :
    α • referenceChartPair Q u v (x,y) =
      Γ.twoHoleShiftedFormPair hN gr X Y C x y (conormalEvaluation Q α u) (conormalEvaluation Q α v) := by
  have eq := reference_pair_real_smul (Q:=Q) (Real.sqrt α) (Real.sqrt α) u v (x,y)
  rw [Real.mul_self_sqrt ha] at eq
  apply eq.symm.trans
  change Γ.twoHoleShiftedFormPair hN gr X Y C x y (Q.evaluation (Real.sqrt α • u)) (Q.evaluation (Real.sqrt α • v)) = _
  rw [Q.evaluation.map_smul_of_tower,Q.evaluation.map_smul_of_tower]
  rfl

/-- As an ordinary integral over all y, the supported form still pairs the actual
original decaying columns. The equality holds on every physical x, even before any
absolute convergence or x-derivative estimate is invoked. -/
theorem conormal_reference_integral {α : ℝ} (ha : 0≤α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (u v : supported Q.Carrier mY) (x : Phys) :
    α • (∫ y in Y₀, referenceChartPair Q (u.val y) (v.val y) (x,y)) =
      ∫ y, Γ.twoHoleShiftedFormPair hN gr X Y C x y (conormalEvaluation Q α (u.val y)) (conormalEvaluation Q α (v.val y)) := by
  let f : Phys → ℂ := fun y => Γ.twoHoleShiftedFormPair hN gr X Y C x y
    (conormalEvaluation Q α (u.val y)) (conormalEvaluation Q α (v.val y))
  have off : ∀ᵐ y ∂μ, y∉Y₀ → f y=0 := by
    filter_upwards [(mem_supported_iff mY u.val).mp u.property] with y hu hy
    change Γ.twoHoleShiftedFormPair hN gr X Y C x y (conormalEvaluation Q α (u.val y)) (conormalEvaluation Q α (v.val y))=0
    rw [←conormal_reference_pair Q ha,hu hy]
    have z := reference_pair_real_smul (Q:=Q) 0 1 (0:Q.Carrier) (v.val y) (x,y)
    simp only [zero_smul,one_smul,zero_mul] at z
    rw [z,smul_zero]
  let h := fun y : Phys => α • referenceChartPair Q (u.val y) (v.val y) (x,y)
  have eq : h=f := funext fun y => conormal_reference_pair Q ha (u.val y) (v.val y) x y
  calc
    _ = ∫ y in Y₀, h y := (integral_smul ..).symm
    _ = ∫ y, Y₀.indicator f y := eq ▸ (integral_indicator mY).symm
    _ = ∫ y, f y := by
      apply integral_congr_ae
      filter_upwards [off] with y hy
      by_cases mem : y∈Y₀
      · exact indicator_of_mem mem f
      · exact (indicator_of_notMem mem f).trans (hy mem).symm

end ThermalCrystals.Ground.GroundCell
