import ThermalCrystals.LocalWeightedWindowKets

/-! # Trace of a complete conditional window mixture on a measurable event -/
noncomputable section
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
variable {N n m : ℕ}

/-- Sum the actual alternating sector operators over a countable outcome bank.
The trace charges exactly the old exterior slices of the accepted event.
This applies even if the accepted old state or its complement has zero mass. -/
theorem window_event_operator_in {J : Type} [Countable J] (S : Lattice)
    (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell) (hU : MeasurableSet U)
    {V : Submodule ℂ (SpaceSpinL2 S N)} (hV : IsPreparationSector V)
    (v : SpaceSpinL2 S N) (hv : v ∈ V)
    (E : Set (SectorConfig n)) (hE : MeasurableSet E)
    (p : J → SectorConfig n → ℝ) (mp : ∀ j, Measurable (p j))
    (range : ∀ j y, p j y ∈ Icc (0:ℝ) 1)
    (mass : ∀ y, HasSum (fun j => p j y) (E.indicator (fun _ => (1:ℝ)) y))
    (f : J → SectorConfig n → Fin n → C(Cell,ℝ))
    (mf : ∀ j i, Measurable (fun z : SectorConfig n × Cell => f j z.1 i z.2))
    (orth : ∀ j y, 0<p j y → ∀ i i', (∫ θ, f j y i θ*f j y i' θ ∂cellMeasure S) = if i=i' then 1 else 0)
    (supp : ∀ j y, 0<p j y → ∀ i θ, θ ∉ U → f j y i θ=0) :
    let μ := fermionConfigMeasure S n
    let ν := fermionConfigMeasure S m
    let w := fun j y => preparedKet S (weightedWindowExtension S e U v (p j) (f j) y)
    let A := fun j => ensembleOperator μ (w j)
    let T := ∑' j, A j
    let mult := (Fintype.card (Equiv.Perm (Fin N)):ℝ)/(chamberStabilizer (insideLabels e)).card
    HasSum A T ∧ T.IsPositive ∧ (∀ z, T z ∈ V) ∧
      ∀ {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ (SpaceSpinL2 S N)),
        HasSum (fun j => (inner ℂ (b j) (T (b j))).re)
          (∫ y in E, mult*∫ z, ‖chamberColumn S e U v y z‖^2 ∂ν ∂μ) := by
  classical
  intro μ ν w A T mult
  let b := fun y => mult*∫ z, ‖chamberColumn S e U v y z‖^2 ∂ν
  have ib : Integrable b μ := ((memLp_two_iff_integrable_sq_norm
    (measurable_chamberColumn S e U hU v).aestronglyMeasurable).1
    (chamberColumn_memLp S e U hU v)).integral_prod_left.const_mul mult
  have nb (y) : 0 ≤ b y := mul_nonneg (by dsimp [mult]; positivity)
    (integral_nonneg fun _ => sq_nonneg _)
  let g := fun j y => p j y * b y
  have row (y) : HasSum (fun j => g j y) (E.indicator b y) := by
    convert (mass y).mul_right (b y) using 1
    by_cases mem : y ∈ E <;> simp [mem]
  have totals := hasSum_integral_of_dominated_convergence g
    (fun j => (mp j).aestronglyMeasurable.mul ib.aestronglyMeasurable)
    (fun j => ae_of_all μ fun y => le_of_eq (Real.norm_of_nonneg (mul_nonneg (range j y).1 (nb y))))
    (ae_of_all μ fun y => (row y).summable)
    ((ib.indicator hE).congr (ae_of_all μ fun y => (row y).tsum_eq.symm))
    (ae_of_all μ row)
  rw [integral_indicator hE] at totals
  have dat j := weightedWindowKet_data_in S e U hU hV v hv (p j) (mp j) (range j) (f j) (mf j) (orth j) (supp j)
  have prop j := weightedWindow_outcome_operator_in S e U hU hV v hv (p j) (mp j) (range j) (f j) (mf j) (orth j) (supp j)
  apply positive_ensemble_sum A (fun j => ∫ y, g j y ∂μ) _ totals (fun j => (prop j).1)
    V hV.isClosed (fun j => (prop j).2.1) (fun basis j => (prop j).2.2 basis)
  intro j
  have h := norm_integral_le_integral_norm (μ:=μ) fun y => rankOne ℂ (w j y) (w j y)
  simp only [norm_rankOne,← pow_two] at h
  apply h.trans_eq
  exact integral_congr_ae ((dat j).2.2.mono fun _ hy => hy.2.2)

end ThermalCrystals.PhysicalBoundary
