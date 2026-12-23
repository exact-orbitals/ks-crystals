module

public import ThermalCrystals.LowerBoundOfTail
public import ThermalCrystals.OrientedWardIncrement

/-! Local averages of the electron density of the Gibbs states, their limits, and the lower bound
for the limit density. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal ContDiff
namespace ThermalCrystals.Interacting

/-- The continuous function on the primitive cell whose integral against a density is the average
of the density about `x` at scale `r`. -/
def densityAverageTest (Λ : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η)
    (x : Phys) {r : ℝ} (hr : 0 < r) : C(Cell,ℝ) :=
  ⟨fun θ => periodizedSmear Λ (dilatedProfile η r) (toCell (toCoord Λ x)-θ),
    by
      let s := (hη.dilate hr).toNeutral
      change Continuous ((periodizedSmear Λ s.profile) ∘ (fun θ : Cell => toCell (toCoord Λ x)-θ))
      apply (continuous_of_isSmoothCell (periodizedSmear_smooth Λ s.smooth s.compact)).comp
      fun_prop⟩

/-- Its integral against `d` is the convolution of the periodic lift of `d` with the mollifier,
evaluated at `x`. -/
theorem densityAverageTest_pair (Λ : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η)
    (x : Phys) {r : ℝ} (hr : 0 < r) {d : Cell → ℝ} (hd : Integrable d μcell) :
    (∫ θ, densityAverageTest Λ hη x hr θ * d θ ∂cellMeasure Λ) =
      ∫ y, dilatedProfile η r (x-y) * Λ.lift d y := by
  let q := toCell (toCoord Λ x)
  let s := (hη.dilate hr).toNeutral
  have e := periodized_probe_pair Λ s (F := fun θ => d (q-θ)) (hd.comp_sub_left q)
  change (∫ z, dilatedProfile η r z * d (q-toCell (toCoord Λ z))) =
    ∫ θ, periodizedSmear Λ s.profile θ * d (q-θ) ∂cellMeasure Λ at e
  rw [← integral_sub_left_eq_self (fun y => dilatedProfile η r (x-y) * Λ.lift d y) volume x]
  simp only [sub_sub_cancel]
  have sub (y : Phys) : Λ.lift d (x-y) = d (q-toCell (toCoord Λ y)) := by
    have h : toCoord Λ (x-y) = toCoord Λ x - toCoord Λ y := Matrix.mulVec_sub _ _ _
    change d (toCell (toCoord Λ (x-y))) = _
    rw [h]; rfl
  simp_rw [sub]
  rw [e, cellMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  change (∫ θ, periodizedSmear Λ s.profile (q-θ) * d θ ∂μcell) = _
  rw [← integral_sub_left_eq_self (fun θ => periodizedSmear Λ s.profile θ * d (q-θ)) μcell q]
  simp only [sub_sub_cancel]

/-- The local averages converge along a weakly convergent sequence of measures. -/
theorem local_average_tendsto (Λ : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η)
    {μ : ℕ → Measure Cell} {ν : Measure Cell}
    (weak : ∀ h : C(Cell,ℝ), Tendsto (fun j => ∫ θ, h θ ∂μ j) atTop (𝓝 (∫ θ, h θ ∂ν)))
    {d : C(Cell,ℝ)} (hd : ∀ θ, 0 ≤ d θ)
    (rep : ν = (cellMeasure Λ).withDensity (fun θ => ENNReal.ofReal (d θ)))
    (x : Phys) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => ∫ θ, densityAverageTest Λ hη x hr θ ∂μ j) atTop
      (𝓝 (∫ y, dilatedProfile η r (x-y) * Λ.lift d y)) := by
  let h := densityAverageTest Λ hη x hr
  have representation : (∫ θ, h θ ∂ν) = ∫ θ, h θ * d θ ∂cellMeasure Λ := by
    rw [rep, integral_withDensity_eq_integral_toReal_smul₀
      d.continuous.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hd _),smul_eq_mul,mul_comm]
  rw [← densityAverageTest_pair Λ hη x hr (d.continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)), ← representation]
  exact weak h

/-- Suppose that for every centre, scale `r < r₀` and energy `R ≥ 1` a fixed `p₀ > 0` is at most
`(A + B e^(βR/2))` times the square root of the local average plus `D R^(-1/4)`, for infinitely
many supercells. Then the limit density has an explicit positive lower bound at every point. -/
theorem floor_of_insertion_bounds (Λ : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η)
    {μ : ℕ → Measure Cell} {ν : Measure Cell}
    (weak : ∀ h : C(Cell,ℝ), Tendsto (fun j => ∫ θ, h θ ∂μ j) atTop (𝓝 (∫ θ, h θ ∂ν)))
    {d : C(Cell,ℝ)} (hd : ∀ θ, 0 ≤ d θ)
    (rep : ν = (cellMeasure Λ).withDensity (fun θ => ENNReal.ofReal (d θ)))
    {β p₀ A B D r₀ : ℝ} (hp : 0 < p₀) (hA : 0 ≤ A)
    (hB : 0 < B) (hD : 0 ≤ D) (hr₀ : 0 < r₀)
    (finite : ∀ x : Phys, ∀ (r : ℝ) (hr : r ∈ Ioo 0 r₀), ∀ R ≥ (1:ℝ),
      ∃ᶠ j in atTop, p₀ ≤ (A + B * Real.exp (β * R / 2)) *
        Real.sqrt (∫ θ, densityAverageTest Λ hη x hr.1 θ ∂μ j) +
        D * R ^ (-(1/4:ℝ))) :
    let R := max 1 ((4*D/p₀)^4)
    let m := ((p₀/2)/(A + B*Real.exp (β*R/2)))^2
    0 < m ∧ ∀ θ, m ≤ d θ := by
  intro R m
  let z (x : Phys) (r : ℝ) := ∫ y, dilatedProfile η r (x-y) * Λ.lift d y
  have bound (x : Phys) (r : ℝ) (hr : r ∈ Ioo 0 r₀) :
      0 < m ∧ m ≤ z x r := by
    apply floor_of_tail hp hA hB hD
    · exact integral_nonneg fun y => mul_nonneg ((hη.dilate hr.1).nonneg _) (hd _)
    · intro E hE
      have conv := (Real.continuous_sqrt.continuousAt.tendsto.comp
        (local_average_tendsto Λ hη weak hd rep x hr.1)).const_mul
          (A+B*Real.exp (β*E/2))
      exact ge_of_tendsto_of_frequently (conv.add_const (D*E^(-(1/4:ℝ)))) (finite x r hr E hE)
  exact ⟨(bound 0 (r₀/2) ⟨by linarith,by linarith⟩).1,
    floor_of_continuous_of_ae Λ d.continuous (ae_floor_of_mollified_floor Λ
      (show Integrable (⇑d) (cellMeasure Λ) from
        d.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hη hr₀
      (fun x r hr => (bound x r hr).2))⟩

end ThermalCrystals.Interacting
