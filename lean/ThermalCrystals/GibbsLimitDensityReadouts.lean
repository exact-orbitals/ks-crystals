import ThermalCrystals.GibbsSignedWardModes
import ThermalCrystals.WardMassBound
import ThermalCrystals.SpectatorTailReadout
import ThermalCrystals.OrientedWardIncrement

/-! Physical-volume readouts of the folded Gibbs measure at fixed center and scale. -/
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal ContDiff
namespace ThermalCrystals.PhysicalBoundary

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

private def scaledSmear {η : Phys → ℝ} (hη : FloorMollifier η) {r : ℝ} (hr : 0 < r) :
    NeutralSmear where
  profile := floorMollifierAt η r
  smooth := by
    have smoothScale : ContDiff ℝ ∞ (fun u : Phys => r⁻¹ • u) := by fun_prop
    exact contDiff_const.mul (hη.smooth.comp smoothScale)
  compact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Phys) r) (by
    intro u hu
    have h := hη.supportAtScale hr 0
    have hm : -u ∈ Function.support (fun y => floorMollifierAt η r (0-y)) := by
      simpa only [Function.mem_support, zero_sub, neg_neg] using hu
    simpa using (ball_subset_closedBall (h hm)))
  nonneg := hη.nonnegAtScale hr
  radial := by
    intro u v e
    change (r^3)⁻¹ * η (r⁻¹ • u) = (r^3)⁻¹ * η (r⁻¹ • v)
    exact congrArg ((r^3)⁻¹ * ·) (hη.radial (r⁻¹ • u) (r⁻¹ • v) (by simp only [norm_smul,e]))
  mass := by simpa only [zero_sub,integral_neg_eq_self] using hη.massAtScale hr (0:Phys)

/-- A continuous primitive-cell test for a physical, unit-mass local readout.
The state is folded before the test is evaluated. -/
def densityReadoutTest (Λ : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η)
    (x : Phys) {r : ℝ} (hr : 0 < r) : C(Cell,ℝ) :=
  ⟨fun θ => periodizedSmear Λ (floorMollifierAt η r) (toCell (toCoord Λ x)-θ),
    by
      let s := scaledSmear hη hr
      change Continuous ((periodizedSmear Λ s.profile) ∘ (fun θ : Cell => toCell (toCoord Λ x)-θ))
      apply (continuous_of_isSmoothCell (periodizedSmear_smooth Λ s.smooth s.compact)).comp
      fun_prop⟩

/-- Unfolding the continuous torus test recovers the Euclidean mollifier at x.
Physical cell measure carries the full lattice-volume factor. -/
theorem densityReadoutTest_pair (Λ : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η)
    (x : Phys) {r : ℝ} (hr : 0 < r) {d : Cell → ℝ} (hd : Integrable d μcell) :
    (∫ θ, densityReadoutTest Λ hη x hr θ * d θ ∂cellMeasure Λ) =
      ∫ y, floorMollifierAt η r (x-y) * Λ.lift d y := by
  let q := toCell (toCoord Λ x)
  let s := scaledSmear hη hr
  have e := periodized_probe_pair Λ s (F := fun θ => d (q-θ)) (hd.comp_sub_left q)
  change (∫ z, floorMollifierAt η r z * d (q-toCell (toCoord Λ z))) =
    ∫ θ, periodizedSmear Λ s.profile θ * d (q-θ) ∂cellMeasure Λ at e
  rw [← integral_sub_left_eq_self (fun y => floorMollifierAt η r (x-y) * Λ.lift d y) volume x]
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

/-- This local density observable averages all physical tags in the joint
canonical law with the inverse number of primitive cells. -/
theorem GibbsCell.densityReadout_eq_tag_sum {Λ : Lattice} {M : NeutralMotif Λ}
    {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl)
    {η : Phys → ℝ} (hη : FloorMollifier η) (x : Phys) {r : ℝ} (hr : 0 < r) :
    (∫ θ, densityReadoutTest Λ hη x hr θ ∂B.primitiveMeasure) =
      ((l:ℝ)^3)⁻¹ * ∑ i : Fin (M.q*l^3), ∫ q,
        densityReadoutTest Λ hη x hr (l • (q i).1) ∂B.configurationLaw := by
  let h := densityReadoutTest Λ hη x hr
  rw [GibbsCell.primitiveMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_finsetSum_measure, smul_eq_mul]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hm : Measurable (fun q : SectorConfig (M.q*l^3) => l • (q i).1) := by fun_prop
    exact integral_map hm.aemeasurable h.continuous.aestronglyMeasurable
  · intro i _
    exact h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Each fixed physical probe converges along the specified measure limit. -/
theorem physical_readout_tendsto (Λ : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η)
    {μ : ℕ → Measure Cell} {ν : Measure Cell}
    (weak : ∀ h : C(Cell,ℝ), Tendsto (fun j => ∫ θ, h θ ∂μ j) atTop (𝓝 (∫ θ, h θ ∂ν)))
    {d : C(Cell,ℝ)} (hd : ∀ θ, 0 ≤ d θ)
    (rep : ν = (cellMeasure Λ).withDensity (fun θ => ENNReal.ofReal (d θ)))
    (x : Phys) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => ∫ θ, densityReadoutTest Λ hη x hr θ ∂μ j) atTop
      (𝓝 (∫ y, floorMollifierAt η r (x-y) * Λ.lift d y)) := by
  let h := densityReadoutTest Λ hη x hr
  have representation : (∫ θ, h θ ∂ν) = ∫ θ, h θ * d θ ∂cellMeasure Λ := by
    rw [rep, integral_withDensity_eq_integral_toReal_smul₀
      d.continuous.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hd _),smul_eq_mul,mul_comm]
  rw [← densityReadoutTest_pair Λ hη x hr (d.continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)), ← representation]
  exact weak h

/-- The good finite indices can depend on the center, the spatial scale, and
the energy cutoff. The lower bound applies at every point of this particular
continuous density, including at a nuclear site. -/
theorem spectator_floor_of_weak_readouts (Λ : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η)
    {μ : ℕ → Measure Cell} {ν : Measure Cell}
    (weak : ∀ h : C(Cell,ℝ), Tendsto (fun j => ∫ θ, h θ ∂μ j) atTop (𝓝 (∫ θ, h θ ∂ν)))
    {d : C(Cell,ℝ)} (hd : ∀ θ, 0 ≤ d θ)
    (rep : ν = (cellMeasure Λ).withDensity (fun θ => ENNReal.ofReal (d θ)))
    {β p₀ A B D r₀ : ℝ} (hβ : 0 < β) (hp : 0 < p₀) (hA : 0 ≤ A)
    (hB : 0 < B) (hD : 0 ≤ D) (hr₀ : 0 < r₀)
    (finite : ∀ x : Phys, ∀ (r : ℝ) (hr : r ∈ Ioo 0 r₀), ∀ R ≥ (1:ℝ),
      ∃ᶠ j in atTop, p₀ ≤ (A + B * Real.exp (β * R / 2)) *
        Real.sqrt (∫ θ, densityReadoutTest Λ hη x hr.1 θ ∂μ j) +
        D * R ^ (-(1/4:ℝ))) :
    let R := max 1 ((4*D/p₀)^4)
    let m := ((p₀/2)/(A + B*Real.exp (β*R/2)))^2
    0 < m ∧ ∀ θ, m ≤ d θ := by
  intro R m
  let z (x : Phys) (r : ℝ) := ∫ y, floorMollifierAt η r (x-y) * Λ.lift d y
  have bound (x : Phys) (r : ℝ) (hr : r ∈ Ioo 0 r₀) :
      0 < m ∧ m ≤ z x r := by
    apply floor_from_readout hp hβ hA hB hD
    · exact integral_nonneg fun y => mul_nonneg (hη.nonnegAtScale hr.1 _) (hd _)
    · intro E hE
      have conv := (Real.continuous_sqrt.continuousAt.tendsto.comp
        (physical_readout_tendsto Λ hη weak hd rep x hr.1)).const_mul
          (A+B*Real.exp (β*E/2))
      exact ge_of_tendsto_of_frequently (conv.add_const (D*E^(-(1/4:ℝ)))) (finite x r hr E hE)
  exact ⟨(bound 0 (r₀/2) ⟨by linarith,by linarith⟩).1,
    floor_of_continuous_of_ae Λ d.continuous (ae_floor_of_mollified_floor Λ
      (show Integrable (⇑d) (cellMeasure Λ) from
        d.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hη hr₀
      (fun x r hr => (bound x r hr).2))⟩

/-- The large-volume spectator inequality is required separately for each
fixed physical probe and energy cutoff. Its size threshold can vary with both. -/
def EventualSpectatorReadouts (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∃ (η : Phys → ℝ) (hη : FloorMollifier η) (p₀ A B D r₀ : ℝ),
    0 < p₀ ∧ 0 ≤ A ∧ 0 < B ∧ 0 ≤ D ∧ 0 < r₀ ∧
    ∀ x : Phys, ∀ (r : ℝ) (hr : r ∈ Ioo 0 r₀), ∀ R ≥ (1:ℝ),
      ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (state : GibbsCell M β l hl),
        p₀ ≤ (A + B*Real.exp (β*R/2)) *
          Real.sqrt (∫ θ, densityReadoutTest Λ hη x hr.1 θ ∂state.primitiveMeasure) +
          D*R^(-(1/4:ℝ))

end ThermalCrystals.PhysicalBoundary
