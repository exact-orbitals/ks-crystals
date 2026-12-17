import ThermalCrystals.SharedCountCalibratedSelf

/-! # Self energy before spectral averaging -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Convolution ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate BlobBudget

/-- The calibrated self-energy envelope is pointwise, so the same constant
works for every normalized input density. -/
theorem level_self_energy (Λ : Lattice) {W : ℝ} (d : CalibratedData W) :
    ∃ Cs : ℝ → ℝ → ℝ, ∀ {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)
      (ν : Measure (SectorConfig w.D.N)) [IsProbabilityMeasure ν],
      Integrable w.trial.self ν ∧
      ∫ x, w.trial.self x ∂ν ≤ Cs w.D.A w.D.r * w.D.K^(3/2:ℝ) *
        (∫ x, (w.D.gate x)^2 ∂ν) := by
  obtain ⟨C, hC, ewald⟩ := torus_smear_potential_bounds Λ
  have hc : 0 ≤ blobSelfCoulomb d.u := integral_nonneg fun w =>
    mul_nonneg ((greenSmear_convolution_data d.hsm d.hsm).nonneg w) (inv_nonneg.mpr (norm_nonneg w))
  let P := ∫ s, collarProfile s
  have hP : 0 ≤ P := integral_nonneg fun s => (collarProfile_range s).1.le
  let Cs : ℝ → ℝ → ℝ := fun A r =>
    blobSelfCoulomb d.u/2*(2*A)^(1/6:ℝ)*(2:ℝ)^(5/6:ℝ)*(64*(1+A)*(1+P)/r) + A*C
  refine ⟨Cs, ?_⟩
  intro M β w ν _
  let D := w.D
  have bound : ∀ a, 0 < a → a + a ≤ greenInjectivityRadius w.D.S / 2 →
      -C ≤ calSelfPotential w.D.S w.D.B.green d.u a ∧
      calSelfPotential w.D.S w.D.B.green d.u a ≤ blobSelfCoulomb d.u / a + C := by
    intro a ha hsmall
    have hs := greenSmear_convolution_data (blobProfile_smear d.hsm ha 0) (blobProfile_smear d.hsm ha 0)
    obtain ⟨-, lo, hi⟩ := ewald D.l D.hl D.B.green D.B.green_eq (a+a) _ hs hsmall
    have e : calProfile d.u a = blobProfile d.u a 0 := by simp [calProfile, ha]
    refine ⟨?_, ?_⟩
    · rw [calSelfPotential, e]; exact lo
    · rw [calSelfPotential, e, ← blobSelfCoulomb_scale d.u ha 0]; exact hi
  have hA := D.hA
  have hK : 4 ≤ D.K := D.hK
  have hr := D.hr
  have K32 : 0 ≤ D.K^(3/2:ℝ) := Real.rpow_nonneg (by linarith) _
  have Cs0 : 0 ≤ Cs D.A D.r := by
    have : 0 ≤ (2*D.A)^(1/6:ℝ) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ (2:ℝ)^(5/6:ℝ) := Real.rpow_nonneg (by norm_num) _
    simp only [Cs]; positivity
  have meas : Measurable w.trial.self := w.measurable_self
  -- pointwise bounds
  have g1 (x : SectorConfig D.N) : (D.gate x)^2 ≤ 1 := by
    have := D.gate_le x
    nlinarith [abs_le.mp this, sq_abs (D.gate x)]
  have pw (x : SectorConfig D.N) : w.trial.self x ≤ (D.gate x)^2 * (Cs D.A D.r * D.K^(3/2:ℝ)) ∧
      |w.trial.self x| ≤ D.A*D.K*C + Cs D.A D.r * D.K^(3/2:ℝ) := by
    have AKC : 0 ≤ D.A*D.K*C := mul_nonneg (mul_nonneg hA.le (by linarith)) hC
    have tot : 0 ≤ D.A*D.K*C + Cs D.A D.r * D.K^(3/2:ℝ) := add_nonneg AKC (mul_nonneg Cs0 K32)
    by_cases hx : D.gate x = 0
    · have e : w.trial.self x = 0 := by simp [ReplacementTrial.self]; exact Or.inl hx
      refine ⟨by rw [e, hx]; simp, by rw [e, abs_zero]; exact tot⟩
    obtain ⟨lo, hi⟩ := calibrated_self_pointwise w hC bound hc x hx
    have q0 := sq_nonneg (D.gate x)
    have q1 := g1 x
    simp only [ReplacementTrial.self]
    set Bx := blobSelfEnergy M D.l D.hl D.B.green (D.inside x) (w.trial.profile x)
    change Bx ≤ Cs D.A D.r * D.K^(3/2:ℝ) at hi
    change -(D.A*D.K*C) ≤ Bx at lo
    refine ⟨mul_le_mul_of_nonneg_left hi q0, ?_⟩
    rw [abs_le]
    have u1 := mul_le_mul_of_nonneg_left hi q0
    have u2 := mul_le_mul_of_nonneg_left lo q0
    have u3 := mul_le_mul_of_nonneg_right q1 (mul_nonneg Cs0 K32)
    have u4 := mul_le_mul_of_nonneg_right q1 AKC
    constructor <;> nlinarith
  have ig : Integrable (fun x => (D.gate x)^2) ν :=
    Integrable.of_bound (D.gate.continuous.measurable.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact g1 x)
  have iS : Integrable w.trial.self ν :=
    Integrable.of_bound meas.aestronglyMeasurable _ (ae_of_all _ fun x => (pw x).2)
  refine ⟨iS, ?_⟩
  calc (∫ x, w.trial.self x ∂ν) ≤ ∫ x, (D.gate x)^2 * (Cs D.A D.r * D.K^(3/2:ℝ)) ∂ν :=
        integral_mono iS (ig.mul_const _) fun x => (pw x).1
    _ = Cs D.A D.r * D.K^(3/2:ℝ) * (∫ x, (D.gate x)^2 ∂ν) := by
        rw [integral_mul_const, mul_comm]

end ThermalCrystals.Ground
