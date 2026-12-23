module

public import ThermalCrystals.Ground.GaussianHilbertFiniteHarmonic
public import ThermalCrystals.Ground.GaussianHilbertWeakProjection
public import ThermalCrystals.Ground.ScaledColumnSharpEnergy
public import ThermalCrystals.Ground.LimitGaussianMass

/-! A finite list of annular harmonic tests detects a uniformly positive projection of the rescaled
column onto degrees at most the integer part of the limit frequency. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace ThermalCrystals.Ground

open Interacting


/-- A square integrable field for the Gaussian measure is locally integrable. -/
theorem locallyIntegrable_of_memLp_gaussian {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : Phys → H} (hF : MemLp F 2 degreeGaussianMeasure) : LocallyIntegrable F volume := by
  have := degreeGaussianMeasure_finite
  have h := gaussianHilbertPairing_integrable_to_volume (memLp_const (1 : ℝ)) hF
  have hc : Continuous fun x : Phys => Real.exp (‖x‖ ^ 2 / 2) := by fun_prop
  have h' := (locallyIntegrableOn_univ.2 h.locallyIntegrable).continuousOn_smul
    isOpen_univ.isLocallyClosed hc.continuousOn
  refine (locallyIntegrableOn_univ.1 h').congr (ae_of_all _ fun x => ?_)
  simp only [mul_one, smul_smul, ← Real.exp_add]
  rw [show ‖x‖ ^ 2 / 2 + -‖x‖ ^ 2 / 2 = 0 by ring, Real.exp_zero, one_smul]

private theorem norm_integral_real_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : Phys → ℝ) (F : Phys → H) {A B D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (h : A * B = D) :
    ‖∫ x, f x • ((A : ℂ) • F x)‖ * B = ‖(D : ℂ) • ∫ x, ((f x : ℝ) : ℂ) • F x‖ := by
  simp only [Complex.coe_smul, smul_comm (_ : ℝ) A, integral_smul, norm_smul,
    Real.norm_of_nonneg hA, Real.norm_of_nonneg hD]
  rw [← h]
  ring

variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- The Dirichlet energy of the rescaled column is eventually below every number above the limit
frequency, at every small fixed radius. -/
theorem scaledColumn_energy_lt
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ)
    (G : GroundSequence M) (hanc : G.Anchored c (ρ / 96)) {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) {q : ℝ} (hq : ℓ < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      (∑ k, ∫ x : Phys, ‖(G.ensemble j).scaledColumnGradient c s k x‖ ^ 2
        ∂degreeGaussianMeasure) < q := by
  obtain ⟨C, hC, r₁, hr₁, hev⟩ :=
    GroundSequence.scaledColumn_gaussianEnergy_le_freq_linear c ρ hρ hsep G hanc
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun s => frequency (densityGaussMass Λ n c) s + C * s) (𝓝[>] 0) (𝓝 ℓ) := by
    simpa using hℓ.add (hid.const_mul C)
  filter_upwards [hlim.eventually_lt_const hq, Ioo_mem_nhdsGT hr₁] with s hs hsr
  have hfreq := tendsto_freq G c (limit_density_continuous hn) hn hsr.1
    ((div_pos_iff_of_pos_right (pow_pos hsr.1 _)).mp
      (limitMassQuotient_pos c ρ hρ hsep G hanc hn 0 s hsr.1))
  filter_upwards [hev, (hfreq.add_const (C * s)).eventually_lt_const hs] with j hj hj'
  exact (hj s hsr.1 hsr.2.le).trans_lt hj'

/-- The pairing of a real annular test with the rescaled column is a power of the radius times the
annular moment. -/
theorem norm_integral_annularTest_scaledColumn (G : GroundSequence M) (c : Phys) (j d : ℕ)
    (η : ℝ → ℝ) (a : Fin (2 * d + 1)) {s : ℝ} (hs : 0 < s) :
    ‖∫ x : Phys, (η ‖x‖ * sphHarm d a (‖x‖⁻¹ • x)) • (G.ensemble j).scaledColumn c s x‖ *
        Real.sqrt (G.massQuotient c d j s) = ‖G.annularMoment c d η j a s‖ := by
  have hm := G.mass_pos c j hs
  have hscale : Real.sqrt (s ^ 3 / G.mass c j s) * Real.sqrt (G.massQuotient c d j s) =
      (s ^ d)⁻¹ := by
    rw [← Real.sqrt_mul (by positivity), GroundSequence.massQuotient,
      show s ^ 3 / G.mass c j s * (G.mass c j s / s ^ (3 + 2 * d)) = ((s ^ d)⁻¹) ^ 2 by
        field_simp; ring, Real.sqrt_sq (by positivity)]
  exact norm_integral_real_smul _ (fun x => (G.ensemble j).chartColumn c (s • x))
    (Real.sqrt_nonneg _) (by positivity) hscale

/-- **A finite list detects a low degree.** For the limit frequency `ℓ` at a centre `c` there are
finitely many smooth radial factors supported in one annulus such that, at every small fixed
radius `s` and for all large members of the sequence, one of them, with a harmonic of degree
`d ≤ ⌊ℓ⌋`, has an annular moment of norm at least `c₀ √(A_d(s))`. -/
theorem exists_annularSignal
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ)
    (G : GroundSequence M) (hanc : G.Anchored c (ρ / 96)) {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) :
    ∃ (r₁ r₂ : ℝ) (N : ℕ) (μ : Fin N → ℝ → ℝ), 0 < r₁ ∧
      (∀ i, ContDiff ℝ ∞ (μ i) ∧ tsupport (μ i) ⊆ Icc r₁ r₂) ∧
      ∃ c₀ > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
        ∃ (i : Fin N) (d : ℕ) (a : Fin (2 * d + 1)), d ≤ ⌊ℓ⌋₊ ∧
          c₀ * Real.sqrt (G.massQuotient c d j s) ≤ ‖G.annularMoment c d (μ i) j a s‖ := by
  set p := ⌊ℓ⌋₊ with hp
  have hℓp : ℓ < p + 1 := Nat.lt_floor_add_one ℓ
  have hfloor : 0 < ((p : ℝ) + 1 - ℓ) / (2 * ((p : ℝ) + 1)) :=
    div_pos (by linarith) (by positivity)
  obtain ⟨r₁, r₂, ψ, δ, hr₁, -, hδ, hψ, hsupp, -, hdetect⟩ :=
    gaussianHilbertFiniteAnnular_harmonic p hfloor
  refine ⟨r₁, r₂, p + 1, fun i => finiteGaussianProfile i ψ, hr₁, fun i =>
    ⟨finiteGaussianProfile_smooth i hψ, (finiteGaussianProfile_support i ψ).trans hsupp⟩,
    δ, hδ, ?_⟩
  filter_upwards [scaledColumn_energy_lt hρ hsep G hanc hn hℓ
    (show ℓ < (ℓ + p + 1) / 2 by linarith), self_mem_nhdsWithin] with s hs hs0
  filter_upwards [hs] with j hj
  obtain ⟨hF, hunit, hweak, hD, -⟩ := G.scaledColumn_energy c j hs0
  obtain ⟨⟨m, d, a⟩, hk, hbound⟩ := hdetect hF hunit.le
    (gaussianHilbert_projectionFloor (locallyIntegrable_of_memLp_gaussian hF)
      (fun k => locallyIntegrable_of_memLp_gaussian (hD k)) hweak hF hD hunit hj.le)
  obtain ⟨hm, hd, -⟩ : m < p + 1 ∧ d < m + 1 ∧ True := by
    simpa [gaussianAnnularHarmonicList] using hk
  refine ⟨⟨m, hm⟩, d, a, by omega, ?_⟩
  rw [← norm_integral_annularTest_scaledColumn G c j d _ a hs0]
  exact mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _)

end ThermalCrystals.Ground
