import ThermalCrystals.Ground.RadialPrimitiveEquation

/-! # Endpoint fluxes from the ordinary C¹ gauged profile -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem derivative_continuous_at {f : ℝ → H} (hf : ContDiffAt ℝ 1 f 0) :
    ContinuousAt (deriv f) 0 :=
  (ContinuousLinearMap.apply ℝ H (1:ℝ)).continuous.continuousAt.comp (hf.continuousAt_fderiv (by norm_num))

/-- A raw projected profile that agrees on the positive ray with a C¹ extension has
both its value and its classical interior derivative tending to their physical traces.
No value of p′ at zero is required. -/
private theorem raw_limits {R : ℝ} (hR : 0 < R) {p dp W : ℝ → H}
    (reg : ContDiffAt ℝ 1 W 0) (rep : ∀ t ∈ Ioo 0 R, p t = W t)
    (first : ∀ t ∈ Ioo 0 R, HasDerivAt p (dp t) t) :
    Tendsto p (𝓝[>] 0) (𝓝 (W 0)) ∧ Tendsto dp (𝓝[>] 0) (𝓝 (deriv W 0)) := by
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 R := Ioo_mem_nhdsGT hR
  refine ⟨(reg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (near.mono fun t ht => (rep t ht).symm),
    ((derivative_continuous_at reg).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [near] with t ht
  have around : p =ᶠ[𝓝 t] W := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact rep y hy
  exact (around.deriv_eq.symm.trans (first t ht).deriv)

/-- The mean coefficient tends to its value at the centre, and the true weighted flux
tends to zero, as consequences of regularity of exp(ζs)p(s) at the centre. -/
theorem meanCoulomb_endpoints {ζ R : ℝ} (hR : 0 < R) {p dp W : ℝ → H}
    (reg : ContDiffAt ℝ 1 W 0)
    (rep : ∀ t ∈ Ioo 0 R, p t = Real.exp (-ζ*t) • W t)
    (first : ∀ t ∈ Ioo 0 R, HasDerivAt p (dp t) t) :
    Tendsto (meanGaugedProfile ζ p) (𝓝[>] 0) (𝓝 (W 0)) ∧
      Tendsto (meanCoulombFlux ζ p dp) (𝓝[>] 0) (𝓝 0) := by
  let P := fun t => Real.exp (-ζ*t) • W t
  have preg : ContDiffAt ℝ 1 P 0 := (((contDiff_const.mul contDiff_id).exp).contDiffAt).smul reg
  obtain ⟨hp,hp'⟩ := raw_limits hR preg rep first
  have gauge : Tendsto (fun s : ℝ => Real.exp (ζ*s)) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous (fun s : ℝ => Real.exp (ζ*s)) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have weight : Tendsto (fun s : ℝ => s^2*Real.exp (-ζ*s)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun s : ℝ => s^2*Real.exp (-ζ*s)) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  unfold meanGaugedProfile meanCoulombFlux
  exact ⟨by simpa only [P,mul_zero,Real.exp_zero,one_smul] using gauge.smul hp,
    by simpa only [zero_smul] using weight.smul (hp'.add (hp.const_smul ζ))⟩

/-- A physical C¹ gauged dipole vanishes at the origin. Dividing by its solid power s
then yields the actual derivative of the gauged dipole at zero, and the Coulomb flux
has the zero endpoint required by the primitive. -/
theorem dipoleCoulomb_endpoints {ζ R : ℝ} (hR : 0 < R) {p dp W : ℝ → H}
    (reg : ContDiffAt ℝ 1 W 0) (h0 : W 0 = 0)
    (rep : ∀ t ∈ Ioo 0 R, p t = Real.exp (-ζ*t) • W t)
    (first : ∀ t ∈ Ioo 0 R, HasDerivAt p (dp t) t) :
    Tendsto (dipoleGaugedProfile ζ p) (𝓝[>] 0) (𝓝 (deriv W 0)) ∧
      Tendsto (dipoleCoulombFlux ζ p dp) (𝓝[>] 0) (𝓝 0) := by
  let P := fun t => Real.exp (-ζ*t) • W t
  have preg : ContDiffAt ℝ 1 P 0 := (((contDiff_const.mul contDiff_id).exp).contDiffAt).smul reg
  obtain ⟨hp,hp'⟩ := raw_limits hR preg rep first
  have slope := (reg.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add,h0,sub_zero] at slope
  have exp_half : Tendsto (fun s : ℝ => Real.exp (-ζ*s/2)) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous (fun s : ℝ => Real.exp (-ζ*s/2)) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have weight₁ : Tendsto (fun s : ℝ => s^3) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun s : ℝ => s^3) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have weight₂ : Tendsto (fun s : ℝ => ζ*s^3/2-s^2) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun s : ℝ => ζ*s^3/2-s^2) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  constructor
  · have prelim : Tendsto (fun s : ℝ => Real.exp (-ζ*s/2) • (s⁻¹ • W s)) (𝓝[>] 0) (𝓝 (deriv W 0)) := by
      simpa only [one_smul] using exp_half.smul slope
    apply prelim.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with s hs
    rw [dipoleGaugedProfile,rep s hs]
    have e : Real.exp (-ζ*s/2) = Real.exp (ζ*s/2)*Real.exp (-ζ*s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [smul_smul,e]
    congr 1
    ring
  · unfold dipoleCoulombFlux
    simpa only [zero_smul,add_zero,one_smul] using
      exp_half.smul ((weight₁.smul hp').add (weight₂.smul hp))

/-- A uniform Lipschitz estimate for the original gauged dipole supplies the finite
bound for b on the entire interval, independently of the size of its derivative there. -/
theorem dipoleGaugedProfile_bound {ζ R K : ℝ} (hζ : 0 ≤ ζ) {p W : ℝ → H}
    (rep : ∀ t ∈ Ioo 0 R, p t = Real.exp (-ζ*t) • W t)
    (bound : ∀ t ∈ Ioo 0 R, ‖W t‖ ≤ K*t) {s : ℝ} (hs : s ∈ Ioo 0 R) :
    ‖dipoleGaugedProfile ζ p s‖ ≤ K := by
  rw [dipoleGaugedProfile,rep s hs,smul_smul,norm_smul,Real.norm_of_nonneg (by positivity [hs.1])]
  have scalar : Real.exp (ζ*s/2)/s * Real.exp (-ζ*s) = Real.exp (-ζ*s/2)/s := by
    rw [div_mul_eq_mul_div,← Real.exp_add]
    congr 2
    ring
  rw [scalar,div_mul_eq_mul_div]
  apply (div_le_iff₀ hs.1).mpr
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans (bound s hs)

end ThermalCrystals.Ground
