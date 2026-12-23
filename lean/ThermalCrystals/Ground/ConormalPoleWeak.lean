module

public import ThermalCrystals.Ground.ConormalPoleWeight
public import ThermalCrystals.Ground.ColumnHardy

/-! # The Coulomb commutator across the origin -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.ColumnRegularity

private theorem mask_integral_limit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (a : ℕ → Phys → ℝ) (ha : ∀ n, Measurable (a n)) (cap : ∀ᵐ x ∂(volume : Measure Phys), ∀ n, |a n x| ≤ 1)
    (hlim : ∀ᵐ x ∂(volume : Measure Phys), Tendsto (fun n => a n x) atTop (𝓝 1))
    {f : Phys → H} (hf : Integrable f (volume : Measure Phys)) :
    Tendsto (fun n => ∫ x : Phys, a n x • f x) atTop (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (ha n).aestronglyMeasurable.smul hf.aestronglyMeasurable) hf.norm
  · intro n
    filter_upwards [cap] with x hx
    exact (norm_smul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) (hx n))
  · filter_upwards [hlim] with x hx
    change Tendsto (fun n => a n x • f x) atTop (𝓝 (f x))
    simpa only [one_smul] using hx.smul (tendsto_const_nhds (x := f x))

/-- Integrate the weak conormal derivative against φ/r. The dilation correction
changes its adjoint from −(Λ+3) to −(Λ+2) on 1/r, while rotation keeps divergence
zero. No value of the column at the centre enters. -/
theorem ConormalGenerator.pole_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : ConormalGenerator) (U : Set Phys) {u v : Phys → H} (hw : V.WeakDerivativeOn U u v)
    (hu : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹ • u x) (volume : Measure Phys))
    (hv : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹ • v x) (volume : Measure Phys))
    {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ U) :
    (∫ x, (V.testDerivative φ x+(V.div-V.radialDegree)*φ x) • (‖x‖⁻¹ • u x)) =
      -∫ x, φ x • (‖x‖⁻¹ • v x) := by
  obtain ⟨b,c,p,hm,hp⟩ := exists_conormal_pole_masks
  let D := fun x => V.testDerivative φ x+V.div*φ x
  let f := fun x : Phys => D x • (‖x‖⁻¹ • u x)
  let g := fun x : Phys => (-V.radialDegree*φ x) • (‖x‖⁻¹ • u x)
  let h := fun x : Phys => φ x • (‖x‖⁻¹ • v x)
  have hd1 : HasCompactSupport (V.testDerivative φ) := hc.of_isClosed_subset (isClosed_tsupport _) (V.testDerivative_support φ)
  have hd2 : HasCompactSupport (fun x => V.div*φ x) := hc.mul_left
  have hD : HasCompactSupport D := HasCompactSupport.add hd1 hd2
  have hf : Integrable f := hu.integrable_smul_left_of_hasCompactSupport
    ((V.testDerivative_smooth hφ).continuous.add (continuous_const.mul hφ.continuous))
    hD
  have hg : Integrable g := hu.integrable_smul_left_of_hasCompactSupport (continuous_const.mul hφ.continuous) hc.mul_left
  have hh : Integrable h := hv.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have hbc (n : ℕ) : Measurable (fun x => b n x*c n x) := (hm n).2.1.mul (hm n).2.2
  have h₁ := @mask_integral_limit H _ _ _ b (fun n => (hm n).2.1)
    (hp.mono fun x hx n => (abs_of_nonneg (hx.1 n).1).trans_le (hx.1 n).2.1) (hp.mono fun _ hx => hx.2.1)
  have h₂ := @mask_integral_limit H _ _ _ (fun n x => b n x*c n x) hbc (hp.mono fun x hx n => by
    have hh := hx.1 n
    rw [abs_of_nonneg (mul_nonneg hh.1 hh.2.2.1)]
    exact (mul_le_mul hh.2.1 hh.2.2.2.1 hh.2.2.1 zero_le_one).trans_eq (one_mul _))
    (hp.mono fun _ hx => by simpa only [one_mul] using hx.2.1.mul hx.2.2)
  have hbnd (n : ℕ) : MemLp (b n) ⊤ (volume : Measure Phys) := memLp_top_of_bound (hm n).2.1.aestronglyMeasurable 1
    (hp.mono fun x hx => (abs_of_nonneg (hx.1 n).1).trans_le (hx.1 n).2.1)
  have hbcnd (n : ℕ) : MemLp (fun x => b n x*c n x) ⊤ (volume : Measure Phys) :=
    memLp_top_of_bound (hbc n).aestronglyMeasurable 1 (hp.mono fun x hx => by
      have hh := hx.1 n
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hh.1 hh.2.2.1)]
      exact (mul_le_mul hh.2.1 hh.2.2.2.1 hh.2.2.1 zero_le_one).trans_eq (one_mul _))
  have eqn (n : ℕ) : (∫ x, b n x • f x) + (∫ x, (b n x*c n x) • g x) = -∫ x, b n x • h x := by
    have ib : Integrable (fun x : Phys => b n x • f x) := hf.smul_of_top_right (𝕜 := ℝ) (hbnd n)
    have ic : Integrable (fun x : Phys => (b n x*c n x) • g x) := hg.smul_of_top_right (𝕜 := ℝ) (hbcnd n)
    rw [←integral_add ib ic]
    have w := hw (fun x => φ x*p n x) (hφ.mul (hm n).1) hc.mul_right ((tsupport_mul_subset_left).trans hU)
    refine (integral_congr_ae ?_).trans (w.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [hp] with x hx
      have hz := (hx.1 n).2.2.2.2
      simp only [V.testDerivative_mul hφ (hm n).1,hz.2 V,hz.1,f,g,D,smul_smul,←add_smul]
      congr 1
      ring
    · filter_upwards [hp] with x hx
      simp only [h,smul_smul,(hx.1 n).2.2.2.2.1]
      congr 1
      ring
  have hlim := tendsto_nhds_unique ((h₁ hf).add (h₂ hg)) ((h₁ hh).neg.congr fun n => (eqn n).symm)
  rw [←integral_add hf hg] at hlim
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans hlim
  simp only [f,g,D,←add_smul]
  congr 1
  ring

end ThermalCrystals.Ground.ColumnRegularity
