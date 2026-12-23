module

public import ThermalCrystals.Ground.ConormalPoleWeak
public import ThermalCrystals.Ground.ConormalFlowDomain

/-! # Hardy integrability of the lower-word Coulomb source -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ConormalGenerator.coeff_norm_le (V : ConormalGenerator) (j : Fin 3) (x : Phys) : ‖V.coeff j x‖ ≤ ‖x‖ := by
  cases V with
  | dilation => exact PiLp.norm_apply_le x j
  | rotation i =>
    by_cases hb : j=angPairB i
    · simpa [ConormalGenerator.coeff,hb,EuclideanSpace.proj] using PiLp.norm_apply_le x (angPairA i)
    · by_cases ha : j=angPairA i
      · simpa [ConormalGenerator.coeff,hb,ha,angPairA_ne_angPairB i,EuclideanSpace.proj] using PiLp.norm_apply_le x (angPairB i)
      · simp [ConormalGenerator.coeff,hb,ha]

omit [CompleteSpace H] in
/-- Divide the conormal derivative by the physical radius. The coordinate
coefficients of each generator vanish linearly there, so H¹ of the preceding word
gives this L² estimate directly. -/
theorem ConormalGenerator.div_radius_memLp (V : ConormalGenerator) {g : Fin 3 → Phys → H}
    (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys)) :
    MemLp (fun x : Phys => ‖x‖⁻¹ • V.ofGradient g x) 2 (volume : Measure Phys) := by
  let F := fun j (x : Phys) => (‖x‖⁻¹*V.coeff j x) • g j x
  have hF (j : Fin 3) : MemLp (F j) 2 (volume : Measure Phys) := by
    apply (hg j).norm.mono' (((continuous_norm.measurable.inv.mul (V.coeff j).continuous.measurable).aestronglyMeasurable).smul (hg j).aestronglyMeasurable)
    filter_upwards [volume.ae_ne (0:Phys)] with x hx
    have h : ‖‖x‖⁻¹*V.coeff j x‖ ≤ 1 := by
      rw [norm_mul,norm_inv,Real.norm_eq_abs,abs_norm]
      exact (mul_le_mul_of_nonneg_left (V.coeff_norm_le j x) (by positivity)).trans_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx))
    change ‖((‖x‖⁻¹*V.coeff j x) : ℝ) • g j x‖ ≤ ‖g j x‖
    exact (norm_smul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) h)
  have h := memLp_finsetSum Finset.univ (fun j _ => hF j)
  convert h using 1
  funext x
  simp only [ConormalGenerator.ofGradient,Finset.smul_sum,smul_smul,F]

/-- The three-dimensional Hardy inequality makes the inverse-radius column square-integrable. -/
theorem column_div_radius_memLp [TopologicalSpace.SeparableSpace H] {u : Phys → H} {g : Fin 3 → Phys → H}
    (hu : MemLp u 2 (volume : Measure Phys)) (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys))
    (hw : HasHilbertWeakGradient u g) : MemLp (fun x : Phys => ‖x‖⁻¹ • u x) 2 (volume : Measure Phys) := by
  have hm := continuous_norm.measurable.inv.aestronglyMeasurable.smul hu.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  change Integrable (fun x : Phys => ‖(‖x‖⁻¹:ℝ) • u x‖^2) volume
  simpa only [sub_zero,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,mul_pow,inv_pow,div_eq_inv_mul] using hardy_hilbert_integrable 0 hu hg hw

end ThermalCrystals.Ground.ColumnRegularity
