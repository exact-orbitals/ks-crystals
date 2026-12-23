module

public import ThermalCrystals.LongForceShellNorms

/-! # The `L^{3/2}` bound of the long-range force density

The fourth moment of the count and the second moment of the field bound the `3/2` moment of the
force. Jensen's inequality then bounds the force density. -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace ThermalCrystals.ForceBalance

/-- Hölder's inequality `E[n e^{3/2}] ≤ E[n⁴]^{1/4} E[e²]^{3/4}` for the count `n` and the field
`e`. -/
theorem count_field_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n e : Ω → ℝ} (hn : ∀ᵐ x ∂μ, 0 ≤ n x) (he : ∀ x, 0 ≤ e x)
    (h₄ : MemLp n 4 μ) (h₂ : MemLp e 2 μ) :
    Integrable (fun ω => n ω * e ω ^ (3/2 : ℝ)) μ ∧
    (∫ ω, n ω * e ω ^ (3/2 : ℝ) ∂μ) ≤
      (∫ ω, n ω ^ 4 ∂μ) ^ (1/4 : ℝ) *
      (∫ ω, e ω ^ 2 ∂μ) ^ (3/4 : ℝ) := by
  have p : (4:ℝ).HolderConjugate (4/3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have b : MemLp (fun ω => e ω ^ (3/2 : ℝ)) (ENNReal.ofReal (4/3)) μ := by
    have H := h₂.norm_rpow_div (ENNReal.ofReal (3/2))
    have hz : (2:ℝ≥0∞) / ENNReal.ofReal (3/2) = ENNReal.ofReal (4/3) := by
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    simpa only [hz, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/2), Real.norm_of_nonneg (he _)] using H
  have a : MemLp n (ENNReal.ofReal 4) μ := by simpa using h₄
  have power (ω) : (e ω ^ (3/2:ℝ)) ^ (4/3:ℝ) = e ω ^ 2 := by
    rw [← Real.rpow_mul (he _)]
    norm_num
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg p hn
    (ae_of_all _ fun ω => Real.rpow_nonneg (he ω) (3/2)) a b
  have : ENNReal.HolderTriple (ENNReal.ofReal 4) (ENNReal.ofReal (4/3)) 1 := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4/3),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨memLp_one_iff_integrable.mp (a.fun_mul b), ?_⟩
  simpa only [power, show (1/(4/3):ℝ) = 3/4 by norm_num, Real.rpow_ofNat] using H

variable {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the density of the positions is at most `M`, the integral of the `3/2` power of the force
density is at most `√M` times the `3/2` moment of the force, by Jensen's inequality for the
conditional expectation. -/
theorem longForceDensity_three_halves {η : Measure (X × Y)} [IsFiniteMeasure η]
    {ν : Measure X} {ρ : X → ℝ≥0} {mark : Y → V} {M : ℝ≥0}
    (hρ : Measurable ρ) (cap : ∀ᵐ x ∂ν, ρ x ≤ M)
    (marg : η.fst = ν.withDensity fun x => (ρ x : ℝ≥0∞))
    (sm : StronglyMeasurable mark) (hm : Integrable (fun z : X × Y => mark z.2) η)
    (moment : Integrable (fun z : X × Y => ‖mark z.2‖ ^ (3/2:ℝ)) η) :
    MemLp (longForceDensity η ρ mark hm) (ENNReal.ofReal (3/2)) ν ∧
    (∫ x, ‖longForceDensity η ρ mark hm x‖ ^ (3/2:ℝ) ∂ν) ≤
      Real.sqrt M * (∫ z : X × Y, ‖mark z.2‖ ^ (3/2:ℝ) ∂η) := by
  let q x := ∫ y, ‖mark y‖ ^ (3/2:ℝ) ∂η.condKernel x
  let F := longForceDensity η ρ mark hm
  have q0 x : 0 ≤ q x := integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have dis := moment
  have mdis := hm
  rw [← η.disintegrate η.condKernel] at dis mdis
  have fibers := (Measure.integrable_compProd_iff dis.aestronglyMeasurable).1 dis
  have means := (Measure.integrable_compProd_iff mdis.aestronglyMeasurable).1 mdis
  have hq : Integrable q η.fst := by
    simpa only [q, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using fibers.2
  have jensen : ∀ᵐ x ∂η.fst, ‖∫ y, mark y ∂η.condKernel x‖ ^ (3/2:ℝ) ≤ q x := by
    filter_upwards [means.1, fibers.1] with x hmean hpow
    have J := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 3/2)).map_integral_le
      (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).continuousOn isClosed_Ici
      (ae_of_all _ fun y => norm_nonneg (mark y)) hmean.norm hpow
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) (by norm_num)).trans J
  rw [marg] at jensen hq
  have nonzero := (ae_withDensity_iff hρ.coe_nnreal_ennreal).1 jensen
  have hsm : StronglyMeasurable F := hρ.coe_nnreal_real.stronglyMeasurable.smul sm.integral_kernel
  have point : ∀ᵐ x ∂ν, ‖F x‖ ^ (3/2:ℝ) ≤ Real.sqrt M * ((ρ x : ℝ) * q x) := by
    filter_upwards [cap, nonzero] with x hMx h
    by_cases e : ρ x = 0
    · simp [F, longForceDensity, e]
    have H := h (by simpa using e)
    have r0 : 0 < (ρ x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr e)
    change ‖(ρ x : ℝ) • _‖ ^ (3/2:ℝ) ≤ _
    rw [norm_smul, Real.norm_of_nonneg r0.le, Real.mul_rpow r0.le (norm_nonneg _)]
    calc
      _ ≤ (ρ x : ℝ) ^ (3/2:ℝ) * q x := by gcongr
      _ = Real.sqrt (ρ x) * ((ρ x : ℝ) * q x) := by
        rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, Real.rpow_add r0, Real.rpow_one,
          ← Real.sqrt_eq_rpow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMx) (mul_nonneg r0.le (q0 x))
  have intq : Integrable (fun x => (ρ x : ℝ) * q x) ν :=
    (integrable_withDensity_iff_integrable_coe_smul hρ).1 hq
  have intF : Integrable (fun x => ‖F x‖ ^ (3/2:ℝ)) ν := by
    apply (intq.const_mul (Real.sqrt M)).mono' (hsm.norm.measurable.pow_const _).aestronglyMeasurable
    exact point.mono fun x h => by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨(integrable_norm_rpow_iff (p:=ENNReal.ofReal (3/2)) hsm.aestronglyMeasurable (by norm_num)
    (by simp)).1 (by simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/2)] using intF), (integral_mono_ae intF (intq.const_mul _) point).trans_eq ?_⟩
  rw [integral_const_mul, ← η.integral_condKernel moment, marg, integral_withDensity_eq_integral_smul hρ]
  rfl

end ThermalCrystals.ForceBalance
