import ThermalCrystals.ContinuumTargetMajorant

/-! The nonnegative kinetic field in the physical orbital equation bounds
the positive part of its one common local potential on a positive target. -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget

theorem cell_energy_norm {L : Lattice} (e : C(Cell,ℝ)) {C : ℝ}
    (h : (∫ x, (e x)^2 ∂cellMeasure L) ≤ C) :
    eLpNorm e 2 μcell ≤ ENNReal.ofReal (Real.sqrt (C/L.vol)) := by
  have he : MemLp e 2 μcell := e.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_eq_abs,sq_abs]
  rw [←Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (vol_pos L),mul_comm,←smul_eq_mul,←ENNReal.toReal_ofReal (vol_pos L).le,←integral_smul_measure]
  exact h

theorem positive_norm_of_product {m D K : ℝ} (hm : 0 < m) (hD : 0 ≤ D)
    {v d l τ e : Cell → ℝ} (hv : MemLp v 2 μcell) (hl : eLpNorm l 2 μcell ≤ ENNReal.ofReal K)
    (he : eLpNorm e 2 μcell ≤ ENNReal.ofReal D) (floor : ∀ᵐ x ∂μcell, m ≤ d x)
    (kin : ∀ᵐ x ∂μcell, 0 ≤ τ x) (prod : ∀ᵐ x ∂μcell, l x/4 = v x*d x + τ x - e x) :
    eLpNorm (fun x => max (v x) 0) 2 μcell ≤ ENNReal.ofReal (m⁻¹*(D+|K|)) := by
  let f := fun x => |e x| + |l x|
  have hdom : ∀ᵐ x ∂μcell, ‖max (v x) 0‖ ≤ m⁻¹ * f x := by
    filter_upwards [floor,kin,prod] with x hx ht h
    rw [Real.norm_of_nonneg (le_max_right _ _),←div_eq_inv_mul,le_div_iff₀ hm]
    dsimp [f]
    by_cases hp : 0 ≤ v x
    · rw [max_eq_left hp]; linarith only [mul_le_mul_of_nonneg_left hx hp,h,ht,le_abs_self (e x),le_abs_self (l x),abs_nonneg (l x)]
    · rw [max_eq_right (le_of_not_ge hp),zero_mul]; positivity
  have hvm : AEStronglyMeasurable (fun x => max (v x) 0) μcell := (hv.aemeasurable.max aemeasurable_const).aestronglyMeasurable
  have h₁ : eLpNorm (fun x => ‖e x‖) 2 μcell ≤ ENNReal.ofReal D := by
    rwa [eLpNorm_norm e (show MemLp e 2 μcell from he.trans_lt ENNReal.ofReal_lt_top).aestronglyMeasurable]
  have h₂ : eLpNorm (fun x => ‖l x‖) 2 μcell ≤ ENNReal.ofReal |K| := by
    rw [eLpNorm_norm l (show MemLp l 2 μcell from hl.trans_lt ENNReal.ofReal_lt_top).aestronglyMeasurable]
    exact hl.trans (ENNReal.ofReal_le_ofReal (le_abs_self K))
  have hf : eLpNorm f 2 μcell ≤ ENNReal.ofReal D + ENNReal.ofReal |K| :=
    (eLpNorm_add_le (by norm_num) (f:=fun x => ‖e x‖) (g:=fun x => ‖l x‖)).trans (add_le_add h₁ h₂)
  have z : eLpNorm (fun x => max (v x) 0) 2 μcell ≤ eLpNorm (m⁻¹ • f) 2 μcell :=
    eLpNorm_mono_ae_real hvm hdom
  rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal_abs,abs_of_pos (inv_pos.mpr hm)] at z
  rw [ENNReal.ofReal_mul (inv_pos.mpr hm).le,ENNReal.ofReal_add hD (abs_nonneg _)]
  exact z.trans (mul_le_mul_right hf _)

end ThermalCrystals.ContinuumTarget
