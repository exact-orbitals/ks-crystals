module

public import ThermalCrystals.KatoLp
public import ThermalCrystals.NuclearPotential

/-! # The classes of potentials: `L³`, weak `L³`, `L²` and the Kato class -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals

/-- A function in weak `L³` of the cell is in `L²`: the volume of `{|v| > t}` is at most the volume
of the cell for `t ≤ 1` and a constant times `t⁻³` for `t > 1`, so `t` times this volume is
integrable. -/
theorem Interacting.WeakCellL3.memLp_two {Λ : Lattice} {v : Cell → ℝ}
    (hv : Interacting.WeakCellL3 Λ v) : MemLp v 2 μcell := by
  obtain ⟨meas, C, hC⟩ := hv
  let dx := cellMeasure Λ
  have small : ∫⁻ t in Ioc (0:ℝ) 1, dx {x | t < |v x|} * ENNReal.ofReal (t ^ (2 - 1 : ℝ)) < ⊤ := by
    calc _ ≤ ∫⁻ _ in Ioc (0:ℝ) 1, dx univ := setLIntegral_mono measurable_const fun t ht => by
          have one : ENNReal.ofReal (t ^ (2 - 1 : ℝ)) ≤ 1 := by
            rw [ENNReal.ofReal_le_one]
            exact Real.rpow_le_one ht.1.le ht.2 (by norm_num)
          simpa using mul_le_mul' (measure_mono (subset_univ {x | t < |v x|})) one
      _ < ⊤ := by simp [measure_lt_top]
  have large : ∫⁻ t in Ioi (1:ℝ), dx {x | t < |v x|} * ENNReal.ofReal (t ^ (2 - 1 : ℝ)) < ⊤ := by
    have tail : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul C
    refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans_lt tail.lintegral_lt_top
    have t0 : 0 < t := one_pos.trans ht
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hC t t0
    rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_neg t0.le, Real.rpow_two,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = t ^ 3 * dx.real {x | t < |v x|} := by ring
      _ ≤ C := h
  have square : MemLp v 2 dx := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top meas).2 ?_
    have cake := lintegral_rpow_eq_lintegral_meas_lt_mul dx (f := fun x => |v x|) (p := 2)
      (.of_forall fun x => abs_nonneg _) meas.norm.aemeasurable two_pos
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)] at cake
    convert ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨small, large⟩) using 1
    rw [← cake]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
  refine square.of_measure_le_smul (c := (ENNReal.ofReal Λ.vol)⁻¹)
    (ENNReal.inv_ne_top.2 (by simpa using vol_pos Λ)) (le_of_eq ?_)
  rw [show dx = ENNReal.ofReal Λ.vol • μcell from rfl, smul_smul,
    ENNReal.inv_mul_cancel (by simpa using vol_pos Λ) ENNReal.ofReal_ne_top, one_smul]

/-- **The classes of potentials.** On the cell, `L³` is contained in weak `L³`, weak `L³` in `L²`,
and `L²` in the Kato class. -/
theorem potential_classes (Λ : Lattice) (v : Cell → ℝ) :
    (MemLp v 3 μcell → Interacting.WeakCellL3 Λ v) ∧
      (Interacting.WeakCellL3 Λ v → MemLp v 2 μcell) ∧ (MemLp v 2 μcell → Kato Λ v) :=
  ⟨Interacting.weakCellL3_of_memLp Λ, fun h => h.memLp_two,
    fun h => kato_of_memLp Λ (s := 2) (by norm_num) (by simpa using h)⟩

end ThermalCrystals
