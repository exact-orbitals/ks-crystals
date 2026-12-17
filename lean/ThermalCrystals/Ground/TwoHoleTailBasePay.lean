import ThermalCrystals.Ground.TwoHoleTailStepCosts
import ThermalCrystals.Ground.GenericAngularTransverseMask

/-!
# Paying the first energy from a joint representative

At the base stage the paid Lemma E needs a quantity `X` that pays the wider gate's mass of the
column. When the column has a joint representative `V(x, y)` and the wider gate acts in `y` as a
cutoff times a fibre operator, that mass is a double integral of the representative. This file
proves the generic step:

* `lp_eNorm_sq`: the squared `L²` norm of a Bochner class is the lintegral of the squared
  pointwise norms;
* `mask_slice_eNorm_sq`: the squared norm of `T h` for `T h = f · T_K h` is the lintegral of
  `f² ‖T_K V‖²` for any representative `V` of `h`;
* `pays_of_joint`: a radial cutoff bounded by one and vanishing beyond `ρ` is paid by the
  double integral of `f(y)² ‖T_K V(x, y)‖²` over `x ∈ closedBall 0 ρ`.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {K : Type*} [NormedAddCommGroup K]

theorem lp_eNorm_sq (h : Lp K 2 μ) : ‖h‖ₑ ^ 2 = ∫⁻ y, ‖h y‖ₑ ^ 2 := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable h)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem lp_ofReal_norm_sq (h : Lp K 2 μ) : ENNReal.ofReal (‖h‖ ^ 2) = ∫⁻ y, ‖h y‖ₑ ^ 2 := by
  rw [← lp_eNorm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable [InnerProductSpace ℂ K]

theorem mask_slice_eNorm_sq (T : Lp K 2 μ →L[ℂ] Lp K 2 μ) (TK : K →L[ℂ] K) (f : Phys → ℝ)
    (hT : ∀ h, ⇑(T h) =ᵐ[μ] fun y => f y • TK (h y)) (h : Lp K 2 μ) (V : Phys → K)
    (hV : ⇑h =ᵐ[μ] V) :
    ENNReal.ofReal (‖T h‖ ^ 2) = ∫⁻ y, ENNReal.ofReal ((f y) ^ 2) * ‖TK (V y)‖ₑ ^ 2 := by
  rw [lp_ofReal_norm_sq]
  apply lintegral_congr_ae
  filter_upwards [hT h, hV] with y e e'
  rw [e, e', eNorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

/-- **Payment from a joint representative.** -/
theorem pays_of_joint (wide : ℝ → ℝ) {ρ : ℝ} (hw : ∀ r, |wide r| ≤ 1) (hsupp : ∀ r, ρ < r → wide r = 0)
    (T : Lp K 2 μ →L[ℂ] Lp K 2 μ) (TK : K →L[ℂ] K) (f : Phys → ℝ)
    (hT : ∀ h, ⇑(T h) =ᵐ[μ] fun y => f y • TK (h y))
    (v : Lp (Lp K 2 μ) 2 μ) (V : Phys × Phys → K) (hV : ∀ᵐ x ∂μ, ⇑(v x) =ᵐ[μ] fun y => V (x, y))
    (meas : AEMeasurable (fun z : Phys × Phys => ENNReal.ofReal ((f z.2) ^ 2) * ‖TK (V z)‖ₑ ^ 2)
      ((volume : Measure Phys).prod (volume : Measure Phys)))
    {X : ℝ} (hX : 0 ≤ X)
    (cap : ∫⁻ z in closedBall (0:Phys) ρ ×ˢ univ, ENNReal.ofReal ((f z.2) ^ 2) * ‖TK (V z)‖ₑ ^ 2
      ∂((volume : Measure Phys).prod (volume : Measure Phys)) ≤ ENNReal.ofReal X) :
    Pays wide T v X := by
  apply pays_radialMass wide T v hX
  let F := fun z : Phys × Phys => ENNReal.ofReal ((f z.2) ^ 2) * ‖TK (V z)‖ₑ ^ 2
  have meas' : AEMeasurable ((closedBall (0:Phys) ρ ×ˢ (univ : Set Phys)).indicator F)
      ((volume : Measure Phys).prod (volume : Measure Phys)) :=
    meas.indicator (measurableSet_closedBall.prod MeasurableSet.univ)
  calc angularRadialMass wide (T.compLp v)
      ≤ ∫⁻ x, ∫⁻ y, (closedBall (0:Phys) ρ ×ˢ (univ : Set Phys)).indicator F (x, y) := by
        unfold angularRadialMass
        apply lintegral_mono_ae
        filter_upwards [T.coeFn_compLp v, hV] with x ex hx
        rw [ex]
        by_cases hb : x ∈ closedBall (0:Phys) ρ
        · have eq := mask_slice_eNorm_sq T TK f hT (v x) (fun y => V (x, y)) hx
          have row : ∀ y, (closedBall (0:Phys) ρ ×ˢ (univ : Set Phys)).indicator F (x, y) = F (x, y) :=
            fun y => indicator_of_mem (mk_mem_prod hb (mem_univ y)) _
          simp_rw [row]
          rw [← eq, ENNReal.ofReal_mul (sq_nonneg _)]
          calc ENNReal.ofReal ((wide ‖x‖) ^ 2) * ENNReal.ofReal (‖T (v x)‖ ^ 2)
              ≤ 1 * ENNReal.ofReal (‖T (v x)‖ ^ 2) := by
                gcongr
                rw [ENNReal.ofReal_le_one, ← sq_abs]
                exact pow_le_one₀ (abs_nonneg _) (hw _)
            _ = _ := one_mul _
        · have hr : ρ < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hb
          rw [hsupp _ hr]
          simp
    _ = ∫⁻ z, (closedBall (0:Phys) ρ ×ˢ (univ : Set Phys)).indicator F z
          ∂((volume : Measure Phys).prod (volume : Measure Phys)) := (lintegral_prod _ meas').symm
    _ = ∫⁻ z in closedBall (0:Phys) ρ ×ˢ univ, F z
          ∂((volume : Measure Phys).prod (volume : Measure Phys)) :=
        lintegral_indicator (measurableSet_closedBall.prod MeasurableSet.univ) _
    _ ≤ _ := cap

/-- `pays_of_joint` at the base stage: unweighted, on the full tail. -/
theorem pays_of_joint_base [CompleteSpace K] (ψ : ℝ → ℝ) {ρ : ℝ} (hw : ∀ r, |ψ r| ≤ 1)
    (hsupp : ∀ r, ρ < r → ψ r = 0) (δr : ℝ)
    (T : Lp K 2 μ →L[ℂ] Lp K 2 μ) (TK : K →L[ℂ] K) (f : Phys → ℝ)
    (hT : ∀ h, ⇑(T h) =ᵐ[μ] fun y => f y • TK (h y))
    (v : Lp (Lp K 2 μ) 2 μ) (V : Phys × Phys → K) (hV : ∀ᵐ x ∂μ, ⇑(v x) =ᵐ[μ] fun y => V (x, y))
    (meas : AEMeasurable (fun z : Phys × Phys => ENNReal.ofReal ((f z.2) ^ 2) * ‖TK (V z)‖ₑ ^ 2)
      ((volume : Measure Phys).prod (volume : Measure Phys)))
    {X : ℝ} (hX : 0 ≤ X)
    (cap : ∫⁻ z in closedBall (0:Phys) ρ ×ˢ univ, ENNReal.ofReal ((f z.2) ^ 2) * ‖TK (V z)‖ₑ ^ 2
      ∂((volume : Measure Phys).prod (volume : Measure Phys)) ≤ ENNReal.ofReal X) :
    Pays (fun s => ψ s * angularWeight 0 δr s) T (angularTail 0 v) X := by
  have e : angularTail 0 v = v := by simp [angularTail]
  rw [e]
  simp only [angularWeight_zero, mul_one]
  exact pays_of_joint ψ hw hsupp T TK f hT v V hV meas hX cap

end ThermalCrystals.Ground.ColumnEngine
