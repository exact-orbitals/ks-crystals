import ThermalCrystals.QuotientLocalTests
import ThermalCrystals.QuotientCovGradient

open MeasureTheory Filter Set Topology Complex Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

theorem chartTest_memH1 (L : Lattice) (a : Fin 3 → ℝ) {φ : Phys → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ chartWindow L a) :
    MemH1 (chartTest L a φ) := by
  have hm (i : Fin 3) : MemLp (chartTest L a (physicalPartial φ i)) 2 μcell :=
    chartTest_memLp L a (physicalPartial_continuous hφ i) (hc.fderiv_apply ℝ _)
  apply memH1_of_gradient_coeff L (chartTest_memLp L a hφ.continuous hc) (fun i => (hm i).toLp _)
  intro i n
  rw [coeff_congr_ae (hm i).coeFn_toLp, coeff_chartTest_partial L a hφ hc hs]

theorem covGrad_chartTest_ae (L : Lattice) (κ a : Fin 3 → ℝ) {φ : Phys → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ chartWindow L a)
    (i : Fin 3) :
    (covGrad L κ (chartTest_memH1 L a hφ hc hs) i : Cell → ℂ) =ᵐ[μcell]
      chartTest L a (covariantPartial (L.momentum κ 0) φ i) := by
  let h := chartTest_memH1 L a hφ hc hs
  have hm : MemLp (chartTest L a (physicalPartial φ i)) 2 μcell :=
    chartTest_memLp L a (physicalPartial_continuous hφ i) (hc.fderiv_apply ℝ _)
  have hd : covGrad L 0 h i = hm.toLp _ := by
    apply covGrad_eq_of_coeff
    intro n
    rw [coeff_congr_ae hm.coeFn_toLp, coeff_chartTest_partial L a hφ hc hs]
  rw [covGrad_eq_zero_add, hd]
  filter_upwards [Lp.coeFn_add (hm.toLp _) ((I * (L.momentum κ 0 i : ℂ)) • h.1.toLp _),
    Lp.coeFn_smul (I * (L.momentum κ 0 i : ℂ)) (h.1.toLp _), hm.coeFn_toLp, h.1.coeFn_toLp]
      with x hx hy hz hw
  simp only [hx, Pi.add_apply, hy, Pi.smul_apply, hz, hw, smul_eq_mul]
  rfl

/-- The normalized cell equation transfers to the physical chart for all smooth compact
tests. The orbital and its covariant gradient carry the positive Bloch phase. The
localized periodic test carries the negative one. Each physical integral acquires
the same Jacobian L.vol. -/
theorem localGauge_weakEquation (L : Lattice) (κ a : Fin 3 → ℝ) (w : Cell → ℂ)
    {χ : Cell → ℂ} (hχ : MemH1 χ) (gap : ℂ)
    (heq : ∀ η : Cell → ℂ, ∀ hη : MemH1 η, MemLp η ∞ μcell →
      (∑ i, ∫ θ, w θ * (conj (covGrad L κ hχ i θ) * covGrad L κ hη i θ) ∂μcell) =
        gap * ∫ θ, w θ * (conj (χ θ) * η θ) ∂μcell)
    {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ chartWindow L a) :
    (∑ i, ∫ x, L.lift w x * (conj (gaugePhase (L.momentum κ 0) x *
      L.lift (covGrad L κ hχ i) x) * physicalPartial φ i x)) =
      gap * ∫ x, L.lift w x * (conj (gaugePhase (L.momentum κ 0) x * L.lift χ x) * φ x) := by
  let k := L.momentum κ 0
  let ψ := fun x => gaugePhase (-k) x * φ x
  have hψ : ContDiff ℝ ∞ ψ := (gaugePhase_smooth (-k)).mul hφ
  have hψc : HasCompactSupport ψ := hc.mul_left
  have hψs : tsupport ψ ⊆ chartWindow L a := tsupport_mul_subset_right.trans hs
  let hη := chartTest_memH1 L a hψ hψc hψs
  have hneg (x : Phys) : conj (gaugePhase k x) = gaugePhase (-k) x := by
    simpa only [neg_neg] using conj_gaugePhase_neg (-k) x
  have hleft (i : Fin 3) :
      (L.vol : ℂ) * (∫ θ, w θ * (conj (covGrad L κ hχ i θ) * covGrad L κ hη i θ) ∂μcell) =
        ∫ x, L.lift w x * (conj (gaugePhase k x * L.lift (covGrad L κ hχ i) x) *
          physicalPartial φ i x) := by
    let H (θ : Cell) (x : Phys) := w θ * (conj (covGrad L κ hχ i θ) * covariantPartial k ψ i x)
    have hH : ∀ θ x, x ∉ chartWindow L a → H θ x = 0 := by
      intro θ x hx
      have hd : x ∉ tsupport (physicalPartial φ i) :=
        fun hm => hx (hs (tsupport_fderiv_apply_subset ℝ _ hm))
      simp [H, ψ, covariantPartial_inverseGauge k (hφ.differentiable (by simp)),
        image_eq_zero_of_notMem_tsupport hd]
    calc
      _ = (L.vol : ℂ) * ∫ θ, H θ (chartPoint L a θ) ∂μcell := by
        apply congrArg (fun z : ℂ => (L.vol : ℂ) * z)
        apply integral_congr_ae
        filter_upwards [covGrad_chartTest_ae L κ a hψ hψc hψs i] with θ hθ
        exact congrArg (fun z : ℂ => w θ * (conj (covGrad L κ hχ i θ) * z)) hθ
      _ = _ := by
        rw [integral_window_kernel L a H hH]
        apply integral_congr_ae
        filter_upwards with x
        change _ * (_ * covariantPartial k ψ i x) = _ * (_ * _)
        rw [show covariantPartial k ψ i x = _ from covariantPartial_inverseGauge k
          (hφ.differentiable (by simp)) i x, map_mul, hneg]
        change w (L.lift id x) * _ = w (L.lift id x) * _
        apply congrArg (fun z : ℂ => w (L.lift id x) * z)
        change conj (covGrad L κ hχ i (L.lift id x)) * _ =
          (gaugePhase (-k) x * conj (covGrad L κ hχ i (L.lift id x))) * _
        ring
  have hright :
      (L.vol : ℂ) * (∫ θ, w θ * (conj (χ θ) * chartTest L a ψ θ) ∂μcell) =
        ∫ x, L.lift w x * (conj (gaugePhase k x * L.lift χ x) * φ x) := by
    let H (θ : Cell) (x : Phys) := w θ * (conj (χ θ) * ψ x)
    change (L.vol : ℂ) * (∫ θ, H θ (chartPoint L a θ) ∂μcell) = _
    rw [integral_window_kernel L a H (fun θ x hx => by
      simp [H, ψ, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))])]
    apply integral_congr_ae
    filter_upwards with x
    simp only [H, ψ, map_mul, hneg]
    change w (L.lift id x) * (conj (χ (L.lift id x)) * _) = w (L.lift id x) * ((_ * conj (χ (L.lift id x))) * _)
    ring
  rw [show (∑ i, ∫ x, L.lift w x * (conj (gaugePhase (L.momentum κ 0) x *
      L.lift (covGrad L κ hχ i) x) * physicalPartial φ i x)) = _ from
    Finset.sum_congr rfl fun i _ => (hleft i).symm]
  rw [← Finset.mul_sum, heq (chartTest L a ψ) hη (chartTest_memLp L a hψ.continuous hψc),
    mul_left_comm (L.vol : ℂ), hright]

end ThermalCrystals.Quotient
