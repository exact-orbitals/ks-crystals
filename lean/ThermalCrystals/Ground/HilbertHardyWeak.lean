module

public import ThermalCrystals.Ground.HilbertHardyIteration
public import ThermalCrystals.Ground.HilbertHardyMollification

/-! # Hardy's inequality for weakly differentiable functions -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ContDiff Convolution ENNReal

namespace ThermalCrystals.Ground

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {J : List (Fin n) → Euclid n → H}

/-- The derivatives of the mollified function are the mollified weak derivatives. -/
theorem IsHilbertSobolevJet.mollified_derivative (hJ : IsHilbertSobolevJet p J)
    {ρ : Euclid n → ℝ} (hd : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) {w : List (Fin n)}
    (hw : w.length ≤ p) :
    hardyCartesianDerivative (ρ ⋆[lsmul ℝ ℝ, volume] J []) w =
      ρ ⋆[lsmul ℝ ℝ, volume] J w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hl : w.length < p := by simpa using hw
    simp only [hardyCartesianDerivative, ih hl.le]
    funext x
    exact (hJ.weak w hl).partial_convolution ((hJ.memLp w hl.le).locallyIntegrable (by norm_num))
      hd hc x j

/-- Mollification does not increase the sum of the squared derivatives. -/
theorem IsHilbertSobolevJet.mollified_energy_le (hJ : IsHilbertSobolevJet p J)
    {ρ : Euclid n → ℝ} (hd : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hp : ∀ x, 0 ≤ ρ x) (h1 : (∫ x, ρ x) = 1) (i : ℕ) (w : List (Fin n)) (hw : i+w.length ≤ p) :
    hardyJetEnergy (hardyCartesianDerivative (ρ ⋆[lsmul ℝ ℝ, volume] J [])) i w ≤
      hardyJetEnergy J i w := by
  induction i generalizing w with
  | zero =>
    simp only [zero_add] at hw
    simp only [hardyJetEnergy, hJ.mollified_derivative hd hc hw]
    have h := hilbert_mollifier_norm_sq_le hc hd.continuous hp h1 (hJ.memLp w hw)
    rw [← ofReal_integral_eq_lintegral_ofReal (h.1.integrable_norm_pow (by norm_num))
      (ae_of_all _ fun x => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal ((hJ.memLp w hw).integrable_norm_pow (by norm_num))
      (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h.2
  | succ i ih =>
    exact Finset.sum_le_sum fun j _ => ih (j::w) (by simp; omega)

/-- Bump functions about the origin with radii that tend to zero. -/
def shrinkingBump (n k : ℕ) : ContDiffBump (0 : Euclid n) :=
  ⟨1 / ((k:ℝ)+1), 2 / ((k:ℝ)+1), by positivity,
    div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

variable [CompleteSpace H]

/-- The convolutions with the shrinking bumps converge almost everywhere. -/
theorem ae_tendsto_shrinkingBump {f : Euclid n → H} (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Tendsto (fun k => ((shrinkingBump n k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
      atTop (𝓝 (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) _ _
    (hf.locallyIntegrable (by norm_num))
  · simpa [shrinkingBump, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  · exact Eventually.of_forall fun k => by simp [shrinkingBump, div_eq_mul_inv]

private theorem hardy_fatou {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ≥0∞} {G : α → ℝ≥0∞} {B : ℝ≥0∞}
    (hm : ∀ k, Measurable (F k)) (ht : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (G x)))
    (hb : ∀ k, (∫⁻ x, F k x ∂μ) ≤ B) : (∫⁻ x, G x ∂μ) ≤ B := by
  calc _ = ∫⁻ x, liminf (fun k => F k x) atTop ∂μ :=
           lintegral_congr_ae (ht.mono fun x hx => hx.liminf_eq.symm)
       _ ≤ liminf (fun k => ∫⁻ x, F k x ∂μ) atTop := lintegral_liminf_le hm
       _ ≤ B := by simpa using liminf_le_liminf (f := atTop) (Eventually.of_forall hb)

/-- **Iterated Hardy inequality** for a function in a Sobolev space on `ℝⁿ`, without a condition
on the support. -/
theorem hilbert_hardy_iterate (hJ : IsHilbertSobolevJet p J) (hdim : 2*p < n) :
    (∫⁻ x, ENNReal.ofReal (‖J [] x‖^2 * ‖x‖^(-(2*(p:ℝ))))) ≤
      hardyIterationConstant n p * hardyJetEnergy J p [] := by
  cases n with
  | zero => omega
  | succ m =>
    let n := m+1
    let b := shrinkingBump n
    let ρ := fun q => (b q).normed (volume : Measure (Euclid n))
    let U := fun q => ρ q ⋆[lsmul ℝ ℝ, volume] J []
    have hr (q) : ContDiff ℝ ∞ (ρ q) := (b q).contDiff_normed
    have hrc (q) : HasCompactSupport (ρ q) := (b q).hasCompactSupport_normed
    have hu (q) : ContDiff ℝ ∞ (U q) := (hrc q).contDiff_convolution_left _ (hr q)
      ((hJ.memLp [] (by simp)).locallyIntegrable (by norm_num))
    let F := fun q (x : Euclid n) => ENNReal.ofReal (‖U q x‖^2 * ‖x‖^(-(2*(p:ℝ))))
    apply hardy_fatou (F := F)
    · intro q
      exact ENNReal.measurable_ofReal.comp (((hu q).continuous.norm.pow 2).measurable.mul
        (measurable_norm.pow_const _))
    · filter_upwards [ae_tendsto_shrinkingBump (hJ.memLp [] (by simp))] with x hx
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx.norm.pow 2).mul_const _)
    · intro q
      have hum (z : List (Fin n)) (hz : z.length < p) : MemLp (hardyCartesianDerivative (U q) z) 2 volume := by
        rw [show hardyCartesianDerivative (U q) z = _ from hJ.mollified_derivative (hr q) (hrc q) hz.le]
        exact (hilbert_mollifier_norm_sq_le (hrc q) (hr q).continuous (fun x => (b q).nonneg_normed x)
          ((b q).integral_normed) (hJ.memLp z hz.le)).1
      have h := hilbert_hardy_iterate_smooth hdim (hardyCartesianDerivative (U q)) []
        (fun z => (hardyCartesianDerivative_smooth (hu q) z).of_le (by simp)) (by simpa using hum)
        (fun _ _ _ => rfl)
      exact h.trans (mul_le_mul_right (hJ.mollified_energy_le (hr q) (hrc q)
        (fun x => (b q).nonneg_normed x) ((b q).integral_normed) _ _ (by simp)) _)

end ThermalCrystals.Ground
