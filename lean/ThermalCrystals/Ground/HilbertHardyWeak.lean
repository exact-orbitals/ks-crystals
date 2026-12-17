import ThermalCrystals.Ground.HilbertHardyIteration
import ThermalCrystals.Ground.HilbertHardyMollification

/-! # Weak Cartesian Hardy inequalities by mollification -/

noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ContDiff Convolution ENNReal

namespace ThermalCrystals.Ground

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {J : List (Fin n) → E n → H}

/-- Differentiating a mollification at any order up to the prescribed weak jet gives exactly
the mollification of that component. -/
theorem IsHilbertSobolevJet.mollified_derivative (hJ : IsHilbertSobolevJet p J)
    {ρ : E n → ℝ} (hd : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) {w : List (Fin n)}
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

/-- Smoothing contracts the complete ordered Cartesian seminorm, including multiplicities. -/
theorem IsHilbertSobolevJet.mollified_energy_le (hJ : IsHilbertSobolevJet p J)
    {ρ : E n → ℝ} (hd : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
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

private def bumps (n k : ℕ) : ContDiffBump (0 : E n) :=
  ⟨1 / ((k:ℝ)+1), 2 / ((k:ℝ)+1), by positivity,
    div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

variable [CompleteSpace H]

private theorem ae_tendsto_bumps {f : E n → H} (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Tendsto (fun k => ((bumps n k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
      atTop (𝓝 (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) _ _
    (hf.locallyIntegrable (by norm_num))
  · simpa [bumps, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  · exact Eventually.of_forall fun k => by simp [bumps, div_eq_mul_inv]

private theorem hardy_fatou {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ≥0∞} {G : α → ℝ≥0∞} {B : ℝ≥0∞}
    (hm : ∀ k, Measurable (F k)) (ht : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (G x)))
    (hb : ∀ k, (∫⁻ x, F k x ∂μ) ≤ B) : (∫⁻ x, G x ∂μ) ≤ B := by
  calc _ = ∫⁻ x, liminf (fun k => F k x) atTop ∂μ :=
           lintegral_congr_ae (ht.mono fun x hx => hx.liminf_eq.symm)
       _ ≤ liminf (fun k => ∫⁻ x, F k x ∂μ) atTop := lintegral_liminf_le hm
       _ ≤ B := by simpa using liminf_le_liminf (f := atTop) (Eventually.of_forall hb)

/-- The hidden top-order estimate for even Sobolev data in
dimension 2k+3. A radial representative is automatically even almost everywhere. -/
theorem hilbert_hardy_gradient_top_even (k : ℕ)
    {J : List (Fin (2*k+3)) → E (2*k+3) → H} (hJ : IsHilbertSobolevJet (k+3) J)
    (he : ∀ᵐ x ∂volume, J [] (-x) = J [] x) :
    (∫⁻ x, ENNReal.ofReal ((∑ j, ‖J [j] x‖^2) * ‖x‖ ^ (-(2*((k:ℝ)+2))))) ≤
      (4 * hardyIterationConstant (2*k+3) (k+1)) * hardyJetEnergy J (k+3) [] := by
  let n := 2*k+3
  let b := bumps n
  let ρ := fun q => (b q).normed (volume : Measure (E n))
  let U := fun q => ρ q ⋆[lsmul ℝ ℝ, volume] J []
  let g := fun q (j : Fin n) => ρ q ⋆[lsmul ℝ ℝ, volume] J [j]
  have hr (q) : ContDiff ℝ ∞ (ρ q) := (b q).contDiff_normed
  have hrc (q) : HasCompactSupport (ρ q) := (b q).hasCompactSupport_normed
  have hg (q) (j : Fin n) : Continuous (g q j) :=
    (hrc q).continuous_convolution_left _ (hr q).continuous
      ((hJ.memLp [j] (by simp)).locallyIntegrable (by norm_num))
  let F := fun q (x : E n) => ENNReal.ofReal ((∑ j, ‖g q j x‖^2) * ‖x‖ ^ (-(2*((k:ℝ)+2))))
  apply hardy_fatou (F := F)
  · intro q
    exact ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _
      (fun j _ => ((hg q j).norm.pow 2).measurable)).mul (measurable_norm.pow_const _))
  · have ht (j : Fin n) : ∀ᵐ x ∂volume, Tendsto (fun q => g q j x) atTop (𝓝 (J [j] x)) :=
      ae_tendsto_bumps (hJ.memLp [j] (by simp))
    filter_upwards [ae_all_iff.mpr ht] with x hx
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_finsetSum _ fun j _ => (hx j).norm.pow 2).mul_const _)
  · intro q
    have hu : ContDiff ℝ ∞ (U q) := (hrc q).contDiff_convolution_left _ (hr q)
      ((hJ.memLp [] (by simp)).locallyIntegrable (by norm_num))
    have hum (z : List (Fin n)) (hz : z.length < k+3) : MemLp (hardyCartesianDerivative (U q) z) 2 volume := by
      rw [show hardyCartesianDerivative (U q) z = _ from hJ.mollified_derivative (hr q) (hrc q) hz.le]
      exact (hilbert_mollifier_norm_sq_le (hrc q) (hr q).continuous (fun x => (b q).nonneg_normed x)
        ((b q).integral_normed) (hJ.memLp z hz.le)).1
    have hue (x : E n) : U q (-x) = U q x :=
      convolution_neg_of_neg_eq _ (ae_of_all _ (fun x => (b q).normed_neg x)) he
    have h0 := hardyCartesianDerivative_even_zero (hu.differentiable (by simp) 0) hue
    have h := hilbert_hardy_gradient_top_smooth k hu hum h0
    have hh (j : Fin n) : hardyCartesianDerivative (U q) [j] = g q j :=
      hJ.mollified_derivative (hr q) (hrc q) (by simp)
    simp_rw [hh] at h
    exact h.trans (mul_le_mul_right (hJ.mollified_energy_le (hr q) (hrc q)
      (fun x => (b q).nonneg_normed x) ((b q).integral_normed) _ _ (by simp)) _)

/-- The radial H2 estimate accepts any representative agreeing almost everywhere with a
function of the radius. No pointwise derivative or value at the origin is prescribed. -/
theorem hilbert_hardy_gradient_top_radial (k : ℕ)
    {J : List (Fin (2*k+3)) → E (2*k+3) → H} (hJ : IsHilbertSobolevJet (k+3) J)
    {u : ℝ → H} (hr : J [] =ᵐ[volume] fun x => u ‖x‖) :
    (∫⁻ x, ENNReal.ofReal ((∑ j, ‖J [j] x‖^2) * ‖x‖ ^ (-(2*((k:ℝ)+2))))) ≤
      (4 * hardyIterationConstant (2*k+3) (k+1)) * hardyJetEnergy J (k+3) [] := by
  apply hilbert_hardy_gradient_top_even k hJ
  have hn := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hr
  filter_upwards [hr, hn] with x hx hy
  simpa [Function.comp_def, hx] using hy


/-- Iterated Hardy inequality for an arbitrary weak Cartesian jet on all of ℝⁿ. No compact
support or weighted-integrability assumption is required. -/
theorem hilbert_hardy_iterate (hJ : IsHilbertSobolevJet p J) (hdim : 2*p < n) :
    (∫⁻ x, ENNReal.ofReal (‖J [] x‖^2 * ‖x‖^(-(2*(p:ℝ))))) ≤
      hardyIterationConstant n p * hardyJetEnergy J p [] := by
  cases n with
  | zero => omega
  | succ m =>
    let n := m+1
    let b := bumps n
    let ρ := fun q => (b q).normed (volume : Measure (E n))
    let U := fun q => ρ q ⋆[lsmul ℝ ℝ, volume] J []
    have hr (q) : ContDiff ℝ ∞ (ρ q) := (b q).contDiff_normed
    have hrc (q) : HasCompactSupport (ρ q) := (b q).hasCompactSupport_normed
    have hu (q) : ContDiff ℝ ∞ (U q) := (hrc q).contDiff_convolution_left _ (hr q)
      ((hJ.memLp [] (by simp)).locallyIntegrable (by norm_num))
    let F := fun q (x : E n) => ENNReal.ofReal (‖U q x‖^2 * ‖x‖^(-(2*(p:ℝ))))
    apply hardy_fatou (F := F)
    · intro q
      exact ENNReal.measurable_ofReal.comp (((hu q).continuous.norm.pow 2).measurable.mul
        (measurable_norm.pow_const _))
    · filter_upwards [ae_tendsto_bumps (hJ.memLp [] (by simp))] with x hx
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
