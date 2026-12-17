import ThermalCrystals.Ground.AxisBootstrapSource

/-! # Vanishing scaled errors from the weak equation on the physical chart -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

theorem WeakPoissonOn.small_errors {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {L β : ℝ} (hL : 0<L)
    {u f : Chart d → E} (hpde : WeakPoissonOn (ball 0 L) u f) (hu : IntegrableOn u (ball 0 L))
    (hf : IntegrableOn f (ball 0 L)) (hcont : ContinuousOn u (ball 0 L)) (hsource : VanishingBudget f β)
    (k : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ w : Chart d, ‖w‖≤t →
      t^k*‖jet (ball 0 L) u t k w-jet (ball 0 L) u (t/2) k w‖ ≤ ε*t^β ∧
      ‖average (ball 0 L) (kernel d) t⁻¹ u w-u w‖ ≤ ε*t^β := by
  let J₀ := jetBound (differenceTest d) 0
  let Jk := jetBound (differenceTest d) k
  let D := 1+4*J₀+2*Jk
  have hj₀ : 0≤J₀ := jetBound_nonneg ..
  have hj : 0≤Jk := jetBound_nonneg ..
  have hD : 0<D := by dsimp only [D]; positivity
  obtain ⟨q,p,h,a,b,c,R,hq,hp,hh,ha,hb,hc,hR,hs,hcost⟩ := hsource (ε/D) (div_pos hε hD)
  have hwin {w : Chart d} {t X : ℝ} (hw : ‖w‖≤t) (hX : t<X/4) :
      ball w (2*t)⊆ball 0 X := by
    intro z hz
    rw [mem_ball_zero_iff]
    have hzw : ‖z-w‖<2*t := by simpa only [mem_ball,dist_eq_norm] using hz
    linarith [norm_le_norm_sub_add z w,norm_nonneg w]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<L/4 by positivity)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<R/4 by positivity)),hcost] with t ht htL htR hcst w hw
  change 0<t at ht
  have hball := hwin hw htL
  have hs' := ae_mono (Measure.restrict_mono_set _ (hwin hw htR)) hs
  have hwr : ‖w‖≤2*t := by linarith
  have hnear := hcont.continuousAt (isOpen_ball.mem_nhds (show w∈ball 0 L from
    hball (mem_ball_self (by positivity))))
  have h₁ := hpde.weighted_jet_increment hu hf ht le_rfl hwr hball hq hp hh ha hb hc hs' k
  have h₂ := hpde.local_error hu hf hnear ht le_rfl hwr hball hq hp hh ha hb hc hs'
  have scale (C : ℝ) (hC : 0≤C) (hCD : C≤D) : C*budget d q p h a b c t ≤ ε*t^β := by
    apply (mul_le_mul_of_nonneg_left hcst hC).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
    rw [mul_comm,div_mul_eq_mul_div,div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left hCD hε.le
  exact ⟨h₁.trans (scale (2*Jk) (by positivity) (by dsimp [D]; linarith)),
    h₂.trans (scale (4*J₀) (by positivity) (by dsimp [D]; linarith))⟩

end ThermalCrystals.Ground.AxisBootstrap
