module

public import ThermalCrystals.Ground.LiftDriftSource
public import ThermalCrystals.Ground.HilbertHardyWeak

/-! # Strong convergence of Hilbert-valued mollifications -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity


variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The same normalized compact kernel acts on all form and kinetic rows. -/
def energyKernel (n k : ℕ) : Euclid n → ℝ := (shrinkingBump n k).normed volume

/-- The pointwise convolution of one energy row with a compact smooth kernel. -/
def smoothRow (k : ℕ) (u : Column n H) : Euclid n → H :=
  energyKernel n k ⋆[lsmul ℝ ℝ, volume] (⇑u)

omit [CompleteSpace H] in
private theorem kernel_mass (k : ℕ) (u : Column n H) :
    MemLp (smoothRow k u) 2 volume ∧
    (∫ x, ‖smoothRow k u x‖^2) ≤ ∫ x, ‖u x‖^2 :=
  hilbert_mollifier_norm_sq_le (shrinkingBump n k).hasCompactSupport_normed
    (shrinkingBump n k).continuous_normed (shrinkingBump n k).nonneg_normed (shrinkingBump n k).integral_normed (Lp.memLp u)

omit [CompleteSpace H] in
theorem smoothRow_memLp (k : ℕ) (u : Column n H) : MemLp (smoothRow k u) 2 volume :=
  (kernel_mass k u).1

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem square_integrable {u : Euclid n → H} (m : MemLp u 2 volume) :
    Integrable (fun x => ‖u x‖^2) := m.integrable_norm_pow (by norm_num)

omit [CompleteSpace H] in
private theorem square_distance (u : Column n H) (k : ℕ) :
    ‖jetColumn (smoothRow k u)-u‖^2=∫ x, ‖smoothRow k u x-u x‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (jetColumn (smoothRow k u)) u,jetColumn_ae (smoothRow_memLp k u)] with x h j
  simp only [h,Pi.sub_apply,j,real_inner_self_eq_norm_sq]

/-- The physical convolution approaches the given representative in L².
The proof uses pointwise differentiation of normalized bumps and contraction
of the integrated quadratic norm, so it also applies to infinite-dimensional fibres. -/
theorem smoothRow_tendsto (u : Column n H) :
    Tendsto (fun k => jetColumn (smoothRow k u)) atTop (𝓝 u) := by
  let f := fun k => smoothRow k u
  let p := fun k x => max 0 (4*‖u x‖^2-‖f k x+u x‖^2)
  have m := fun k => smoothRow_memLp k u
  have mu := Lp.memLp u
  have dom : Integrable (fun x => 4*‖u x‖^2) := (square_integrable mu).const_mul 4
  have nonneg (k : ℕ) (x : Euclid n) : 0≤p k x := le_max_left _ _
  have bound (k : ℕ) (x : Euclid n) : ‖p k x‖≤4*‖u x‖^2 := by
    rw [Real.norm_of_nonneg (nonneg k x)]
    exact max_le (by positivity) (by linarith only [sq_nonneg ‖f k x+u x‖])
  have meas (k : ℕ) : AEStronglyMeasurable (p k) volume :=
    (aemeasurable_const.max ((aemeasurable_const.mul (mu.aestronglyMeasurable.norm.aemeasurable.pow_const 2)).sub
      (((m k).aestronglyMeasurable.add mu.aestronglyMeasurable).norm.aemeasurable.pow_const 2))).aestronglyMeasurable
  have pm (k : ℕ) : Integrable (p k) := dom.mono' (meas k) (ae_of_all _ (bound k))
  have tends : ∀ᵐ x ∂volume, Tendsto (fun k => p k x) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_shrinkingBump (Lp.memLp u)] with x hx
    have h : Tendsto (fun k => f k x) atTop (𝓝 (u x)) := hx
    have z : ‖u x+u x‖^2=4*‖u x‖^2 := by
      simpa only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] using
        (show ‖u x+u x‖^2+‖u x-u x‖^2 = 4*‖u x‖^2 by rw [parallelogram_law_with_norm ℝ]; ring)
    simpa only [z,sub_self,max_self] using
      (tendsto_const_nhds.max (tendsto_const_nhds.sub ((h.add_const (u x)).norm.pow 2)) :
        Tendsto (fun k => p k x) atTop (𝓝 (max 0 (4*‖u x‖^2-‖u x+u x‖^2))))
  have small : Tendsto (fun k => ∫ x, p k x) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun x => 4*‖u x‖^2)
      (f:=fun _ => (0:ℝ)) meas dom (fun k => ae_of_all _ (bound k)) tends
  have upper (k : ℕ) : (∫ x, ‖f k x-u x‖^2)≤∫ x, p k x := by
    have mf := square_integrable (m k)
    have muu := square_integrable mu
    have sub : Integrable (fun x => ‖f k x‖^2-‖u x‖^2) := mf.sub muu
    have d : Integrable (fun x => 2*(‖f k x‖^2-‖u x‖^2)) := sub.const_mul 2
    have mi : Integrable (fun x => 2*(‖f k x‖^2-‖u x‖^2)+p k x) := d.add (pm k)
    have one : (∫ x, ‖f k x-u x‖^2) ≤ ∫ x, 2*(‖f k x‖^2-‖u x‖^2)+p k x := by
      apply integral_mono (square_integrable ((m k).sub mu)) mi
      intro x
      have h := le_max_right (0:ℝ) (4*‖u x‖^2-‖f k x+u x‖^2)
      change ‖f k x-u x‖^2≤2*(‖f k x‖^2-‖u x‖^2)+max 0 (4*‖u x‖^2-‖f k x+u x‖^2)
      linarith only [parallelogram_law_with_norm ℝ (f k x) (u x),h]
    have split : (∫ x, ‖f k x‖^2-‖u x‖^2)=(∫ x, ‖f k x‖^2)-(∫ x, ‖u x‖^2) := integral_sub mf muu
    rw [integral_add d (pm k),integral_const_mul,split] at one
    have contract : (∫ x, ‖f k x‖^2) ≤ ∫ x, ‖u x‖^2 := (kernel_mass k u).2
    linarith only [one,contract]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have lim := squeeze_zero (fun k => sq_nonneg ‖jetColumn (smoothRow k u)-u‖)
    (fun k => (square_distance u k).le.trans (upper k)) small
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp lim

end ThermalCrystals.Ground.LiftRegularity
