module

public import ThermalCrystals.Ground.AxisBootstrapWeightedIncrement
public import ThermalCrystals.Ground.AxisBootstrapApproximation
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The local approximation includes points away from both poles -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The sharp scale factor in the Coulomb part of the local test. -/
def poleEnvelope (d : ℕ) (q h a c R : ℝ) :=
  (a*(4*R)^q+c*(4*R)^h)*chartPoleConstant d*2^(2*d+5)

/-- The regular-source coefficient in the local smoothing bound. -/
def regularEnvelope (d : ℕ) (p b R : ℝ) := b*(4*R)^p*volumeConstant d*2^(dimension d)

theorem jet_zero_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (Chart d)) (u : Chart d → E) (t s : ℝ) (w : Chart d) :
    ‖jet Ω u t 0 w-jet Ω u s 0 w‖ = ‖average Ω (kernel d) t⁻¹ u w-average Ω (kernel d) s⁻¹ u w‖ := by
  simp only [jet,iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map]

/-- The smoothing error is bounded by the pole coefficient times the radius and the regular
coefficient times its square. -/
theorem WeakPoissonOn.local_error {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Set (Chart d)} {u f : Chart d → E}
    (hpde : WeakPoissonOn Ω u f) (hu : IntegrableOn u Ω) (hf : IntegrableOn f Ω)
    {w : Chart d} (hcont : ContinuousAt u w) {t R q p h a b c : ℝ}
    (ht : 0<t) (htR : 2*t≤R) (hw : ‖w‖≤R) (hball : ball w (2*t)⊆Ω)
    (hq : 0≤q) (hp : 0≤p) (hh : 0≤h) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hs : ∀ᵐ z ∂volume.restrict (ball w (2*t)),
      ‖f z‖ ≤ a*radius z^q*poles z + b*radius z^p + c*radius z^h*poles z) :
    ‖average Ω (kernel d) t⁻¹ u w-u w‖ ≤ 4*jetBound (differenceTest d) 0 *
      (poleEnvelope d q h a c R*t + regularEnvelope d p b R*t^2) := by
  let r : ℝ := 1/2
  let t' (n : ℕ) := t*r^n
  let A (n : ℕ) := average Ω (kernel d) (t' n)⁻¹ u w
  let P := poleEnvelope d q h a c R
  let Q := regularEnvelope d p b R
  let J := jetBound (differenceTest d) 0
  have hJ : 0≤J := jetBound_nonneg ..
  have hR : 0≤R := (norm_nonneg w).trans hw
  have hV : 0≤volumeConstant d := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hQ : 0≤Q := by dsimp only [Q,regularEnvelope]; positivity
  have hT (n : ℕ) : 0<t' n := by dsimp [t',r]; positivity
  have hle (n : ℕ) : r^n ≤ 1 := pow_le_one₀ (by norm_num [r]) (by norm_num [r])
  have hsub (n : ℕ) : 2*t' n≤2*t := by
    dsimp only [t']; linarith [mul_le_mul_of_nonneg_left (hle n) ht.le]
  have step (n : ℕ) : dist (A n) (A (n+1)) ≤ (2*J*(P*t+Q*t^2))*r^n := by
    have hb' := ball_subset_ball (x := w) (hsub n)
    have H := hpde.weighted_jet_increment hu hf (hT n) ((hsub n).trans htR) hw (hb'.trans hball)
      hq hp hh ha hb hc (ae_mono (Measure.restrict_mono_set _ hb') hs) 0
    rw [pow_zero,one_mul,jet_zero_sub] at H
    have he : t' (n+1)=t' n/2 := by dsimp [t',r]; rw [pow_succ]; ring
    rw [dist_eq_norm]
    apply (show ‖A n-A (n+1)‖ ≤ 2*J*(P*t' n+Q*(t' n)^2) by simpa only [A,he,P,Q,J,
      poleEnvelope,regularEnvelope] using H).trans
    apply le_trans _ (le_of_eq (show 2*J*(P*t*r^n+Q*t^2*r^n)=(2*J*(P*t+Q*t^2))*r^n by ring))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hpow : (r^n)^2≤r^n := by nlinarith [mul_le_mul_of_nonneg_left (hle n) (show 0≤r^n by dsimp [r]; positivity)]
    dsimp only [t']
    nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hQ (sq_nonneg t))]
  have hlim : Tendsto t' atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall hT⟩
    simpa [t'] using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤r by norm_num [r]) (by norm_num [r])).const_mul t
  have hΩ : Ω∈𝓝 w := mem_of_superset (ball_mem_nhds _ (by positivity : 0<2*t)) hball
  have key := dist_le_of_le_geometric_of_tendsto₀ r _ (by norm_num [r]) step
    ((average_tendsto hu hΩ hcont).comp hlim)
  simp only [A,t',pow_zero,mul_one,dist_eq_norm] at key
  calc _ ≤ _ := key
       _ = _ := by dsimp [r,J,P,Q]; ring

end ThermalCrystals.Ground.AxisBootstrap
