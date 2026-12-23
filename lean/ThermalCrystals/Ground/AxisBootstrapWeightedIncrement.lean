module

public import ThermalCrystals.Ground.AxisBootstrapIncrement

/-! # Two-scale estimates before dyadic summation -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- Dyadic jets indexed by length. -/
def jet {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (Chart d)) (u : Chart d → E) (t : ℝ) (k : ℕ) (w : Chart d) :=
  iteratedFDeriv ℝ k (average Ω (kernel d) t⁻¹ u) w

private theorem cancelPole {t : ℝ} (ht : 0<t) (k m : ℕ) :
    t^(k+2)*t⁻¹^(m+1+k)*(2*t)^m = 2^m*t := by
  simp only [pow_add,pow_one,mul_pow,inv_pow,pow_two]
  field_simp [ht.ne']

private theorem cancelRegular {t : ℝ} (ht : 0<t) (k m : ℕ) :
    t^(k+2)*t⁻¹^(m+k)*(2*t)^m = 2^m*t^2 := by
  simp only [pow_add,mul_pow,inv_pow]
  field_simp [ht.ne']

/-- Relative to a coarse chart radius R, the three types of sources give
R^q t, R^p t² and R^h t. Only the last source needs the weighted pole estimate. -/
theorem WeakPoissonOn.weighted_jet_increment {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Set (Chart d)} {u f : Chart d → E}
    (hpde : WeakPoissonOn Ω u f) (hu : IntegrableOn u Ω) (hf : IntegrableOn f Ω)
    {w : Chart d} {t R q p h a b c : ℝ} (ht : 0<t) (htR : 2*t≤R) (hw : ‖w‖≤R)
    (hball : ball w (2*t)⊆Ω) (hq : 0≤q) (hp : 0≤p) (hh : 0≤h) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hs : ∀ᵐ z ∂volume.restrict (ball w (2*t)),
      ‖f z‖ ≤ a*radius z^q*poles z + b*radius z^p + c*radius z^h*poles z) (k : ℕ) :
    t^k * ‖jet Ω u t k w - jet Ω u (t/2) k w‖ ≤
      2*jetBound (differenceTest d) k *
        ((a*(4*R)^q+c*(4*R)^h)*chartPoleConstant d*2^(2*d+5)*t +
          b*(4*R)^p*volumeConstant d*2^(dimension d)*t^2) := by
  have hi := hpde.jet_difference_bound hu hf (inv_pos.mpr ht) (by simpa only [inv_inv] using hball) k
  simp only [inv_inv] at hi
  have hsi := (weighted_source_mass (by positivity : 0<2*t) htR hw hq hp hh ha hb hc
    (hf.mono_set hball).aestronglyMeasurable hs).2
  have hJ := jetBound_nonneg (differenceTest d) k
  have hprod := mul_le_mul_of_nonneg_left (hi.trans <| mul_le_mul_of_nonneg_left hsi
    (by positivity)) (pow_nonneg ht.le (k+2))
  have hl : t^(k+2)*(t⁻¹)^2=t^k := by rw [pow_add,inv_pow]; field_simp [ht.ne']
  have hinv : (t/2)⁻¹=2*t⁻¹ := by rw [inv_div,div_eq_mul_inv]
  have hP := cancelPole ht k (2*d+5)
  have hB := cancelRegular ht k (dimension d)
  change t^(k+2)*t⁻¹^(dimension d+k)*(2*t)^(2*d+5)=2^(2*d+5)*t at hP
  rw [← mul_assoc,hl] at hprod
  simp only [jet,hinv]
  apply hprod.trans_eq
  linear_combination
    2*jetBound (differenceTest d) k*((a*(4*R)^q+c*(4*R)^h)*chartPoleConstant d)*hP +
    2*jetBound (differenceTest d) k*(b*(4*R)^p*volumeConstant d)*hB

end ThermalCrystals.Ground.AxisBootstrap
