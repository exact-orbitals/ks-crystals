import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Interpolating the order-minus-one Ward multiplier

The exponents are fixed. Apply this to the matrix of integrals of a Fourier
kernel over two finite measurable partitions; the weights are the physical
volumes of the partition cells. -/
noncomputable section
open Complex Complex.HadamardThreeLines Set
namespace ThermalCrystals.SharedWard

def weightedMoment {ι : Type*} [Fintype ι] (m : ι → ℝ) (p : ℝ) (x : ι → ℂ) : ℝ :=
  ∑ i, m i * ‖x i‖ ^ p

def matrixPair {ι κ : Type*} [Fintype ι] [Fintype κ] (K : ι → κ → ℂ) (x : ι → ℂ) (y : κ → ℂ) : ℂ :=
  ∑ i, ∑ j, K i j * x i * y j

private def tilt (a : ℝ) (x z : ℂ) :=
  x * exp ((z - 1 / 2) * (a:ℂ) * (Real.log ‖x‖ : ℂ))

private theorem norm_tilt (a : ℝ) (x z : ℂ) (hp : 0 < 1 + (z.re-1/2)*a) :
    ‖tilt a x z‖ = ‖x‖ ^ (1 + (z.re-1/2)*a) := by
  by_cases hx : x = 0
  · rw [hx,norm_zero,Real.zero_rpow hp.ne']
    simp [tilt]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Real.rpow_add hn,Real.rpow_one,Real.rpow_def_of_pos hn]
  simp only [tilt,norm_mul,Complex.norm_exp]
  congr 2
  simp [Complex.mul_re,Complex.sub_re]
  ring

private def tiltCap (a : ℝ) (x : ℂ) := ‖x‖ * Real.exp (|a| * |Real.log ‖x‖|)

private theorem tilt_bound (a : ℝ) (x z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) : ‖tilt a x z‖ ≤ tiltCap a x := by
  change z.re ∈ Icc (0:ℝ) 1 at hz
  simp only [tilt,tiltCap,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have ex : ((z - 1/2)*(a:ℂ)*(Real.log ‖x‖:ℂ)).re = (z.re-1/2)*a*Real.log ‖x‖ := by
    simp [Complex.mul_re,Complex.sub_re]
  rw [ex]
  have hz' : |z.re - 1/2| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  calc
    _ ≤ |(z.re-1/2)*a*(Real.log ‖x‖)| := le_abs_self _
    _ = |z.re-1/2| * (|a| * |Real.log ‖x‖|) := by rw [abs_mul,abs_mul,mul_assoc]
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hz'

private theorem tilt_moment {ι : Type*} [Fintype ι] (m : ι → ℝ) (x : ι → ℂ) (a p : ℝ) (z : ℂ)
    (hp : 0 < 1+(z.re-1/2)*a) :
    weightedMoment m p (fun i => tilt a (x i) z) = weightedMoment m ((1+(z.re-1/2)*a)*p) x := by
  unfold weightedMoment
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_tilt a (x i) z hp,← Real.rpow_mul (norm_nonneg _)]

/-- The Hadamard interpolation step on arbitrary finite weighted partitions.
In particular, it allows zero function values, zero weights, and arbitrary
complex phases. Both input vectors are normalized by their 3/2 moments. -/
theorem matrixPair_three_halves_unit {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → κ → ℂ) (m : ι → ℝ) (n : κ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (left : ∀ x y, ‖matrixPair K x y‖ ≤ C * (weightedMoment m 2 x) ^ (1/2:ℝ) *
      (weightedMoment n (6/5) y) ^ (5/6:ℝ))
    (right : ∀ x y, ‖matrixPair K x y‖ ≤ C * (weightedMoment m (6/5) x) ^ (5/6:ℝ) *
      (weightedMoment n 2 y) ^ (1/2:ℝ))
    {x : ι → ℂ} {y : κ → ℂ}
    (hx : weightedMoment m (3/2) x ∈ Icc (0:ℝ) 1) (hy : weightedMoment n (3/2) y ∈ Icc (0:ℝ) 1) :
    ‖matrixPair K x y‖ ≤ C := by
  let f (z : ℂ) := matrixPair K (fun i => tilt (1/2) (x i) z) (fun j => tilt (-1/2) (y j) z)
  have df : Differentiable ℂ f := by unfold f matrixPair tilt; fun_prop
  have bdd : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨∑ i, ∑ j, ‖K i j‖ * tiltCap (1/2) (x i) * tiltCap (-1/2) (y j), ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    apply (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (norm_sum_le ..).trans ?_)
    apply Finset.sum_le_sum
    intro j _
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (tilt_bound _ _ z hz) (norm_nonneg _))
      (tilt_bound _ _ z hz) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
  have edge {a b c d : ℝ} (H : a ≤ C*b^c*d) (hb : b ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
      (hd : d ∈ Icc (0:ℝ) 1) : a ≤ C := by
    have bb := Real.rpow_le_one hb.1 hb.2 hc
    calc
      _ ≤ _ := H
      _ ≤ C*d := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC bb) hd.1
      _ ≤ C := mul_le_of_le_one_right hC hd.2
  have lo (z : ℂ) (hz : z ∈ re ⁻¹' {0}) : ‖f z‖ ≤ C := by
    have hz' : z.re = 0 := hz
    have h := left (fun i => tilt (1/2) (x i) z) (fun j => tilt (-1/2) (y j) z)
    have xa : weightedMoment m 2 (fun i => tilt (1/2) (x i) z) = weightedMoment m (3/2) x := by
      rw [tilt_moment m x (1/2) 2 z (by rw [hz']; norm_num),hz']; norm_num
    have ya : weightedMoment n (6/5) (fun j => tilt (-1/2) (y j) z) = weightedMoment n (3/2) y := by
      rw [tilt_moment n y (-1/2) (6/5) z (by rw [hz']; norm_num),hz']; norm_num
    rw [xa,ya] at h
    exact edge h hx (by norm_num) ⟨Real.rpow_nonneg hy.1 _,Real.rpow_le_one hy.1 hy.2 (by norm_num)⟩
  have hi (z : ℂ) (hz : z ∈ re ⁻¹' {1}) : ‖f z‖ ≤ C := by
    have hz' : z.re = 1 := hz
    have h := right (fun i => tilt (1/2) (x i) z) (fun j => tilt (-1/2) (y j) z)
    have xa : weightedMoment m (6/5) (fun i => tilt (1/2) (x i) z) = weightedMoment m (3/2) x := by
      rw [tilt_moment m x (1/2) (6/5) z (by rw [hz']; norm_num),hz']; norm_num
    have ya : weightedMoment n 2 (fun j => tilt (-1/2) (y j) z) = weightedMoment n (3/2) y := by
      rw [tilt_moment n y (-1/2) 2 z (by rw [hz']; norm_num),hz']; norm_num
    rw [xa,ya] at h
    exact edge h hx (by norm_num) ⟨Real.rpow_nonneg hy.1 _,Real.rpow_le_one hy.1 hy.2 (by norm_num)⟩
  have mid := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z:=1/2) (by
    change (1/2:ℂ).re ∈ Icc (0:ℝ) 1; norm_num) df.diffContOnCl bdd lo hi
  have sq : C ^ (1/2:ℝ) * C ^ (1/2:ℝ) = C := by
    rw [← Real.rpow_add_of_nonneg hC (by norm_num) (by norm_num)]
    norm_num
  have midB : f (1/2) = matrixPair K x y := by simp [f,tilt]
  rw [midB] at mid
  have mh : (1/2:ℂ).re = 1/2 := by norm_num
  rw [mh,show (1:ℝ)-1/2=1/2 by norm_num,sq] at mid
  exact mid

end ThermalCrystals.SharedWard
