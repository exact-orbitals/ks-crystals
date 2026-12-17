import ThermalCrystals.QuotientHarmonicDecayScale
import ThermalCrystals.QuotientHarmonicDecaySobolev

/-! Ball averages and scalar L² norms under physical dilations. -/
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.HarmonicDecay
open CoulombSystems

theorem pull_ball_average (f : Phys → ℝ) (c : Phys) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    (⨍ x in ball (0:Phys) s, f (c+R • x)) = ⨍ x in ball c (R*s), f x := by
  have hvol := pull_ball_integral (fun _ => (1:ℝ)) c hR s
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hvol
  rw [setAverage_eq,setAverage_eq,pull_ball_integral f c hR s,hvol]
  simp only [smul_eq_mul,mul_inv_rev,inv_inv]
  field_simp

theorem pull_ball_lpNorm {f : Phys → ℝ} {c : Phys} {R s : ℝ} (hR : 0 < R)
    (hf : MemLp f 2 (volume.restrict (ball c (R*s)))) :
    lpNorm (fun x => f (c+R • x)) 2 (volume.restrict (ball 0 s)) =
    (Real.sqrt (R^3))⁻¹ * lpNorm f 2 (volume.restrict (ball c (R*s))) := by
  have h := pull_ball_integral (fun x => ‖f x‖^2) c hR s
  rw [integral_sq_eq_lpNorm_sq (pull_memLp hR hf),integral_sq_eq_lpNorm_sq hf] at h
  have hs := Real.sq_sqrt (pow_nonneg hR.le 3)
  apply (sq_eq_sq₀ lpNorm_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) lpNorm_nonneg)).mp
  rwa [mul_pow,inv_pow,hs]

/-- Transport a unit-ball oscillation estimate to all balls, permitting an arbitrary
constant reference value on the large ball. -/
theorem scale_component_decay {C : ℝ}
    (hu : ∀ {f : Phys → ℝ}, MemLp f 2 (volume.restrict (ball 0 1)) → harmonicOnBall f 0 1 →
      ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/4 →
      lpNorm (fun x => f x - ⨍ y in ball 0 θ, f y) 2 (volume.restrict (ball 0 θ)) ≤
      C*θ^2*lpNorm f 2 (volume.restrict (ball 0 1)))
    {f : Phys → ℝ} {c : Phys} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (ht : θ ≤ 1/4)
    (hf : MemLp f 2 (volume.restrict (ball c R))) (hh : harmonicOnBall f c R) (m : ℝ) :
    lpNorm (fun x => f x - ⨍ y in ball c (R*θ), f y) 2 (volume.restrict (ball c (R*θ))) ≤
    C*θ^2*lpNorm (fun x => f x-m) 2 (volume.restrict (ball c R)) := by
  let B := ball c (R*θ)
  let v := fun x => f x-m
  have hsub : B ⊆ ball c R := ball_subset_ball (by nlinarith [mul_le_mul_of_nonneg_left ht hR.le])
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (ball c R)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hv : MemLp v 2 (volume.restrict (ball c R)) := hf.sub (memLp_const m)
  have hvt : MemLp v 2 (volume.restrict (ball c (R*1))) := by simpa only [mul_one] using hv
  have ha := hu (pull_memLp hR hvt) (pull_harmonic hR (sub_const_harmonic hf hh m)) hθ ht
  have hb := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hm : (⨍ y in B, v y) = (⨍ y in B, f y)-m := by
    rw [show v = f - fun _ => m from rfl,average_sub (hb.integrable (by norm_num)) (integrable_const m),
      setAverage_const (measure_ball_pos volume c (mul_pos hR hθ)).ne' measure_ball_lt_top.ne]
  rw [pull_ball_average v c hR θ,hm,pull_ball_lpNorm hR hvt,mul_one] at ha
  let w := fun x => f x - ⨍ y in B, f y
  have hw : MemLp w 2 (volume.restrict B) := hb.sub (memLp_const _)
  have he : (fun x => v (c+R • x) - ((⨍ y in B, f y)-m)) = fun x => w (c+R • x) := by
    funext x; dsimp [w,v]; ring
  rw [he,pull_ball_lpNorm hR hw] at ha
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hR 3)))).mp (by simpa only [mul_left_comm] using ha)

end ThermalCrystals.HarmonicDecay
