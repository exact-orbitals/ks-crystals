import ThermalCrystals.Ground.DyadicAssemblyBoundary
import ThermalCrystals.Ground.DyadicAssemblyCutoff
import ThermalCrystals.Ground.DyadicAssemblyWeak

/-! # Removal of the origin for physical Cartesian weak derivatives, including dimension one -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.DyadicAssembly

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {R e : ℝ} {f g : Space n → H} {i : Fin n}

/-- The weak derivative extends to every compact test in the ball as soon as its physical
dyadic boundary flux tends to zero. The test function and its gradient may be nonzero at zero. -/
theorem PartialOn.across_zero (partialDeriv : PartialOn R i f g) (hn : 0 < n) (hR : 0 < R)
    (shell : ShellBound R e f) (exponent : 0 < (e+n)/2-1)
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) (hg : MemLp g 2 (volume.restrict (ball 0 R)))
    (φ : Space n → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 R) :
    (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • f x) = -∫ x, φ x • g x := by
  let v := EuclideanSpace.single i (1:ℝ)
  let D := fun x => fderiv ℝ φ x v
  let dχ := fun m x => fderiv ℝ (cutoff n R m) x v
  let c := fun m => cutoff n R m * φ
  let b := fun m x => dχ m x * φ x
  have Dcont : Continuous D := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hd.continuous_fderiv (by simp))
  have hdf := integrable_test_smul measurableSet_ball hf Dcont (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have hgg := integrable_test_smul measurableSet_ball hg hd.continuous hc hs
  have reg (m) : ContDiff ℝ ∞ (c m) := (cutoff_smooth n R m).mul hd
  have bc (m) : Continuous (b m) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp ((cutoff_smooth n R m).continuous_fderiv (by simp))).mul hd.continuous
  have hb (m) : Integrable (fun x => b m x • f x) := integrable_test_smul measurableSet_ball hf (bc m) hc.mul_left
    (tsupport_mul_subset_right.trans hs)
  obtain ⟨K,hK,cutsize⟩ := cutoff_derivative_bound n hR v
  obtain ⟨P,φsize⟩ := hc.exists_bound_of_continuous hd.continuous
  have hP : 0 ≤ P := (norm_nonneg _).trans (φsize 0)
  have bsize (m x) : |b m x| ≤ K*P/dyadicShellRadius R m := by
    rw [show |b m x| = |dχ m x| * |φ x| from abs_mul ..]
    calc
      _ ≤ (K/dyadicShellRadius R m)*P := mul_le_mul (cutsize m x) (φsize x) (abs_nonneg _) (by positivity [dyadicShellRadius_pos hR m])
      _ = _ := by ring
  have bsupp (m x) (hx : x ∉ dyadicShell n R m) : b m x = 0 := by
    simp [b,dχ,cutoff_derivative_support n hR m v x hx]
  obtain ⟨C,_,ebnd⟩ := shell.boundary_integral hR (mul_nonneg hK hP) bsupp bsize
  have e0 : Tendsto (fun m => ∫ x, b m x • f x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) ebnd ((dyadicShellRadius_rpow_summable hR exponent).mul_left C).tendsto_atTop_zero
  have testid (m) : (∫ x, b m x • f x) + (∫ x, cutoff n R m x • (D x • f x)) =
      -∫ x, cutoff n R m x • (φ x • g x) := by
    have h0 : 0 ∉ tsupport (c m) := notMem_tsupport_iff_eventuallyEq.mpr
      ((cutoff_zero_near n R m).mono fun x hx => by simp [c,show cutoff n R m x = 0 from hx])
    have weak := partialDeriv (c m) (reg m) hc.mul_left (tsupport_mul_subset_right.trans hs) h0
    have diff (x) : fderiv ℝ (c m) x v = b m x + cutoff n R m x * D x := by
      have der := (((cutoff_smooth n R m).differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.mul
        ((hd.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
      rw [show fderiv ℝ (c m) x = _ from der.fderiv]
      simp [b,dχ,D,mul_comm,add_comm]
    have hχD : Integrable (fun x => cutoff n R m x • (D x • f x)) := by
      have tmp := integrable_test_smul measurableSet_ball hf ((cutoff_smooth n R m).continuous.mul Dcont)
        (hc.fderiv_apply ℝ v).mul_left (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ v).trans hs))
      simpa only [Pi.mul_apply,mul_smul] using tmp
    change (∫ x, fderiv ℝ (c m) x v • f x) = -∫ x, (c m) x • g x at weak
    simp only [diff,add_smul,mul_smul,integral_add (hb m) hχD] at weak
    simpa only [c,Pi.mul_apply,mul_smul] using weak
  have lim := e0.add (cutoff_integral_tendsto hn hR hdf)
  rw [zero_add] at lim
  exact tendsto_nhds_unique lim ((cutoff_integral_tendsto hn hR hgg).neg.congr fun m => (testid m).symm)

end ThermalCrystals.Ground.DyadicAssembly
