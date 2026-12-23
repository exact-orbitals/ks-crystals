module

public import ThermalCrystals.Ground.PolarTestFunctions

/-! # Polar integration by parts for compactly supported vector fields -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module MvPolynomial
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Coordinate integration by parts, summed before taking spherical slices. -/
theorem weak_polar_flux {ι : Type*} [Fintype ι] (dir : ι → Fin 3) (V : ι → Phys → ℝ)
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hcs : ∀ i, HasCompactSupport (V i))
    {f : Phys → H} {g : Fin 3 → Phys → H} (hf : MemLp f 2 volume)
    (hg : ∀ c, MemLp (g c) 2 volume) (hw : HasHilbertWeakGradient f g) :
    (∫ r in Ioi (0 : ℝ), r ^ 2 • ∫ u : sphere (0 : Phys) 1,
      (∑ i, fderiv ℝ (V i) (r • (u : Phys)) (EuclideanSpace.single (dir i) 1)) •
        f (r • (u : Phys)) ∂sphMeasure) =
    -(∫ r in Ioi (0 : ℝ), r ^ 2 • ∫ u : sphere (0 : Phys) 1,
      ∑ i, V i (r • (u : Phys)) • g (dir i) (r • (u : Phys)) ∂sphMeasure) := by
  classical
  let D (i : ι) (x : Phys) := fderiv ℝ (V i) x (EuclideanSpace.single (dir i) 1)
  have hi (i : ι) : Integrable (fun x => D i x • f x) :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp ((hV i).continuous_fderiv (by simp)))
      ((hcs i).fderiv_apply ℝ _)
  have hj (i : ι) : Integrable (fun x => V i x • g (dir i) x) :=
    ((hg _).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (hV i).continuous (hcs i)
  have hcoord (i : ι) : (∫ x, D i x • f x) = -∫ x, V i x • g (dir i) x := by
    have h := hw (V i) (hV i) (hcs i) (EuclideanSpace.single (dir i) 1)
    simpa [D, Pi.single_apply, ite_smul] using h
  have hleft := integral_polar (integrable_finsetSum Finset.univ fun i _ => hi i)
  have hright := integral_polar (integrable_finsetSum Finset.univ fun i _ => hj i)
  simp only [Finset.sum_smul]
  change (∫ r in Ioi (0 : ℝ), r ^ 2 • ∫ u : sphere (0 : Phys) 1,
      ∑ i, D i (r • (u : Phys)) • f (r • (u : Phys)) ∂sphMeasure) = _
  rw [← hleft, ← hright, integral_finsetSum _ fun i _ => hi i,
    integral_finsetSum _ fun i _ => hj i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hcoord i

/-- Dividing by a radial monomial preserves a test supported in the positive half-line. -/
theorem div_pow_radial_test {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi 0) (n : ℕ) :
    ContDiff ℝ ∞ (fun r => ψ r / r ^ n) ∧
    HasCompactSupport (fun r => ψ r / r ^ n) ∧ tsupport (fun r => ψ r / r ^ n) ⊆ Ioi 0 := by
  have hsub : tsupport (fun r => ψ r / r ^ n) ⊆ tsupport ψ := by
    apply closure_mono
    exact fun r hr hz => hr (by simp [hz])
  refine ⟨contDiff_iff_contDiffAt.2 fun r => ?_, hc.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hs⟩
  by_cases hr : r = 0
  · subst r
    have h0 : (0 : ℝ) ∉ tsupport ψ := fun h => (lt_irrefl (0 : ℝ)) (hs h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds h0] with x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · exact hψ.contDiffAt.div (contDiffAt_id.pow _) (pow_ne_zero _ hr)

/-- Cancellation of the power introduced by the polar Jacobian and the solid harmonic. -/
theorem div_pow_radial_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (n : ℕ)
    {r : ℝ} (hr : 0 < r) :
    r ^ (n + 1) * deriv (fun s => ψ s / s ^ n) r +
      (n : ℝ) * r ^ n * (ψ r / r ^ n) = r * deriv ψ r := by
  have hd := ((hψ.differentiable (by simp) r).hasDerivAt.div
    (hasDerivAt_pow n r) (pow_ne_zero _ hr.ne')).deriv
  change deriv (fun s => ψ s / s ^ n) r = _ at hd
  rw [hd]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_add, pow_one]
    field_simp
    ring

end ThermalCrystals.Ground
