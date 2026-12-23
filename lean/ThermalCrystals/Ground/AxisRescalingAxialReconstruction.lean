module

public import ThermalCrystals.Ground.AxisBootstrapAxialInjectivity
public import ThermalCrystals.Ground.AxisRescalingFiniteGrowth
public import ThermalCrystals.Ground.AxisRescalingFiniteTaylor
public import Mathlib.Analysis.Analytic.CPolynomial

/-! The finite harmonic blow-up is determined by its spectator-axis values. -/

@[expose] public noncomputable section
open Set Metric MeasureTheory Filter Asymptotics
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

private theorem zero_ray_coeffs {l : ℕ} (c : ℕ → ℂ)
    (h : ∀ t : ℝ, 0 < t → ∑ k ∈ Finset.range l, t^k • c k = 0) :
    ∀ k < l, c k = 0 := by
  apply axial_coefficients_eq_zero_of_bigO l c
  apply IsBigO.of_bound 0
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [h t ht, norm_zero, zero_mul]

/-- A globally weak harmonic profile of polynomial growth is exactly the
finite Taylor polynomial in the original product chart. -/
theorem global_harmonic_eq_axis_polynomial {d : ℕ} {H : Chart d → ℂ}
    (hH : Continuous H) (h : ∀ R : ℝ, WeakPoissonOn (ball 0 R) H 0)
    {b : ℝ} (hb : 0 ≤ b) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ z : Chart d, ‖H z‖ ≤ M*(1+‖z‖)^b) :
    ∀ z, H z = polynomial (fun k => iteratedFDeriv ℝ k H 0) ⌊b⌋₊ z := by
  intro z
  exact finite_taylor_of_iteratedFDeriv_zero (contDiff_of_global_zero_source hH h)
    (iteratedFDeriv_eq_zero_of_global_growth hH h hM hb hg
      (by simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one b)) z

/-- Axis restriction is injective on these tag-radial polynomial-growth
solutions. The harmonic recurrence determines each homogeneous term from its axis restriction. -/
theorem global_harmonic_zero_of_zero_axis {d : ℕ} {H : Chart d → ℂ}
    (hH : Continuous H) (h : ∀ R : ℝ, WeakPoissonOn (ball 0 R) H 0)
    {b : ℝ} (hb : 0 ≤ b) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ z : Chart d, ‖H z‖ ≤ M*(1+‖z‖)^b)
    (hr : TagRadialOn H univ) (ha : ∀ y : Dim 1, H (0,y) = 0) : H = 0 := by
  let n := ⌊b⌋₊
  let P : FormalMultilinearSeries ℝ (Chart d) ℂ := fun k => iteratedFDeriv ℝ k H 0
  let V := homogeneousTerm P
  have hrep (z : Chart d) : H z = ∑ k ∈ Finset.range (n+1), V k z :=
    global_harmonic_eq_axis_polynomial hH h hb hM hg z
  have hexp : (fun z => H z-polynomial P n z) =o[𝓝 0] fun z => radius z^(n:ℝ) := by
    apply IsLittleO.of_bound
    intro ε hε
    exact .of_forall fun z => by
      change ‖H z-∑ k ∈ Finset.range (n+1), V k z‖ ≤ _
      rw [hrep z, sub_self, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg _)
  have hsource : VanishingSource (0 : Chart d → ℂ) (n:ℝ) := by
    intro ε hε
    refine ⟨0,0,0,0,0,0,1,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,zero_lt_one,?_,?_⟩
    · exact .of_forall (fun z => by simp)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simpa only [totalBound, poleEnvelope, regularEnvelope, zero_mul, zero_add] using
        mul_nonneg hε.le (Real.rpow_nonneg ht'.le (n:ℝ))
  have hharm {k : ℕ} (hk : k≤n) (z : Chart d) : cartesianLaplacian (V k) z=0 :=
    (h 1).harmonic_coefficient zero_lt_one le_rfl (integrable_zero _ _ _)
      hH.continuousOn hsource hexp hk z
  have ray (t : ℝ) (z : Chart d) :
      H (t•z) = ∑ k ∈ Finset.range (n+1), t^k • V k z := by
    rw [hrep (t•z)]
    simp only [V, homogeneousTerm_smul]
  have hrad {k : ℕ} (hk : k≤n) : TagRadialOn (V k) univ := by
    intro x x' y _ hx
    have Hsame (t : ℝ) : H (t • (x,y)) = H (t • (x',y)) := by
      simp only [Prod.smul_mk]
      apply hr _ _ _ (mem_univ _)
      rw [norm_smul, norm_smul, hx]
    have he := zero_ray_coeffs (l := n+1) (fun j => V j (x,y)-V j (x',y)) (fun t _ => by
      simp only [smul_sub, Finset.sum_sub_distrib, ← ray, Hsame, sub_self]) k (Nat.lt_succ_of_le hk)
    exact sub_eq_zero.mp he
  have hav {k : ℕ} (hk : k≤n) (y : Dim 1) : V k (0,y) = 0 :=
    zero_ray_coeffs (l := n+1) (fun j => V j (0,y)) (fun t _ => by
      rw [← ray, Prod.smul_mk, smul_zero, ha]) k (Nat.lt_succ_of_le hk)
  funext z
  rw [hrep]
  apply Finset.sum_eq_zero
  intro k hk
  have hkn : k≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact homogeneousTerm_eq_zero_of_axis P k (hrad hkn) (hharm hkn) (hav hkn) z

/-- The recovered trace is analytic at every point on the axis, including the origin. -/
theorem axis_analytic_of_polynomial {d : ℕ} {H : Chart d → ℂ}
    {P : FormalMultilinearSeries ℝ (Chart d) ℂ} {n : ℕ}
    (hpoly : ∀ z, H z = polynomial P n z) (y : Dim 1) :
    AnalyticAt ℝ (fun w : Dim 1 => H (0,w)) y := by
  simp_rw [hpoly, polynomial]
  apply Finset.analyticAt_fun_sum
  intro k _
  let i : Dim 1 →L[ℝ] Chart d := (0 : Dim 1 →L[ℝ] Dim (2*d+1)).prod (ContinuousLinearMap.id ℝ (Dim 1))
  let I : Dim 1 →L[ℝ] (Fin k → Chart d) := ContinuousLinearMap.pi (fun _ => i)
  exact ((P k).analyticAt.comp (I.analyticAt y)).const_smul

end ThermalCrystals.Ground.AxisBootstrap
