module

public import ThermalCrystals.Ground.AxisBootstrapRadialLaplacian

/-! # Injectivity of restriction of a tag-radial harmonic polynomial to the axis -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dimension-dependent coefficient of the Laplacian of a radial power. -/
private def factor (d j : ℕ) : ℝ := 2*(j:ℝ)*(2*(j-1:ℕ)+(2*d+3:ℕ))

private theorem radialCoefficient_past (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) (y : Dim 1) :
    radialCoefficient P k (k+1) y=0 := by
  apply Finset.sum_eq_zero
  intro s _
  have hs : s.card≤k := by simpa using Finset.card_le_univ s
  simp only [ite_eq_right (show s.card≠2*(k+1) by omega)]

/-- The complete differential recursion for the smooth radial coefficients
follows from global joint harmonicity in the physical coordinates. -/
theorem radialCoefficient_recursion (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ)
    (hrad : TagRadialOn (homogeneousTerm P k) univ) (hharm : ∀ z, cartesianLaplacian (homogeneousTerm P k) z=0)
    {j : ℕ} (hj : j≤k) (y : Dim 1) :
    (2*((j:ℝ)+1)*(2*(j:ℝ)+(2*d+3:ℕ))) • radialCoefficient P k (j+1) y +
      partialLaplacian (radialCoefficient P k j) y=0 := by
  let b := radialCoefficient P k
  let C i := factor d i • b i y
  let D i := partialLaplacian (b i) y
  have Czero : C 0=0 := by simp [C,factor]
  have Cpast : C (k+1)=0 := by simp [C,b,radialCoefficient_past]
  let S := Finset.range (k+1)
  let A (i : ℕ) (x : Dim (2*d+1)) := (‖x‖^2)^i
  let F (i : ℕ) (w : Chart d) := A i w.1 • b i w.2
  have hA (i : ℕ) : ContDiff ℝ ∞ (A i) := (contDiff_norm_sq ℝ).pow _
  have hb (i : ℕ) : ContDiff ℝ ∞ (b i) := radialCoefficient_smooth P k i
  have hF (i : ℕ) : ContDiff ℝ ∞ (F i) := ((hA i).comp contDiff_fst).smul ((hb i).comp contDiff_snd)
  have rep : homogeneousTerm P k = fun w => ∑ i∈S, F i w :=
    funext fun w => homogeneousTerm_radialPolynomial P k hrad w.1 w.2
  have shift (t : ℝ) : (∑ i∈S, t^(i-1) • C i)=∑ i∈S, t^i • C (i+1) := by
    change (∑ i∈Finset.range (k+1), t^(i-1) • C i)=∑ i∈Finset.range (k+1), t^i • C (i+1)
    rw [Finset.sum_range_succ' (f := fun i => t^(i-1) • C i),Finset.sum_range_succ (f := fun i => t^i • C (i+1))]
    simp [Czero,Cpast]
  have eqn (t : ℝ) (ht : 0≤t) : (∑ i∈S, t^i • (C (i+1)+D i))=0 := by
    let e : Dim (2*d+1) := EuclideanSpace.basisFun _ ℝ 0
    let x := Real.sqrt t • e
    have hx : ‖x‖^2=t := by
      rw [show ‖x‖=‖Real.sqrt t‖*‖e‖ from norm_smul _ _,show ‖e‖=1 from (EuclideanSpace.basisFun _ ℝ).orthonormal.1 0,
        mul_one,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ht]
    have H := hharm (x,y)
    rw [rep,cartesianLaplacian_sum S F (fun i _ => hF i)] at H
    have term (i : ℕ) : cartesianLaplacian (F i) (x,y)=t^(i-1) • C i+t^i • D i := by
      rw [show F i=(fun z : Chart d => A i z.1 • b i z.2) by rfl,cartesianLaplacian_separated (hA i) (hb i)]
      change partialLaplacian (fun p : Dim (2*d+1) => (‖p‖^2)^i) x • b i y + (‖x‖^2)^i • D i = _
      rw [partialLaplacian_power,hx,mul_smul,smul_comm]
      rfl
    simpa only [term,Finset.sum_add_distrib,shift,smul_add] using H
  have bound : (fun t : ℝ => ∑ i∈Finset.range (k+1), t^i • (C (i+1)+D i)) =O[𝓝[>] 0] fun t => t^(k+1) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    rw [eqn t ht.le,norm_zero,zero_mul]
  have H := axial_coefficients_eq_zero_of_bigO (k+1) (fun i => C (i+1)+D i) bound j (by omega)
  simpa [C,D,factor,b] using H

/-- A homogeneous harmonic polynomial invariant under rotations of the tag
factor is completely determined by its restriction to the spectator axis. -/
theorem homogeneousTerm_eq_zero_of_axis (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ)
    (hrad : TagRadialOn (homogeneousTerm P k) univ) (hharm : ∀ z, cartesianLaplacian (homogeneousTerm P k) z=0)
    (haxis : ∀ y : Dim 1, homogeneousTerm P k (0,y)=0) (z : Chart d) : homogeneousTerm P k z=0 := by
  have hzero (i : ℕ) (hi : i≤k) : radialCoefficient P k i = 0 := by
    induction i with
    | zero =>
      funext y
      have H := haxis y
      rw [homogeneousTerm_radialPolynomial P k hrad,Finset.sum_range_succ'] at H
      simpa using H
    | succ i ih =>
      have prev := ih (by omega)
      funext y
      have h := radialCoefficient_recursion P k hrad hharm (j := i) (by omega) y
      rw [prev] at h
      simp [partialLaplacian] at h
      exact h.resolve_left (by push Not; constructor <;> positivity)
  rw [show z=(z.1,z.2) by rfl,homogeneousTerm_radialPolynomial P k hrad]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [hzero i (by simpa using hi),Pi.zero_apply,smul_zero]

end ThermalCrystals.Ground.AxisBootstrap
