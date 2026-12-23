module

public import ThermalCrystals.Ground.AxisBootstrapKernel

/-! # The Euclidean chart Laplacian and the divergence of the radial test field -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- Indices of the Euclidean coordinates in the two factors. -/
abbrev Coord (d : ℕ) := Fin (2*d+3) ⊕ Fin 3

/-- The coordinate unit vector in the joint chart. -/
def axis {d : ℕ} (i : Coord d) : Chart d := match i with
  | .inl j => (EuclideanSpace.basisFun _ ℝ j,0)
  | .inr j => (0,EuclideanSpace.basisFun _ ℝ j)

/-- Trace in the physical orthonormal coordinates of the two Euclidean factors. -/
def laplacian {d : ℕ} (f : Chart d → ℝ) (z : Chart d) :=
  ∑ i : Coord d, fderiv ℝ (fun x => fderiv ℝ f x (axis i)) z (axis i)

/-- The continuous linear functional of pairing with a chart vector. -/
def dotMap {d : ℕ} (v : Chart d) : Chart d →L[ℝ] ℝ :=
  (innerSL ℝ v.1).comp (ContinuousLinearMap.fst _ _ _) +
    (innerSL ℝ v.2).comp (ContinuousLinearMap.snd _ _ _)

theorem dotMap_apply {d : ℕ} (v z : Chart d) : dotMap v z=dot z v := by
  simp [dotMap,dot,real_inner_comm]

theorem frame_expansion {d : ℕ} (z : Chart d) :
    ∑ i : Coord d, dot z (axis i) • axis i = z := by
  rw [Fintype.sum_sum_type]
  have hX := (EuclideanSpace.basisFun _ ℝ).sum_repr z.1
  have hY := (EuclideanSpace.basisFun _ ℝ).sum_repr z.2
  apply Prod.ext
  · simpa [axis,dot,EuclideanSpace.inner_single_right,Prod.fst_sum] using hX
  · simpa [axis,dot,EuclideanSpace.inner_single_right,Prod.snd_sum] using hY

theorem axis_dot_self {d : ℕ} (i : Coord d) : dot (axis i) (axis i) = 1 := by
  rcases i with i | i <;> simp [axis,dot]

/-- The radial test potential satisfies the divergence identity for the normalized kernel. -/
theorem laplacian_potential {d : ℕ} (z : Chart d) :
    laplacian (potential d) z = -(dimension d:ℝ)*kernel d z - fderiv ℝ (kernel d) z z := by
  have hk := ((kernel_smooth d).differentiable (by simp)).differentiableAt (x := z)
  have hdr (i : Coord d) := (((dotMap (axis i)).hasFDerivAt (x := z)).neg.mul hk.hasFDerivAt).fderiv
  have entry (i : Coord d) : fderiv ℝ (fun x => fderiv ℝ (potential d) x (axis i)) z (axis i) =
      -(kernel d z) - dot z (axis i) * fderiv ℝ (kernel d) z (axis i) := by
    simp only [potential_fderiv,← dotMap_apply]
    change (fderiv ℝ (-((dotMap (axis i)) : Chart d → ℝ) * kernel d) z) (axis i) = _
    rw [hdr i]
    simp [dotMap_apply,axis_dot_self]
    ring
  have ht := congrArg (fderiv ℝ (kernel d) z) (frame_expansion z)
  simp only [map_sum,map_smul,smul_eq_mul] at ht
  simp only [laplacian,entry,Finset.sum_sub_distrib,ht,Finset.sum_const,Finset.card_univ,
    Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,dimension]
  push_cast
  ring

end ThermalCrystals.Ground.AxisBootstrap
