import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveCut
import ThermalCrystals.Ground.OneHoleJetLiftPoleStep

/-! # The singular weights on the third drift derivative

For t = xᵢ f, the third pole uses f/r². The derivative of t at the
second pole uses f/r² and Df/r. The first pole on the Hessian is
ordinary three-dimensional Hardy. These are L² claims before extending
the product across the puncture.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
variable {k : ℕ} {A B D : ℝ} {u v : Column 3 H}

def OneHoleLocalPole (k : ℕ) (u : Column 3 H) (B : ℝ) : Prop :=
  ∃ y : Column 3 H, ‖y‖ ≤ B ∧ ∀ᵐ x ∂volume, y x = (‖x‖⁻¹ ^ k) • u x

private theorem pole_one (o : OneHoleModeOrder 1 u B) :
    OneHoleLocalPole 1 u (oneHoleHardyCost 1 B) := by
  rw [OneHoleModeOrder] at o
  refine ⟨_,oneHole_primary_hardy 1 u o.2,?_⟩
  obtain ⟨_,g,w,_⟩ := o
  filter_upwards [parentPrimaryPole_ae 1 u g w] with x h
  rw [h,one_smul,pow_one]

private theorem pole_coord (i : Fin 3) (h : OneHoleLocalPole k u B)
    (e : ∀ᵐ x ∂volume, v x = x i • u x) : OneHoleLocalPole (k+1) v B := by
  obtain ⟨y,b,r⟩ := h
  have norm := (oneHole_axis_dir_le 1 i y).trans
    (mul_le_mul_of_nonneg_left b (abs_nonneg (1 : ℝ)))
  refine ⟨oneHoleAxisDir 1 i y, ?_, ?_⟩
  · simpa only [abs_one, one_mul] using norm
  · filter_upwards [oneHole_axis_dir_ae 1 i y,e,r] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃,one_mul,cuspDirection,div_eq_mul_inv,smul_smul,smul_smul,pow_succ]
    congr 1
    ring

private theorem pole_cut (φ : Cutoff 3) (cap : ∀ x, |φ x| ≤ D)
    (h : OneHoleLocalPole k u B) : OneHoleLocalPole k (cutColumn φ u) (D*B) := by
  obtain ⟨y,b,r⟩ := h
  refine ⟨cutColumn φ y,oneHole_cut_le φ y cap b,?_⟩
  filter_upwards [cutColumn_ae φ y,cutColumn_ae φ u,r] with x a b' c
  rw [a,b',c,smul_comm]

private theorem axis_read (θ : Cutoff 3) (i : Fin 3) (u : Column 3 H) :
    ∀ᵐ x ∂volume, cutColumn (oneHoleCoordCut θ i) u x = x i • cutColumn θ u x := by
  filter_upwards [cutColumn_ae (oneHoleCoordCut θ i) u,cutColumn_ae θ u] with x a b
  rw [a,b,smul_smul,mul_comm] <;> rfl

/-- The actual differentiated coordinate cutoff, including its collar. -/
theorem oneHole_local_coord_deriv (θ : Cutoff 3) (i k : Fin 3) (x : Phys) :
    cutDeriv k (oneHoleCoordCut θ i) x =
      cutDeriv k θ x * x i + θ x * (EuclideanSpace.single k (1:ℝ)) i := by
  let e := EuclideanSpace.single k (1:ℝ)
  let p := (EuclideanSpace.proj i : Phys →L[ℝ] ℝ)
  have d : HasDerivAt (fun t : ℝ => θ (x+t • e)) (cutDeriv k θ x) 0 :=
    (θ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt e
  have q : HasDerivAt (fun t : ℝ => p (x+t • e)) (p e) 0 := p.hasFDerivAt.hasLineDerivAt e
  have s : HasDerivAt (fun t : ℝ => θ (x+t • e) * p (x+t • e))
      (cutDeriv k (oneHoleCoordCut θ i) x) 0 :=
    ((oneHoleCoordCut θ i).contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt e
  have px : p x = x i := rfl
  have pe : p e = (EuclideanSpace.single k (1 : ℝ)) i := rfl
  simpa only [zero_smul, add_zero, px, pe] using s.unique (d.mul q)

private theorem unit_coord (i k : Fin 3) :
    |(EuclideanSpace.single k (1:ℝ)) i| ≤ 1 := by
  simpa [PiLp.norm_single] using
    (PiLp.norm_apply_le (EuclideanSpace.single k (1:ℝ)) i)

end LiftRegularity
end ThermalCrystals.Ground
