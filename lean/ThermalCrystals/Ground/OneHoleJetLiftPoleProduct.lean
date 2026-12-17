import ThermalCrystals.Ground.OneHoleJetLiftProjectedRadial
import ThermalCrystals.Ground.OneHoleJetLiftPoleStep
import ThermalCrystals.Ground.OneHoleJetLiftProductSecond

/-! # Signed product Hessian for the primary pole

Keep every mixed entry of the physical Hessian and use the linear
vanishing of the multiplier on the same support. The output includes
the two costs for the singular term before harmonic projection.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private cutProduct cutProduct_ae cutProduct_weak cutProduct_le cutDiff cutDiff_le
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond
variable {S : Lattice} {n : ℕ}
local notation "H" => ColumnSpace S n
local notation "X" => Column 3 (ColumnSpace S n)

/-- General multiplier estimate with uniform value, slope and curvature
bounds on the physical ball and a separate first-order zero. -/
theorem oneHole_cut_product_pole (Z : ℝ) (L : H →L[ℝ] H)
    (φ : Cutoff 3) (f : Phys → Rep n) (df : Fin 3 → Phys → Rep n)
    (dd : Fin 3 → Fin 3 → Phys → Rep n)
    (cf : Continuous f) (cd : ∀ i, Continuous (df i)) (cs : ∀ i j, Continuous (dd i j))
    (der : ∀ i x, HasLineDerivAt ℝ f (df i x) x (EuclideanSpace.single i (1:ℝ)))
    (der₂ : ∀ i j x, HasLineDerivAt ℝ (df i) (dd i j x) x (EuclideanSpace.single j (1:ℝ)))
    {R A C D T : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (sub : tsupport (⇑φ) ⊆ ball 0 R)
    (cap : OneHoleCutBudget φ D)
    (pay : ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (f x) y)‖ ≤ C * ‖y‖)
    (dpay : ∀ i, ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (df i x) y)‖ ≤ C * ‖y‖)
    (spay : ∀ i j, ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (dd i j x) y)‖ ≤ C * ‖y‖)
    (zero : ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (f x) y)‖ ≤ A*‖x‖*‖y‖)
    (v : X) (paid : OneHolePhysicalTwo v T) :
    ∃ u : X, (∀ᵐ x ∂volume, u x = -(φ x • L (columnMult S (f x) (v x)))) ∧
      ‖u‖ ≤ D*C*T ∧ OneHoleGradient u (3*(D*C*T)) ∧ OneHoleHessian u (9*(D*C*T)) ∧
      ‖parentPrimaryPole Z u‖ ≤ oneHoleHardyCost Z (3*(D*C*T)) ∧
      OneHoleGradient (parentPrimaryPole Z u)
        (D*A*oneHoleHardyCost Z T + oneHoleHardyCost Z (9*(D*C*T))) := by
  obtain ⟨g,p,h,hg,hv,bg,bp⟩ := paid
  obtain ⟨hφ,dφ,ddφ⟩ := cap
  let a := fun i => cutDiff L φ (df i) (dd i) v g
  let b := fun i => cutDiff L (cutDeriv i φ) f df v g
  let c := fun i => cutDiff L φ f df (g i) (p i)
  let t := fun i j => (a i j + b i j) + c i j
  let du := cutDiff L φ f df v g
  have second (i : Fin 3) : HasHilbertWeakGradientN (du i) (fun j => t i j) :=
    gradient_add (gradient_add
      (cutProduct_weak L φ (df i) (dd i) (cd i) (cs i) (der₂ i) v g h)
      (cutProduct_weak L (cutDeriv i φ) f df cf cd der v g h))
      (cutProduct_weak L φ f df cf cd der (g i) (p i) (hg i))
  have cost (i j : Fin 3) : ‖t i j‖ ≤ 9*(D*C*T) := by
    have si : tsupport (⇑(cutDeriv i φ)) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans sub
    have x : ‖a i j‖ ≤ 3*(D*C*T) :=
      cutDiff_le L φ _ _ (cd i) (cs i) v g hC sub hφ dφ (dpay i) (spay i) hv bg j
    have y : ‖b i j‖ ≤ 3*(D*C*T) :=
      cutDiff_le L _ f df cf cd v g hC si (dφ i) (ddφ i) pay dpay hv bg j
    have z : ‖c i j‖ ≤ 3*(D*C*T) :=
      cutDiff_le L φ f df cf cd (g i) (p i) hC sub hφ dφ pay dpay (bg i) (bp i) j
    dsimp only [t]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add x y)) z)).trans_eq (by ring)
  let u := cutProduct L φ f v
  have read : ∀ᵐ x ∂volume, u x = -(φ x • L (columnMult S (f x) (v x))) := by
    filter_upwards [cutProduct_ae L φ f cf v] with x e
    unfold u
    rw [e,columnMult_smul_rep,map_smul]
  have hD : 0 ≤ D := (abs_nonneg _).trans (hφ 0)
  have lin : ∀ᵐ x ∂volume, ‖u x‖ ≤ D*A*‖x‖*‖v x‖ := by
    filter_upwards [read] with x e
    rw [e,norm_neg,norm_smul,Real.norm_eq_abs]
    by_cases hx : x ∈ ball (0 : Phys) R
    · exact (mul_le_mul (hφ x) (zero x hx (v x)) (norm_nonneg _) hD).trans_eq (by ring)
    · rw [image_eq_zero_of_notMem_tsupport (fun a => hx (sub a)),abs_zero,zero_mul]
      positivity
  have weak := cutProduct_weak L φ f df cf cd der v g h
  have grad : OneHoleGradient u (3*(D*C*T)) :=
    ⟨du,weak,cutDiff_le L φ f df cf cd v g hC sub hφ dφ pay dpay hv bg⟩
  have hess : OneHoleHessian u (9*(D*C*T)) := ⟨du,t,weak,second,cost⟩
  exact ⟨u,read,cutProduct_le L φ f cf v hC sub hφ pay hv,grad,hess,
    oneHole_primary_hardy Z u grad,
    oneHole_primary_pole_gradient Z u v (mul_nonneg hD hA) lin hess ⟨g,h,bg⟩⟩

end LiftRegularity
end ThermalCrystals.Ground
