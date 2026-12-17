import ThermalCrystals.Ground.OneHoleJetLiftAxisRemainder

/-! # The eight lower products of the signed physical Hessian

One common estimate pays a signed cutoff product and its two weak
derivatives. The orders of the symbol in the eight products are
2, 1, 1, 1, 0, 0, 1, 0, in the order of the two cutDiff expressions
and the last pair. The column is either W or a first derivative of W.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
namespace LiftRegularity
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private cutProduct cutProduct_weak cutDiff cutDiff_le
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond
variable {S : Lattice} {n : ℕ}
local notation "H" => ColumnSpace S n
local notation "X" => Column 3 (ColumnSpace S n)

/-- The Hessian estimate does not require the symbol to vanish at zero. -/
def OneHoleLowerFactor (L : H →L[ℝ] H) (R C : ℝ) (f : Phys → Rep n) : Prop :=
  ∀ (φ : Cutoff 3) (D T : ℝ), tsupport (⇑φ) ⊆ ball 0 R → OneHoleCutBudget φ D →
    ∀ v : X, OneHolePhysicalTwo v T → OneHoleHessian (cutProduct L φ f v) (9*(D*C*T))

theorem oneHole_lower_factor (L : H →L[ℝ] H)
    (f : Phys → Rep n) (df : Fin 3 → Phys → Rep n)
    (dd : Fin 3 → Fin 3 → Phys → Rep n)
    (cf : Continuous f) (cd : ∀ i, Continuous (df i)) (cs : ∀ i j, Continuous (dd i j))
    (der : ∀ i x, HasLineDerivAt ℝ f (df i x) x (EuclideanSpace.single i (1:ℝ)))
    (der₂ : ∀ i j x, HasLineDerivAt ℝ (df i) (dd i j x) x (EuclideanSpace.single j (1:ℝ)))
    {R C : ℝ} (hC : 0 ≤ C)
    (pay : ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (f x) y)‖ ≤ C * ‖y‖)
    (dpay : ∀ i, ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (df i x) y)‖ ≤ C * ‖y‖)
    (spay : ∀ i j, ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (dd i j x) y)‖ ≤ C * ‖y‖)
    : OneHoleLowerFactor L R C f := by
  intro φ D T sub cap v paid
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
  exact ⟨du,t,cutProduct_weak L φ f df cf cd der v g h,second,cost⟩

private theorem lower_first {W : X} {B : ℝ} (col : OneHolePhysicalThree W B)
    (g : Fin 3 → X) (w : HasHilbertWeakGradientN W (fun i => g i)) (i : Fin 3) :
    OneHolePhysicalTwo (g i) B := by
  obtain ⟨f,p,h,d,_,b,c,t⟩ := col
  have same : g i = f i := tendsto_nhds_unique
    (difference_tendsto _ _ w i) (difference_tendsto _ _ h i)
  rw [same]
  have row := t i
  unfold OneHoleGradient at row
  choose r dr br using row
  exact ⟨p i,r,d i,dr,b i,c i,br⟩

/-- Keep every cutoff derivative. The two symbol derivatives on the
first term are the only ones that need a fourth derivative of β. -/
theorem oneHole_lower_eight (L : H →L[ℝ] H) (ζ : Cutoff 3) (β : Phys → Rep n)
    (d : Fin 3 → Phys → Rep n) (dd : Fin 3 → Fin 3 → Phys → Rep n)
    {R C D B : ℝ} (pay : OneHoleLowerFactor L R C β)
    (first : ∀ i, OneHoleLowerFactor L R C (d i))
    (second : ∀ i j, OneHoleLowerFactor L R C (dd i j))
    (sub : tsupport (⇑ζ) ⊆ ball 0 R) (cap : OneHoleRegularCut ζ D)
    (W : X) (g : Fin 3 → X) (col : OneHolePhysicalThree W B)
    (w : HasHilbertWeakGradientN W (fun i => g i)) (a b : Fin 3) :
    OneHoleHessian (oneHoleDoubleLower L ζ β d dd W g a b) (8*(9*(D*C*B))) := by
  have value : OneHolePhysicalTwo W B := by
    obtain ⟨v,p,h,k,m,c,e,_⟩ := col
    exact ⟨v,p,h,k,m,c,e⟩
  have row := lower_first col g w
  have ds (i : Fin 3) : tsupport (⇑(cutDeriv i ζ)) ⊆ ball 0 R :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans sub
  have ds₂ : tsupport (⇑(cutDeriv b (cutDeriv a ζ))) ⊆ ball 0 R :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single b (1:ℝ))).trans (ds a)
  have t₁ := second a b ζ D B sub cap.cap W value
  have t₂ := first a _ D B (ds b) (cap.first b) W value
  have t₃ := first a ζ D B sub cap.cap (g b) (row b)
  have t₄ := first b _ D B (ds a) (cap.first a) W value
  have t₅ := pay _ D B ds₂ (cap.second a b) W value
  have t₆ := pay _ D B (ds a) (cap.first a) (g b) (row b)
  have t₇ := first b ζ D B sub cap.cap (g a) (row a)
  have t₈ := pay _ D B (ds b) (cap.first b) (g a) (row a)
  let T := 9*(D*C*B)
  rw [show 8*(9*(D*C*B)) = ((T+T+T)+(T+T+T))+(T+T) by unfold T; ring]
  unfold oneHoleDoubleLower cutDiff
  exact oneHole_hessian_add (oneHole_hessian_add
    (oneHole_hessian_add (oneHole_hessian_add t₁ t₂) t₃)
    (oneHole_hessian_add (oneHole_hessian_add t₄ t₅) t₆)) (oneHole_hessian_add t₇ t₈)

end LiftRegularity
end ThermalCrystals.Ground
