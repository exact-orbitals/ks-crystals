import ThermalCrystals.Ground.OneHoleJetLiftDoubleTag
import ThermalCrystals.Ground.OneHoleJetLiftPairRows

/-! # The principal fourth difference in the physical increment

The weak Hessian of the compact signed product has nine terms. The
eight with at most one derivative on the column are kept together.
Apply the exact two-step product rule to the remaining term. No tag
difference has been commuted through the angular integration.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private cutProduct cutProduct_ae
  cutProduct_weak cutDiff
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource
attribute [local instance] InnerProductSpace.complexToReal

section
variable {S : Lattice} {n : ℕ}
local notation "H" => ColumnSpace S n
local notation "X" => Column 3 (ColumnSpace S n)

/-- A mixed entry with all cutoff and symbol derivatives explicit.
The minus sign is included in every cut product. -/
def oneHoleDoubleLower (L : H →L[ℝ] H) (ζ : Cutoff 3)
    (β : Phys → Rep n) (dβ : Fin 3 → Phys → Rep n)
    (ddβ : Fin 3 → Fin 3 → Phys → Rep n) (W : X) (g : Fin 3 → X) (a b : Fin 3) : X :=
  (cutDiff L ζ (dβ a) (ddβ a) W g b + cutDiff L (cutDeriv a ζ) β dβ W g b) +
    (cutProduct L ζ (dβ b) (g a) + cutProduct L (cutDeriv b ζ) β (g a))

/-- Compactify the physical multiplier on the same support before taking
symbol differences. ζ can be any plateau above the physical cutoff. -/
def oneHoleSignedCompactOp (L : H →L[ℝ] H) (ζ : Cutoff 3) (β : Phys → Rep n) (x : Phys) :
    H →L[ℝ] H :=
  ζ x • oneHoleSignedTagOp L β x

private theorem compact_action (L : H →L[ℝ] H) (ζ : Cutoff 3)
    (β : Phys → Rep n) (cf : Continuous β) (u : X) :
    ∀ᵐ x ∂volume, cutProduct L ζ β u x = oneHoleSignedCompactOp L ζ β x (u x) := by
  filter_upwards [cutProduct_ae L ζ β cf u] with x e
  rw [e,columnMult_smul_rep,map_smul]
  change -(ζ x • L (columnMult S (β x) (u x))) = ζ x • -L (gateCLM S n (β x) (u x))
  rw [gateCLM_apply,smul_neg]

end

/-- Use the actual scalar derivatives of the physical increment. The
fixed-cell Hessian witness does not enter any pre-cell constant. -/
theorem oneHole_double_increment_hessian {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys)
    (ζ : Cutoff 3) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let β := E.oneHoleIncrementRep η hη c
    let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
    let dβ := fun i => E.oneHoleLowerWord η hη c [i]
    let ddβ := fun i j => E.oneHoleLowerWord η hη c [j, i]
    ∀ (L : ColumnSpace S n →L[ℝ] ColumnSpace S n) (W P : Column 3 (ColumnSpace S n)),
      (∃ T : ℝ, OneHoleHessian W T) →
      (∀ᵐ x ∂volume, P x = oneHoleSignedTagOp L β x (W x)) →
      ∃ (g : Fin 3 → Column 3 (ColumnSpace S n)) (p z : Fin 3 → Fin 3 → Column 3 (ColumnSpace S n)),
        HasHilbertWeakGradientN W (fun j => g j) ∧
        (∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) ∧
        OneHoleHessianRows (cutColumn ζ P)
          (fun a b => oneHoleDoubleLower L ζ β dβ ddβ W g a b + z a b) ∧
        ∀ a b, (∀ᵐ x ∂volume, z a b x = oneHoleSignedCompactOp L ζ β x (p a b x)) ∧
          OneHoleDoubleProduct (oneHoleSignedCompactOp L ζ β) (p a b) (z a b) := by
  intro S n β e dβ ddβ L W P paid read
  obtain ⟨_,g,p,w,h,_⟩ := paid
  have cf : Continuous β := E.continuous_oneHoleIncrementRep η hη c
  have cd (i : Fin 3) : Continuous (dβ i) := E.oneHoleLowerWord_continuous η hη c [i]
  have cs (i j : Fin 3) : Continuous (ddβ i j) :=
    E.oneHoleLowerWord_continuous η hη c [j, i]
  have der (i : Fin 3) (x : Phys) : HasLineDerivAt ℝ β (dβ i x) x (e i) :=
    E.oneHoleIncrementRep_line η hη c i x
  have der₂ (i j : Fin 3) (x : Phys) : HasLineDerivAt ℝ (dβ i) (ddβ i j x) x (e j) :=
    E.oneHoleLowerWord_line η hη c [i] j x
  have eq : cutColumn ζ P = cutProduct L ζ β W := by
    apply Lp.ext
    filter_upwards [cutColumn_ae ζ P,read,compact_action L ζ β cf W] with x a b j
    rw [a,b,j] <;> rfl
  refine ⟨g,p,fun a b => cutProduct L ζ β (p a b),w,h,?_,?_⟩
  · rw [eq]
    refine ⟨cutDiff L ζ β dβ W g,cutProduct_weak L ζ β dβ cf cd der W g w,?_⟩
    intro a
    have grad := gradient_add (gradient_add
      (cutProduct_weak L ζ (dβ a) (ddβ a) (cd a) (cs a) (der₂ a) W g w)
      (cutProduct_weak L (cutDeriv a ζ) β dβ cf cd der W g w))
      (cutProduct_weak L ζ β dβ cf cd der (g a) (p a) (h a))
    simpa only [oneHoleDoubleLower,cutDiff,add_assoc] using grad
  · intro a b
    have val := compact_action L ζ β cf (p a b)
    exact ⟨val,oneHole_double_product_ae _ _ _ val⟩

end ThermalCrystals.Ground
