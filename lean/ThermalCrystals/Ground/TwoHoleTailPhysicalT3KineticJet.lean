import ThermalCrystals.Ground.TwoHoleTailPhysicalT3JointJet
import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticRows

/-! The tests in physical_paired_jet act on the ungated angular
tails behind a fixed multiplier. The joint representatives belong
to the corresponding gated kinetic words. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volX" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 volX

theorem physical_t3_kinetic_jet (G : AngularChartDomain F Q H 3)
    (W B : H →L[ℂ] H) (k : ℕ) (U : Lp F 2 volX) (V : Fin 3 → Lp F 2 volX)
    {R s R₀ s₀ : ℝ} (rx : R ≤ R₀) (sy : s ≤ s₀) (T : K →L[ℂ] K)
    (gate : ∀ v, ∀ᵐ y ∂volX, y ∈ ball (0:Phys) s₀ → W v y = T (v y))
    (first : ∀ i, PhysicalTailDerivative T R₀ s₀ i (angularTail k (G.kinetic.compLp U))
      (angularTail k ((G.dy i).compLp U)))
    (second : ∀ i j, PhysicalTailDerivative T R₀ s₀ j (angularTail k ((G.dy i).compLp U))
      (angularTail k (B.compLp ((G.dy j).compLp (V i)))))
    (J : List (Fin 3) → Phys × Phys → K)
    (read : ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R), ∀ w : List (Fin 3),
      (fun y => physicalKineticWord G W B k U V w x y) =ᵐ[(volume : Measure Phys).restrict (ball 0 s)]
        (fun y => J w (x,y))) :
    ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R),
      IsHilbertSobolevJetOn (ball (0:Phys) s) 2 (fun w y => J w (x,y)) := by
  let raw : List (Fin 3) → Lp H 2 volX
    | [] => angularTail k (G.kinetic.compLp U)
    | [i] => angularTail k ((G.dy i).compLp U)
    | [j,i] => angularTail k (B.compLp ((G.dy j).compLp (V i)))
    | _ => 0
  refine physical_t3_joint_jet rx sy T W gate raw (physicalKineticWord G W B k U V) J ?_ read ?_
  · intro w hw
    cases w with
    | nil => rfl
    | cons j w =>
      cases w with
      | nil => rfl
      | cons i w =>
        cases w with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons] at hw; omega
  · intro w hw j
    cases w with
    | nil => exact first j
    | cons i w =>
      cases w with
      | nil => exact second i j
      | cons _ _ => simp only [List.length_cons] at hw; omega

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
