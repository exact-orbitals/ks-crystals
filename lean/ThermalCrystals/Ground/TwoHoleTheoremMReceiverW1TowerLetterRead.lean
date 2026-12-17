import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstLowerCost
import ThermalCrystals.Ground.LiftInteriorSquaredMask
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterProjection
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterSameRadius

/-! # Read each first letter at the two physical cutoffs -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open private radius_order radius_kinetic from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterSameRadius

attribute [local instance] GraphTransport.graphInner

variable {n p : ℕ} {H Q E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space n × Phys
local notation "IdH" => ContinuousLinearMap.id ℝ H

/-- The fine graph is measured after its first weak edge. The two wide
observations use the inner receiver cut. The projected kinetic graph
uses the outer cut. The same argument covers both. -/
theorem m1_window_letter_read (P : H →L[ℝ] H)
    {b L : ℝ} (hb : 0 < b) (ξ : Cutoff n) (η : Cutoff 3)
    (sx : tsupport (⇑ξ) ⊆ ball 0 (b/2)) (sy : tsupport (⇑η) ⊆ ball 0 (b/2))
    (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑η) ⊆ ball (0 : Z) L)
    (V : List (Fin 3) → Z → H) (k : Fin 3)
    (edge : M1ModeLetter (ball 0 (b/2)) (ball 0 b) V [] k)
    (mv : MemLp (V []) 2 (volume.restrict (ball 0 (b/2))))
    (md : MemLp (V [k]) 2 (volume.restrict (ball 0 (b/2))))
    {U : List (Fin n) → List (Fin 3) → Z → H} (jet : IsMixedSobolevJet p 2 U)
    (base : (fun z => P (V [] z)) =ᵐ[volume.restrict (ball 0 L)] U [] [])
    (u : Column n (Column 3 H))
    (read : ∀ᵐ x ∂volume, ⇑(u x) =ᵐ[volume] fun y => η y • ξ x • V [k] (x,y)) :
    let P₃ := P.compLpL 2 (volume : Measure Phys)
    P₃.compLpL 2 volume u = m1_box ξ η (U [] [k]) ∧
    ∀ᵐ x ∂volume, ⇑(P₃.compLpL 2 volume u x) =ᵐ[volume]
      fun y => η y • ξ x • P (V [k] (x,y)) := by
  intro P₃
  let B := fun e z => P (V e z)
  have rep : ∀ᵐ x ∂volume, ⇑(P₃.compLpL 2 volume u x) =ᵐ[volume]
      fun y => η y • ξ x • B [k] (x,y) := by
    filter_upwards [topZero_double_map_ae P u,read] with x h e
    filter_upwards [h,e] with y a c
    exact a.trans ((congrArg P c).trans (by rw [map_smul,map_smul] <;> rfl))
  refine ⟨m1_tower_letter_value ξ η measurableSet_ball sx sy B k
    (radius_order P hb V k edge mv md) jet ?_ _ rep,rep⟩
  rw [EventuallyEq,ae_restrict_iff' measurableSet_ball,Measure.volume_eq_prod] at base
  filter_upwards [Measure.ae_ae_of_ae_prod base] with x h
  filter_upwards [h] with y e hx hy
  exact (e (sub ⟨hx,hy⟩)).symm

/-- Use the existing projected graph constructor for the padded
cutoff. The two G1 families can be chosen before this step. -/
theorem m1_window_letter_kinetic (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (P : H →L[ℝ] H) {b L : ℝ} (hb : 0 < b) (ξ : Cutoff n) (η : Cutoff 3)
    (sx : tsupport (⇑ξ) ⊆ ball 0 (b/2)) (sy : tsupport (⇑η) ⊆ ball 0 (b/2))
    (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑η) ⊆ ball (0 : Z) L)
    (V : List (Fin 3) → Z → H) (k : Fin 3)
    (edge : ∀ j, M1ModeLetter (ball 0 (b/2)) (ball 0 b) V [] j)
    (mv : MemLp (V []) 2 (volume.restrict (ball 0 (b/2))))
    (md : ∀ j, MemLp (V [j]) 2 (volume.restrict (ball 0 (b/2))))
    {U : List (Fin n) → List (Fin 3) → Z → H} (jet : IsMixedSobolevJet p 2 U)
    (base : (fun z => P (V [] z)) =ᵐ[volume.restrict (ball 0 L)] U [] []) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let B := fun e z => P (V e z)
    (∀ j : Fin 3, ∃ z : energyGraph n J, ∀ᵐ x ∂volume,
      ⇑(energyValue J z x) =ᵐ[volume] fun y => η y • ξ x • V [j] (x,y)) →
    (∀ j, M1ModeLetter (ball 0 (b/2)) (ball 0 (b/2)) B [] j) ∧
    ∃ W : Fin 3 → Column n (energyGraph 3 IdH), ∃ DX : Fin n → Column n (Column 3 H),
      let val := fun j => (energyValue (n := 3) IdH).compLpL 2 volume (W j)
      (∀ j, val j = m1_box ξ η (U [] [j])) ∧
      (∀ j, ∀ᵐ x ∂volume, ⇑(val j x) =ᵐ[volume] fun y => η y • ξ x • B [j] (x,y)) ∧
      HasHilbertWeakGradientN (val k) (fun i => DX i) := by
  intro J B seed
  choose z read using seed
  have kin (j : Fin 3) : ∃ W : Column n (energyGraph 3 IdH), ∃ DX : Fin n → Column n (Column 3 H),
      (energyValue (n := 3) IdH).compLpL 2 volume W =
        (P.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (energyValue J (z j)) ∧
      HasHilbertWeakGradientN ((energyValue (n := 3) IdH).compLpL 2 volume W) (fun i => DX i) :=
    radius_kinetic I R P (energyValue J (z j)) ⟨z j,rfl⟩
  choose W hW using kin
  choose G hG using hW
  have value (j : Fin 3) := (hG j).1
  have weak (j : Fin 3) := (hG j).2
  have e (j) := m1_window_letter_read P hb ξ η sx sy sub V j (edge j) mv (md j) jet base
    (energyValue J (z j)) (read j)
  refine ⟨fun j => radius_order P hb V j (edge j) mv (md j),W,G k,
    fun j => (value j).trans (e j).1,?_,weak k⟩
  intro j
  exact Eq.mpr (congrArg (fun c : Column n (Column 3 H) =>
    ∀ᵐ x ∂volume, ⇑(c x) =ᵐ[volume] fun y => η y • ξ x • B [j] (x,y)) (value j)) (e j).2

end ThermalCrystals.Ground.LiftRegularity
