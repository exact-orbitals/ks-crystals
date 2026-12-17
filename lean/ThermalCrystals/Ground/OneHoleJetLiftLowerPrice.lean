import ThermalCrystals.Ground.OneHoleJetLiftLowerWord
import ThermalCrystals.Ground.OneHoleJetLiftLowerProduct

/-! # One field factor for all the mixed symbol entries through order four

Use the physical increment jet before taking the angular projection.
On the half-width spectator support, clearance identifies both the
increment and the original field. The four positive orders use the
same threshold from Prop G.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
open private field_ball_mono from ThermalCrystals.Ground.OneHoleJetLiftIncrement
open private reciprocal_bound from ThermalCrystals.Ground.OneHoleJetLiftKinetic
attribute [local instance] InnerProductSpace.complexToReal

/-- The same reciprocal field pays the three multiplier families.
In particular the mixed second entry uses all four ordered indices. -/
theorem oneHole_lower_factors {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let a := δ / 2 / (l : ℝ)
      let L := (gateCLM S n (oneHoleSmoothRep z a n *
        E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
      let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
      let β := E.oneHoleIncrementRep η hη c
      let d := fun i => E.oneHoleLowerWord η hη c [i]
      let dd := fun i j => E.oneHoleLowerWord η hη c [j, i]
      OneHoleLowerFactor L (r_obs/4) C β ∧
        (∀ i, OneHoleLowerFactor L (r_obs/4) C (d i)) ∧
        ∀ i j, OneHoleLowerFactor L (r_obs/4) C (dd i j) := by
  obtain ⟨C,L₀,hC,paid⟩ := oneHole_lower_four_half M c hc hδ η hη hr hfit hclear
  refine ⟨C,L₀,hC,?_⟩
  intro l hl hL E S n z a L e β d dd
  let f := E.oneHoleLowerWord η hη c
  have price (w : List (Fin 3)) (len : w.length ≤ 4) (x : Phys) (hx : x ∈ ball 0 (r_obs/4))
      (y : ColumnSpace S n) : ‖L (columnMult S (f w x) y)‖ ≤ C*‖y‖ :=
    reciprocal_bound E η hη c r_obs z a (f w x) hC
      (fun t ht => paid l hl hL E t ht x (mem_ball_zero_iff.mp hx) w len) y
  have factor (w : List (Fin 3)) (len : w.length ≤ 2) :
      OneHoleLowerFactor L (r_obs/4) C (f w) := by
    exact oneHole_lower_factor L (f w) (fun i => f (i::w)) (fun i j => f (j::i::w))
      (E.oneHoleLowerWord_continuous η hη c w)
      (fun i => E.oneHoleLowerWord_continuous η hη c (i::w))
      (fun i j => E.oneHoleLowerWord_continuous η hη c (j::i::w))
      (E.oneHoleLowerWord_line η hη c w) (fun i => E.oneHoleLowerWord_line η hη c (i::w))
      hC (price w (by omega)) (fun i => price (i::w) (by simp only [List.length_cons]; omega))
      (fun i j => price (j::i::w) (by simp only [List.length_cons]; omega))
  exact ⟨factor [] (by simp),fun i => factor [i] (by simp),fun i j => factor [j,i] (by simp)⟩

end ThermalCrystals.Ground
