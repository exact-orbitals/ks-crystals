import ThermalCrystals.SharedCountChamberTrim
import ThermalCrystals.SharedCountPhysicalRadius

/-! # The cost of restricting the physical trial to pair-containing placements -/
noncomputable section
open MeasureTheory Set Metric Finset
namespace ThermalCrystals.RadialCountGate
open PhysicalBoundary GateKinetic

/-- On an empty strip choose the actual smooth gate that allows only chambers
with two or more interior labels. Removing the vacuum and one-particle lists
costs an absolute stretched-exponential error in the original canonical
success probability. Each physical gradient is dominated pointwise. -/
theorem physical_pair_chamber_gate {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (z : Phys)
    {r t ℓ K α b : ℝ} (hr : 0 < r) (ht : 2*r < t) (hℓ : 0 < ℓ) (scale : ℓ ≤ r)
    (fit : 2*r < greenInjectivityRadius (Λ.supercell l hl)) (hK : 4 ≤ K)
    (L : Cell → Phys) (left : ∀ q ∈ closedBall z (t+ℓ), L (greenProjection (Λ.supercell l hl) q)=q)
    (ξ ρ : WardPilot.Profile (Λ.supercell l hl)) :
    let S := Λ.supercell l hl
    let χ := physicalCountProfile S z hr
    let O := radialCoreBall S z t
    let g := gate (N:=M.q*l^3) K α b χ ξ ρ
    let D := derivatives (N:=M.q*l^3) K α b χ ξ ρ
    (∀ x, g x ≠ 0 → ∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) →
    ∃ (f : Rep (M.q*l^3)) (J : Derivatives S f),
      (∀ x, f x = if 2 ≤ taggedCount O x then g x else 0) ∧
      (∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), f (x ∘ σ)=f x) ∧
      (∀ x, |f x| ≤ 1) ∧ (∀ i j x, |J.d i j x| ≤ |D.d i j x|) ∧
      (∫ x, (g x)^2 ∂B.configurationLaw) ≤ (∫ x, (f x)^2 ∂B.configurationLaw) +
        Real.exp (-(1/2 : ℝ)*K^(1+α)) := by
  classical
  intro S χ O g D strip
  obtain ⟨f,J,value,symm,absLe,der⟩ := select_interior_cardinality S z hℓ (by linarith : ℓ<t)
    L left 2 g D (symmetric K α b χ ξ ρ) strip
  refine ⟨f,J,value,symm,fun x => (absLe x).trans (abs_le_one (by linarith : 0≤K) χ ξ ρ x),der,?_⟩
  let E := {x : SectorConfig (M.q*l^3) | taggedCount (radialCoreBall S z (2*r)) x ≤ K/2}
  have mE : MeasurableSet E := measurableSet_le
    (measurable_taggedCount (measurableSet_radialCoreBall S z (2*r))) measurable_const
  let p := fun x => (g x)^2
  let q := fun x => (f x)^2
  have ip : Integrable p B.configurationLaw := (g.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have iq : Integrable q B.configurationLaw := (f.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have mono (x : SectorConfig (M.q*l^3)) :
      taggedCount (radialCoreBall S z (2*r)) x ≤ taggedCount O x := by
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,image_mono (closedBall_subset_closedBall ht.le) (mem_filter.mp hi).2⟩
  have inequality (x) : p x ≤ q x+E.indicator p x := by
    by_cases inside : x ∈ E
    · rw [indicator_of_mem inside]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [indicator_of_notMem inside,add_zero]
    change ¬ taggedCount (radialCoreBall S z (2*r)) x ≤ K/2 at inside
    have two : (2:ℝ) ≤ taggedCount O x := by linarith [mono x]
    change (g x)^2 ≤ (f x)^2
    have large : (2:ℝ) ≤ taggedCount (radialCoreBall S z t) x := two
    simp [value x,large]
  have averaged := integral_mono ip (iq.add (ip.indicator mE)) inequality
  change (∫ x, p x ∂B.configurationLaw) ≤ (∫ x, q x+E.indicator p x ∂B.configurationLaw) at averaged
  rw [integral_add iq (ip.indicator mE),integral_indicator mE] at averaged
  exact averaged.trans (add_le_add le_rfl (physical_gate_low_count_mass B z hr fit K α b hK ξ ρ))

end ThermalCrystals.RadialCountGate
