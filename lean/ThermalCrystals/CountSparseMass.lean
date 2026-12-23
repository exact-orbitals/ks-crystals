module

public import ThermalCrystals.CountChamberTrim
public import ThermalCrystals.CountRadiusChoice

/-! # The cutoff restricted to at least two inside electrons -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Finset
namespace ThermalCrystals.RadialCountCutoff
open Interacting SmoothMultiplier

/-- If no electron lies in the strip where the cutoff `g` is not zero, then `g` restricted to at
least two inside electrons is a smooth symmetric cutoff whose derivatives are nowhere larger. The
restriction loses at most `exp(-K^{1+α}/2)` of the mass. -/
theorem pair_chamber_cutoff (S : Lattice) {N : ℕ} (ν : Measure (SectorConfig N))
    [IsProbabilityMeasure ν] (z : Phys)
    {r t ℓ K α b : ℝ} (hr : 0 < r) (ht : 2*r < t) (hℓ : 0 < ℓ) (scale : ℓ ≤ r)
    (fit : 2*r < greenInjectivityRadius S) (hK : 4 ≤ K)
    (L : Cell → Phys) (left : ∀ q ∈ closedBall z (t+ℓ), L (greenProjection S q)=q)
    (ξ ρ : WeightedDerivatives.Profile S) :
    let χ := countProfile_cartesian S z hr
    let O := torusBall S z t
    let g := cutoff (N := N) K α b χ ξ ρ
    let D := derivatives (N := N) K α b χ ξ ρ
    (∀ x, g x ≠ 0 → ∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) →
    ∃ (f : Rep N) (J : Derivatives S f),
      (∀ x, f x = if 2 ≤ electronCount O x then g x else 0) ∧
      (∀ x (σ : Equiv.Perm (Fin N)), f (x ∘ σ)=f x) ∧
      (∀ x, |f x| ≤ 1) ∧ (∀ i j x, |J.d i j x| ≤ |D.d i j x|) ∧
      (∫ x, (g x)^2 ∂ν) ≤ (∫ x, (f x)^2 ∂ν) +
        Real.exp (-(1/2 : ℝ)*K^(1+α)) := by
  classical
  intro χ O g D strip
  obtain ⟨f,J,value,symm,absLe,der⟩ := select_interior_cardinality S z hℓ (by linarith : ℓ<t)
    L left 2 g D (symmetric K α b χ ξ ρ) strip
  refine ⟨f,J,value,symm,fun x => (absLe x).trans (abs_le_one (by linarith : 0≤K) χ ξ ρ x),der,?_⟩
  let E := {x : SectorConfig N | electronCount (torusBall S z (2*r)) x ≤ K/2}
  have mE : MeasurableSet E := measurableSet_le
    (measurable_electronCount (measurableSet_radialCoreBall S z (2*r))) measurable_const
  let p := fun x => (g x)^2
  let q := fun x => (f x)^2
  have ip : Integrable p ν := (g.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have iq : Integrable q ν := (f.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have mono (x : SectorConfig N) :
      electronCount (torusBall S z (2*r)) x ≤ electronCount O x := by
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,image_mono (closedBall_subset_closedBall ht.le) (mem_filter.mp hi).2⟩
  have inequality (x) : p x ≤ q x+E.indicator p x := by
    by_cases inside : x ∈ E
    · rw [indicator_of_mem inside]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [indicator_of_notMem inside,add_zero]
    change ¬ electronCount (torusBall S z (2*r)) x ≤ K/2 at inside
    have two : (2:ℝ) ≤ electronCount O x := by linarith [mono x]
    change (g x)^2 ≤ (f x)^2
    have large : (2:ℝ) ≤ electronCount (torusBall S z t) x := two
    simp [value x,large]
  have averaged := integral_mono ip (iq.add (ip.indicator mE)) inequality
  change (∫ x, p x ∂ν) ≤ (∫ x, q x+E.indicator p x ∂ν) at averaged
  rw [integral_add iq (ip.indicator mE),integral_indicator mE] at averaged
  exact averaged.trans (add_le_add le_rfl (cutoff_low_count_mass S ν z hr fit K α b hK ξ ρ))

end ThermalCrystals.RadialCountCutoff
