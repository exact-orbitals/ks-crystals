import ThermalCrystals.Ground.ShortScalarJet
import ThermalCrystals.Ground.ShortImageDual

/-! The same graph image supplies the source and the frozen mixed energy.
The wave coefficient needs no support on the tighter plateau. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)

/-- Choose the image once at the original contrast. Its energy estimate
holds on every sufficiently late refinement of the original subsequence. -/
theorem wave_source {green : T.TestGreen} {η : NeutralSmear} {t : ℝ}
    {hη : GreenSmear t η.profile} {r s ε β C K τ U : ℝ}
    {b : Fin (2*T.q+1)} {i : Fin 3} {φ : ℕ → ℕ} {Ξ : ∀ n, T.TestColumn (φ n)}
    (hs : 0 < s) (hβ : β ≤ s/2) (hK : 1 ≤ K) (hτ : 0 < τ) (mono : StrictMono φ)
    (selected : ∀ᶠ n in atTop, T.testAt green η hη r s ε β C K τ U b i (φ n) (Ξ n)) :
    ∃ Υ : ∀ n, T.TestColumn (φ n),
    (∀ᶠ n in atTop, T.sourcePair green η r s C K U (φ n) (Ξ n) (Υ n)) ∧
    ∀ {L ρ : ℝ}, 0 < L → L ≤ ρ →
    (∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η) → T.liftEnergy s L φ →
    ∃ N : ℕ, ∀ ν : ℕ → ℕ, StrictMono ν → (∀ n, N ≤ ν n) →
      formEnergy L (fun n => T.imageForm green hη r s C K (φ (ν n)) (Υ (ν n)) b) := by
  obtain ⟨Υ,both⟩ := T.choose_axis_pair hs hβ hK hτ selected
  refine ⟨Υ,both.mono fun _ h => h.1,?_⟩
  intro L ρ hL fit low lift
  refine T.physical_energy (U := PhysicalNormingTest.dualBound τ (3*ε/4)) (b := b)
    le_rfl fit low hs hL lift (fun n => T.imageForm green hη r s C K (φ n) (Υ n) b) ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * (‖toCoordCLM Λ‖ * L))
  filter_upwards [both,(T.seq.size_tendsto.comp mono.tendsto_atTop).eventually_ge_atTop N]
    with n hn large
  obtain ⟨x,hx,Q,y,ev,dual⟩ := hn.2
  have cell : ‖toCoordCLM S(φ n)‖ * L < 1/2 := by
    rw [toCoordCLM_supercell_norm,div_mul_eq_mul_div,
      div_lt_iff₀ (Nat.cast_pos.mpr (T.seq.size_pos (φ n)) : (0:ℝ) < _)]
    have h : (N:ℝ) ≤ T.seq.size (φ n) := Nat.cast_le.mpr large
    linarith
  obtain ⟨u,hu,read⟩ := T.image_dual green hη r s C K (φ n) hs cell (Υ n) x Q y ev dual b
  exact ⟨u,hu.trans hx,read⟩

end ThermalCrystals.Ground.CFinalGDRetained
