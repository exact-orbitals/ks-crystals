import ThermalCrystals.Ground.ShortImageInt
import ThermalCrystals.Ground.OriginFrozen

/-! The principal row of the retained equation, before passage to the limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport AxisBootstrap
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p

/-- Read the principal physical equation on any refinement of the retained pair. -/
theorem retained_law :
    ∃ sMax > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ sMax → ∃ ρ > (0 : ℝ),
    ∀ {green : T.TestGreen} {η : NeutralSmear}
      {r C K U : ℝ} {b : Fin (2*T.q+1)}
      {φ : ℕ → ℕ} {Ξ Υ : ∀ n, T.TestColumn (φ n)},
    StrictMono φ →
    (∀ᶠ n in atTop, T.sourcePair green η r s C K U (φ n) (Ξ n) (Υ n)) →
    ∀ {L : ℝ}, L ≤ ρ → ∀ v : JOrigin.Row T.q L,
    (∀ᶠ n in atTop, v.u n =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R T.q b (Ξ n)) →
    ∀ᶠ n in atTop, T.sourcePair green η r s C K U (φ n) (Ξ n) (Υ n) ∧
      WeakPoissonOn (ball 0 L) (v.u n) (physicalSource (centreCharge M c)
        (M.charge T.p.1) (v.u n) (T.frozenSource green s C (φ n) (Ξ n) (Υ n) T.q b) 0) := by
  obtain ⟨sMax,positive,law⟩ := T.axisCarrier_weak
  refine ⟨sMax,positive,?_⟩
  intro s hs small
  obtain ⟨ρ,hρ,tail⟩ := law s hs small
  refine ⟨ρ,hρ,?_⟩
  intro green η r C K U b φ Ξ Υ mono pair L hL v rep
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * (‖toCoordCLM Λ‖ * L))
  filter_upwards [pair,rep,mono.tendsto_atTop.eventually tail,
    (T.seq.size_tendsto.comp mono.tendsto_atTop).eventually_ge_atTop N]
    with n both eq cell big
  have fit : ‖toCoordCLM (Λ.supercell (T.seq.size (φ n)) (T.seq.size_pos (φ n)))‖ * L < 1/2 := by
    rw [toCoordCLM_supercell_norm, div_mul_eq_mul_div,
      div_lt_iff₀ (Nat.cast_pos.mpr (T.seq.size_pos (φ n)) : (0 : ℝ) < _)]
    have h : (N : ℝ) ≤ T.seq.size (φ n) := Nat.cast_le.mpr big
    linarith
  obtain ⟨fix,_,Q,vξ,_,ev,_⟩ := both.1
  obtain ⟨A,inc,weak⟩ := cell green C (Ξ n) Q vξ ev fix.2
  have raw := T.frozen_raw hs fit both.1 T.q b (A := A)
    (fun y hy => inc y (ball_subset_ball hL hy))
  refine ⟨both,(WeakPoissonOn.congr_ae (EventuallyEq.refl _ _) ?_).mp (weak hL b v n eq).1⟩
  filter_upwards [raw] with z hz
  simp only [physicalSource,hz]

end ThermalCrystals.Ground.CFinalGDRetained
