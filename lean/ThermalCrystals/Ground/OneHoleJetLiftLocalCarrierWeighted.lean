import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierPoly
import ThermalCrystals.Ground.OneHoleJetLiftZero
import ThermalCrystals.Ground.OneHoleJetLiftThree
import ThermalCrystals.Ground.OneHoleJetLiftFour
import ThermalCrystals.Ground.OneHoleJetLiftStatements
import ThermalCrystals.Ground.SobolevJetNative

/-! # Weighted first lift at every degree

The order d+1 graph rows suffice for the d+2 weighted jet. Restrict
the higher graph before extraction, retaining its original gate. The
full mask removes the additional smooth powers on the plateau.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
section
attribute [local instance] InnerProductSpace.complexToReal
local notation "Word" => List (Fin 3)
open private read_powered_quarter from ThermalCrystals.Ground.OneHoleJetLiftTwo
open private restrict_mode from ThermalCrystals.Ground.OneHoleJetLiftCommon

theorem oneHole_carrier_weighted {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (d p q : ℕ) (hd : 2 ≤ d) :
    ∃ (r_lift C : ℝ) (L₀ : ℕ), 0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2*d+1)),
        let S := Λ.supercell l hl
        let n := spectators M l
        let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
        let W := E.oneHoleWeightRep η hη c r_obs (p : ℝ) (q : ℝ)
        ∃ J : List (Fin (2*d+3)) → PartialWaveSpace d → ColumnSpace S n,
          IsHilbertSobolevJet (d+2) J ∧ hilbertJetNormSq J (d+2) ≤ C ∧
          ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 r_lift →
            J [] X = columnMult S W (b (oneHoleLiftedProfile E c Z d a X)) := by
  refine Classical.byContradiction fun hne1 => ?_
  obtain ⟨s,L₀,hs,hsc,_,row⟩ := oneHole_lift_mode_exists M c hc hδ η hη hr hfit hclear
  obtain ⟨r,hpos,_,_,graphs⟩ := oneHole_carrier_graphs M c hc hδ η hη hr hfit hclear
  obtain ⟨shift,L₁,_,form⟩ := oneHole_shifted_form_realization_holds M c (δ/4) (by positivity)
  apply hne1
  let R := min s r
  have hR : 0 < R := lt_min hs hpos
  have rs : R ≤ s := min_le_left _ _
  have hRc := rs.trans hsc
  let outer : ContDiffBump (0 : PartialWaveSpace d) := ⟨s,2*s,hs,by linarith⟩
  let χ : Cutoff (2*d+3) := ⟨outer,outer.contDiff,outer.hasCompactSupport,fun _ _ => trivial⟩
  have plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) s, ⇑χ =ᶠ[𝓝 X] fun _ => 1 :=
    fun _ hx => outer.eventuallyEq_one_of_mem_ball hx
  refine Classical.byContradiction fun hne2 => ?_
  obtain ⟨φ,inside,low,_⟩ := oneHole_regular_pad (2*d+3)
    (a := R/2) (b := 5*R/8) (R := R) (by positivity) (by linarith) (by linarith)
  apply hne2
  have top := graphs R hR (min_le_right _ _) d p q 0 hd
  rw [Nat.zero_add] at top
  refine Classical.byContradiction fun hne3 => ?_
  obtain ⟨B,L₂,hB,paid⟩ := top shift φ inside
  apply hne3
  refine ⟨R/2,oneHoleEnergyJetBudget (2*d+3) (d+1) B,max L₀ (max L₁ L₂),
    by positivity,by linarith,by unfold oneHoleEnergyJetBudget; positivity,?_⟩
  intro l hl hL E a S n b W
  refine Classical.byContradiction fun hne4 => ?_
  obtain ⟨h₀,h₁,h₂⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l by simpa only [max_le_iff] using hL)
  obtain ⟨g,-⟩ := E.exists_greenLocalRepresentative
  obtain ⟨Q⟩ := form l hl h₁ E g shift le_rfl
  obtain ⟨w,F,hmode⟩ := row l hl h₀ E g shift Q d a χ plateau
  apply hne4
  have mode := restrict_mode rs hmode
  let I := Q.evaluation.restrictScalars ℝ
  have hI : ∀ v, ‖I v‖ ≤ ‖v‖ :=
    fun v => (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  let z := cellPoint S c
  let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (d+4)).restrictScalars ℝ
  have rows : OneHoleEnergyRows (d+1) I K w φ B := by
    obtain ⟨v,ev,step,cap⟩ := paid l hl h₂ E g Q a χ w F mode
    exact ⟨v,ev,fun a ha => step a (by omega),fun a ha => cap a (by omega)⟩
  refine Classical.byContradiction fun hne5 => ?_
  obtain ⟨J,jet,cost,read⟩ := oneHole_energy_rows_extract I hI (b.restrictScalars ℝ)
    (norm_oneHoleSmoothMask_apply_le S n z _) K w φ hB rows
  apply hne5
  refine ⟨J,jet,cost,?_⟩
  filter_upwards [cutColumn_eq_of_one φ (K.compLpL 2 volume (energyValue I w)),
    K.coeFn_compLpL (energyValue I w),mode.value] with X hcut hk hval hx
  have hxR : X ∈ ball (0 : PartialWaveSpace d) R := ball_subset_ball (by linarith : R/2 ≤ R) hx
  have one : φ X = 1 := (low X hx).eq_of_nhds
  rw [read]
  change b (cutColumn φ (K.compLpL 2 volume (energyValue I w)) X) = _
  rw [hcut one,hk,hval hxR]
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  exact read_powered_quarter z hδ hlpos W (d+4) (oneHoleLiftedProfile E c Z d a X)

end

/-- The physical moment producer supplies the necessary weights internally. -/
theorem oneHole_weighted_first_lift_holds : oneHole_weighted_first_lift_statement := by
  intro Λ M c ρ_c Z δ hc hδ d p q
  match d with
  | 0 => exact oneHole_weighted_first_lift_zero M c ρ_c Z δ hc hδ p q
  | 1 =>
    obtain ⟨A,h⟩ := oneHole_weighted_first_lift_one M c ρ_c Z δ hc hδ p q
    refine ⟨A,fun r_obs ρ η hη hr hfit hclear mom => ?_⟩
    obtain ⟨r,C,L,h₁,h₂,h₃,h'⟩ := h r_obs ρ η hη hr hfit hclear mom
    refine ⟨r,C,L,h₁,h₂,h₃,fun l hl hL E a => ?_⟩
    obtain ⟨J,hJ,rest⟩ := h' l hl hL E a
    exact ⟨J,IsHilbertSobolevJet.native hJ,rest⟩
  | k+2 =>
    refine ⟨0,fun r_obs ρ η hη hr hfit hclear _ => ?_⟩
    obtain ⟨r,C,L,h₁,h₂,h₃,h'⟩ :=
      oneHole_carrier_weighted M c hc hδ η hη hr hfit hclear (k+2) p q (by omega)
    refine ⟨r,C,L,h₁,h₂,h₃,fun l hl hL E a => ?_⟩
    obtain ⟨J,hJ,rest⟩ := h' l hl hL E a
    exact ⟨J,IsHilbertSobolevJet.native hJ,rest⟩

end ThermalCrystals.Ground
