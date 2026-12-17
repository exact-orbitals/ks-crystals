import ThermalCrystals.Ground.OneHoleJetLiftMaskNorm
import ThermalCrystals.Ground.OneHoleJetLiftExtract
import ThermalCrystals.Ground.OneHoleJetLiftRegularRadial

/-! # Reading an inner sharp jet from the mixed graphs

At prescribed output width δ use the graph family at width δ/2. Its
power gate has width δ/4 and its original row has width δ/8. The sharp
projection at δ/2 absorbs both before the full δ form is evaluated.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private power_action from ThermalCrystals.Ground.OneHoleJetLiftPower
open private unit_column from ThermalCrystals.Ground.OneHoleJetLiftMaskNorm
attribute [local instance] InnerProductSpace.complexToReal

private theorem sharp_power {S : Lattice} {n : ℕ} (z : Cell) {w : ℝ}
    (hw : 0 < w) (m : ℕ) (v : ColumnSpace S n) :
    oneHoleMask S n z (2*w)
      (oneHoleLiftGateMap S z w 1 m (oneHoleSmoothMask S n z (w/2) v)) =
      oneHoleMask S n z (2*w) v := by
  induction m with
  | zero =>
    change oneHoleMask S n z (2*w)
      (gateCLM S n 1 (oneHoleSmoothMask S n z w (oneHoleSmoothMask S n z (w/2) v))) = _
    have pad := oneHoleSmoothMask_padded S n z (show 0 < w/2 by positivity) v
    rw [show 2*(w/2) = w by ring] at pad
    rw [gateCLM_apply,unit_column,pad,oneHoleMask_two_comp_oneHoleSmoothMask S n z hw]
  | succ m ih => rw [power_action,oneHoleMask_two_comp_oneHoleSmoothMask S n z hw,ih]

set_option maxHeartbeats 2400000 in
/-- Actual radial representative and all smooth-masked form levels,
including the top graph level. No differentiation of the sharp mask
in spectator variables is involved. -/
theorem oneHole_lift_inner_read {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {c : Phys} {δ Z R shift : ℝ} {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile}
    {Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
      (δ / 2 / 4 / (l : ℝ)) shift} {d : ℕ} {a : Fin (2*d+1)} {χ : Cutoff (2*d+3)}
    {w : energyGraph (2*d+3) (Q.evaluation.restrictScalars ℝ)}
    {F : Column (2*d+3) (ColumnSpace (Λ.supercell l hl) (spectators M l))}
    (mode : OneHoleLiftMode E g c (δ/2) Z R shift η hη Q d a χ w F)
    (hδ : 0 < δ) (hR : 0 < R) (hs : 0 ≤ shift) (φ : Cutoff (2*d+3))
    (inside : tsupport (⇑φ) ⊆ ball 0 R)
    (flat : ∀ x ∈ ball (0 : Space (2*d+3)) (R/2), ⇑φ =ᶠ[𝓝 x] fun _ => 1)
    (rad : ∃ p : ℝ → ℝ, ∀ x, φ x = p ‖x‖)
    (s m : ℕ) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let z := cellPoint S c
    let I := Q.evaluation.restrictScalars ℝ
    let K := (oneHoleLiftGateMap S z (δ / 2 / 2 / (l : ℝ)) (1 : Rep n) m).restrictScalars ℝ
    let b := oneHoleSmoothMask S n z (δ / (l : ℝ))
    (∀ q, ∑ i, ∑ j, ((oneHoleSmoothFirstDerivatives S n z (δ / (l : ℝ))).d i j q)^2 ≤ L) →
    OneHoleEnergyRows s I K w φ B →
    ∃ J : List (Fin (2*d+3)) → PartialWaveSpace d → ColumnSpace S n,
      IsHilbertSobolevJet (s+1) J ∧
      (∃ V : ℝ → ColumnSpace S n, J [] =ᵐ[volume] fun X => V ‖X‖) ∧
      (∀ᵐ X ∂volume, X ∈ ball 0 (R/2) → J [] X = oneHoleInnerLiftedProfile E c Z δ d a X) ∧
      hilbertJetNormSq J (s+1) ≤ oneHoleEnergyJetBudget (2*d+3) s B ∧
      ∀ u : List (Fin (2*d+3)), u.length ≤ s →
        (∀ᵐ X ∂volume, OneHoleFormDomain z (δ / (l : ℝ)) (b (J u X))) ∧
        Integrable (fun X => holeForm E z (b (J u X))) volume ∧
        (∫ X, holeForm E z (b (J u X))) ≤ (4+L)*B^2 := by
  intro S n z I K b grad rows
  obtain ⟨v,ev,read,bd⟩ := rows
  let T := (oneHoleMask S n z (δ / (l : ℝ) / 2)).restrictScalars ℝ
  have hT : ∀ y, ‖T y‖ ≤ ‖y‖ := fun y =>
    ((oneHoleMask S n z (δ / (l : ℝ) / 2)).le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_oneHoleMask_le _ _ _ _))
  have hI : ∀ y, ‖I y‖ ≤ ‖y‖ := fun y =>
    (Q.evaluation.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  let J := fun u X => T (physicalEnergyJet I v u X)
  obtain ⟨jet,cost⟩ := oneHole_energy_jet_extract I hI T hT s v read hB bd
  let project := fun f : Column (2*d+3) (ColumnSpace S n) =>
    fun X : PartialWaveSpace d => T (f X)
  have nil : J [] = fun X => T (cutColumn φ (K.compLpL 2 volume (energyValue I w)) X) :=
    congrArg project ev
  refine ⟨J,jet,?_,?_,cost,?_⟩
  · obtain ⟨f,eq⟩ := oneHole_regular_mode_radial mode K φ inside rad
    refine ⟨fun r => T (f r),?_⟩
    rw [nil]
    filter_upwards [eq] with X hx
    exact congrArg T hx
  · rw [nil]
    filter_upwards [cutColumn_ae φ (K.compLpL 2 volume (energyValue I w)),
      K.coeFn_compLpL (energyValue I w),mode.value] with X cut kv val hx
    have hxR : X ∈ ball (0 : PartialWaveSpace d) R := ball_subset_ball (by linarith : R/2 ≤ R) hx
    have one : φ X = 1 := (flat X hx).eq_of_nhds
    rw [cut,kv,one]
    refine (congrArg T (one_smul ℝ (K (energyValue I w X)))).trans ?_
    refine (congrArg T (congrArg K (val hxR))).trans ?_
    let t := δ / 2 / 2 / (l : ℝ)
    let u := oneHoleLiftedProfile E c Z d a X
    change oneHoleMask S n z (δ / (l : ℝ) / 2)
      (oneHoleLiftGateMap S z t 1 m (oneHoleSmoothMask S n z (δ / 2 / 4 / (l : ℝ)) u)) =
        oneHoleMask S n z (δ / (2*(l : ℝ))) u
    rw [show δ / (l : ℝ) / 2 = 2*t by unfold t; ring,
      show δ / 2 / 4 / (l : ℝ) = t/2 by unfold t; ring,
      show δ / (2*(l : ℝ)) = 2*t by unfold t; ring]
    exact sharp_power z (by unfold t; positivity) m u
  · intro u hu
    have idJ : J u = fun X => T (energyValue I (v u) X) := by
      cases u with
      | nil => rfl
      | cons i a => exact congrArg project (read a (Nat.lt_of_succ_le hu) i).symm
    rw [idJ]
    exact oneHole_lift_form_level Q (show 0 < δ / (l : ℝ) by positivity)
      hs hL grad (v u) (bd u hu)

end ThermalCrystals.Ground
