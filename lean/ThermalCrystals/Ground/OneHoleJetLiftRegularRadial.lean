import ThermalCrystals.Ground.OneHoleJetLiftRegularDrift
import ThermalCrystals.Ground.TwoHoleShellRatesRadialCutoff

/-! # Radiality of the physical padded graph

The selected mode has a radial value after the harmonic projection.
Both spectator gates are fixed along the tag. A radial physical plateau
therefore supplies the critical Hardy input in dimension five.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

/-- A radial pad, supported strictly inside the tested ball. -/
theorem oneHole_regular_pad (n : ℕ) {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < R) :
    ∃ ψ : Cutoff n, tsupport (⇑ψ) ⊆ ball 0 R ∧
      (∀ x ∈ ball (0 : Space n) a, ⇑ψ =ᶠ[𝓝 x] fun _ => 1) ∧
      ∃ p : ℝ → ℝ, ∀ x, ψ x = p ‖x‖ := by
  let ψ : Cutoff n := ⟨ShellRates.radialCutoff ha hab,ShellRates.radialCutoff_contDiff ha hab,
    ShellRates.radialCutoff_hasCompactSupport ha hab,fun _ _ => trivial⟩
  refine ⟨ψ,(ShellRates.radialCutoff_tsupport (n := n) ha hab).trans (closedBall_subset_ball hb),?_,
    (fun r => ShellRates.radialBump ha hab (r^2)),fun _ => rfl⟩
  exact fun x hx => ShellRates.radialCutoff_eventually_one ha hab (mem_ball_zero_iff.mp hx)

private theorem radial_gate_cut {N : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H →L[ℝ] H) (u : Column N H) (ψ : Cutoff N) {R : ℝ}
    (outer : tsupport (⇑ψ) ⊆ ball 0 R)
    (p : ℝ → ℝ) (ep : ∀ x, ψ x = p ‖x‖) (V : ℝ → H)
    (val : ∀ᵐ x ∂volume, x ∈ ball 0 R → u x = V ‖x‖) :
    ∃ f : ℝ → H, ⇑(cutColumn ψ (K.compLpL 2 volume u)) =ᵐ[volume] fun x => f ‖x‖ := by
  refine ⟨fun r => p r • K (V r), ?_⟩
  filter_upwards [cutColumn_ae ψ (K.compLpL 2 volume u), K.coeFn_compLpL u, val] with x s t v
  have e : cutColumn ψ (K.compLpL 2 volume u) x = ψ x • K.compLpL 2 volume u x := s
  have h : K.compLpL 2 volume u x = K (u x) := t
  change cutColumn ψ (K.compLpL 2 volume u) x = p ‖x‖ • K (V ‖x‖)
  rw [e,h,← ep x]
  by_cases hx : x ∈ ball (0 : Space N) R
  · rw [v hx]
  · have off : x ∉ tsupport (⇑ψ) := fun ht => hx (outer ht)
    have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport off
    rw [hz,zero_smul,zero_smul]

/-- No derivative or radiality of the unprojected state is needed. -/
theorem oneHole_regular_mode_radial {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {c : Phys} {δ Z R shift : ℝ} {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile}
    {Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
      (δ / 4 / (l : ℝ)) shift} {d : ℕ} {a : Fin (2*d+1)} {χ : Cutoff (2*d+3)}
    {w : energyGraph (2*d+3) (Q.evaluation.restrictScalars ℝ)}
    {F : Column (2*d+3) (ColumnSpace (Λ.supercell l hl) (spectators M l))}
    (mode : OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F)
    (K : ColumnSpace (Λ.supercell l hl) (spectators M l) →L[ℝ]
      ColumnSpace (Λ.supercell l hl) (spectators M l))
    (ψ : Cutoff (2*d+3)) (outer : tsupport (⇑ψ) ⊆ ball 0 R)
    (radial : ∃ p : ℝ → ℝ, ∀ x, ψ x = p ‖x‖) :
    let I := Q.evaluation.restrictScalars ℝ
    ∃ f : ℝ → ColumnSpace (Λ.supercell l hl) (spectators M l),
      ⇑(cutColumn ψ (K.compLpL 2 volume (energyValue I w))) =ᵐ[volume] fun x => f ‖x‖ := by
  intro I
  obtain ⟨p,ep⟩ := radial
  let S := Λ.supercell l hl
  let b := oneHoleSmoothMask S (spectators M l) (cellPoint S c) (δ / 4 / (l : ℝ))
  let V := fun r : ℝ => b ((Real.exp (oneHoleCuspRate Z d * r) * (r^d)⁻¹) •
    oneHoleRadialMoment E c d a r)
  exact radial_gate_cut K (energyValue I w) ψ outer p ep V mode.value

end ThermalCrystals.Ground
