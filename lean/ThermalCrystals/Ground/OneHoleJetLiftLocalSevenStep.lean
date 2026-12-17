import ThermalCrystals.Ground.OneHoleJetLiftLocalSevenRegular
import ThermalCrystals.Ground.OneHoleJetLiftRegularRadial
import ThermalCrystals.Ground.OneHoleJetLiftPower
import ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge

/-! # A lifted graph successor with fixed physical weights

The target and the pad have the same exponent. The loss uses the
preceding exponent and one extra count. Only the increment at the
target exponent is needed. Every cutoff is fixed before the cell.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private LiftRegularity.cutoff_smaller_radius from
  ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
attribute [local instance] InnerProductSpace.complexToReal

private theorem radial_above {n : ℕ} {R : ℝ} (hR : 0 < R)
    (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ ball 0 R) :
    ∃ ψ : Cutoff n, tsupport (⇑ψ) ⊆ ball 0 R ∧
      (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) ∧
      ∃ b : ℝ → ℝ, ∀ x, ψ x = b ‖x‖ := by
  obtain ⟨r,pos,lt,sub⟩ := LiftRegularity.cutoff_smaller_radius φ hR inside
  obtain ⟨ψ,outside,flat,rad⟩ := oneHole_regular_pad n pos
    (show r < (r+R)/2 by linarith) (show (r+R)/2 < R by linarith)
  exact ⟨ψ,outside,fun x hx => flat x (sub hx),rad⟩

/-- Bounds for the graph at exponent e and all fixed interior cutoffs.
The radius, observation data and real shifted form stay unchanged. -/
def OneHoleGraphsAt {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (δ Z R r_obs : ℝ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (d s p q e : ℕ) : Prop :=
  ∀ (shift : ℝ) (φ : Cutoff (2*d+3)), tsupport (⇑φ) ⊆ ball 0 R →
    ∃ (U : ℝ) (L : ℕ), 0 ≤ U ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W e).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          OneHoleEnergyRows s I K w φ U

/-- The actual normalized increment jet at a specified gate exponent. -/
def OneHoleIncrementAt {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (δ Z R r_obs : ℝ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (d s p q e : ℕ) : Prop :=
    ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W e).restrictScalars ℝ
        let t := shift + oneHoleNuclearPart M l hl g z 0
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∃ J : List (Fin (2*d+3)) → Space (2*d+3) → ColumnSpace S (spectators M l),
            IsHilbertSobolevJet s J ∧
            (∀ b : List (Fin (2*d+3)), b.length ≤ s → ‖jetColumn (J b)‖ ≤ C) ∧
            ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R →
              tagMaskedColumn φ K (F - t • energyValue I w) =
                cutColumn φ (jetColumn (J []))

/-- One graph gain on the same ball, including the endpoint s = d+2. -/
theorem oneHole_lift_graph_step {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ R r_obs : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hR : 0 < R)
    (d s p q e : ℕ) (hs : s ≤ d+2)
    (target : OneHoleGraphsAt M c δ Z R r_obs η hη d s p q (e+1))
    (loss : OneHoleGraphsAt M c δ Z R r_obs η hη d s p (q+1) e)
    (inc : OneHoleIncrementAt M c δ Z R r_obs η hη d s p q (e+1)) :
    OneHoleGraphsAt M c δ Z R r_obs η hη d (s+1) p q (e+1) := by
  intro shift φ inside
  -- Eliminators and projections rather than `obtain`: `cases` on this goal times out.
  refine (radial_above hR φ inside).elim fun ψ e₀ => ?_
  have outer := e₀.1
  have flat := e₀.2.1
  have rad := e₀.2.2
  clear e₀
  refine (oneHole_lift_cap_exists s φ).elim fun D hφ => ?_
  refine (exists_oneHoleNuclearPart_zero_bound M c hc).elim fun N e₁ => e₁.2.elim fun L₀ nuc => ?_
  clear e₁
  refine (oneHole_lift_power_gate M c hδ η hη r_obs p q e).elim fun C e₂ => e₂.elim fun L₁ e₂ => ?_
  have gate := e₂.2
  clear e₂
  refine (target shift φ inside).elim fun B e₃ => e₃.elim fun L₂ e₃ => ?_
  have hB := e₃.1
  have base := e₃.2
  clear e₃
  refine (target shift ψ outer).elim fun X e₄ => e₄.elim fun L₃ e₄ => ?_
  have pad := e₄.2
  clear e₄
  refine (loss shift φ inside).elim fun Y e₅ => e₅.elim fun L₄ e₅ => ?_
  have err := e₅.2
  clear e₅
  refine inc.elim fun A e₆ => e₆.elim fun L₅ e₆ => ?_
  have jet := e₆.2
  clear e₆
  let T := oneHoleLiftSourceCost (2*d+3) s (oneHoleCuspRate Z d) (|shift|+N) D X A
  refine ⟨max B (Real.sqrt 2*T + Real.sqrt C*(Real.sqrt 2*Y)),
    max L₀ (max L₁ (max L₂ (max L₃ (max L₄ L₅)))),hB.trans (le_max_left _ _),?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode
  obtain ⟨l₀,l₁,l₂,l₃,l₄,l₅⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l ∧ L₄ ≤ l ∧ L₅ ≤ l by
    simpa only [max_le_iff] using hL)
  let t := shift + oneHoleNuclearPart M l hl g z 0
  have ht : |t| ≤ |shift|+N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl l₀ E.cell.green_eq g))
  have hI : ∀ v, ‖I v‖ ≤ ‖v‖ :=
    fun v => (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  let u := δ / 2 / (l : ℝ)
  let V := E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ)
  let J := (oneHoleLiftGateMap S z u V e).restrictScalars ℝ
  let H := fun f : Q.Carrier => OneHoleLiftTest z u (δ / 4 / (l : ℝ)) (Q.evaluation f)
  refine (gate l hl l₁ E g shift Q).elim fun L e₇ => ?_
  have compat := e₇.1
  have sym := e₇.2.1
  have range := e₇.2.2.1
  have ims := e₇.2.2.2
  clear e₇
  refine (jet l hl l₅ E g shift Q a χ w F mode).elim fun P e₈ => ?_
  have hP := e₈.1
  have cost := e₈.2.1
  have read := e₈.2.2
  clear e₈
  have src : OneHoleModeOrder s (tagMaskedColumn φ K (F - t • energyValue I w)) (2^s*(D*A)) := by
    rw [read φ inside]
    exact oneHole_lift_order_cut hφ (oneHole_order_of_jet hP cost s [] (by simp))
  have paid := oneHole_lift_order_source d s hs I hI K w ψ φ flat (oneHoleCuspRate Z d) t F
    (pad l hl l₃ E g Q a χ w F mode) ht hφ (oneHole_regular_mode_radial mode K ψ outer rad) src
  exact oneHole_local_masked_gain s I Q.evaluation_injective' H w
    (originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w) (ball 0 R) mode.law
    L K J C compat sym ims range φ inside (base l hl l₂ E g Q a χ w F mode)
    (err l hl l₄ E g Q a χ w F mode) paid

end ThermalCrystals.Ground
