import ThermalCrystals.Ground.OneHoleJetLiftMixed
import ThermalCrystals.Ground.OneHoleJetLiftCommon

/-! # The uniform weighted H³ lift on the original one-hole chart

The complete cutoff product supplies all derivatives through order three.
At degree one this is precisely the order required by the first lift.
The degree-zero proof remains independent of the second mixed estimate.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private cut_budget_two read_powered_quarter from ThermalCrystals.Ground.OneHoleJetLiftTwo
open private restrict_mode from ThermalCrystals.Ground.OneHoleJetLiftCommon
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

/-- The top derivative is read from the last graph gradient. -/
theorem oneHole_energy_jet_three {n : ℕ} {F : Type*} {H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (hI : ∀ v, ‖I v‖ ≤ ‖v‖) (T : H →L[ℝ] H) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    (K : H →L[ℝ] H) (w : energyGraph n I) (ψ : Cutoff n) {B : ℝ}
    (hB : 0 ≤ B) (rows : OneHoleMixedRows I K w ψ B) :
    ∃ J : List (Fin n) → Space n → H, IsHilbertSobolevJet 3 J ∧
      hilbertJetNormSq J 3 ≤ oneHoleEnergyJetBudget n 2 B ∧
      J [] = fun x => T (cutColumn ψ (K.compLpL 2 volume (energyValue I w)) x) := by
  obtain ⟨b,v,z,ev,hb,dv,hv,dz,hz⟩ := rows
  let family : List (Fin n) → energyGraph n I
    | [] => b
    | [i] => v i
    | j::i::_ => z i j
  have phys : ∀ a, a.length < 2 → ∀ j, energyValue I (family (j::a)) = energyGradient I j (family a) := by
    intro a ha j
    cases a with
    | nil => exact dv j
    | cons i a =>
      cases a with
      | nil => exact dz i j
      | cons k a =>
        simp only [List.length_cons] at ha
        omega
  have paid : ∀ a, a.length ≤ 2 → ‖family a‖ ≤ B := by
    intro a _
    cases a with
    | nil => exact hb
    | cons j a =>
      cases a with
      | nil => exact hv j
      | cons i a => exact hz i j
  obtain ⟨jet,cost⟩ := oneHole_energy_jet_extract I hI T hT 2 family phys hB paid
  refine ⟨_,jet,cost,?_⟩
  change (fun x => T (energyValue I b x)) = _
  rw [ev]

end LiftRegularity

private theorem three_masked_read {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T K : H →L[ℝ] H) (ψ : Cutoff n) (u : Column n H) (f : Space n → H)
    (read : f = fun x => T (cutColumn ψ (K.compLpL 2 volume u) x)) :
    ∀ᵐ x ∂volume, ψ x = 1 → f x = T (K (u x)) := by
  filter_upwards [cutColumn_ae ψ (K.compLpL 2 volume u),K.coeFn_compLpL u] with x h k hx
  change cutColumn ψ (K.compLpL 2 volume u) x = ψ x • K.compLpL 2 volume u x at h
  change K.compLpL 2 volume u x = K (u x) at k
  refine (congrFun read x).trans ?_
  change T (cutColumn ψ (K.compLpL 2 volume u) x) = _
  rw [h,k,hx,one_smul]

private theorem cut_budget_three {n : ℕ} (ψ : Cutoff n) :
    ∃ D : ℝ, (∀ X, |ψ X| ≤ D) ∧ (∀ i X, |cutDeriv i ψ X| ≤ D) ∧
      (∀ i j X, |cutDeriv j (cutDeriv i ψ) X| ≤ D) ∧
      ∀ i j k X, |cutDeriv k (cutDeriv j (cutDeriv i ψ)) X| ≤ D := by
  obtain ⟨D,hψ,dψ,ddψ⟩ := cut_budget_two ψ
  let f (a : Fin n × Fin n × Fin n) : Space n →ᵇ ℝ :=
    (cutDeriv a.2.2 (cutDeriv a.2.1 (cutDeriv a.1 ψ)) : Space n →ᵇ ℝ)
  obtain ⟨U,hu⟩ := (Set.finite_range (fun a => ‖f a‖)).bddAbove
  refine ⟨max D U,fun x => (hψ x).trans (le_max_left _ _),
    fun i x => (dψ i x).trans (le_max_left _ _),
    fun i j x => (ddψ i j x).trans (le_max_left _ _),?_⟩
  intro i j k x
  rw [← Real.norm_eq_abs]
  exact ((f (i,j,k)).norm_coe_le_norm x).trans
    ((hu ⟨(i,j,k),rfl⟩).trans (le_max_right _ _))

/-- The same full-width, weighted H³ conclusion in every lifted dimension.
No assumption about the higher-order jet or its form lift is used. -/
theorem oneHole_lift_weighted_three {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (d p q : ℕ) :
    ∃ (r_lift C : ℝ) (L₀ : ℕ), 0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2*d+1)),
        let S := Λ.supercell l hl
        let n := spectators M l
        let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
        let W := E.oneHoleWeightRep η hη c r_obs (p : ℝ) (q : ℝ)
        ∃ J : List (Fin (2*d+3)) → PartialWaveSpace d → ColumnSpace S n,
          IsHilbertSobolevJet 3 J ∧ hilbertJetNormSq J 3 ≤ C ∧
          ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 r_lift →
            J [] X = columnMult S W (b (oneHoleLiftedProfile E c Z d a X)) := by
  refine Exists.elim (oneHole_lift_mode_exists M c hc hδ η hη hr hfit hclear)
    (fun s byMode => ?_)
  refine Exists.elim byMode (fun L₀ modes => ?_)
  refine Exists.elim (oneHole_lift_second_paid M c hc hδ η hη hr hfit hclear)
    (fun r second => ?_)
  refine Exists.elim (oneHole_shifted_form_realization_holds M c (δ/4) (by positivity))
    (fun shift byForm => ?_)
  refine Exists.elim byForm (fun L₁ form => ?_)
  let R := min s r
  have hR : 0 < R := lt_min modes.1 second.1
  have rs : R ≤ s := min_le_left _ _
  have hhalf : R/2 ≤ R := half_le_self hR.le
  let outer : ContDiffBump (0 : PartialWaveSpace d) :=
    ⟨s,2*s,modes.1,by linarith only [modes.1]⟩
  let χ : Cutoff (2*d+3) := ⟨outer,outer.contDiff,outer.hasCompactSupport,fun _ _ => trivial⟩
  have plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) s, ⇑χ =ᶠ[𝓝 X] fun _ => 1 :=
    fun _ hx => outer.eventuallyEq_one_of_mem_ball hx
  let core : ContDiffBump (0 : PartialWaveSpace d) :=
    ⟨R/2,3*R/4,half_pos hR,by linarith only [hR]⟩
  let ψ : Cutoff (2*d+3) := ⟨core,core.contDiff,core.hasCompactSupport,fun _ _ => trivial⟩
  have inside : tsupport (⇑ψ) ⊆ ball 0 R := by
    change tsupport (⇑core) ⊆ ball (0 : PartialWaveSpace d) R
    rw [core.tsupport_eq]
    exact closedBall_subset_ball (by change 3*R/4 < R; linarith only [hR])
  have one : ∀ X ∈ ball (0 : PartialWaveSpace d) (R/2), ψ X = 1 :=
    fun _ hx => (core.eventuallyEq_one_of_mem_ball hx).eq_of_nhds
  refine Exists.elim (cut_budget_three ψ) (fun D bounds => ?_)
  refine Exists.elim (second.2.2.2 R hR (min_le_right _ _) shift D d p q 0)
    (fun B byPaid => ?_)
  refine Exists.elim byPaid (fun L₂ paid => ?_)
  refine ⟨R/2,oneHoleEnergyJetBudget (2*d+3) 2 B,max L₀ (max L₁ L₂),
    half_pos hR,hhalf.trans (rs.trans modes.2.1),by unfold oneHoleEnergyJetBudget; positivity,?_⟩
  intro l hl hL E a S n b W
  have h₀ := (max_le_iff.mp hL).1
  have limits := max_le_iff.mp (max_le_iff.mp hL).2
  as_aux_lemma =>
    refine Exists.elim E.exists_greenLocalRepresentative (fun g _ => ?_)
    refine Nonempty.elim (form.2 l hl limits.1 E g shift le_rfl) (fun Q => ?_)
    refine Exists.elim (modes.2.2.2 l hl h₀ E g shift Q d a χ plateau) (fun w bySource => ?_)
    refine Exists.elim bySource (fun F hmode => ?_)
    have mode := restrict_mode rs hmode
    let I := Q.evaluation.restrictScalars ℝ
    have hI : ∀ v, ‖I v‖ ≤ ‖v‖ :=
      fun v => (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
    let z := cellPoint S c
    let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W 3).restrictScalars ℝ
    let T := b.restrictScalars ℝ
    have hT : ∀ v, ‖T v‖ ≤ ‖v‖ := norm_oneHoleSmoothMask_apply_le S n z (δ / (l : ℝ))
    have rows : OneHoleMixedRows I K w ψ B :=
      paid.2 l hl limits.2 E g Q a χ w F mode ψ inside
        bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
    refine Exists.elim (oneHole_energy_jet_three I hI T hT K w ψ paid.1 rows) (fun J data => ?_)
    refine ⟨J,data.1,data.2.1,?_⟩
    have obs := three_masked_read T K ψ (energyValue I w) (J []) data.2.2
    have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (show 0 < l from hl)
    filter_upwards [obs,mode.value] with X read hval hx
    have hxR : X ∈ ball (0 : PartialWaveSpace d) R := ball_subset_ball hhalf hx
    have iden : T (K (oneHoleMaskedLiftedProfile E c Z (δ / 4) d a X)) =
        columnMult S W (b (oneHoleLiftedProfile E c Z d a X)) :=
      read_powered_quarter (S := S) z hδ hlpos W 3 (oneHoleLiftedProfile E c Z d a X)
    exact (read (one X hx)).trans
      ((congrArg (fun v : ColumnSpace S n => T (K v)) (hval hxR)).trans iden)

/-- The degree-one specialization of the frozen first lift. The required
moments were supplied internally, independently of the order-zero premise. -/
theorem oneHole_weighted_first_lift_one :
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (p q : ℕ), ∃ A : ℕ,
      ∀ (r_obs ρ : ℝ) (η : NeutralSmear) (hη : GreenSmear ρ η.profile),
        0 < r_obs → ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ → r_obs + 2 * ρ ≤ 4 * ρ_c →
        oneHoleChartMoments M c δ r_obs η A →
        ∃ (r_lift C : ℝ) (L₀ : ℕ), 0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * 1 + 1)),
            let S := Λ.supercell l hl
            let n := spectators M l
            let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
            let W := E.oneHoleWeightRep η hη c r_obs (p : ℝ) (q : ℝ)
            ∃ J : List (Fin (2 * 1 + 3)) → PartialWaveSpace 1 → ColumnSpace S n,
              IsHilbertSobolevJet (1 + 2) J ∧ hilbertJetNormSq J (1 + 2) ≤ C ∧
              ∀ᵐ X ∂(volume : Measure (PartialWaveSpace 1)), X ∈ ball 0 r_lift →
                J [] X = columnMult S W (b (oneHoleLiftedProfile E c Z 1 a X)) := by
  intro Λ M c ρ_c Z δ hc hδ p q
  refine ⟨0,?_⟩
  intro r_obs ρ η hη hr hfit hclear _
  exact oneHole_lift_weighted_three M c hc hδ η hη hr hfit hclear 1 p q

end ThermalCrystals.Ground
