import ThermalCrystals.Ground.OneHoleJetLiftExtract
import ThermalCrystals.Ground.OneHoleExteriorForm

/-! # The uniform weighted H² lift on the original one-hole chart

No differentiated principal source is used. The gauge is constant as a
cutoff on the entire row ball. The inner cutoff is supported there and
equals one on the concentric ball of half the radius.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

private theorem cut_budget_two {n : ℕ} (φ : Cutoff n) :
    ∃ D : ℝ, (∀ X, |φ X| ≤ D) ∧ (∀ i X, |cutDeriv i φ X| ≤ D) ∧
      ∀ i j X, |cutDeriv j (cutDeriv i φ) X| ≤ D := by
  let b := fun ψ : Cutoff n => ‖(ψ : Space n →ᵇ ℝ)‖
  have sup (ψ : Cutoff n) (X : Space n) : |ψ X| ≤ b ψ := by
    rw [← Real.norm_eq_abs]
    exact (ψ : Space n →ᵇ ℝ).norm_coe_le_norm X
  obtain ⟨U,hU⟩ := (Set.finite_range (fun i => b (cutDeriv i φ))).bddAbove
  obtain ⟨V,hV⟩ := (Set.finite_range
    (fun ij : Fin n × Fin n => b (cutDeriv ij.2 (cutDeriv ij.1 φ)))).bddAbove
  refine ⟨max (b φ) (max U V), fun X => (sup φ X).trans (le_max_left _ _), ?_, ?_⟩
  · intro i X
    exact (sup (cutDeriv i φ) X).trans ((hU ⟨i,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · intro i j X
    exact (sup (cutDeriv j (cutDeriv i φ)) X).trans ((hV ⟨(i,j),rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _)))

private theorem read_powered_quarter {S : Lattice} {n : ℕ} (z : Cell)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (W : Rep n) (m : ℕ) (v : ColumnSpace S n) :
    oneHoleSmoothMask S n z (δ / t)
      (oneHoleLiftGateMap S z (δ / 2 / t) W m (oneHoleSmoothMask S n z (δ / 4 / t) v)) =
      columnMult S W (oneHoleSmoothMask S n z (δ / t) v) := by
  have h := oneHole_lift_power_read (S := S) z (show 0 < δ / 2 / t by positivity)
    W m (oneHoleSmoothMask S n z (δ / 4 / t) v)
  have q := oneHole_lift_quarter_absorb S n z (show 0 < δ / 4 / t by positivity) v
  rw [show 2 * (δ / 2 / t) = δ / t by ring] at h
  rw [show 4 * (δ / 4 / t) = δ / t by ring] at q
  rw [h,q,gateCLM_apply]

-- Move the gate through the graph in the abstract real Hilbert spaces.
-- Only the plateau value needs to be identified on the physical column.
private theorem masked_jet_two {n : ℕ} {F : Type*} {H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (hI : ∀ v, ‖I v‖ ≤ ‖v‖) (T : H →L[ℝ] H) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (w : energyGraph n I) (φ : Cutoff n) {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (base : ‖cutEnergy I φ (transverseMask I A K compat w)‖ ≤ B)
    (der : ∀ i, ‖cutEnergy I (cutDeriv i φ) (transverseMask I A K compat w)‖ ≤ B)
    (mixed : ∀ i, ∃ v : energyGraph n I,
      energyValue I v = cutColumn φ (K.compLpL 2 volume (energyGradient I i w)) ∧ ‖v‖ ≤ V) :
    ∃ J : List (Fin n) → Space n → H, IsHilbertSobolevJet 2 J ∧
      hilbertJetNormSq J 2 ≤ oneHoleEnergyJetBudget n 1 (B + V) ∧
      ∀ᵐ x ∂(volume : Measure (Space n)), φ x = 1 → J [] x = T (K (energyValue I w x)) := by
  let u := transverseMask I A K compat w
  have rows (i : Fin n) : ∃ v : energyGraph n I,
      energyValue I v = cutColumn φ (energyGradient I i u) ∧ ‖v‖ ≤ V := by
    refine Exists.elim (mixed i) (fun v row => ?_)
    have grad : energyGradient I i u = K.compLpL 2 volume (energyGradient I i w) :=
      transverseMask_gradient I A K compat w i
    exact ⟨v, row.1.trans (congrArg (cutColumn φ) grad.symm), row.2⟩
  refine Exists.elim (oneHole_energy_jet_two I hI T hT u φ hB hV base der rows)
    (fun J data => ?_)
  refine ⟨J, data.1, data.2.1, ?_⟩
  have hv : energyValue I u = K.compLpL 2 volume (energyValue I w) :=
    transverseMask_value I A K compat w
  filter_upwards [cutColumn_ae φ (K.compLpL 2 volume (energyValue I w)),
    K.coeFn_compLpL (energyValue I w)] with x hcut hk one
  have read : J [] x = T (cutColumn φ (energyValue I u) x) := congrFun data.2.2 x
  have mul : cutColumn φ (K.compLpL 2 volume (energyValue I w)) x =
      φ x • (K.compLpL 2 volume (energyValue I w) x) := hcut
  have act : K.compLpL 2 volume (energyValue I w) x = K (energyValue I w x) := hk
  rw [hv, mul, one, one_smul, act] at read
  exact read

/-- The first mixed graph gives an H² jet on a common ball for every
degree. At degree zero this is the full order of the weighted first lift. -/
theorem oneHole_lift_weighted_two {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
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
          IsHilbertSobolevJet 2 J ∧ hilbertJetNormSq J 2 ≤ C ∧
          ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 r_lift →
            J [] X = columnMult S W (b (oneHoleLiftedProfile E c Z d a X)) := by
  refine Exists.elim (oneHole_lift_mode_exists M c hc hδ η hη hr hfit hclear)
    (fun R byMode => ?_)
  refine Exists.elim byMode (fun L₀ modes => ?_)
  have hR : 0 < R := modes.1
  have hRo : R ≤ r_obs / 4 := modes.2.2.1
  have hhalf : R/2 ≤ R := half_le_self hR.le
  refine Exists.elim (oneHole_shifted_form_realization_holds M c (δ/4) (by positivity))
    (fun shift byForm => ?_)
  refine Exists.elim byForm (fun L₁ form => ?_)
  let outer : ContDiffBump (0 : PartialWaveSpace d) := ⟨R,2*R,hR,by linarith only [hR]⟩
  let χ : Cutoff (2*d+3) := ⟨outer,outer.contDiff,outer.hasCompactSupport,fun _ _ => trivial⟩
  have plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1 :=
    fun _ hx => outer.eventuallyEq_one_of_mem_ball hx
  let core : ContDiffBump (0 : PartialWaveSpace d) :=
    ⟨R/2,3*R/4,half_pos hR,by linarith only [hR]⟩
  let φ : Cutoff (2*d+3) := ⟨core,core.contDiff,core.hasCompactSupport,fun _ _ => trivial⟩
  have inside : tsupport (⇑φ) ⊆ ball 0 R := by
    change tsupport (⇑core) ⊆ ball (0 : PartialWaveSpace d) R
    rw [core.tsupport_eq]
    exact closedBall_subset_ball (by change 3*R/4 < R; linarith only [hR])
  have one : ∀ X ∈ ball (0 : PartialWaveSpace d) (R/2), φ X = 1 :=
    fun _ hx => (core.eventuallyEq_one_of_mem_ball hx).eq_of_nhds
  refine Exists.elim (cut_budget_two φ) (fun D bounds => ?_)
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q 1) (fun _ byGate => ?_)
  refine Exists.elim byGate (fun L₂ gates => ?_)
  refine Exists.elim (oneHole_lift_power_gradient M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q 1) (fun B byBudget => ?_)
  refine Exists.elim byBudget (fun L₃ budget => ?_)
  refine Exists.elim (oneHole_lift_first_gain_paid M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q 0) (fun V byGain => ?_)
  refine Exists.elim byGain (fun L₄ gain => ?_)
  refine ⟨R/2,oneHoleEnergyJetBudget (2*d+3) 1 (B + V),
    max L₀ (max L₁ (max L₂ (max L₃ L₄))), half_pos hR, hhalf.trans modes.2.1,
    by unfold oneHoleEnergyJetBudget; positivity, ?_⟩
  intro l hl hL E a S n b W
  have h₀ : L₀ ≤ l := (max_le_iff.mp hL).1
  have tail₁ := (max_le_iff.mp hL).2
  have h₁ : L₁ ≤ l := (max_le_iff.mp tail₁).1
  have tail₂ := (max_le_iff.mp tail₁).2
  have h₂ : L₂ ≤ l := (max_le_iff.mp tail₂).1
  have h₃ : L₃ ≤ l := (max_le_iff.mp (max_le_iff.mp tail₂).2).1
  have h₄ : L₄ ≤ l := (max_le_iff.mp (max_le_iff.mp tail₂).2).2
  as_aux_lemma =>
    refine Exists.elim E.exists_greenLocalRepresentative (fun g _ => ?_)
    refine Nonempty.elim (form.2 l hl h₁ E g shift le_rfl) (fun Q => ?_)
    refine Exists.elim (modes.2.2.2 l hl h₀ E g shift Q d a χ plateau) (fun w byRow => ?_)
    refine Exists.elim byRow (fun F mode => ?_)
    let I := Q.evaluation.restrictScalars ℝ
    have hI : ∀ v, ‖I v‖ ≤ ‖v‖ :=
      fun v => (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
    let z := cellPoint S c
    let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W 2).restrictScalars ℝ
    let T := b.restrictScalars ℝ
    have hT : ∀ v, ‖T v‖ ≤ ‖v‖ := norm_oneHoleSmoothMask_apply_le S n z (δ / (l : ℝ))
    refine Exists.elim (gates.2 l hl h₂ E g shift Q) (fun A gate => ?_)
    have compat : I.comp A = K.comp I := gate.1
    have low := budget.2 l hl h₃ E g Q a χ w F mode
    have sub (i : Fin (2*d+3)) : tsupport (cutDeriv i φ) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset (f := ⇑φ) ℝ (EuclideanSpace.single i (1:ℝ))).trans inside
    have mixed := gain.2 l hl h₄ E g Q a χ w F mode φ inside bounds.1 bounds.2.1 bounds.2.2
    refine Exists.elim (masked_jet_two I hI T hT A K compat w φ budget.1 gain.1
      ((low φ inside bounds.1 bounds.2.1).2.2.2 A compat)
      (fun i => (low (cutDeriv i φ) (sub i) (bounds.2.1 i) (bounds.2.2 i)).2.2.2 A compat)
      mixed) (fun J data => ?_)
    refine ⟨J, data.1, data.2.1, ?_⟩
    as_aux_lemma =>
      have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (show 0 < l from hl)
      filter_upwards [data.2.2, mode.value] with X read hval hx
      have hxR : X ∈ ball (0 : PartialWaveSpace d) R := ball_subset_ball hhalf hx
      have iden : T (K (oneHoleMaskedLiftedProfile E c Z (δ / 4) d a X)) =
          columnMult S W (b (oneHoleLiftedProfile E c Z d a X)) :=
        read_powered_quarter (S := S) z hδ hlpos W 2 (oneHoleLiftedProfile E c Z d a X)
      exact (read (one X hx)).trans
        ((congrArg (fun v : ColumnSpace S n => T (K v)) (hval hxR)).trans iden)

end ThermalCrystals.Ground
