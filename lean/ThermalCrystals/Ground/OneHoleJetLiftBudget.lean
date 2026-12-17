import ThermalCrystals.Ground.OneHoleJetLiftMode

/-! # Volume-uniform payment of the first differentiated spectator IMS term

The lower gate uses the undifferentiated projected source at the same field
power and one higher count power. The next gate has precisely this lower
map as its IMS error, up to a pre-cell scalar.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private cut_scaled_error from ThermalCrystals.Ground.OneHoleJetLiftGate
attribute [local instance] InnerProductSpace.complexToReal

private theorem cut_contract {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K J : H →L[ℝ] H)
    (dom : ∀ v, ‖K v‖ ≤ ‖J v‖) (φ : Cutoff n) (v : Column n H) :
    ‖cutColumn φ (K.compLpL 2 volume v)‖ ≤ ‖cutColumn φ (J.compLpL 2 volume v)‖ := by
  rw [← cutColumn_compLp, ← cutColumn_compLp]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [K.coeFn_compLpL (cutColumn φ v), J.coeFn_compLpL (cutColumn φ v)] with x h e
  rw [h,e]
  exact dom _

-- Keep the absorption and the uniqueness of the transverse map over abstract
-- Hilbert spaces. Only the application below needs the physical L² instances.
private theorem budget_absorb {n : ℕ} {F H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (w : energyGraph n I) (κ : ℝ) (S : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
      EnergyEquationAt I w θ (originalDriftForcing I κ (⇑S) w) 0)
    (A : F →L[ℝ] F) (K E : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖E (I v)‖ ^ 2)
    (range : ∀ f, D (A (A f))) (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U)
    {B : ℝ} (src : ‖cutColumn φ (K.compLpL 2 volume S)‖ ≤ B)
    (val : ‖cutColumn φ (K.compLpL 2 volume (energyValue I w))‖ ≤ B)
    (der : ∀ i, ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume (energyValue I w))‖ ≤ B)
    (err : ‖cutColumn φ (E.compLpL 2 volume (energyValue I w))‖ ≤ B) :
    let G := Real.sqrt 2 * oneHoleDriftBudget n κ B + B
    let T := B + n * (|κ| * G) + (κ^2/2) * B
    let cap := max (max B (max G T)) (oneHoleDriftBudget n κ B)
    (∀ i, ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume (energyValue I w))‖ ≤ cap) ∧
    (∀ i, ‖cutColumn φ (K.compLpL 2 volume (energyGradient I i w))‖ ≤ cap) ∧
    ‖cutColumn φ (K.compLpL 2 volume (originalDriftForcing I κ (⇑S) w))‖ ≤ cap ∧
    ∀ (P : F →L[ℝ] F) (hP : I.comp P = K.comp I),
      ‖cutEnergy I φ (transverseMask I P K hP w)‖ ≤ cap := by
  intro G T cap
  have pay := oneHole_lift_absorb_drift I D w κ S U base A K E compat sym ims range
    φ inside src val der err
  have h : max B (max G T) ≤ cap := le_max_left _ _
  have ht : max G T ≤ cap := (le_max_right _ _).trans h
  refine ⟨fun i => (der i).trans ((le_max_left _ _).trans h),
    fun i => (pay.2.1 i).trans ((le_max_left _ _).trans ht),
    pay.2.2.trans ((le_max_right _ _).trans ht), ?_⟩
  intro P hP
  have eq : P = A := by
    apply ContinuousLinearMap.ext
    intro f
    apply inj
    exact (DFunLike.congr_fun hP f).trans (DFunLike.congr_fun compat f).symm
  subst P
  exact pay.1.trans (le_max_right _ _)

/-- Both the value and the gradient are controlled after the powered gate.
The cutoff and its first derivatives may vary within the given sup bound.
The full drift forcing is included in the same budget. -/
theorem oneHole_lift_power_gradient {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hR : 0 < R) (hRo : R ≤ r_obs / 4) (shift D : ℝ) (d p q m : ℕ) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+1)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R → (∀ X, |φ X| ≤ D) →
            (∀ i X, |cutDeriv i φ X| ≤ D) →
            (∀ i, ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume (energyValue I w))‖ ≤ B) ∧
            (∀ i, ‖cutColumn φ (K.compLpL 2 volume (energyGradient I i w))‖ ≤ B) ∧
            ‖cutColumn φ (K.compLpL 2 volume
              (originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w))‖ ≤ B ∧
            ∀ (A : Q.Carrier →L[ℝ] Q.Carrier) (compat : I.comp A = K.comp I),
              ‖cutEnergy I φ (transverseMask I A K compat w)‖ ≤ B := by
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q m) (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₀ gates => ?_)
  refine Exists.elim (oneHole_lift_half_cut_mass M c hc hδ η hη hr hfit hclear hR d p q)
    (fun B₁ byMass => ?_)
  refine Exists.elim byMass (fun L₁ massCells => ?_)
  refine Exists.elim (oneHole_lift_half_cut_mass M c hc hδ η hη hr hfit hclear hR d p (q+1))
    (fun B₂ byError => ?_)
  refine Exists.elim byError (fun L₂ err => ?_)
  refine Exists.elim (oneHole_lift_projected_forcing M c hc hδ η hη hr hfit hclear hRo shift d p q)
    (fun B₃ bySource => ?_)
  refine Exists.elim bySource (fun L₃ src => ?_)
  let B := max (Real.sqrt (D^2 * B₁)) (max (Real.sqrt (C * (D^2 * B₂))) (Real.sqrt (D^2 * B₃)))
  let κ := oneHoleCuspRate Z d
  let N := 2*d+3
  let G := Real.sqrt 2 * oneHoleDriftBudget N κ B + B
  let U := B + N * (|κ| * G) + (κ^2/2) * B
  have b₁ : Real.sqrt (D^2 * B₁) ≤ B := le_max_left _ _
  have b₂ : Real.sqrt (C * (D^2 * B₂)) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have b₃ : Real.sqrt (D^2 * B₃) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let V := max B (max G U)
  let cap := max V (oneHoleDriftBudget N κ B)
  have hV : V ≤ cap := le_max_left _ _
  have hbase : B ≤ cap := (le_max_left _ _).trans hV
  refine ⟨cap, max (max L₀ L₁) (max L₂ L₃),
    ((Real.sqrt_nonneg _).trans b₁).trans hbase, ?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode φ inside hφ hdφ
  have h₀ : L₀ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).1).1
  have h₁ : L₁ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).1).2
  have h₂ : L₂ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).2).1
  have h₃ : L₃ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).2).2
  as_aux_lemma =>
    let r := δ / 2 / (l : ℝ)
    let T := E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ)
    let J := (oneHoleLiftGateMap S z r T m).restrictScalars ℝ
    let Y := energyValue I w
    let H := fun v : Q.Carrier => OneHoleLiftTest z r (δ / 4 / (l : ℝ)) (Q.evaluation v)
    have mass (ψ : Cutoff (2*d+3)) (sub : tsupport (⇑ψ) ⊆ ball 0 R)
        (hψ : ∀ X, |ψ X| ≤ D) : ‖cutColumn ψ (K.compLpL 2 volume Y)‖ ≤ B := by
      let V := ((gateCLM S (spectators M l) W).comp
        (oneHoleSmoothMask S (spectators M l) z r)).restrictScalars ℝ
      have raw : ‖cutColumn ψ (V.compLpL 2 volume Y)‖ ^ 2 ≤ D ^ 2 * B₁ :=
        massCells.2 l hl h₁ E a Y mode.value ψ sub D hψ
      exact (cut_contract K V (oneHole_lift_power_contract (S := S) z r W (m+1)) ψ Y).trans
        ((Real.le_sqrt_of_sq_le raw).trans b₁)
    have paid : ‖cutColumn φ ((Real.sqrt C • J).compLpL 2 volume Y)‖ ≤ B := by
      let V := ((gateCLM S (spectators M l) T).comp
        (oneHoleSmoothMask S (spectators M l) z r)).restrictScalars ℝ
      have raw : ‖cutColumn φ (V.compLpL 2 volume Y)‖ ^ 2 ≤ D ^ 2 * B₂ :=
        err.2 l hl h₂ E a Y mode.value φ inside D hφ
      have dom := cut_contract J V (oneHole_lift_power_contract (S := S) z r T m) φ Y
      have scale : ‖cutColumn φ ((Real.sqrt C • J).compLpL 2 volume Y)‖ ^ 2 =
          C * ‖cutColumn φ (J.compLpL 2 volume Y)‖ ^ 2 :=
        cut_scaled_error (n := 2*d+3) (H := ColumnSpace S (spectators M l)) J gates.1 φ Y
      exact (Real.le_sqrt_of_sq_le (scale.trans_le (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) dom 2).trans raw) gates.1))).trans b₂
    have forcing : ‖cutColumn φ (K.compLpL 2 volume F)‖ ≤ B := by
      as_aux_lemma =>
        refine Exists.elim mode.source (fun P byPair => ?_)
        refine Exists.elim byPair (fun A₀ byGrad => ?_)
        refine Exists.elim byGrad (fun du row => ?_)
        let cost := fun v : Column (2*d+3) (ColumnSpace S (spectators M l)) =>
          ‖cutColumn φ (K.compLpL 2 volume v)‖
        have raw := src.2 l hl h₃ E g P A₀ du row.1 row.2.1 row.2.2.1
          (oneHoleLiftGateMap S z r W (m+1)) (oneHole_lift_power_contract (S := S) z r W (m+1))
          a χ mode.plateau φ inside D hφ
        exact (congrArg cost row.2.2.2).trans_le ((Real.le_sqrt_of_sq_le raw).trans b₃)
    have deriv (i : Fin (2*d+3)) :
        ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume Y)‖ ≤ B := by
      have sub : tsupport (cutDeriv i φ) ⊆ tsupport φ :=
        tsupport_fderiv_apply_subset (f := ⇑φ) ℝ (EuclideanSpace.single i (1:ℝ))
      exact mass _ (sub.trans inside) (hdφ i)
    refine Exists.elim (gates.2 l hl h₀ E g shift Q) (fun A gate => ?_)
    exact budget_absorb I Q.evaluation_injective' H w κ F (ball 0 R) mode.law
      A K (Real.sqrt C • J) gate.1 gate.2.1 gate.2.2.2 gate.2.2.1
      φ inside forcing (mass φ inside hφ) deriv paid

private theorem scaled_bound {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (J : H →L[ℝ] H)
    {C B : ℝ} (hC : 0 ≤ C) (φ : Cutoff n) (v : Column n H)
    (h : ‖cutColumn φ (J.compLpL 2 volume v)‖ ≤ B) :
    ‖cutColumn φ ((Real.sqrt C • J).compLpL 2 volume v)‖ ≤ Real.sqrt (C * B^2) := by
  apply Real.le_sqrt_of_sq_le
  exact (cut_scaled_error J hC φ v).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hC)

private theorem local_chart_error {n : ℕ} {F H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (w : energyGraph n I) (φ : Cutoff n) {B : ℝ}
    (grad : ∀ i, ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume (energyGradient I i w))‖ ≤ B)
    (val : ∀ i, ‖cutColumn (cutDeriv i (cutDeriv i φ))
      (K.compLpL 2 volume (energyValue I w))‖ ≤ B) :
    ‖chartError I φ (transverseMask I A K compat w)‖ ≤ (n : ℝ) * (B + (1/2) * B) := by
  unfold chartError
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _i : Fin n, (B + (1/2) * B)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ?_
    rw [transverseMask_gradient, transverseMask_value, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact add_le_add (grad i) (mul_le_mul_of_nonneg_left (val i) (by norm_num))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

-- Do the two IMS estimates and the chart commutator before specializing to
-- the complex spectator column viewed as a real Hilbert space.
private theorem budget_gain {n : ℕ} {F H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (D : F → Prop) (w : energyGraph n I) (G : Column n H)
    (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric) {C : ℝ} (hC : 0 ≤ C)
    (ims : ∀ v : F, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖(Real.sqrt C • J) (I v)‖ ^ 2)
    (range : ∀ f, D (A (A f))) (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U)
    (i : Fin n) {B V : ℝ} (src : ‖cutColumn φ (K.compLpL 2 volume G)‖ ≤ B)
    (grad : ∀ j, ‖cutColumn (cutDeriv j φ) (K.compLpL 2 volume (energyGradient I j w))‖ ≤ B)
    (val : ∀ j, ‖cutColumn (cutDeriv j (cutDeriv j φ))
      (K.compLpL 2 volume (energyValue I w))‖ ≤ B)
    (ec : ‖cutColumn (cutDeriv i φ) (J.compLpL 2 volume (energyValue I w))‖ ≤ V)
    (eg : ‖cutColumn φ (J.compLpL 2 volume (energyGradient I i w))‖ ≤ V)
    (cut : ‖cutEnergy I (cutDeriv i φ) (transverseMask I A K compat w)‖ ≤ B) :
    let X := (n : ℝ) * (B + (1/2) * B)
    let Y := Real.sqrt (C * V^2)
    ∃ v : energyGraph n I,
      energyValue I v = cutColumn φ (K.compLpL 2 volume (energyGradient I i w)) ∧
      ‖v‖ ≤ Real.sqrt 2 * (B + X) + (Y + Y) + B := by
  intro X Y
  have chart := local_chart_error I A K compat w φ grad val
  have c := scaled_bound J hC (cutDeriv i φ) (energyValue I w) ec
  have g := scaled_bound J hC φ (energyGradient I i w) eg
  refine Exists.elim (oneHole_lift_first_energy I D w G U base A K (Real.sqrt C • J)
    compat sym ims range φ inside i) (fun v data => ?_)
  exact ⟨v, data.1, data.2.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add src chart) (Real.sqrt_nonneg 2))
      (add_le_add c g)) cut)⟩

/-- The first differentiated graph is paid using the same source twice:
at the chosen gate and at the next lower power with one extra count. The
scalar bound includes both spectator IMS errors and the chart commutator.
The first derivative is in the lifted variables, and no derivative is
required of the projected regular input. -/
theorem oneHole_lift_first_gain_paid {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hR : 0 < R) (hRo : R ≤ r_obs / 4) (shift D : ℝ) (d p q m : ℕ) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+2)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R → (∀ X, |φ X| ≤ D) →
            (∀ i X, |cutDeriv i φ X| ≤ D) → (∀ i j X, |cutDeriv j (cutDeriv i φ) X| ≤ D) →
            ∀ i, ∃ v : energyGraph (2*d+3) I,
              energyValue I v = cutColumn φ (K.compLpL 2 volume (energyGradient I i w)) ∧
              ‖v‖ ≤ B := by
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q (m+1)) (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₀ gates => ?_)
  refine Exists.elim (oneHole_lift_power_gradient M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q (m+1)) (fun B byBudget => ?_)
  refine Exists.elim byBudget (fun L₁ budget => ?_)
  refine Exists.elim (oneHole_lift_power_gradient M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p (q+1) m) (fun V byWide => ?_)
  refine Exists.elim byWide (fun L₂ wide => ?_)
  let X := ((2*d+3 : ℕ) : ℝ) * (B + (1/2) * B)
  let Y := Real.sqrt (C * V^2)
  have hB : 0 ≤ B := budget.1
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  refine ⟨Real.sqrt 2 * (B + X) + (Y + Y) + B, max L₀ (max L₁ L₂), by positivity, ?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode φ inside hφ hdφ hddφ i
  have h₀ : L₀ ≤ l := (max_le_iff.mp hL).1
  have h₁ : L₁ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).2).1
  have h₂ : L₂ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).2).2
  as_aux_lemma =>
    let r := δ / 2 / (l : ℝ)
    let T := E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ)
    let J := (oneHoleLiftGateMap S z r T (m+1)).restrictScalars ℝ
    let H := fun f : Q.Carrier => OneHoleLiftTest z r (δ / 4 / (l : ℝ)) (Q.evaluation f)
    let G := originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w
    refine Exists.elim (gates.2 l hl h₀ E g shift Q) (fun A gate => ?_)
    have compat : I.comp A = K.comp I := gate.1
    have b := budget.2 l hl h₁ E g Q a χ w F mode
    have sub (j : Fin (2*d+3)) : tsupport (cutDeriv j φ) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset (f := ⇑φ) ℝ (EuclideanSpace.single j (1:ℝ))).trans inside
    have der := fun j : Fin (2*d+3) => b (cutDeriv j φ) (sub j) (hdφ j) (hddφ j)
    have low := wide.2 l hl h₂ E g Q a χ w F mode φ inside hφ hdφ
    exact budget_gain I H w G (ball 0 R) mode.law A K J compat gate.2.1 gates.1
      gate.2.2.2 gate.2.2.1 φ inside i (B := B) (V := V) (b φ inside hφ hdφ).2.2.1
      (fun j => (der j).2.1 j) (fun j => (der j).1 j) (low.1 i) (low.2.1 i)
      ((der i).2.2.2 A compat)

end ThermalCrystals.Ground
