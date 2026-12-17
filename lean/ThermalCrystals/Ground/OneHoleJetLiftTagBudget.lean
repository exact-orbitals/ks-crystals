import ThermalCrystals.Ground.OneHoleJetLiftTag
import ThermalCrystals.Ground.OneHoleJetLiftTwo

/-! # Volume-uniform physical tag derivatives of the matched one-hole row

All weight powers, the physical radius, the width and the shift precede the
choice of cell. The weights multiply the original tag gradient. There is
no angular projection or angular derivative in this estimate.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private single_cut_cost single_plateau_lower from ThermalCrystals.Ground.PhysicalJointCutNorm
open private mode_column_test from ThermalCrystals.Ground.OneHoleJetLiftMode
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
open private cut_scaled_error from ThermalCrystals.Ground.OneHoleJetLiftGate
attribute [local instance] InnerProductSpace.complexToReal

private theorem tag_window_cost {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (χ : Cutoff 3) (K : H →L[ℝ] H) (u : Column 3 H)
    {R D B : ℝ} (inside : tsupport χ ⊆ ball 0 R)
    (cut : ∀ x, |χ x| ≤ D) (hB : 0 ≤ B)
    (mass : (∫⁻ x in ball (0 : Phys) R, ‖K (u x)‖ₑ^2) ≤ ENNReal.ofReal B) :
    ‖tagMaskedColumn χ K u‖^2 ≤ D^2 * B := by
  have cap (x : Phys) : ‖χ x‖ₑ^2 ≤ ENNReal.ofReal (D^2) := by
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (cut x) 2)
  have h := (single_cut_cost χ K u measurableSet_ball inside _ ENNReal.ofReal_ne_top cap).trans
    (mul_le_mul' le_rfl mass)
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hB)).mp h

/-- Unprojected value at any power of the fixed half-width gate. -/
theorem oneHole_tag_power_mass {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (R : ℝ) (p q : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let W := E.oneHoleWeightRep η hη c r_obs p q
      ∀ (P : Column 3 (ColumnSpace S n)),
        (∀ᵐ x ∂volume, x ∈ ball 0 R →
          P x = oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)) →
        ∀ m : ℕ, (∫⁻ x in ball (0 : Phys) R,
          ‖oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W m (P x)‖ₑ^2) ≤ ENNReal.ofReal C := by
  obtain ⟨C,L,hC,mass⟩ := oneHole_lift_half_moments M c hc hδ η hη hr hfit hclear p p q le_rfl R
  refine ⟨C,L,hC,?_⟩
  intro l hl hL E S n z W P read m
  let r := δ / 2 / (l : ℝ)
  let b := oneHoleSmoothMask S n z r
  have mx : (∫⁻ x in ball (0 : Phys) R, ENNReal.ofReal
      (‖columnMult S W (b (E.chartColumn c x))‖ ^ 2)) ≤ ENNReal.ofReal C := by
    refine le_trans (le_of_eq ?_) (mass l hl hL E)
    apply lintegral_congr
    intro x
    rw [ofReal_norm_columnMult_sq]
    apply lintegral_congr
    intro t
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    dsimp only [W]
    rw [E.oneHoleWeightRep_apply,Real.rpow_natCast,Real.rpow_natCast,mul_pow,
      ← pow_mul,← pow_mul,mul_comm p 2,mul_comm q 2]
  refine le_trans ?_ mx
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae read] with x hx h
  have hw : 0 < δ / 4 / (l : ℝ) := div_pos (by positivity) (Nat.cast_pos.mpr (show 0 < l from hl))
  have erase : b (P x) = b (E.chartColumn c x) := by
    rw [h hx]
    dsimp only [b,r]
    rw [show δ / 2 / (l : ℝ) = 2 * (δ / 4 / (l : ℝ)) by ring]
    exact oneHoleSmoothMask_padded S n z hw _
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← erase,← gateCLM_apply]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (oneHole_lift_power_contract z r W m (P x)) 2)

-- The three volume estimates are scalar inputs. Scale the IMS column
-- and contract the regular column before inserting the physical carrier.
private theorem tag_window_inputs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (χ : Cutoff 3) (K J : H →L[ℝ] H)
    (P f : Column 3 H) (G : H → H) (dom : ∀ v, ‖K v‖ ≤ ‖G v‖)
    {R D C U V T : ℝ} (inside : tsupport (⇑χ) ⊆ ball 0 R)
    (hχ : ∀ x, |χ x| ≤ D) (hdχ : ∀ i x, |cutDeriv i χ x| ≤ D)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (val : (∫⁻ x in ball (0 : Phys) R, ‖K (P x)‖ₑ^2) ≤ ENNReal.ofReal U)
    (err : (∫⁻ x in ball (0 : Phys) R, ‖J (P x)‖ₑ^2) ≤ ENNReal.ofReal V)
    (src : (∫⁻ x in ball (0 : Phys) R, ‖G (f x)‖ₑ^2) ≤ ENNReal.ofReal T) :
    let B := max (Real.sqrt (D^2 * U)) (max (Real.sqrt (C * (D^2 * V))) (Real.sqrt (D^2 * T)))
    ‖tagMaskedColumn χ K f‖ ≤ B ∧ ‖tagMaskedColumn χ K P‖ ≤ B ∧
    (∀ i, ‖tagMaskedColumn (cutDeriv i χ) K P‖ ≤ B) ∧
    ‖tagMaskedColumn χ (Real.sqrt C • J) P‖ ≤ B := by
  intro B
  have mass (ψ : Cutoff 3) (supp : tsupport ψ ⊆ ball 0 R) (cap : ∀ x, |ψ x| ≤ D) :
      ‖tagMaskedColumn ψ K P‖ ≤ B :=
    (Real.le_sqrt_of_sq_le (tag_window_cost ψ K P supp cap hU val)).trans (le_max_left _ _)
  have deriv (i : Fin 3) : ‖tagMaskedColumn (cutDeriv i χ) K P‖ ≤ B :=
    mass _ ((tsupport_fderiv_apply_subset (f := ⇑χ) ℝ
      (EuclideanSpace.single i (1:ℝ))).trans inside) (hdχ i)
  refine ⟨?_, mass χ inside hχ, deriv, ?_⟩
  · have cap : (∫⁻ x in ball (0 : Phys) R, ‖K (f x)‖ₑ^2) ≤ ENNReal.ofReal T := by
      refine le_trans (lintegral_mono fun x => ?_) src
      rw [← ofReal_norm, ← ofReal_norm]
      exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (dom (f x))) 2
    exact (Real.le_sqrt_of_sq_le (tag_window_cost χ K f inside hχ hT cap)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · have scale : ‖tagMaskedColumn χ (Real.sqrt C • J) P‖^2 =
        C * ‖tagMaskedColumn χ J P‖^2 := cut_scaled_error (n := 3) (H := H) J hC χ P
    have loss := scale.trans_le (mul_le_mul_of_nonneg_left
      (tag_window_cost χ J P inside hχ hV err) hC)
    exact (Real.le_sqrt_of_sq_le loss).trans ((le_max_left _ _).trans (le_max_right _ _))

private theorem tag_window_read {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (χ : Cutoff 3) (K : H →L[ℝ] H)
    (v : Column 3 H) {r Y : ℝ} (plateau : EqOn (⇑χ) 1 (ball 0 r))
    (kin : ‖tagMaskedColumn χ K v‖ ≤ Y) :
    (∫⁻ x in ball (0 : Phys) r, ‖K (v x)‖ₑ^2) ≤ ENNReal.ofReal (Y^2) := by
  refine (single_plateau_lower χ K v measurableSet_ball plateau).trans ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) kin 2)

/-- The ambient gradient of the physical chart column on a concentric
ball. The same H¹ representative supplies both the value and all three
directions of the original tag. -/
theorem oneHole_tag_gradient_budget {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧ ∀ p q m : ℕ,
      ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+2)).restrictScalars ℝ
        ∃ (P : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
          HasHilbertWeakGradientN P (fun i => du i) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 r →
            P x = oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)) ∧
          ∀ i, (∫⁻ x in ball (0 : Phys) r, ‖K (du i x)‖ₑ^2) ≤ ENNReal.ofReal B := by
  refine Exists.elim (oneHole_lift_physical_row_half M c hc hδ η hη hr hfit hclear)
    (fun s byRow => ?_)
  refine Exists.elim byRow (fun L₀ rows => ?_)
  refine Exists.elim (oneHole_shifted_form_realization_holds M c (δ/4) (by positivity))
    (fun shift byForm => ?_)
  refine Exists.elim byForm (fun L₁ form => ?_)
  let R := min s (r_obs/4)
  have hR : 0 < R := lt_min rows.1 (by positivity)
  have hRo : R ≤ r_obs / 4 := min_le_right _ _
  have sub : ball (0 : Phys) R ⊆ ball 0 s := ball_subset_ball (min_le_left _ _)
  let core : ContDiffBump (0 : Phys) := ⟨R/2,3*R/4,half_pos hR,by linarith only [hR]⟩
  let χ : Cutoff 3 := ⟨core,core.contDiff,core.hasCompactSupport,fun _ _ => trivial⟩
  have inside : tsupport (⇑χ) ⊆ ball 0 R := by
    change tsupport (⇑core) ⊆ ball (0 : Phys) R
    rw [core.tsupport_eq]
    exact closedBall_subset_ball (by change 3*R/4 < R; linarith only [hR])
  have plateau : EqOn (⇑χ) 1 (ball 0 (R/2)) :=
    fun _ hx => (core.eventuallyEq_one_of_mem_ball hx).eq_of_nhds
  refine Exists.elim (cut_budget_two χ) (fun D bounds => ?_)
  have le : R/2 ≤ R := half_le_self hR.le
  refine ⟨R/2,half_pos hR,le.trans ((min_le_left _ _).trans rows.2.1),le.trans hRo,?_⟩
  intro p q m
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q (m+1)) (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₂ gates => ?_)
  refine Exists.elim (oneHole_tag_power_mass M c hc hδ η hη hr hfit hclear R p q)
    (fun U byValue => ?_)
  refine Exists.elim byValue (fun L₃ val => ?_)
  refine Exists.elim (oneHole_tag_power_mass M c hc hδ η hη hr hfit hclear R p (q+1))
    (fun V byErr => ?_)
  refine Exists.elim byErr (fun L₄ err => ?_)
  refine Exists.elim (oneHole_lift_regular_mass M c hc hδ η hη hr hfit hclear hRo shift p q)
    (fun T bySource => ?_)
  refine Exists.elim bySource (fun L₅ src => ?_)
  let B := max (Real.sqrt (D^2 * U)) (max (Real.sqrt (C * (D^2 * V))) (Real.sqrt (D^2 * T)))
  let Y := Real.sqrt 2 * Real.sqrt (7*B^2 + (6 * |Z| * B)^2) + B
  refine ⟨Y^2,max L₀ (max L₁ (max L₂ (max L₃ (max L₄ L₅)))),sq_nonneg _,?_⟩
  intro l hl hL E S n z W K
  have h₀ := (max_le_iff.mp hL).1
  have r₁ := max_le_iff.mp (max_le_iff.mp hL).2
  have r₂ := max_le_iff.mp r₁.2
  have r₃ := max_le_iff.mp r₂.2
  have r₄ := max_le_iff.mp r₃.2
  as_aux_lemma =>
    refine Exists.elim E.exists_greenLocalRepresentative (fun g _ => ?_)
    refine Nonempty.elim (form.2 l hl r₁.1 E g shift le_rfl) (fun Q => ?_)
    refine Exists.elim (rows.2.2.2 l hl h₀ E g shift Q) (fun u byGrad => ?_)
    refine Exists.elim byGrad (fun du byReg => ?_)
    refine Exists.elim byReg (fun f row => ?_)
    let I := Q.evaluation.restrictScalars ℝ
    let P := I.compLpL 2 volume u
    let a := δ / 2 / (l : ℝ)
    let J := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ))
      (m+1)).restrictScalars ℝ
    let H := fun v : Q.Carrier => OneHoleLiftTest z a (δ / 4 / (l : ℝ)) (Q.evaluation v)
    refine Exists.elim (gates.2 l hl r₂.1 E g shift Q) (fun A gate => ?_)
    have rd : ∀ᵐ x ∂volume, x ∈ ball 0 R →
        P x = oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x) :=
      row.2.1.mono fun _ h hx => h (sub hx)
    have reg := src.2 l hl r₄.2 E g P f rd (row.2.2.1.mono fun _ h hx => h (sub hx))
    have paid := tag_window_inputs χ K J P f
      (fun v => gateCLM S n W (oneHoleSmoothMask S n z a v))
      (oneHole_lift_power_contract (S := S) z a W (m+2)) inside bounds.1 bounds.2.1
      gates.1 val.1 err.1 src.1 (val.2 l hl r₃.1 E P rd (m+2)) (err.2 l hl r₄.1 E P rd (m+1)) reg
    let G := parentPrimaryPole Z P + f
    have kin := oneHole_tag_cut_kinetic I Q.evaluation_injective' H u du row.1 Z f s
      (fun φ sm cp supp v hv =>
        mode_column_test (inner ℝ (∫ x, φ x • u x) v) (modeKinetic φ (fun i => du i))
          (∫ x, φ x • G x) (I v) (row.2.2.2 φ sm cp supp v hv))
      A K (Real.sqrt C • J) gate.1 gate.2.1 gate.2.2.2 gate.2.2.1 χ (inside.trans sub)
      (B := B) paid.1 paid.2.1 paid.2.2.1 paid.2.2.2
    refine ⟨P,du,row.1,rd.mono (fun _ h hx => h (ball_subset_ball le hx)),?_⟩
    exact fun i => tag_window_read χ K (du i) plateau (kin i)

end ThermalCrystals.Ground
