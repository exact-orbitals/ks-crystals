import ThermalCrystals.Ground.OneHoleJetLiftSignedHardy
import ThermalCrystals.Ground.OneHoleJetLiftSignedSource
import ThermalCrystals.Ground.OneHoleJetLiftTagBudget

/-! # The top physical first derivative at unchanged field power

Choose any compact cutoff on the original chart. On its support the
signed source is the difference of the transverse and regular forms.
At field power p only the masses (p,q) and (p,q+1) enter the estimate.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode
open private mode_column_test from ThermalCrystals.Ground.OneHoleJetLiftMode
open private tag_window_cost from ThermalCrystals.Ground.OneHoleJetLiftTagBudget
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
open private cut_scaled_error from ThermalCrystals.Ground.OneHoleJetLiftGate
attribute [local instance] InnerProductSpace.complexToReal

private theorem signed_window_inputs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (χ : Cutoff 3) (K J : H →L[ℝ] H)
    (P : Column 3 H) {R D C U V : ℝ} (inside : tsupport (⇑χ) ⊆ ball 0 R)
    (hχ : ∀ x, |χ x| ≤ D) (hdχ : ∀ i x, |cutDeriv i χ x| ≤ D)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (val : (∫⁻ x in ball (0 : Phys) R, ‖K (P x)‖ₑ^2) ≤ ENNReal.ofReal U)
    (err : (∫⁻ x in ball (0 : Phys) R, ‖J (P x)‖ₑ^2) ≤ ENNReal.ofReal V) :
    let B := max (Real.sqrt (D^2 * U)) (Real.sqrt (C * (D^2 * V)))
    ‖tagMaskedColumn χ K P‖ ≤ B ∧ (∀ i, ‖tagMaskedColumn (cutDeriv i χ) K P‖ ≤ B) ∧
    ‖tagMaskedColumn χ (Real.sqrt C • J) P‖ ≤ B := by
  intro B
  have mass (ψ : Cutoff 3) (supp : tsupport ψ ⊆ ball 0 R) (cap : ∀ x, |ψ x| ≤ D) :
      ‖tagMaskedColumn ψ K P‖ ≤ B :=
    (Real.le_sqrt_of_sq_le (tag_window_cost ψ K P supp cap hU val)).trans (le_max_left _ _)
  refine ⟨mass χ inside hχ, ?_, ?_⟩
  · intro i
    have sub : tsupport (cutDeriv i χ) ⊆ tsupport χ :=
      tsupport_fderiv_apply_subset (f := ⇑χ) ℝ (EuclideanSpace.single i (1:ℝ))
    exact mass _ (sub.trans inside) (hdχ i)
  · have scale : ‖tagMaskedColumn χ (Real.sqrt C • J) P‖^2 =
        C * ‖tagMaskedColumn χ J P‖^2 := cut_scaled_error (n := 3) (H := H) J hC χ P
    have loss := scale.trans_le (mul_le_mul_of_nonneg_left
      (tag_window_cost χ J P inside hχ hV err) hC)
    exact (Real.le_sqrt_of_sq_le loss).trans (le_max_right _ _)

-- The pointwise source is stated in the native real L² pairing. Hardy
-- works over a complex Hilbert space with its restricted real pairing.
private theorem signed_window_pair {S : Lattice} {n : ℕ} (x y : ColumnSpace S n) {b : ℝ}
    (h : inner ℝ x y ≤ b) :
    @inner ℝ (ColumnSpace S n)
      (InnerProductSpace.complexToReal : InnerProductSpace ℝ (ColumnSpace S n)).toInner x y ≤ b := by
  let native : InnerProductSpace ℝ (ColumnSpace S n) := MeasureTheory.L2.innerProductSpace
  let restricted : InnerProductSpace ℝ (ColumnSpace S n) := InnerProductSpace.complexToReal
  exact (same_real_inner native restricted x y).symm.trans_le h

theorem oneHole_tag_signed_top {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ χ : Cutoff 3, tsupport (⇑χ) ⊆ ball 0 R →
    ∀ p q m : ℕ, ∃ (Y : ℝ) (L : ℕ), 0 ≤ Y ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+1)).restrictScalars ℝ
        ∃ (P : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
          HasHilbertWeakGradientN P (fun i => du i) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            P x = oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)) ∧
          ∀ i, ‖tagMaskedColumn χ K (du i)‖ ≤ Y := by
  refine Exists.elim (oneHole_lift_physical_row_half M c hc hδ η hη hr hfit hclear)
    (fun s byRow => ?_)
  refine Exists.elim byRow (fun L₀ rows => ?_)
  refine Exists.elim (oneHole_shifted_form_realization_holds M c (δ/4) (by positivity))
    (fun shift byForm => ?_)
  refine Exists.elim byForm (fun L₁ form => ?_)
  refine Exists.elim (oneHole_lift_signed_source M c hc hδ η hη hr hfit hclear)
    (fun T bySource => ?_)
  refine Exists.elim bySource (fun L₅ src => ?_)
  refine ⟨min s (r_obs/4),lt_min rows.1 (by positivity),(min_le_left _ _).trans rows.2.1,
    min_le_right _ _,?_⟩
  intro R _ le χ inside p q m
  have sub : ball (0 : Phys) R ⊆ ball 0 s := ball_subset_ball (le.trans (min_le_left _ _))
  have hRo : R ≤ r_obs/4 := le.trans (min_le_right _ _)
  refine Exists.elim (cut_budget_two χ) (fun D bounds => ?_)
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q m) (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₂ gates => ?_)
  refine Exists.elim (oneHole_tag_power_mass M c hc hδ η hη hr hfit hclear R p q)
    (fun U byValue => ?_)
  refine Exists.elim byValue (fun L₃ val => ?_)
  refine Exists.elim (oneHole_tag_power_mass M c hc hδ η hη hr hfit hclear R p (q+1))
    (fun V byErr => ?_)
  refine Exists.elim byErr (fun L₄ err => ?_)
  let B := max (Real.sqrt (D^2 * U)) (Real.sqrt (C * (D^2 * V)))
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  refine ⟨Real.sqrt ((4*T + 16*Z^2 + 10)*B^2) + B,
    max L₀ (max L₁ (max L₂ (max L₃ (max L₄ L₅)))),add_nonneg (Real.sqrt_nonneg _) hB,?_⟩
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
      m).restrictScalars ℝ
    let H := fun v : Q.Carrier => OneHoleLiftTest z a (δ / 4 / (l : ℝ)) (Q.evaluation v)
    refine Exists.elim (gates.2 l hl r₂.1 E g shift Q) (fun A gate => ?_)
    have rd : ∀ᵐ x ∂volume, x ∈ ball 0 R →
        P x = oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x) :=
      row.2.1.mono fun _ h hx => h (sub hx)
    have paid := signed_window_inputs χ K J P inside bounds.1 bounds.2.1 gates.1 val.1 err.1
      (val.2 l hl r₃.1 E P rd (m+1)) (err.2 l hl r₄.1 E P rd m)
    let G := parentPrimaryPole Z P + f
    refine ⟨P,du,row.1,rd,?_⟩
    refine oneHole_tag_signed_hardy I Q.evaluation_injective' H u du row.1 Z f R
      (fun φ sm cp supp v hv =>
        mode_column_test (inner ℝ (∫ x, φ x • u x) v) (modeKinetic φ (fun i => du i))
          (∫ x, φ x • G x) (I v) (row.2.2.2 φ sm cp (supp.trans sub) v hv))
      A K (Real.sqrt C • J) gate.1 gate.2.1 gate.2.2.2 gate.2.2.1 χ inside
      (B := B) src.1 ?_ paid.1 paid.2.1 paid.2.2
    filter_upwards [src.2 l hl r₄.2 E g shift Q,row.2.2.1,I.coeFn_compLpL u] with x h e ev hx
    have readx : P x = I (u x) := ev
    have link : I (A (u x)) = K (I (u x)) := DFunLike.congr_fun gate.1 (u x)
    have small := (mem_ball_zero_iff.mp hx).le.trans hRo
    let t := shift + oneHoleNuclearPart M l hl g z 0
    let L := fun y : ColumnSpace S n => (t : ℂ) • y - columnMult S (E.oneHoleIncrementRep η hη c x) y
    have eqf : f x = L (I (u x)) := (e (sub hx)).trans (congrArg L readx)
    refine signed_window_pair (K (f x)) (K (I (u x))) ?_
    exact (congrArg (fun y => inner ℝ (K y) (K (I (u x)))) eqf).trans_le
      (h small (oneHoleLiftPower (oneHoleSmoothRep z a n) W (m+1)) (A (u x)) (u x) link)

end ThermalCrystals.Ground
