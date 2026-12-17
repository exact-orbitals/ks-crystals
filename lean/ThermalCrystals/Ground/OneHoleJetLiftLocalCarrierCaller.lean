import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierApply

/-! # Physical caller at one arbitrary source order

Intersect the gauged physical row with the symbol extension once.
Choose the shift, the orders, the cutoff budgets and both sets of
weights before selecting the cell. All words at the given order
share a single form realization and one original gauged row.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
local notation "Word" => List (Fin 3)
open private tail_read_cut from ThermalCrystals.Ground.OneHoleJetLiftLocalTailFour
open private LiftRegularity.ledger_nonneg from ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierLedger

theorem oneHole_carrier_step {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ρ_c ∧ a ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ a → ∀ s p q m : ℕ,
      let f := oneHoleCarrierFamily M c δ Z η hη r_obs p q (m+s+3)
      let y := oneHoleCarrierFamily M c δ Z η hη r_obs p (q+1) (m+s+2)
      OneHoleCarrierOld f R s → OneHoleCarrierOld y R s → OneHoleCarrierLevel f R s := by
  refine Classical.byContradiction fun hne1 => ?_
  obtain ⟨a,L₀,ha,ac,ao,row⟩ := oneHole_tag_gauged_row M c hc hδ η hη hr hfit hclear
  obtain ⟨b,T,L₁,hb,_,_,_,symbols⟩ := oneHole_carrier_symbol M c hc hδ η hη hr hfit hclear
  obtain ⟨σ,L₂,_,form⟩ := oneHole_shifted_form_realization_holds M c (δ/4) (by positivity)
  obtain ⟨N,_,L₃,nuc⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  apply hne1
  let shift := max σ T
  refine ⟨min a b,lt_min ha hb,(min_le_left _ _).trans ac,(min_le_left _ _).trans ao,?_⟩
  intro R hR le s p q m f y high low
  refine Classical.byContradiction fun hne2 => ?_
  obtain ⟨ra,rb⟩ := le_min_iff.mp le
  obtain ⟨C,L₄,hC,gate⟩ := oneHole_lift_power_gate M c hδ η hη r_obs (p+1) q (m+s+2)
  obtain ⟨D,hD,symbol⟩ := symbols (2*s)
  apply hne2
  apply high.finish
  intro χ sub rad
  refine Classical.byContradiction fun hne3 => ?_
  obtain ⟨X,L₅,_,top⟩ := oneHole_carrier_uniform f (oneHoleLedgerFloor s) (fun _ => s+1)
    s χ R sub (high.top χ sub rad)
  obtain ⟨Y,L₆,_,err⟩ := oneHole_carrier_uniform y (oneHoleLedgerFloor s) (fun _ => s+1)
    s χ R sub (low.top χ sub rad)
  obtain ⟨r,P,L₇,_,inside,rest⟩ := high.rest hR Z χ sub rad
  apply hne3
  let A₀ := P + ((|shift|+N)*X + |Z^2/2| * X)
  let B := oneHoleLedgerCost s C A₀ X Y D (s-1)
  let Lmax := max L₀ (max L₁ (max L₂ (max L₃ (max L₄ (max L₅ (max L₆ L₇))))))
  have all (l : ℕ) (hl : 1 ≤ l) (hL : Lmax ≤ l) (E : GroundCell M l hl) :
      ∀ w : Word, w.length < s →
      ∃ v : Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l)),
        (∀ᵐ x ∂volume, v x = oneHoleWordCut χ w x • f l hl E x) ∧
        OneHoleModeOrder (s+2) (angularTail (oneHoleLedgerFloor s w) v) B := by
    refine Classical.byContradiction fun hne1 => ?_
    obtain ⟨l₀,l₁,l₂,l₃,l₄,l₅,l₆,l₇⟩ :
        L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l ∧ L₄ ≤ l ∧ L₅ ≤ l ∧ L₆ ≤ l ∧ L₇ ≤ l := by
      simpa only [Lmax,max_le_iff] using hL
    apply hne1
    let S := Λ.supercell l hl
    let z := cellPoint S c
    let w₀ := δ / 2 / (l:ℝ)
    let W := E.oneHoleWeightRep η hη c r_obs ((p+1:ℕ):ℝ) q
    let K := oneHoleLiftGateMap S z w₀ W (m+s+3)
    let J := oneHoleLiftGateMap S z w₀
      (E.oneHoleWeightRep η hη c r_obs ((p+1:ℕ):ℝ) ((q+1:ℕ):ℝ)) (m+s+2)
    let K' := K.restrictScalars ℝ
    let J' := J.restrictScalars ℝ
    refine Classical.byContradiction fun hne2 => ?_
    obtain ⟨g,-⟩ := E.exists_greenLocalRepresentative
    obtain ⟨Q⟩ := form l hl l₂ E g shift (le_max_left _ _)
    apply hne2
    letI : TopologicalSpace.SeparableSpace Q.Carrier :=
      OneHoleJetTop.separableSpace_of_injective Q.evaluation Q.evaluation_injective'
    let I := Q.evaluation.restrictScalars ℝ
    let H := fun v : Q.Carrier => OneHoleLiftTest z w₀ (δ / 4 / (l:ℝ)) (Q.evaluation v)
    let t := shift + oneHoleNuclearPart M l hl g z 0
    have ht : |t| ≤ |shift|+N :=
      (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl l₃ E.cell.green_eq g))
    refine Classical.byContradiction fun hne3 => ?_
    obtain ⟨A,compat,sym,range,ims⟩ := gate l hl l₄ E g shift Q
    obtain ⟨u,F,read,act,law⟩ := row R hR ra l hl l₀ E g shift Q
    obtain ⟨G,table,zero,small,agree⟩ := symbol l hl l₁ E g shift (le_max_right _ _) Q
    apply hne3
    let U := K'.compLpL 2 volume (energyValue I u)
    let V := J'.compLpL 2 volume (energyValue I u)
    let d := fun j => K'.compLpL 2 volume (energyGradient I j u)
    have weak : HasHilbertWeakGradientN U (fun j => d j) :=
      weakGradient_fiber K' _ _ (energyValue_gradient I u)
    have hu : ∀ᵐ x ∂volume, x ∈ ball 0 R → U x = f l hl E x := by
      filter_upwards [K'.coeFn_compLpL (energyValue I u),read] with x h v hx
      exact h.trans (congrArg K' (v hx))
    have hv : ∀ᵐ x ∂volume, x ∈ ball 0 R → V x = y l hl E x := by
      filter_upwards [J'.coeFn_compLpL (energyValue I u),read] with x h v hx
      exact h.trans (congrArg J' (v hx))
    refine Classical.byContradiction fun hne4 => ?_
    obtain ⟨P₀,d₀,eq,wp,drift⟩ := rest l hl l₇ E U d weak hu
    apply hne4
    have same : ∀ᵐ x ∂volume, x ∈ ball 0 r → P₀ x = K' (energyValue I u x) := by
      filter_upwards [eq,K'.coeFn_compLpL (energyValue I u)] with x e h hx
      exact (e hx).trans h
    have src := oneHole_carrier_mask_source I Q.evaluation_injective' z w₀ W (m+s+3)
      (E.oneHoleIncrementRep η hη c) (G []) (ball 0 R)
      (fun x hx => agree x (ball_subset_ball rb hx) W (m+s+3))
    have pay := oneHole_carrier_apply s Q.evaluation K J (X := X) (Y := Y) (P := P)
      (N := |shift|+N) hC hD
      G table zero small Q.evaluation_injective' A compat sym ims H range Z t ht u F (ball 0 R)
      law (fun φ supp => src φ supp t (energyValue I u) F act) P₀ d₀ (ball 0 r) same wp χ sub inside
      (top l hl l₅ E U hu) (err l hl l₆ E V hv) drift
    intro w hw
    refine ⟨tagMaskedColumn (oneHoleWordCut χ w) K' (energyValue I u),?_,pay w hw⟩
    exact tail_read_cut _ ((oneHole_word_support χ w).trans sub) K' _ read
  intro w hw
  exact ⟨B,Lmax,LiftRegularity.ledger_nonneg _ _ _ _ _ _ _,fun l hl hL E => all l hl hL E w hw⟩

end ThermalCrystals.Ground
