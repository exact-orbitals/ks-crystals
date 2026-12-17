import ThermalCrystals.Ground.OneHoleJetLiftBudget
import ThermalCrystals.Ground.PhysicalFullForcingDerivativeBudget

/-! # First derivative of the full forcing for the second mixed energy row

The first mixed rows already include the IMS losses and require no derivative
of the regular projection. They pay the singular derivative of the drift by
Hardy. We separate the constant nuclear and form shift from the regular
projection before differentiating, so only the increment remains to be paid.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private gradient_add gradient_smul from ThermalCrystals.Ground.LiftPhysicalDriftSource

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def slotBudget (κ V : ℝ) (j i : Fin n) : ℝ :=
  Real.sqrt ((liftDriftConstant κ j [i])^2 *
    ((2/((n:ℝ)-2))^2 * (n * (Real.sqrt 2 * V)^2))) +
    |liftDriftConstant κ j []| * (Real.sqrt 2 * V)

private theorem slot_le (I : F →L[ℝ] H) (κ : ℝ) (j i : Fin n)
    (v : energyGraph n I) {V : ℝ} (hv : ‖v‖ ≤ V) :
    firstDriftSlotCost I κ j i v ≤ slotBudget κ V j i := by
  have grad (k : Fin n) : ‖energyGradient I k v‖ ≤ Real.sqrt 2 * V :=
    ((energyGradient I k).le_opNorm v).trans
      (mul_le_mul (energyGradient_norm_le I k) hv (norm_nonneg _) (Real.sqrt_nonneg _))
  have sq : (∑ k, ‖energyGradient I k v‖^2) ≤ n * (Real.sqrt 2 * V)^2 := by
    calc
      _ ≤ ∑ _k : Fin n, (Real.sqrt 2 * V)^2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (grad k) 2
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left sq (sq_nonneg _)) (sq_nonneg _)))
    (mul_le_mul (le_abs_self _) (grad i) (norm_nonneg _) (abs_nonneg _))

/-- A dimension-only budget once the preceding graph and mass bounds
and the scalar shift bound have been fixed. -/
def oneHoleForceCost (n : ℕ) (κ B V T : ℝ) :=
  T * (B + B) + (∑ i : Fin n, ∑ j : Fin n, slotBudget κ V j i) + (κ^2/2) * (B + B)

theorem oneHoleForceCost_nonneg (n : ℕ) (κ B V T : ℝ)
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hT : 0 ≤ T) : 0 ≤ oneHoleForceCost n κ B V T := by
  unfold oneHoleForceCost slotBudget
  positivity

/-- The increment derivative enters with coefficient one. The additive
constant uses only the masked first rows, the two mass terms and the
absolute bound for the scalar part of the potential. -/
theorem oneHole_force_derivative_cost (hn : 2 < n) (κ B V T : ℝ)
    (hV : 0 ≤ V) (hT : 0 ≤ T) :
    ∀ (I : F →L[ℝ] H) (φ : Cutoff n) (K : H →L[ℝ] H)
      (w : energyGraph n I) (f : Column n H) (t : ℝ), |t| ≤ T →
      (∀ i, ‖tagMaskedColumn (cutDeriv i φ) K (energyValue I w)‖ ≤ B) →
      (∀ i, ‖tagMaskedColumn φ K (energyGradient I i w)‖ ≤ B) →
      (∀ i, ∃ v : energyGraph n I,
        energyValue I v = tagMaskedColumn φ K (energyGradient I i w) ∧ ‖v‖ ≤ V) →
      ∀ dp : Fin n → Column n H,
        HasHilbertWeakGradientN (tagMaskedColumn φ K (f - t • energyValue I w))
          (fun i => dp i) →
        ∃ dg : Fin n → Column n H,
          HasHilbertWeakGradientN (tagMaskedColumn φ K (originalDriftForcing I κ (⇑f) w))
            (fun i => dg i) ∧ ∀ i, ‖dg i‖ ≤ ‖dp i‖ + oneHoleForceCost n κ B V T := by
  let U := ∑ i : Fin n, ∑ j : Fin n, slotBudget κ V j i
  have pos (i : Fin n) : 0 ≤ ∑ j : Fin n, slotBudget κ V j i :=
    Finset.sum_nonneg (fun j _ => by unfold slotBudget; positivity)
  intro I φ K w f t ht val grd rows dp wp
  choose z read cost using rows
  let u := K.compLpL 2 volume (energyValue I w)
  let du := fun i => K.compLpL 2 volume (energyGradient I i w)
  have ku : HasHilbertWeakGradientN u (fun i => du i) :=
    weakGradient_congr_ae (HasHilbertWeakGradientN.map_real K (energyValue_gradient I w)
      (Lp.memLp _) (fun i => Lp.memLp _)) (K.coeFn_compLpL _).symm (fun i => (K.coeFn_compLpL _).symm)
  let dm := fun i => cutColumn (cutDeriv i φ) u + cutColumn φ (du i)
  have mass : HasHilbertWeakGradientN (tagMaskedColumn φ K (energyValue I w)) (fun i => dm i) :=
    cutColumn_gradient φ u du ku
  let df := fun i => dp i + t • dm i
  have wf : HasHilbertWeakGradientN (tagMaskedColumn φ K f) (fun i => df i) := by
    have add := gradient_add wp (gradient_smul t mass)
    rw [map_sub, map_smul, sub_add_cancel] at add
    exact add
  refine ⟨maskedForcingDerivative I κ φ K w z df,
    original_forcing_mask_derivative hn I κ φ K f w z read df wf, ?_⟩
  intro i
  have d : ‖df i‖ ≤ ‖dp i‖ + T * (B + B) := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ht ((norm_add_le _ _).trans (add_le_add (val i) (grd i)))
      (norm_nonneg _) hT
  have slots : (∑ j, firstDriftSlotCost I κ j i (z j)) ≤ U :=
    (Finset.sum_le_sum (fun j _ => slot_le I κ j i (z j) (cost j))).trans
      (Finset.single_le_sum (fun k _ => pos k) (Finset.mem_univ i))
  refine (maskedForcingDerivative_norm hn I κ φ K w z df i).trans ?_
  unfold oneHoleForceCost
  rw [← add_assoc ‖dp i‖, ← add_assoc ‖dp i‖]
  exact add_le_add (add_le_add d slots)
    (mul_le_mul_of_nonneg_left (add_le_add (val i) (grd i)) (by positivity))

-- Convert the cut rows to the bundled linear map while the two Hilbert
-- spaces are still abstract. The input and output weak gradients already
-- use the bundled map.
private theorem force_cost_from_cut (hn : 2 < n) (κ B V T : ℝ) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (I : F →L[ℝ] H) (φ : Cutoff n) (K : H →L[ℝ] H)
    (w : energyGraph n I) (f : Column n H) (t : ℝ) (ht : |t| ≤ T)
    (val : ∀ i, ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume (energyValue I w))‖ ≤ B)
    (grd : ∀ i, ‖cutColumn φ (K.compLpL 2 volume (energyGradient I i w))‖ ≤ B)
    (rows : ∀ i, ∃ v : energyGraph n I,
      energyValue I v = cutColumn φ (K.compLpL 2 volume (energyGradient I i w)) ∧ ‖v‖ ≤ V)
    (dp : Fin n → Column n H)
    (wp : HasHilbertWeakGradientN (tagMaskedColumn φ K (f - t • energyValue I w))
      (fun i => dp i)) :
    ∃ dg : Fin n → Column n H,
      HasHilbertWeakGradientN (tagMaskedColumn φ K (originalDriftForcing I κ (⇑f) w))
        (fun i => dg i) ∧ ∀ i, ‖dg i‖ ≤ ‖dp i‖ + oneHoleForceCost n κ B V T := by
  exact oneHole_force_derivative_cost hn κ B V T hV hT I φ K w f t ht val grd rows dp wp

end LiftRegularity

-- Specialize the real Hilbert estimate to a complex L² column before
-- instantiating the spectator measure. The rest of the lower budget is
-- irrelevant here, and neither the cell nor the mode occurs in this proof.
private theorem column_force_from_budget {n : ℕ} {F α : Type} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hn : 2 < n) (κ B V T : ℝ) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (I : F →L[ℝ] Lp ℂ 2 μ) (φ : Cutoff n) (K : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ)
    (w : energyGraph n I) (f : Column n (Lp ℂ 2 μ)) (t : ℝ) (ht : |t| ≤ T)
    {rest : Prop}
    (low : (∀ i, ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume (energyValue I w))‖ ≤ B) ∧
      (∀ i, ‖cutColumn φ (K.compLpL 2 volume (energyGradient I i w))‖ ≤ B) ∧ rest)
    (mixed : ∀ i, ∃ v : energyGraph n I,
      energyValue I v = cutColumn φ (K.compLpL 2 volume (energyGradient I i w)) ∧ ‖v‖ ≤ V) :
    ∀ dp : Fin n → Column n (Lp ℂ 2 μ),
      HasHilbertWeakGradientN (tagMaskedColumn φ K (f - t • energyValue I w))
        (fun i => dp i) →
      ∃ dg : Fin n → Column n (Lp ℂ 2 μ),
        HasHilbertWeakGradientN (tagMaskedColumn φ K (originalDriftForcing I κ (⇑f) w))
          (fun i => dg i) ∧ ∀ i, ‖dg i‖ ≤ ‖dp i‖ + oneHoleForceCost n κ B V T := by
  intro dp wp
  exact force_cost_from_cut hn κ B V T hV hT I φ K w f t ht low.1 low.2.1 mixed dp wp

/-- The second mixed row needs one derivative of the masked increment.
The previous mixed row uses only undifferentiated forcing. All costs here
are fixed before choosing a cell, a mode or a cutoff. -/
theorem oneHole_lift_higher_forcing {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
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
            let t := shift + oneHoleNuclearPart M l hl g z 0
            ∀ dp : Fin (2*d+3) → Column (2*d+3) (ColumnSpace S (spectators M l)),
              HasHilbertWeakGradientN (tagMaskedColumn φ K (F - t • energyValue I w))
                (fun i => dp i) →
              ∃ dg : Fin (2*d+3) → Column (2*d+3) (ColumnSpace S (spectators M l)),
                HasHilbertWeakGradientN (tagMaskedColumn φ K
                  (originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w)) (fun i => dg i) ∧
                ∀ i, ‖dg i‖ ≤ ‖dp i‖ + B := by
  refine Exists.elim (exists_oneHoleNuclearPart_zero_bound M c hc) (fun N byNucleus => ?_)
  refine Exists.elim byNucleus.2 (fun L₀ nuc => ?_)
  refine Exists.elim (oneHole_lift_power_gradient M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q (m+1)) (fun B byBudget => ?_)
  refine Exists.elim byBudget (fun L₁ budget => ?_)
  refine Exists.elim (oneHole_lift_first_gain_paid M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q m) (fun V byGain => ?_)
  refine Exists.elim byGain (fun L₂ gain => ?_)
  let κ := oneHoleCuspRate Z d
  have hT : 0 ≤ |shift| + N := add_nonneg (abs_nonneg _) byNucleus.1
  refine ⟨oneHoleForceCost (2*d+3) κ B V (|shift|+N), max L₀ (max L₁ L₂),
    oneHoleForceCost_nonneg _ _ _ _ _ budget.1 gain.1 hT, ?_⟩
  have hn : 2 < 2*d+3 := by omega
  intro l hl hL E g Q S z I W K a χ w F mode φ inside hφ hdφ hddφ t
  have h₀ : L₀ ≤ l := (max_le_iff.mp hL).1
  have h₁ : L₁ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).2).1
  have h₂ : L₂ ≤ l := (max_le_iff.mp (max_le_iff.mp hL).2).2
  have ht : |t| ≤ |shift| + N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl h₀ E.cell.green_eq g))
  exact column_force_from_budget (F := Q.Carrier) (μ := columnMeasure S (spectators M l))
    hn κ B V (|shift|+N) gain.1 hT I φ K w F t ht
    (budget.2 l hl h₁ E g Q a χ w F mode φ inside hφ hdφ)
    (gain.2 l hl h₂ E g Q a χ w F mode φ inside hφ hdφ hddφ)

end ThermalCrystals.Ground
