import ThermalCrystals.Ground.OneHoleDerivativeReceiverPacket
import ThermalCrystals.Ground.OneHoleReceiverSelectedField
import ThermalCrystals.Ground.GroundLocalBudgetField

/-! # Signed full electronic-field pairing on a fixed spectator section -/

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private derivativeReceiverProfile from ThermalCrystals.Ground.OneHoleDerivativeReceiverPacket

/-- The full electronic field includes the fixed tag electron as well as the
spectators. Each Cartesian sign is obtained by taking the corresponding
signed unit direction. For a.e. original tag, the bound holds at every
observation centre within the fixed cutoff, on the same form-domain section.
The right side consists only of the original form, the truncated nuclear
pole, and the enlarged local count form. -/
theorem signedReceiver_fullElectronField_le {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {b : ℝ} (hη : GreenSmear b η.profile)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ (a : ℝ), 0 < a ∧ ∃ Rₚ R' : ℝ, ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl), ∀ᵐ y : Phys, ∀ z : Phys, ‖z-y‖ ≤ r →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
      ∀ u : Phys, ‖u‖ ≤ 1 →
      let S := Λ.supercell l hl;
      a * (∫ p, ⟪neutralField S E.cell.green η
          ((List.ofFn fun i => ((-1 : ℝ), (p.2.2 i).1)) ++ [((-1 : ℝ), greenProjection S y)])
          (greenProjection S z), u⟫_ℝ * ‖v p‖ ^ 2 ∂columnMeasure S (spectators M l)) ≤
        E.spectatorForm (greenProjection S y) v +
          nuclearTruncField M l hl Rₚ (greenProjection S y) * ‖v‖ ^ 2 +
          K * countForm (radialCoreBall S z R') v := by
  obtain ⟨a, ha, Rₚ, R', L, K, hK, hpacket⟩ := derivativeReceiverPacket_field_le M η hη r hr
  obtain ⟨Lt, Ct, hCt, htag⟩ := receiver_selectedElectron_field_bound (Λ := Λ) η hη r
  obtain ⟨Cn, hCn, hnuc⟩ := ground_nuclear_field_bound M η
  obtain ⟨A, _, hD⟩ := derivativeReceiverProfile hη
  refine ⟨a, ha, Rₚ, R', max L Lt, K + a * (Ct + Cn), by positivity, ?_⟩
  intro l hl hL E
  have ht := htag l hl ((le_max_right L Lt).trans hL) E
  have hn := hnuc l hl E.cell.green E.cell.green_eq
  filter_upwards [hpacket l hl ((le_max_left L Lt).trans hL) E] with y hy
  intro z hyz v hv u hu S
  let I := clampedCharges M l hl
  let Q (p : ColumnIndex (spectators M l)) :=
    (List.ofFn fun i => ((-1 : ℝ), (p.2.2 i).1))
  let T := [((-1 : ℝ), greenProjection S y)]
  let F (X : List (ℝ × Cell)) := neutralField S E.cell.green η X (greenProjection S z)
  let f (p : ColumnIndex (spectators M l)) := ⟪F (I ++ Q p), u⟫_ℝ * ‖v p‖ ^ 2
  let g (p : ColumnIndex (spectators M l)) := ⟪F (Q p ++ T), u⟫_ℝ * ‖v p‖ ^ 2
  let α := ⟪F T, u⟫_ℝ - ⟪F I, u⟫_ℝ
  let μ := columnMeasure S (spectators M l)
  have hF (X Y : List (ℝ × Cell)) : F (X ++ Y) = F X + F Y :=
    congrFun (neutralField_superpose S E.cell.green_eq η X Y) _
  have hgf (p : ColumnIndex (spectators M l)) : g p = f p + α * ‖v p‖ ^ 2 := by
    dsimp only [g, f, α]
    rw [hF, hF, inner_add_left, inner_add_left]
    ring
  have hT : |⟪F T, u⟫_ℝ| ≤ Ct := ht y z hyz u hu
  have hI : |⟪F I, u⟫_ℝ| ≤ Cn := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hu).trans (hn _))
  have hα : α ≤ Ct + Cn := by
    dsimp only [α]
    linarith only [(le_abs_self _).trans hT, (neg_abs_le (⟪F I, u⟫_ℝ)), hI]
  obtain ⟨hdm, hdB, hdR, _⟩ := hD u hu
  let d (t : Phys) := fderiv ℝ η.profile t u
  have hf : Integrable f μ := by
    have hInt := integrable_receiverAverage_tagPotential_column E z hdm
      ⟨A, hdB⟩ ⟨b+1, fun t ht => hdR t (by linarith)⟩ v
    refine hInt.neg.congr (ae_of_all _ fun p => ?_)
    change -((∫ t, d t * tagPotential M l hl E.cell.green
      (greenProjection S (z+t)) p.2.2) * ‖v p‖ ^ 2) = f p
    rw [← neg_mul, receiver_derivative_tagPairing_eq_field M hl E.cell.green_eq η hη z u]
  have hV : Integrable (fun p => ‖v p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hnorm : (∫ p, ‖v p‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
    have h' := norm_sq_toLp (Lp.memLp v)
    rw [Lp.toLp_coeFn] at h'
    exact h'.symm
  have hgi : ∫ p, g p ∂μ = (∫ p, f p ∂μ) + α * ‖v‖ ^ 2 := by
    simp_rw [hgf]
    rw [integral_add hf (hV.const_mul _), integral_const_mul, hnorm]
  have hcount := norm_sq_le_countForm (measurableSet_radialCoreBall S z R') v
  have hpay := (mul_le_mul_of_nonneg_right hα (sq_nonneg ‖v‖)).trans
    (mul_le_mul_of_nonneg_left hcount (add_nonneg hCt hCn))
  have H := hy z hyz v hv u hu
  change a * (∫ p, f p ∂μ) ≤ _ at H
  change a * (∫ p, g p ∂μ) ≤ _
  rw [hgi, mul_add]
  have hpaid := mul_le_mul_of_nonneg_left hpay ha.le
  linear_combination H + hpaid

end ThermalCrystals.Ground
