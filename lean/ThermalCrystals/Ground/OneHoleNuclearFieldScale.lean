import ThermalCrystals.Ground.OneHoleNuclearSignedSlice
import ThermalCrystals.Ground.OneHoleNuclearRowSum

/-! # Cubic growth of the signed field and the two short-pole prices

The field has two powers of the shell cap. Only the integrated new
pole and the old-pole Hardy integral can use all three powers.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian Transport

private theorem price_shift {K Z : ℝ} (hk : 1 ≤ K) (hz : 0 ≤ Z) :
    (K+Z)^2 ≤ (1+Z)^2 * K^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2

private theorem price_pole (a : ℝ) {K Z : ℝ} (hk : 1 ≤ K) (hz : 0 ≤ Z) :
    oneHoleNuclear_pole_row a Z K ≤
      oneHoleNuclear_pole_row a Z 1 * ENNReal.ofReal (K^2) := by
  unfold oneHoleNuclear_pole_row
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (price_shift hk hz) (by norm_num : (0:ℝ) ≤ 2))) le_rfl).trans_eq ?_
  rw [← mul_assoc (2:ℝ), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (1+Z)^2)]
  ac_rfl

/-- A fixed coefficient for the translated field and count moment. -/
def oneHoleNuclear_field_coefficient (a : ℝ) (η : NeutralSmear)
    (A Z V F C : ℝ) : ℝ≥0∞ :=
  let d := 2 * ENNReal.ofReal V
  d * ENNReal.ofReal (8*a^2*WardShell.smearMass η.profile) * ENNReal.ofReal F +
    (d * ENNReal.ofReal (32*A^2*a^4) + 2 * (2 * oneHoleNuclear_pole_row a Z 1)) *
      ENNReal.ofReal C

theorem oneHoleNuclear_field_coefficient_finite (a : ℝ) (η : NeutralSmear)
    (A Z V F C : ℝ) : oneHoleNuclear_field_coefficient a η A Z V F C ≠ ⊤ := by
  have hp := poleMass_ne_top a
  unfold oneHoleNuclear_field_coefficient oneHoleNuclear_pole_row
  finiteness

def oneHoleNuclear_hardy_coefficient (V Q : ℝ) : ℝ≥0∞ :=
  (4 * ENNReal.ofReal V) * (4 * ENNReal.ofReal ((1+Q)^2))

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => spectators M l

theorem oneHoleNuclear_hardy_cubic (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (y : Phys) (a : ℝ) {K V Q : ℝ} (hk : 1 ≤ K)
    (hV : spaceSpinMeasure (Λ.supercell l hl) (Prod.fst ⁻¹'
      countWindow (Λ.supercell l hl) y (a/2)) ≤ ENNReal.ofReal V)
    (hQ : windowNuclearCharge M l hl (countWindow (Λ.supercell l hl) y a) ≤ Q) :
    oneHoleNuclear_hardy_factor M hl y a K ≤
      oneHoleNuclear_hardy_coefficient V Q * ENNReal.ofReal (K^3) := by
  let B := windowNuclearCharge M l hl (countWindow (Λ.supercell l hl) y a)
  have hb : 0 ≤ B := windowNuclearCharge_nonneg _ _ _ _
  have h : K*(K+B)^2 ≤ (1+Q)^2*K^3 := by
    have h' : (K+B)^2 ≤ (1+Q)^2*K^2 :=
      (pow_le_pow_left₀ (by linarith) (add_le_add le_rfl hQ) 2).trans (price_shift hk (hb.trans hQ))
    exact (mul_le_mul_of_nonneg_left h' (zero_le_one.trans hk)).trans_eq (by ring)
  unfold oneHoleNuclear_hardy_factor oneHoleNuclear_hardy_coefficient
  refine (mul_le_mul' (mul_le_mul' le_rfl hV)
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h))).trans_eq ?_
  rw [ENNReal.ofReal_mul (sq_nonneg (1+Q))]
  ac_rfl

theorem oneHoleNuclear_field_cubic (E : GroundCell M l hl) (c y : Phys)
    (a : ℝ) (η : NeutralSmear) (A : ℝ) {Z V F C : ℝ} (hZ : 0 ≤ Z)
    (j : ℕ) (z : ColumnSpace S N)
    (hV : spaceSpinMeasure S (Prod.fst ⁻¹' countWindow S y (a/2)) ≤ ENNReal.ofReal V)
    (hF : (∫⁻ X, ENNReal.ofReal (WardShell.fieldEnergy (closedBall (y-c) (2*a))
        (smearChart S E.cell.green η (chargeList M hl X) (toCoord S c)))
      ∂tagConfigLaw S (particles_succ M hl) (cellPoint S c) z) ≤ ENNReal.ofReal F)
    (hC : oneHoleNuclear_count_sum (countWindow S y (a/2)) z ≤ ENNReal.ofReal C) :
    oneHoleNuclear_rows (fun r σ => oneHoleNuclear_field_row E c y a η A Z j σ
      (columnSlice z r σ)) ≤
    oneHoleNuclear_field_coefficient a η A Z V F C * ENNReal.ofReal (weightedShellCap j ^ 3) := by
  let K := weightedShellCap j
  let μ := spaceSpinMeasure S (Prod.fst ⁻¹' countWindow S y (a/2))
  have hk : 1 ≤ K := weightedShellCap_one_le j
  have hD : ENNReal.ofReal (K^2) * 2 * μ ≤
      2 * ENNReal.ofReal V * ENNReal.ofReal (K^3) := by
    refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (pow_le_pow_right₀ hk (by decide : 2 ≤ (3:ℕ)))) le_rfl) hV).trans_eq ?_
    ac_rfl
  have hP : ENNReal.ofReal K * (2 * (2 * oneHoleNuclear_pole_row a Z K)) ≤
      2 * (2 * oneHoleNuclear_pole_row a Z 1) * ENNReal.ofReal (K^3) := by
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (mul_le_mul' le_rfl (price_pole a hk hZ)))).trans_eq ?_
    rw [show K^3 = K*K^2 by ring, ENNReal.ofReal_mul (zero_le_one.trans hk)]
    ac_rfl
  refine (oneHoleNuclear_field_column E c y a η A j (oneHoleNuclear_pole_row a Z K) z).trans ?_
  refine (add_le_add (mul_le_mul' (mul_le_mul' hD le_rfl) hF)
    (mul_le_mul' (add_le_add (mul_le_mul' hD le_rfl) hP) hC)).trans_eq ?_
  unfold oneHoleNuclear_field_coefficient K
  simp only [add_mul]
  ac_rfl

end ThermalCrystals.Ground
