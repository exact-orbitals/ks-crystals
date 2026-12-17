import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordForm
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroXContract

/-! # Read product tests as X columns after the receiver contraction -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

namespace ThermalCrystals.Ground.LiftRegularity
open private topJoint_scalar_pair from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroJointTest
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {n m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Commute the X and receiver tests in the actual L² columns. The
joint readout is used only on the product of the test supports. -/
theorem topZero_contract_pair {ψ : Space n → ℝ} {φ : Space m → ℝ}
    (hψ : Continuous ψ) (cψ : HasCompactSupport ψ)
    (hφ : Continuous φ) (cφ : HasCompactSupport φ)
    (U : Column m (Column n H)) (θ : H) (f : Space n × Space m → ℂ)
    (hi : Integrable (fun z => (ψ z.1 * φ z.2) • f z))
    (read : ∀ᵐ y ∂(volume : Measure (Space m)), ∀ᵐ x ∂(volume : Measure (Space n)),
      x ∈ tsupport ψ → y ∈ tsupport φ → inner ℝ (U y x) θ = (f (x,y)).re) :
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    inner ℝ (∫ x, ψ x • (probe b U) x) θ = (TopZero.pair ψ φ f).re := by
  intro b
  have a : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport cψ
  let V := (probe (H := H) a).compLpL 2 volume U
  have flip : (∫ x, ψ x • (probe b U) x) = ∫ y, φ y • V y := by
    rw [← probe_apply a (probe b U), ← probe_apply b V]
    exact (probe_fiber (probe a) b U).symm
  let μ := (volume : Measure (Space n))
  let ν := (volume : Measure (Space m))
  let r := fun z : Space n × Space m => (ψ z.1 * φ z.2) • f z
  have hr : Integrable (fun z => (r z).re) (μ.prod ν) := hi.re
  rw [flip, topJoint_scalar_pair φ hφ cφ V θ]
  refine Eq.trans ?_ ((integral_prod_symm _ hr).symm.trans (integral_re hi))
  apply integral_congr_ae
  filter_upwards [read, (probe (H := H) a).coeFn_compLpL U] with y hy hv
  change V y = probe a (U y) at hv
  rw [hv, probe_apply, topJoint_scalar_pair ψ hψ cψ (U y) θ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  change φ y * (ψ x * inner ℝ (U y x) θ) = Complex.reCLM ((ψ x * φ y) • f (x, y))
  rw [map_smul, smul_eq_mul]
  by_cases ix : x ∈ tsupport ψ
  · by_cases iy : y ∈ tsupport φ
    · rw [hx ix iy]
      change φ y * (ψ x * (f (x, y)).re) = ψ x * φ y * (f (x, y)).re
      ring
    · simp only [image_eq_zero_of_notMem_tsupport iy, mul_zero, zero_mul]
  · simp only [image_eq_zero_of_notMem_tsupport ix, mul_zero, zero_mul]

/-- Integrate the derivative tests as one ordinary kinetic column.
The one-half coefficient belongs to this column exactly once. -/
def topZero_receiver_contraction {φ : Space m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (cφ : HasCompactSupport φ) (dy : Fin m → Column m (Column n H)) : Column n H :=
  (1 / 2 : ℝ) • ∑ j, probe
    (show MemLp (twoHoleTheoremM_part j φ) 2 volume from
      (twoHoleTheoremM_part_smooth j hφ).continuous.memLp_of_hasCompactSupport
        (cφ.fderiv_apply ℝ _)) (dy j)

theorem topZero_receiver_contraction_pair {ψ : Space n → ℝ}
    (hψ : Continuous ψ) (cψ : HasCompactSupport ψ)
    {φ : Space m → ℝ} (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (dy : Fin m → Column m (Column n H)) (θ : H) :
    inner ℝ (∫ x, ψ x • topZero_receiver_contraction hφ cφ dy x) θ =
      (1 / 2 : ℝ) * ∑ j, inner ℝ (∫ x, ψ x • (probe
        (show MemLp (twoHoleTheoremM_part j φ) 2 volume from
          (twoHoleTheoremM_part_smooth j hφ).continuous.memLp_of_hasCompactSupport
            (cφ.fderiv_apply ℝ _)) (dy j)) x) θ := by
  have hm : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport cψ
  simp only [← probe_apply hm, topZero_receiver_contraction, map_smul, map_sum,
    real_inner_smul_left, sum_inner]

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.LiftRegularity
open private receiverSeedColumnField receiverSeedColumnField_ae from
  ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedField

open scoped ENNReal
variable {n m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Apply the receiver-dependent field before testing in the receiver
variable. Its action on the X column is the one in receiverSeedXField. -/
def topZero_x_form_action (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m))) (W : Column m (energyGraph n I)) :
    Column m (Column n F) :=
  let P : energyGraph n I →L[ℝ] Column n F := energyTransverse (n := n) I
  let M : Column m (energyGraph n I) →L[ℝ] Column m (Column n F) :=
    P.compLpL 2 (volume : Measure (Space m))
  secondTagFormAction (m := m) (F := Column n F) (receiverSeedColumnField (m := n) B) (M W)

theorem topZero_x_form_action_ae (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m))) (W : Column m (energyGraph n I)) :
    ∀ᵐ y ∂(volume : Measure (Space m)), topZero_x_form_action I B W y =
      (B y).compLpL 2 volume (energyTransverse I (W y)) := by
  let P : energyGraph n I →L[ℝ] Column n F := energyTransverse (n := n) I
  let M : Column m (energyGraph n I) →L[ℝ] Column m (Column n F) :=
    P.compLpL 2 (volume : Measure (Space m))
  let V : Column m (Column n F) := M W
  let C := receiverSeedColumnField (m := n) B
  have action : topZero_x_form_action I B W = secondTagFormAction C V := rfl
  rw [action]
  filter_upwards [secondTagFormAction_ae C V,
    receiverSeedColumnField_ae (m := n) B, P.coeFn_compLpL W] with y hy hb hw
  have eq : C y = (B y).compLpL 2 (volume : Measure (Space n)) := hb
  have ev : V y = P (W y) := hw
  exact hy.trans (congrArg₂ (fun (T : Column n F →L[ℝ] Column n F) (u : Column n F) => T u) eq ev)

end ThermalCrystals.Ground.LiftRegularity
