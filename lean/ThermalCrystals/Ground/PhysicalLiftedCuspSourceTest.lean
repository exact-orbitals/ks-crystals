import ThermalCrystals.Ground.PhysicalLiftedCuspLocalData
import ThermalCrystals.Ground.PhysicalLiftedCuspEnergyTests

/-! # Test the signed first-order source of the radial x gauge -/

noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private drift_mem from ThermalCrystals.Ground.PhysicalLiftedCuspLocalData

variable {n : ℕ} {F H E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem test_agree {U : Set (Space n)} {φ : Space n → ℝ} {f g : Space n → E}
    (sub : tsupport φ ⊆ U) (agree : ∀ᵐ x ∂volume, x∈U → f x=g x) :
    (∫ x, φ x • f x)=∫ x, φ x • g x := by
  apply integral_congr_ae
  filter_upwards [agree] with x e
  by_cases h : x∈tsupport φ
  · exact congrArg (φ x • ·) (e (sub h))
  · simp only [image_eq_zero_of_notMem_tsupport h,zero_smul]

private theorem twist_test {s h φ : Space n → ℝ} (agree : ∀ x∈tsupport φ, s x=h x) (f : Space n → E) :
    (∫ x, φ x • (h x • f x))=∫ x, (s*φ) x • f x := by
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x∈tsupport φ
  · simp [Pi.mul_apply,agree x hx,smul_smul,mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem sum_drift_mem (I : F →L[ℝ] H) (κ : ℝ) (v : energyGraph n I) :
    MemLp (fun x => ∑ i, (κ*cuspDirection i x) • energyGradient I i v x) 2 volume := by
  apply memLp_finsetSum _ (fun i _ => ?_)
  exact ((cuspDirection_memLp_top i).const_mul κ).smul (r:=2) (Lp.memLp (energyGradient I i v))

private theorem test_smul_int {f : Space n → H} (mf : MemLp f 2 volume) {φ : Space n → ℝ}
    (s : Continuous φ) (c : HasCompactSupport φ) : Integrable (fun x => φ x • f x) :=
  (mf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport s c

/-- Testing the genuine drift source recovers the original ambient source
multiplied by the gauge and the signed drift and mass terms of the gauged graph. -/
theorem tested_originalDriftForcing (I : F →L[ℝ] H) (κ : ℝ) (χ : Cutoff n) (v : energyGraph n I)
    (G : Column n H) {U : Set (Space n)} (plateau : ∀ x∈U, ⇑χ=ᶠ[𝓝 x] fun _ => 1)
    {φ : Space n → ℝ} (cφ : Continuous φ) (hc : HasCompactSupport φ) (inside : tsupport φ⊆U) :
    let src := originalDriftForcing I κ (⇑(cuspSourceColumn κ χ G)) v
    (∫ x, φ x • src x) = (∫ x, φ x • (cuspGauge κ x • G x)) -
      (∫ x, φ x • ∑ i, (κ*cuspDirection i x) • energyGradient I i v x) +
        (κ^2/2) • ∫ x, φ x • energyValue I v x := by
  let g := cuspSourceColumn κ χ G
  let drift := fun x => ∑ i, (κ*cuspDirection i x) • energyGradient I i v x
  let a := fun x => φ x • g x
  let b := fun x => φ x • drift x
  let c := fun x => φ x • energyValue I v x
  have ma : Integrable a := test_smul_int (Lp.memLp g) cφ hc
  have mb : Integrable b := test_smul_int (sum_drift_mem I κ v) cφ hc
  have mc : Integrable c := test_smul_int (Lp.memLp (energyValue I v)) cφ hc
  have msc : Integrable (fun x => (κ^2/2) • c x) := mc.smul (κ^2/2)
  have read := originalDriftForcing_read I κ g v
  have e : (∫ x, φ x • originalDriftForcing I κ (⇑g) v x) =
      ∫ x, (a x-b x)+(κ^2/2) • c x := by
    apply integral_congr_ae
    filter_upwards [read] with x eq
    change φ x • originalDriftForcing I κ (⇑g) v x=(a x-b x)+(κ^2/2) • c x
    rw [eq]
    simp only [a,b,c,drift,smul_add,smul_sub,smul_comm (φ x) (κ^2/2)]
  have aa : Integrable (fun x => a x-b x) := ma.sub mb
  rw [integral_add aa msc,integral_smul,integral_sub ma mb] at e
  have gread : (∫ x, a x)=∫ x, φ x • (cuspGauge κ x • G x) :=
    test_agree inside (cuspSourceColumn_plateau κ χ G U plateau)
  rwa [gread] at e

end ThermalCrystals.Ground.LiftRegularity
