import ThermalCrystals.Ground.LiftDriftTest
import ThermalCrystals.Ground.PhysicalSecondTagSourceTests

/-! # Hardy pairings of both singular terms on actual product tests -/

noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (I : E →L[ℝ] H)

section
variable {n : ℕ}

private theorem scalar_mem {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : Space n → ℝ} (cf : Continuous f) (hf : HasCompactSupport f) (z : T) :
    MemLp (fun y => f y • z) 2 volume :=
  (cf.smul continuous_const).memLp_of_hasCompactSupport hf.smul_right

omit [CompleteSpace H] in
private theorem product_value {φ : Space n → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (θ : E) :
    ⇑(I.compLpL 2 volume (jetColumn (fun y => φ y • θ))) =ᵐ[volume] fun y => φ y • I θ := by
  filter_upwards [I.coeFn_compLpL (jetColumn (fun y => φ y • θ)),jetColumn_ae (scalar_mem hs.continuous hc θ)] with y h t
  rw [h,t,map_smul]

/-- A compact smooth scalar test tensored with the independent energy test. -/
def yGraphTest (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (θ : E) : energyGraph n I :=
  let χ : Cutoff n := ⟨φ, hs, hc, fun _ _ => trivial⟩
  energyOf I (jetColumn (fun y => φ y • θ)) (fun i => jetColumn (fun y => cutDeriv i χ y • I θ)) (by
    have line (i : Fin n) (y : Space n) : HasLineDerivAt ℝ (fun x => φ x • I θ)
        (cutDeriv i χ y • I θ) y (EuclideanSpace.single i 1) := by
      exact ((hs.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt
        (EuclideanSpace.single i 1)).smul_const (I θ)
    exact weakGradient_congr_ae
      (weak_of_coordinate_lines (hs.continuous.smul continuous_const)
        (fun i => (cutDeriv i χ).continuous.smul continuous_const) line)
      (product_value I hs hc θ).symm
      (fun i => (jetColumn_ae (scalar_mem (cutDeriv i χ).continuous
        (cutDeriv i χ).hasCompactSupport (I θ))).symm))

end

theorem yGraphTest_value (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (θ : E) :
    ⇑(energyValue I (yGraphTest I φ hs hc θ)) =ᵐ[volume] fun y => φ y • I θ :=
  product_value I hs hc θ

end ThermalCrystals.Ground.LiftRegularity
