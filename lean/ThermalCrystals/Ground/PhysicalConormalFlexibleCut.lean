import ThermalCrystals.Ground.PhysicalConormalInteriorStep

/-! # Flexible radial plateaus on physical conormal charts -/

noncomputable section
open Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine
namespace ConormalInteriorStep

/-- Scalar radial profile equal to one through a and zero from b onward. -/
def variableRadialCut (a b : ℝ) (s : ℝ) := Real.smoothTransition (((a+b)/2-s)/((b-a)/2))

theorem variableRadialCut_core {a b : ℝ} (ab : a<b) {s : ℝ} (below : s≤a) : variableRadialCut a b s=1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (show 0<(b-a)/2 by linarith)).mpr (by linarith))

theorem variableRadialCut_outer {a b : ℝ} (ab : a<b) {s : ℝ} (far : b ≤ s) : variableRadialCut a b s=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem variableRadialCut_eq (a b : ℝ) (x : Phys) :
    variableRadialCut a b ‖x‖=Interior.radialCutoff 0 a b x := by
  simp only [variableRadialCut,Interior.radialCutoff,dist_zero_right]
  rw [add_comm a b]

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} {G : AngularChartDomain F Q H n}

/-- The same physical step with any prescribed compact radial plateau strictly
inside its test set. This can preserve a positive common ball through all finite
depths while retaining the original form, electron mask and charges. -/
def recut (s : ConormalInteriorStep G) {a b : ℝ} (ha : 0<a) (ab : a<b)
    (inside : closedBall (0:Phys) b ⊆ s.O) : ConormalInteriorStep G :=
  let h := Interior.radialCutoff_spec (0:Phys) ha ab
  let ds : ContDiff ℝ ∞ (variableRadialCut a b) := Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  let same := funext (variableRadialCut_eq a b)
  { s with
    r := b
    hr := ha.le.trans ab.le
    inner := inside
    χ := variableRadialCut a b
    smooth := same ▸ h.1.1
    compact := same ▸ h.1.2.1
    outside := fun _ hp => variableRadialCut_outer ab hp.le
    diff := fun t _ => ds.differentiable (by simp) t }

end ConormalInteriorStep
end ThermalCrystals.Ground.ColumnEngine
