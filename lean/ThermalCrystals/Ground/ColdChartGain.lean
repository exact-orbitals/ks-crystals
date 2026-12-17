import ThermalCrystals.Ground.ColdMixedGain
import ThermalCrystals.Ground.MixedChartJet

/-! # One gain at any chart degree

Separate the local equation from the cutoff. The analytic step accepts
the last weak edges, whatever their source. The signed step obtains
those edges from a first-order energy equation for each predecessor.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity M1Tight ShellRates

variable {d p : ℕ} {L C D : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "N" => 2*d+3
local notation "Z" => PartialWaveSpace d × Phys
local notation "Sheet" => List (Fin N) → List (Fin 3) → Z → K

/-- The bound depends only on the dimension, order, radius and the two
input bounds. It can be fixed before the cell and the mode. -/
def chartBound (n p : ℕ) (hL : 0 < L) (D C : ℝ) : ℝ :=
  Real.sqrt (budget (max |D| C) (window n hL) (p+1) 2)

/-- The last local edges give a global jet agreeing with the physical
mode on the two half-radius balls. The X profile stays radial. -/
theorem chartStep {U : Sheet} {f : Z → K}
    (hL : 0 < L) (kin : IsMixedSobolevJet p 2 U) (cap : mixedJetNormSq U p 2 ≤ D^2)
    (mode : U [] [] =ᵐ[volume.restrict (ball 0 L)] f)
    (radial : ∃ t : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure Z).restrict (ball 0 L),
      U [] [] z = t (‖z.1‖, z.2))
    (top : LastEdges (ball 0 L) p 2 C U) :
    ∃ V, TopZeroChartJet (d := d) (p+1) (chartBound N p hL D C) (L/2) (L/2) f V := by
  let χ := window N hL
  obtain ⟨jet, norm, hit⟩ := ColdGain.extend χ (window_support hL) kin cap top
  refine ⟨joint (max |D| C) χ (U [] []), jet, ?_, ?_, ?_⟩
  · unfold chartBound
    rw [Real.sq_sqrt']
    exact norm.trans (le_max_left _ _)
  · obtain ⟨t, rep⟩ := radial
    have a : 0 < L/2 := by linarith
    have b : L/2 < 3*L/4 := by linarith
    refine ⟨fun z => (radialBump a b (z.1^2) * radialCutoff a b z.2) • t z, ?_⟩
    have agree := supported_smul (t := ⇑χ) (g := fun z => t (‖z.1‖, z.2))
      measurableSet_ball (window_support hL) rep
    filter_upwards [hit, agree] with z hz he
    exact hz.trans he
  · filter_upwards [hit, (ae_restrict_iff' measurableSet_ball).mp mode] with z hz he hx hy
    have a : 0 < L/2 := by linarith
    have b : L/2 < 3*L/4 := by linarith
    have x := mem_ball_zero_iff.mp hx
    have y := mem_ball_zero_iff.mp hy
    have one : χ z = 1 := by
      change radialCutoff a b z.1 * radialCutoff a b z.2 = 1
      rw [radialCutoff_eq_one a b x.le, radialCutoff_eq_one a b y.le, one_mul]
    rw [hz, one, one_smul]
    refine he (ball_subset_ball (half_le_self hL.le) ?_)
    rw [← ball_prod_same]
    exact ⟨hx, hy⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {I : F →L[ℝ] Column 3 K}

end ThermalCrystals.Ground.ColdGain
