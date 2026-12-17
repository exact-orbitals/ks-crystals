import ThermalCrystals.Ground.OriginRowsLocal
import ThermalCrystals.Ground.TheoremJLimit

/-! Row two needs only the limiting equation of the dipole. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Bootstrap on the projected image itself. The centred gain starts
the iteration at order two and oddness allows the critical last step. -/
theorem image_dipole {d : ℕ} {Z ζ L : ℝ} {a g : Chart d → ℂ}
    (hL : 0 < L) (cont : ContinuousOn a (ball 0 L)) (scalar : TheoremJScalarLimit d L a)
    (eq : WeakPoissonOn (ball 0 L) (chartPi1 a) (physicalSource Z ζ (chartPi1 a) g 0))
    (meas : AEStronglyMeasurable (physicalSource Z ζ (chartPi1 a) g 0)
      (volume.restrict (ball 0 L)))
    (small : g =o[𝓝 0] fun z => radius z ^ (2:ℝ)) :
    chartPi1 a =o[𝓝 0] fun z => radius z ^ (4:ℝ) := by
  have pc := theoremJ_pi1_continuousOn d L a hL cont
  have pr := chartPi1_radial scalar.radial
  have po := chartPi1_odd scalar.radial
  have pa := chartPi1_axis scalar.axis
  have zero : (0 : Chart d → ℂ) =O[𝓝 0] fun z => radius z ^ (10:ℝ) * poles z :=
    Asymptotics.isBigO_zero _ _
  have p₂ := theoremJ_pi1_centred hL cont scalar.gain
  obtain ⟨_,hfirst⟩ := physical_noncritical (u := chartPi1 a) (g := g) (W := 0)
    (β := 5/2) (q := 2) (p := 2) (h := 10) Z ζ hL 2 (by norm_num) (by norm_num)
    eq pc pr meas (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) p₂.isBigO small.isBigO zero
  have mid : chartPi1 a =o[𝓝 0] fun z => radius z ^ (5/2:ℝ) :=
    (hfirst.axial le_rfl (axis_isBigO_of_zero hL pa _)).2
  obtain ⟨_,hsecond⟩ := physical_noncritical (u := chartPi1 a) (g := g) (W := 0)
    (β := 13/4) (q := 5/2) (p := 2) (h := 10) Z ζ hL 3 (by norm_num) (by norm_num)
    eq pc pr meas (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) mid.isBigO small.isBigO zero
  have high : chartPi1 a =o[𝓝 0] fun z => radius z ^ (13/4:ℝ) :=
    (hsecond.axial le_rfl (axis_isBigO_of_zero hL pa _)).2
  have src : g =o[𝓝 0] fun z => radius z ^ (((4:ℕ):ℝ) - 2) := by
    rw [show ((4:ℕ):ℝ) - 2 = 2 by norm_num]
    exact small
  obtain ⟨_,hlast,_⟩ := physical_critical (u := chartPi1 a) (g := g) (W := 0)
    (q := 13/4) (h := 10) Z ζ hL 4 (by norm_num) (by decide) eq pc pr po meas
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) high.isBigO src zero
  have h := (hlast.axial le_rfl (axis_isBigO_of_zero hL pa _)).2
  rw [show ((4:ℕ):ℝ) = (4:ℝ) by norm_num] at h
  exact h

end ThermalCrystals.Ground.JOrigin
