import ThermalCrystals.Ground.CornerParentDefs

/-!
# The corner parent: AX at order six and the forced dipole

* `cornerParent_sixth_order` (node S2d.4): AX with the weighted remainder `O(T⁶)·poles`, run as
  noncritical 4 → 19/4 → 11/2 (`AxisBootstrap.physical_noncritical`) and critical ℓ = 6
  (`AxisBootstrap.physical_critical`). AX as delivered by TN covers every step.
* `cornerParent_dipole_eq_zero_of_trace` (node S2d.7): an order-six axis trace
  `ζ (u·y) s⁵/360` of a function that is `o(T⁶)` forces `u = 0`
  (`critical_axial_trace_forces_zero`, ray by ray).
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

/-- **Node S2d.4.** A continuous, X-radial, odd solution of `−Δw/2 = (Z/r+ζ/s) w + g + W` on a
chart ball, with `w = O(T⁴)`, `g = o(T⁴)`, `W = O(T⁶)·(1/r + 1/s)` and axis trace `O(s⁶)`, is
`o(T⁶)`. The proof runs AX noncritically at β = 19/4 and 11/2 (the axis trace removes the
harmonic polynomials at each step) and then critically at ℓ = 6. -/
theorem cornerParent_sixth_order {k : ℕ} {Z ζ L : ℝ} {w g W : Chart k → ℂ} (hL : 0 < L)
    (eqn : WeakPoissonOn (ball 0 L) w (physicalSource Z ζ w g W))
    (cont : ContinuousOn w (ball 0 L)) (radial : TagRadialOn w (ball 0 L))
    (odd : ∀ z ∈ ball (0 : Chart k) L, w (-z) = -w z)
    (meas : AEStronglyMeasurable (physicalSource Z ζ w g W) (volume.restrict (ball 0 L)))
    (hw : w =O[𝓝 0] fun z => radius z ^ (4:ℝ))
    (hg : g =o[𝓝 0] fun z => radius z ^ (4:ℝ))
    (hW : W =O[𝓝 0] fun z => radius z ^ (6:ℝ) * poles z)
    (trace : (fun y : Dim 1 => w (0, y)) =O[𝓝 0] fun y => ‖y‖ ^ (6:ℝ)) :
    w =o[𝓝 0] fun z => radius z ^ (6:ℝ) := by
  obtain ⟨P1, h1⟩ := physical_noncritical (q := 4) (p := 4) (h := 6) (β := 19/4) Z ζ hL 4
    (by norm_num) (by norm_num) eqn cont radial meas (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw hg.isBigO hW
  have s1 := (h1.axial (α := 6) (by norm_num) trace).2
  obtain ⟨P2, h2⟩ := physical_noncritical (q := 19/4) (p := 4) (h := 6) (β := 11/2) Z ζ hL 5
    (by norm_num) (by norm_num) eqn cont radial meas (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) s1.isBigO hg.isBigO hW
  have s2 := (h2.axial (α := 6) (by norm_num) trace).2
  have hg6 : g =o[𝓝 0] fun z => radius z ^ (((6:ℕ):ℝ) - 2) := by
    convert hg using 3; norm_num
  obtain ⟨P3, h3, -⟩ := physical_critical (q := 11/2) (h := 6) Z ζ hL 6 (by norm_num)
    (by decide) eqn cont radial odd meas (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    s2.isBigO hg6 hW
  have s3 := (h3.axial (α := 6) (by norm_num) trace).2
  simpa using s3

/-- **Node S2d.7.** If `ζ > 0`, the axis trace of `Wf` is `ζ (u·y) s⁵/360` near the origin and
`Wf = o(T⁶)`, then `u = 0`. Along each ray `y = t e` the trace is `t⁶ (ζ/360) (u·e)`, and
`critical_axial_trace_forces_zero` applies. -/
theorem cornerParent_dipole_eq_zero_of_trace {k : ℕ} {ζ : ℝ} {Wf : Chart k → ℂ}
    {u : Fin 3 → ℂ} (hζ : 0 < ζ)
    (trace : ∀ᶠ y in 𝓝 (0 : Dim 1), Wf (0, y) = (ζ*‖y‖^5/360) • cornerParent_dipole u y)
    (small : Wf =o[𝓝 0] fun z => radius z ^ (6:ℝ)) :
    u = 0 := by
  have unit (e : Space 3) (he : ‖e‖ = 1) : cornerParent_dipole u e = 0 := by
    apply critical_axial_trace_forces_zero ζ hζ
    -- the ray map t ↦ (0, t e)
    have hray : Tendsto (fun t : ℝ => ((0 : Dim (2*k+1)), t • e)) (𝓝[>] 0) (𝓝 (0 : Chart k)) := by
      have hc : Continuous (fun t : ℝ => ((0 : Dim (2*k+1)), t • e)) := by fun_prop
      simpa [Prod.mk_zero_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hray2 : Tendsto (fun t : ℝ => t • e) (𝓝[>] 0) (𝓝 (0 : Dim 1)) := by
      have hc : Continuous (fun t : ℝ => t • e) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcomp := small.comp_tendsto hray
    have hrad : ∀ t : ℝ, 0 < t → radius (((0 : Dim (2*k+1)), t • e) : Chart k) = t := by
      intro t ht
      simp [radius, norm_smul, he, Real.norm_of_nonneg ht.le, Real.sqrt_sq ht.le]
    refine (hcomp.congr' ?_ ?_)
    · filter_upwards [hray2.eventually trace, self_mem_nhdsWithin] with t ht htpos
      change Wf (0, t • e) = _
      rw [ht, norm_smul, he, Real.norm_of_nonneg (le_of_lt htpos), mul_one, map_smul, smul_smul,
        smul_smul]
      congr 1
      ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change radius _ ^ (6:ℝ) = t ^ 6
      rw [hrad t ht]
      exact_mod_cast Real.rpow_natCast t 6
  funext i
  have h := unit (EuclideanSpace.single i 1) (by simp)
  rwa [cornerParent_dipole_single] at h

end ThermalCrystals.Ground
