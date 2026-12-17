import ThermalCrystals.Ground.TheoremJLimit

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- A pointwise ninth-order envelope controls every receiver sphere,
including the axis, and yields both dipole estimates for the defect. -/
theorem defect_gain {d : ℕ} {L B : ℝ} (hL : 0 < L) (e : Chart d → ℂ)
    (me : Measurable e) (hB : 0 ≤ B) (cap : ∀ z, ‖e z‖ ≤ B * ‖z.1‖^9) :
    LocallyIntegrableOn e (ball 0 L) ∧ SphereSliceIntegrable e L ∧
    (e =O[𝓝 0] fun z => radius z ^ (3/2 : ℝ)) ∧
    (chartPi1 e =o[𝓝 0] fun z => radius z ^ (2 : ℝ)) ∧
    (chartPi1 e =o[𝓝 0] fun z => radius z ^ (4 : ℝ)) := by
  have hi : IntegrableOn e (ball 0 L) := by
    refine (integrableOn_const (C := B * L^9) measure_ball_lt_top.ne).mono'
      me.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact (cap z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_fst_le z).trans (mem_ball_zero_iff.mp hz).le) 9) hB)
  have slices : SphereSliceIntegrable e L := by
    intro X _ s _ _
    have c : Continuous (fun ω : sphere (0 : Phys) 1 => (X, s • (ω : Phys))) :=
      by fun_prop
    have i : Integrable (fun _ : sphere (0 : Phys) 1 => ((B * ‖X‖^9 : ℝ) : ℂ)) sphMeasure :=
      theoremJ_sphere_continuous_integrable continuous_const
    refine i.norm.mono' (me.comp c.measurable).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Complex.norm_real]
    exact (cap (X, s • (ω : Phys))).trans (Real.le_norm_self _)
  have order {f : Chart d → ℂ} {C : ℝ}
      (bound : ∀ z ∈ ball (0 : Chart d) L, ‖f z‖ ≤ C * ‖z.1‖^9) :
      f =O[𝓝 0] fun z => radius z ^ ((9 : ℕ) : ℝ) := by
    refine Asymptotics.IsBigO.trans ?_ (theoremJ_fst_rpow_isBigO_radius
      (p := ((9 : ℕ) : ℝ)) (by norm_num))
    refine theoremJ_isBigO_of_ball_le hL (C := C) (fun z => by positivity) fun z hz => ?_
    rw [Real.rpow_natCast]
    exact bound z hz
  have raw := order (f := e) (C := B) (fun z _ => cap z)
  have sph : YSpherical (fun z : Chart d => B * ‖z.1‖^9) := fun _ _ _ _ => rfl
  have proj := order (f := chartPi1 e) (C := pi1Const * B) (by
    intro z hz
    rw [mul_assoc]
    exact theoremJ_pi1_le_of_ball (f := e) sph (fun w _ => cap w) hz)
  have gain {p : ℝ} (hp : 0 ≤ p) (lt : p < 9) :=
    theoremJ_radius_rpow_isLittleO (d := d) (p := ((9 : ℕ) : ℝ)) hp (by simpa using lt)
  exact ⟨hi.locallyIntegrableOn, slices,
    raw.trans (gain (p := 3/2) (by norm_num) (by norm_num)).isBigO,
    proj.trans_isLittleO (gain (p := 2) (by norm_num) (by norm_num)),
    proj.trans_isLittleO (gain (p := 4) (by norm_num) (by norm_num))⟩

end ThermalCrystals.Ground.JOrigin
