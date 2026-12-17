import ThermalCrystals.Ground.ShortGainAE

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Pull a chart property back to almost every direction on almost every receiver sphere. -/
private theorem ae_receiver_sphere {d : ℕ} {P : Chart d → Prop}
    (h : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ z ∂(volume : Measure (Chart d)), ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
      P (z.1, ‖z.2‖ • (ω : Phys)) := by
  obtain ⟨N, sub, meas, null⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let p : Chart d × sphere (0 : Phys) 1 → Chart d :=
    fun x => (x.1.1, ‖x.1.2‖ • (x.2 : Phys))
  have hm : Measurable (N.indicator (1 : Chart d → ℝ≥0∞)) := measurable_one.indicator meas
  have hp : Measurable (fun x => N.indicator (1 : Chart d → ℝ≥0∞) (p x)) :=
    hm.comp theoremJ_measurable_sphere_point
  have zero : ∫⁻ x, N.indicator 1 (p x) ∂((volume : Measure (Chart d)).prod sphMeasure) = 0 := by
    rw [lintegral_prod _ hp.aemeasurable]
    exact (theoremJ_lintegral_sphereAverage hm).trans (by
      rw [lintegral_indicator_one meas, null, mul_zero])
  have hzero : ∀ᵐ x ∂((volume : Measure (Chart d)).prod sphMeasure),
      N.indicator (1 : Chart d → ℝ≥0∞) (p x) = 0 := (lintegral_eq_zero_iff hp).mp zero
  filter_upwards [Measure.ae_ae_of_ae_prod hzero] with z hz
  filter_upwards [hz] with ω hω
  by_contra bad
  have mem : p (z, ω) ∈ N := sub bad
  simp [Set.indicator_of_mem mem] at hω

/-- A uniformly small error preserves the essential oscillation estimate. -/
theorem ReceiverDifference.add_small {d : ℕ} {L : ℝ} {q f g : ℕ → Chart d → ℂ}
    (hL : 0 < L) (h : ReceiverDifference L f)
    (eq : ∀ n, ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), q n z = f n z + g n z)
    (cap : ∀ ε > (0:ℝ), ∀ᶠ z : Chart d in 𝓝 0, ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
      ∀ ω : sphere (0 : Phys) 1,
        ‖g n (z.1, ‖z.2‖ • (ω : Phys))‖ ≤ ε * ‖radius z ^ (2:ℝ)‖ + δ) :
    ReceiverDifference L q := by
  obtain ⟨ok, full, osc⟩ := h
  let good := fun z : Chart d => z ∈ ball 0 L → ∀ n, q n z = f n z + g n z
  have hg : ∀ᵐ z ∂volume, good z :=
    (ae_restrict_iff' measurableSet_ball).mp (ae_all_iff.mpr eq)
  let slice := fun z : Chart d => ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
    good (z.1, ‖z.2‖ • (ω : Phys))
  refine ⟨fun z => ok z ∧ slice z, full.and (ae_restrict_of_ae (ae_receiver_sphere hg)), ?_⟩
  intro ε hε
  filter_upwards [ball_mem_nhds (0 : Chart d) hL, osc (ε/2) (half_pos hε),
    cap (ε/2) (half_pos hε)] with z hz hf hg'
  rintro ⟨ho, hs⟩ δ hδ
  filter_upwards [hf ho (δ/2) (half_pos hδ), hg' (δ/2) (half_pos hδ)] with n hn bound
  obtain ⟨c, hc⟩ := hn
  refine ⟨c, ?_⟩
  filter_upwards [hs, hc] with ω he hw
  rw [he (theoremJ_sphere_point_mem_ball hz ω) n, add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add hw (bound ω)).trans_eq (by ring))

end ThermalCrystals.Ground.JOrigin
