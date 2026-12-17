import ThermalCrystals.Ground.ShortProjection
import ThermalCrystals.Ground.TheoremJPi1Integrability

/-! Square mass of the regular forcing after first angular projection. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

private theorem two_norm_bound {d : ℕ} {μ : Measure (Chart d)} {g : Chart d → ℂ}
    {D : ℝ≥0∞} (hm : AEStronglyMeasurable g μ) (hb : (∫⁻ z, ‖g z‖ₑ ^ 2 ∂μ) ≤ D) :
    eLpNorm g 2 μ ≤ D ^ (1/2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow hb (by norm_num)

/-- The displacement is integrable on the entire chart ball. -/
theorem integrableOn_of_mass {d : ℕ} {L : ℝ} {D : ℝ≥0∞} {q : Chart d → ℂ}
    (hD : D ≠ ⊤) (mass : AEStronglyMeasurable q (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball (0 : Chart d) L, ‖q z‖ₑ ^ 2) ≤ D) :
    IntegrableOn q (ball 0 L) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Chart d) L)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hq : MemLp q 2 (volume.restrict (ball 0 L)) :=
    (two_norm_bound mass.1 mass.2).trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hD)
  exact hq.integrable one_le_two

/-- A uniformly bounded continuous part and a displacement with bounded square
mass give a single L² bound on all projected differences. -/
theorem projected_L2 {d : ℕ} {L B : ℝ} {D : ℝ≥0∞} {p q : ℕ → Chart d → ℂ}
    (hD : D ≠ ⊤)
    (hc : ∀ n, ContinuousOn (p n) (ball 0 L))
    (hb : ∀ n, ∀ z ∈ ball (0 : Chart d) L, ‖p n z‖ ≤ B)
    (mass : ∀ n, AEStronglyMeasurable (q n) (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball (0 : Chart d) L, ‖q n z‖ₑ ^ 2) ≤ D) :
    ∃ hf : ∀ n, MemLp (chartPi1 (p n - q n)) 2 (volume.restrict (ball 0 L)),
      ∃ U : ℝ, ∀ n, ‖(hf n).toLp (chartPi1 (p n - q n))‖ ≤ U := by
  let μ := (volume : Measure (Chart d)).restrict (ball 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hp (n) : AEStronglyMeasurable (p n) μ :=
    (hc n).aestronglyMeasurable measurableSet_ball
  have hm (n) : AEStronglyMeasurable (p n - q n) μ := (hp n).sub (mass n).1
  let A := eLpNorm (fun _ : Chart d => B) 2 μ + D ^ (1/2 : ℝ)
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨(memLp_const (μ := μ) (p := 2) B).eLpNorm_ne_top,
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD⟩
  have bound (n) : eLpNorm (p n - q n) 2 μ ≤ A := by
    have bp : eLpNorm (p n) 2 μ ≤ eLpNorm (fun _ : Chart d => B) 2 μ := by
      refine eLpNorm_mono_ae_real (hp n) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using hb n z hz
    calc
      _ ≤ eLpNorm (p n) 2 μ + eLpNorm (q n) 2 μ := eLpNorm_sub_le one_le_two
      _ ≤ A := add_le_add bp (two_norm_bound (mass n).1 (mass n).2)
  obtain ⟨K,hK,proj⟩ := projection_mass (d := d) (L := L)
  let C := (K * A ^ 2) ^ (1/2 : ℝ)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hK (ENNReal.pow_ne_top hA))
  have cap (n) : eLpNorm (chartPi1 (p n - q n)) 2 μ ≤ C := by
    refine two_norm_bound (D := K * A ^ 2) (proj _ (hm n)).1 ?_
    refine (proj _ (hm n)).2.trans (mul_le_mul' le_rfl ?_)
    have eq : eLpNorm (p n - q n) 2 μ ^ 2 = ∫⁻ z, ‖(p n - q n) z‖ₑ ^ 2 ∂μ := by
      simpa only [NNReal.coe_two, ENNReal.coe_two, ENNReal.rpow_two] using
        eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero (hm n)
    exact eq.ge.trans (pow_le_pow_left' (bound n) 2)
  have hf (n) : MemLp (chartPi1 (p n - q n)) 2 μ := (cap n).trans_lt hC.lt_top
  refine ⟨hf,C.toReal,fun n => ?_⟩
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_mono hC (cap n)

end ThermalCrystals.Ground.JOrigin
