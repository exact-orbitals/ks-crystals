module

public import ThermalCrystals.Ground.OneHoleForm
public import ThermalCrystals.Ground.ColumnBallMass
public import ThermalCrystals.Ground.AngularFormPair

/-!
# Two elementary facts about annular moments

* `oneHoleAnnularMoment_sq_le`: the squared norm of the annular moment at radius `t` is at most a
  constant of the test times the Gaussian mass at `t`, divided by `t ^ (2 k + 3)`.
* `oneHoleAnnularMoment_dilate`: the moment with radial factor `t ↦ μ (B t)` at radius `B r` is
  `B ^ (-(k + 3))` times the moment with radial factor `μ` at radius `r`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Pointwise

namespace ThermalCrystals.Ground

open Interacting Spectator ColumnChart

variable {Λ : Lattice}

private theorem norm_integral_smul_sq_le {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {μ : Measure α}
    {f : α → ℂ} {F : α → H} (hf : MemLp f 2 μ) (hF : MemLp F 2 μ) :
    ‖∫ x, f x • F x ∂μ‖ ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖F x‖ ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ x, ‖F x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hc := ColumnRegularity.angular_integral_cauchy hf.norm hF.norm
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
  calc
    ‖∫ x, f x • F x ∂μ‖ ^ 2 ≤ (∫ x, ‖f x • F x‖ ∂μ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
    _ = (∫ x, ‖f x‖ * ‖F x‖ ∂μ) ^ 2 := by simp only [norm_smul]
    _ ≤ (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc 2
    _ = (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖F x‖ ^ 2 ∂μ) := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- The Cauchy--Schwarz bound of an annular moment by the Gaussian mass at the same radius. -/
theorem oneHoleAnnularMoment_sq_le {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (k : ℕ) {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂)
    (a : Fin (2 * k + 1)) {t : ℝ} (ht : 0 < t) :
    ‖oneHoleAnnularMoment E c k η a t‖ ^ 2 ≤
      (∫ x in ball (0 : Phys) r₂, ‖oneHoleAnnularTest k η a x‖ ^ 2) *
        Real.exp (r₂ ^ 2 / 2) * (E.gaussMass c t).toReal * (t ^ (2 * k + 3))⁻¹ := by
  let ψ : Phys → ℂ := oneHoleAnnularTest k η a
  let F : Phys → _ := fun x => E.chartColumn c (t • x)
  let B : Set Phys := ball 0 r₂
  have hset : t • B = ball (0 : Phys) (r₂ * t) := by
    dsimp [B]
    rw [_root_.smul_ball ht.ne', smul_zero, Real.norm_eq_abs, abs_of_pos ht, mul_comm]
  have hball := ball_mass_le_gauss E c r₂ t ht
  change (IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (ball (0 : Phys) (r₂ * t)) ∧
    (∫ x in ball (0 : Phys) (r₂ * t), ‖E.chartColumn c x‖ ^ 2) ≤
      Real.exp (r₂ ^ 2 / 2) * (E.gaussMass c t).toReal) at hball
  have hn : IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (t • B) := hset.symm ▸ hball.1
  have hn' : IntegrableOn (fun x => ‖F x‖ ^ 2) B := by
    have hmeas : MeasurableSet (t • B) := by rw [hset]; exact measurableSet_ball
    have hi := hn.integrable_indicator hmeas
    have hc : Integrable
        (fun x => (t • B).indicator (fun y => ‖E.chartColumn c y‖ ^ 2) (t • x)) volume :=
      hi.comp_smul ht.ne'
    have heq : (fun x => (t • B).indicator (fun y => ‖E.chartColumn c y‖ ^ 2) (t • x)) =
        B.indicator (fun x => ‖F x‖ ^ 2) := by
      funext x
      by_cases hx : x ∈ B
      · have htx : t • x ∈ t • B := Set.smul_mem_smul_set hx
        simp [hx, htx, F]
      · have htx : t • x ∉ t • B := by
          simpa only [Set.smul_mem_smul_set_iff₀ ht.ne'] using hx
        simp [hx, htx]
    rw [heq] at hc
    exact (integrable_indicator_iff (by dsimp [B]; exact measurableSet_ball)).mp hc
  have hFm : StronglyMeasurable F := by
    apply E.column_stronglyMeasurable.comp_measurable
    exact (measurable_greenProjection _).comp
      (measurable_const_add c |>.comp (measurable_const_smul t))
  have hFmem : MemLp F 2 (volume.restrict B) :=
    (memLp_two_iff_integrable_sq_norm hFm.aestronglyMeasurable).mpr hn'
  have hψmem : MemLp ψ 2 (volume.restrict B) :=
    ((hη.continuous_annularTest k a).memLp_of_hasCompactSupport
      (hη.hasCompactSupport_annularTest k a) (μ := volume) (p := 2)).restrict B
  have hcs := norm_integral_smul_sq_le hψmem hFmem
  have hwhole : (∫ x in B, ψ x • F x) = ∫ x, ψ x • F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hnorm : r₂ ≤ ‖x‖ := by
      have hx' : x ∉ ball (0 : Phys) r₂ := hx
      simpa [mem_ball_zero_iff] using hx'
    have hz : η r₂ = 0 := by
      have h1 : Tendsto η (𝓝[>] r₂) (𝓝 (η r₂)) :=
        hη.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto η (𝓝[>] r₂) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hη.eq_zero_of_gt ht).symm)
      exact tendsto_nhds_unique h1 h2
    have hη0 : η ‖x‖ = 0 := by
      rcases hnorm.eq_or_lt with h | h
      · rw [← h]; exact hz
      · exact hη.eq_zero_of_gt h
    simp [ψ, oneHoleAnnularTest, hη0]
  have hchange := Measure.setIntegral_comp_smul_of_pos (volume : Measure Phys)
    (fun x => ‖E.chartColumn c x‖ ^ 2) B ht
  rw [hset, finrank_euclideanSpace_fin, smul_eq_mul] at hchange
  have hsecond : (∫ x in B, ‖F x‖ ^ 2) ≤
      (t ^ 3)⁻¹ * (Real.exp (r₂ ^ 2 / 2) * (E.gaussMass c t).toReal) := by
    rw [hchange]
    exact mul_le_mul_of_nonneg_left hball.2 (inv_nonneg.mpr (pow_nonneg ht.le _))
  have hQ : 0 ≤ ∫ x in B, ‖ψ x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hcsWhole : ‖∫ x, ψ x • F x‖ ^ 2 ≤
      (∫ x in B, ‖ψ x‖ ^ 2) * (∫ x in B, ‖F x‖ ^ 2) := by
    rw [← hwhole]
    exact hcs
  have hcs' : ‖∫ x, ψ x • F x‖ ^ 2 ≤
      (∫ x in B, ‖ψ x‖ ^ 2) *
        ((t ^ 3)⁻¹ * (Real.exp (r₂ ^ 2 / 2) * (E.gaussMass c t).toReal)) :=
    hcsWhole.trans (mul_le_mul_of_nonneg_left hsecond hQ)
  change ‖(((t ^ k)⁻¹ : ℝ) : ℂ) • ∫ x, ψ x • F x‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos ht k))]
  calc
    ((t ^ k)⁻¹) ^ 2 * ‖∫ x, ψ x • F x‖ ^ 2 ≤
        ((t ^ k)⁻¹) ^ 2 * ((∫ x in B, ‖ψ x‖ ^ 2) *
          ((t ^ 3)⁻¹ * (Real.exp (r₂ ^ 2 / 2) * (E.gaussMass c t).toReal))) :=
      mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
    _ = (∫ x in B, ‖ψ x‖ ^ 2) * Real.exp (r₂ ^ 2 / 2) *
        (E.gaussMass c t).toReal * (t ^ (2 * k + 3))⁻¹ := by
      dsimp only [ψ]
      field_simp [ne_of_gt ht]
      ring

private theorem integral_eq_smul_integral_comp_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (f : Phys → H) {B : ℝ} (hB : 0 < B) :
    ∫ x, f x = ((B ^ 3 : ℝ) : ℂ) • ∫ x, f (B • x) := by
  rw [Measure.integral_comp_smul (volume : Measure Phys) f B, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.2 (pow_pos hB 3)), Complex.coe_smul, smul_inv_smul₀ (pow_pos hB 3).ne']

/-- Dilation of the radial factor of an annular moment. -/
theorem oneHoleAnnularMoment_dilate {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (k : ℕ) (μ : ℝ → ℝ) (a : Fin (2 * k + 1)) {B r : ℝ}
    (hB : 0 < B) (hr : 0 < r) :
    oneHoleAnnularMoment E c k μ a r =
      ((B ^ (k + 3) : ℝ) : ℂ) • oneHoleAnnularMoment E c k (fun t => μ (B * t)) a (B * r) := by
  have h : ∀ x : Phys, oneHoleAnnularTest k μ a (B • x) • E.chartColumn c (r • B • x) =
      oneHoleAnnularTest k (fun t => μ (B * t)) a x • E.chartColumn c ((B * r) • x) := fun x => by
    unfold oneHoleAnnularTest
    rw [norm_smul, Real.norm_of_nonneg hB.le, smul_smul, smul_smul, mul_inv, mul_comm B r,
      mul_comm B⁻¹, mul_assoc, inv_mul_cancel₀ hB.ne', mul_one]
  have key := integral_eq_smul_integral_comp_smul
    (fun x => oneHoleAnnularTest k μ a x • E.chartColumn c (r • x)) hB
  simp only [h] at key
  unfold oneHoleAnnularMoment
  refine (congrArg (fun v => (((r ^ k)⁻¹ : ℝ) : ℂ) • v) key).trans ?_
  simp only [smul_smul]
  congr 1
  push_cast
  have : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

end ThermalCrystals.Ground
