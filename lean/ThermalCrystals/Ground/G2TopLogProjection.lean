import ThermalCrystals.Ground.G2TopReceiverSlice
import ThermalCrystals.Ground.G1LogLift

/-! # Log derivatives of the normalized projection on the entire T2 window -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- Dividing each log derivative by the same inverse radial power leaves
a smooth function at zero, before choosing the physical cell. -/
private theorem g2_top_log_factor (k : ℕ) (κ χ : ℝ) (m : ℕ) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
      iteratedDeriv m (g1LogScalar k κ (fun _ => 1) χ) =
        fun x => c (Real.exp x) * (Real.exp x)⁻¹ ^ k := by
  induction m with
  | zero =>
    refine ⟨fun r => -Real.exp (κ*r) * χ,
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).neg.mul contDiff_const, ?_⟩
    funext x
    simp [g1LogScalar]
  | succ m ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨fun r => deriv c r * r - k * c r,
      (((contDiff_infty_iff_deriv.mp hc).2).mul contDiff_id).sub (contDiff_const.mul hc), ?_⟩
    rw [iteratedDeriv_succ, he]
    funext x
    have hp : HasDerivAt (fun s => (Real.exp s)⁻¹ ^ k)
        (-(k : ℝ) * (Real.exp x)⁻¹ ^ k) x := by
      have h : HasDerivAt (fun s : ℝ => -(k : ℝ) * s) (-(k : ℝ)) x := by
        simpa only [id, mul_one] using (hasDerivAt_id x).const_mul (-(k : ℝ))
      have he' : HasDerivAt (fun s => Real.exp (-(k : ℝ) * s))
          (Real.exp (-(k : ℝ) * x) * (-(k : ℝ))) x := (Real.hasDerivAt_exp _).comp x h
      have hex (s : ℝ) : Real.exp (-(k : ℝ) * s) = (Real.exp s)⁻¹ ^ k := by
        rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, inv_pow]
      simp only [hex] at he'
      simpa only [mul_comm] using he'
    have hd := ((hc.differentiable (by simp) (Real.exp x)).hasDerivAt.comp x
      (Real.hasDerivAt_exp x)).mul hp
    exact (hd.congr_deriv (by simp only [Function.comp_apply]; ring)).deriv

/-- The same Cauchy bound applies to the Leibniz sum and to the finite
angular couplings. The normalization factor need not be a probability. -/
theorem g2_top_sum_cost {X K ι : Type*} [MeasurableSpace X] [NormedAddCommGroup K]
    {μ : Measure X} (S : Finset ι) (f : ι → X → K) (B : ι → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hf : ∀ i ∈ S, MemLp (f i) 2 μ)
    (hc : ∀ i ∈ S, a * (∫ x, ‖f i x‖ ^ 2 ∂μ) ≤ (B i * b) ^ 2) :
    MemLp (fun x => ∑ i ∈ S, f i x) 2 μ ∧
    a * (∫ x, ‖∑ i ∈ S, f i x‖ ^ 2 ∂μ) ≤
      (Real.sqrt (S.card * ∑ i ∈ S, (B i) ^ 2) * b) ^ 2 := by
  have hm : MemLp (fun x => ∑ i ∈ S, f i x) 2 μ := memLp_finsetSum S hf
  have hi (i) (h : i ∈ S) : Integrable (fun x => ‖f i x‖ ^ 2) μ :=
    (hf i h).integrable_norm_pow (by norm_num)
  have hn : (∫ x, ‖∑ i ∈ S, f i x‖ ^ 2 ∂μ) ≤
      (S.card : ℝ) * ∑ i ∈ S, ∫ x, ‖f i x‖ ^ 2 ∂μ := by
    rw [← integral_finsetSum S hi, ← integral_const_mul]
    refine integral_mono (hm.integrable_norm_pow (by norm_num))
      ((integrable_finsetSum S hi).const_mul _) fun x => ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i => f i x)) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => ‖f i x‖))
  refine ⟨hm, (mul_le_mul_of_nonneg_left hn ha).trans ?_⟩
  rw [mul_left_comm, Finset.mul_sum, mul_pow, Real.sq_sqrt (by positivity), mul_assoc,
    Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i h => by
    simpa only [mul_pow] using hc i h) (Nat.cast_nonneg _)

/-- Applying a pointwise bounded map to one measured row preserves
the shell normalization. -/
theorem g2_top_map_cost {X K : Type*} [MeasurableSpace X] [NormedAddCommGroup K]
    {μ : Measure X} {f g : X → K} {a b D : ℝ} (ha : 0 ≤ a)
    (hf : MemLp f 2 μ) (hc : a * (∫ z, ‖f z‖ ^ 2 ∂μ) ≤ b ^ 2)
    (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ z ∂μ, ‖g z‖ ≤ D * ‖f z‖) :
    MemLp g 2 μ ∧ a * (∫ z, ‖g z‖ ^ 2 ∂μ) ≤ (D * b) ^ 2 := by
  have hm : MemLp g 2 μ := (hf.norm.const_mul D).mono' hg h
  have hi : (∫ z, ‖g z‖ ^ 2 ∂μ) ≤ D ^ 2 * (∫ z, ‖f z‖ ^ 2 ∂μ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hm.integrable_norm_pow (by norm_num))
      ((hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _) ?_
    filter_upwards [h] with z hz
    exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (mul_pow _ _ _)
  refine ⟨hm, (mul_le_mul_of_nonneg_left hi ha).trans ?_⟩
  rw [mul_left_comm, mul_pow]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

/-- Cost of the actual log Leibniz row. The input rows can be specified
only on the measured open shell. The sign is positive for χ = -1 and
negative for χ = 1. -/
theorem g2_top_joint_log_cost (k j : ℕ) (κ χ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (a : Fin (2*k+1)) (Y : Set Phys), MeasurableSet Y →
    ∀ (u : ℕ → Phys × Phys → K) (t B α : ℝ), 0 < t → t ≤ R/2 → 0 ≤ B →
    let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t} ×ˢ Y
    let L : Set (PartialWaveSpace k × Phys) := g1ClosedShell t ×ˢ Y
    let F := fun z : PartialWaveSpace k × Phys =>
      g1LogLiftTower k a κ (fun _ => 1) χ (fun i x => u i (x,z.2)) j (Real.log ‖z.1‖)
    (∀ i ≤ j, MemLp (u i) 2 (volume.restrict A) ∧
      t ^ (-(3 : ℝ)) * (∫ z in A, ‖u i z‖ ^ 2) ≤ (B * t ^ ((k:ℝ) + α)) ^ 2) →
    MemLp F 2 (volume.restrict L) ∧
      t ^ (-(2*(k:ℝ)+3)) * (∫ z in L, ‖F z‖ ^ 2) ≤ (D * B * t ^ α) ^ 2 := by
  obtain ⟨P,hP,hproj⟩ := g2_top_projection_cost k hR
  choose c hc he using fun i : ℕ => g2_top_log_factor k κ χ (j-i)
  let w (i : ℕ) (r : ℝ) := (j.choose i : ℝ) * c i r
  have hw (i) : Continuous (w i) := continuous_const.mul (hc i).continuous
  choose C hC using fun i => (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hw i).continuousOn
  let S := Finset.range (j+1)
  let D := Real.sqrt (S.card * ∑ i ∈ S, C i ^ 2)
  refine ⟨D * P, mul_nonneg (Real.sqrt_nonneg _) hP, ?_⟩
  intro K _ _ _ a Y hY u t B α ht htR hB A L F hu
  let f (i : ℕ) (z : PartialWaveSpace k × Phys) :=
    w i ‖z.1‖ • AxisBootstrap.degreeLift k a (u i) z
  have hL : MeasurableSet L := (measurableSet_Icc.preimage measurable_norm).prod hY
  have hscale : 0 ≤ t ^ (-(2*(k:ℝ)+3)) := Real.rpow_nonneg ht.le _
  have hslot (i) (hi : i ∈ S) : MemLp (f i) 2 (volume.restrict L) ∧
      t ^ (-(2*(k:ℝ)+3)) * (∫ z in L, ‖f i z‖ ^ 2) ≤ (C i * (P * B * t ^ α)) ^ 2 := by
    have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨hm,hb⟩ := hproj K a Y hY (u i) t B α ht htR hB (hu i hij).1 (hu i hij).2
    refine g2_top_map_cost hscale hm hb
      (((hw i).comp continuous_fst.norm).aestronglyMeasurable.smul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hL] with z hz
    have hzR : ‖z.1‖ ≤ R := (show ‖z.1‖ ≤ 2*t from hz.1.2).trans (by linarith)
    unfold f
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC i _ ⟨norm_nonneg _,hzR⟩) (norm_nonneg _)
  obtain ⟨hm,hb⟩ := g2_top_sum_cost S f C hscale
    (fun i hi => (hslot i hi).1) (fun i hi => (hslot i hi).2)
  have heq : (fun z => ∑ i ∈ S, f i z) =ᵐ[volume.restrict L] F := by
    filter_upwards [ae_restrict_mem hL] with z hz
    have hp : 0 < ‖z.1‖ := (half_pos ht).trans_le hz.1.1
    unfold F g1LogLiftTower
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, w, AxisBootstrap.degreeLift, he i, Real.exp_log hp, smul_smul, mul_assoc]
  refine ⟨hm.ae_eq heq, ?_⟩
  have heI := integral_congr_ae (show (fun z => ‖∑ i ∈ S, f i z‖ ^ 2) =ᵐ[volume.restrict L]
    fun z => ‖F z‖ ^ 2 from heq.mono fun _ h => congrArg (fun q => ‖q‖ ^ 2) h)
  rw [← heI]
  simpa only [D, mul_assoc] using hb

end ThermalCrystals.Ground
