import ThermalCrystals.Ground.OneHoleStatements
import ThermalCrystals.Ground.CrossRadiusAssembly
import ThermalCrystals.Ground.SlotBallMass
import ThermalCrystals.Ground.GenericAngularFormPair

set_option maxHeartbeats 400000

/-!
# The coefficient step after cross-radius mask selection

The lower-degree estimate is proved directly by Bochner Cauchy--Schwarz.  The
mass in `CrossRadiusPremises` is Gaussian mass, so `ball_mass_le_gauss`
contributes the fixed factor `exp (r₂² / 2)`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian Pointwise

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

variable {Λ : Lattice}

private theorem norm_integral_smul_sq_le {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {μ : Measure α}
    {f : α → ℂ} {F : α → H} (hf : MemLp f 2 μ) (hF : MemLp F 2 μ) :
    ‖∫ x, f x • F x ∂μ‖ ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖F x‖ ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ x, ‖F x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hc := ColumnEngine.angular_integral_cauchy hf.norm hF.norm
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
  calc
    ‖∫ x, f x • F x ∂μ‖ ^ 2 ≤ (∫ x, ‖f x • F x‖ ∂μ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
    _ = (∫ x, ‖f x‖ * ‖F x‖ ∂μ) ^ 2 := by simp only [norm_smul]
    _ ≤ (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc 2
    _ = (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ x, ‖F x‖ ^ 2 ∂μ) := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

private theorem oneHoleAnnularMoment_sq_le {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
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
      <;> ring

private theorem crossRadiusMoment_sq_le {M : NeutralMotif Λ} (G : GroundSequence M)
    (c : Phys) {m k : ℕ} (hkm : k ≤ m) {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂) (hr₂ : 0 < r₂) (j : ℕ)
    (a : Fin (2 * k + 1)) {t : ℝ} (ht : 0 < t) :
    ‖G.crossRadiusMoment c k η j a t‖ ^ 2 ≤
      ((∫ x in ball (0 : Phys) r₂, ‖oneHoleAnnularTest k η a x‖ ^ 2) *
        Real.exp (r₂ ^ 2 / 2)) * G.crossRadiusA c m j t * t ^ (2 * (m - k)) := by
  have h := oneHoleAnnularMoment_sq_le (G.ensemble j) c k hη a ht
  change ‖oneHoleAnnularMoment (G.ensemble j) c k η a t‖ ^ 2 ≤ _
  refine h.trans_eq ?_
  have hpow : t ^ (3 + 2 * m) = t ^ (2 * k + 3) * t ^ (2 * (m - k)) := by
    rw [← pow_add]
    congr 1
    omega
  unfold GroundSequence.crossRadiusA
  change _ = _ * (((G.ensemble j).gaussMass c t).toReal / t ^ (3 + 2 * m)) * _
  rw [hpow]
  field_simp [ne_of_gt ht]
  <;> ring

private theorem crossRadiusU_norm {M : NeutralMotif Λ} (G : GroundSequence M)
    (c : Phys) (k : ℕ) (η : ℝ → ℝ) (j : ℕ) (a : Fin (2 * k + 1)) (t : ℝ) :
    ‖G.crossRadiusU c k η j a t‖ = ‖G.crossRadiusMoment c k η j a t‖ := by
  unfold GroundSequence.crossRadiusU
  refine lp.norm_single (p := 2) ?_ j _
  norm_num

/-- The lower-degree annular moments are controlled by the degree-`m` Gaussian
mass.  The statement is the elementary Cauchy--Schwarz estimate used by the
coefficient step; it is not an additional cross-radius hypothesis. -/
theorem crossRadiusLowerMoment {M : NeutralMotif Λ}
    (G : GroundSequence M) (n : Cell → ℝ) (c : Phys) (ρ K : ℝ)
    (m : ℕ) (η : ℝ → ℝ) :
  CrossRadiusPremises G n c ρ K m η → TangentTraceLimit G n c m η →
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ (k : ℕ), k < m →
      ∀ (a : Fin (2 * k + 1)) (t : ℝ), 0 < t → t ≤ r₀ →
        IsBoundedUnder (· ≤ ·) atTop
          (fun j => ‖G.crossRadiusU c k η j a t‖ ^ 2) ∧
        limsup (fun j => ‖G.crossRadiusU c k η j a t‖ ^ 2) atTop ≤
          C * crossRadiusLimitA Λ n c m t * t ^ (2 * (m - k)) := by
  intro hP _
  obtain ⟨r₁, r₂, hprofile⟩ := hP.profile
  have hex : ∃ t, 0 < η t := by
    by_contra hn
    push Not at hn
    have hz : η = 0 := funext fun t => le_antisymm (hn t) (hprofile.nonneg t)
    apply hprofile.normalization_ne
    simp [crossRadiusI, hz]
  obtain ⟨x, hx⟩ := hex
  have hxs := hprofile.support (subset_tsupport _ hx.ne')
  have hr₂ : 0 < r₂ := hprofile.inner_pos.trans_le (hxs.1.trans hxs.2)
  let hη : OneHoleAnnularProfile η r₁ r₂ :=
    ⟨hprofile.smooth, hprofile.support, hprofile.inner_pos, hprofile.outer_le_one⟩
  let C : ℝ := ∑ q : Fin (m + 1), ∑ b : Fin (2 * (q : ℕ) + 1),
    (∫ x in ball (0 : Phys) r₂, ‖oneHoleAnnularTest (q : ℕ) η b x‖ ^ 2) *
      Real.exp (r₂ ^ 2 / 2)
  have hC : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro q _
    apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le
  refine ⟨C, hC, 1, one_pos, ?_⟩
  intro k hkm a t ht _
  have hpoint (j : ℕ) : ‖G.crossRadiusU c k η j a t‖ ^ 2 ≤
      C * G.crossRadiusA c m j t * t ^ (2 * (m - k)) := by
    rw [crossRadiusU_norm]
    have h := crossRadiusMoment_sq_le G c hkm.le hη hr₂ j a ht
    have hterm : (∫ x in ball (0 : Phys) r₂, ‖oneHoleAnnularTest k η a x‖ ^ 2) *
        Real.exp (r₂ ^ 2 / 2) ≤ C := by
      let q : Fin (m + 1) := ⟨k, Nat.lt_succ_of_lt hkm⟩
      have hinner : (∫ x in ball (0 : Phys) r₂, ‖oneHoleAnnularTest k η a x‖ ^ 2) *
          Real.exp (r₂ ^ 2 / 2) ≤ ∑ b : Fin (2 * k + 1),
            (∫ x in ball (0 : Phys) r₂, ‖oneHoleAnnularTest k η b x‖ ^ 2) *
              Real.exp (r₂ ^ 2 / 2) := by
        exact Finset.single_le_sum
          (fun b _ => mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le)
          (Finset.mem_univ a)
      refine hinner.trans ?_
      exact Finset.single_le_sum (fun q' _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le)
        (Finset.mem_univ q)
    refine h.trans ?_
    calc
      (∫ x in ball (0 : Phys) r₂, ‖oneHoleAnnularTest k η a x‖ ^ 2) *
          Real.exp (r₂ ^ 2 / 2) * G.crossRadiusA c m j t * t ^ (2 * (m - k)) =
          (∫ x in ball (0 : Phys) r₂, ‖oneHoleAnnularTest k η a x‖ ^ 2) *
            Real.exp (r₂ ^ 2 / 2) * (G.crossRadiusA c m j t * t ^ (2 * (m - k))) := by ring
      _ ≤ C * (G.crossRadiusA c m j t * t ^ (2 * (m - k))) :=
        mul_le_mul_of_nonneg_right hterm
          (mul_nonneg (div_nonneg (G.mass_pos c j ht).le (pow_nonneg ht.le _))
            (pow_nonneg ht.le _))
      _ = C * G.crossRadiusA c m j t * t ^ (2 * (m - k)) := by ring

  have hmass : Tendsto (fun j => G.mass c j t) atTop
      (𝓝 (densityGaussMass Λ n c t)) := by
    refine (freqAnchor_tendsto_densityGaussMass hP.density_limit c ht).congr' ?_
    exact Eventually.of_forall fun j => (G.mass_eq_density c j ht).symm
  have hA : Tendsto (fun j => G.crossRadiusA c m j t) atTop
      (𝓝 (crossRadiusLimitA Λ n c m t)) := by
    simpa only [GroundSequence.crossRadiusA, crossRadiusLimitA] using
      hmass.div_const (t ^ (3 + 2 * m))
  have hv : Tendsto (fun j => C * G.crossRadiusA c m j t * t ^ (2 * (m - k))) atTop
      (𝓝 (C * crossRadiusLimitA Λ n c m t * t ^ (2 * (m - k)))) :=
    (hA.const_mul C).mul_const _
  have huAbove : IsBoundedUnder (· ≤ ·) atTop
      (fun j => ‖G.crossRadiusU c k η j a t‖ ^ 2) := by
    obtain ⟨B, hB⟩ := hv.isBoundedUnder_le.eventually_le
    exact isBoundedUnder_of_eventually_le (hB.mono fun j hj => (hpoint j).trans hj)
  have huBelow : IsBoundedUnder (· ≥ ·) atTop
      (fun j => ‖G.crossRadiusU c k η j a t‖ ^ 2) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => sq_nonneg _)
  refine ⟨huAbove, ?_⟩
  have hls := limsup_le_limsup (Eventually.of_forall hpoint)
    huBelow.isCoboundedUnder_le hv.isBoundedUnder_le
  rwa [hv.limsup_eq] at hls

end ThermalCrystals.Ground


namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

private theorem crossRadiusI_pos_of_profile {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (h : CrossRadiusProfile m η r₁ r₂) : 0 < crossRadiusI m η := by
  have hnonneg : 0 ≤ crossRadiusI m η := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_pos ht _).le (h.nonneg t)
  exact lt_of_le_of_ne hnonneg (Ne.symm h.normalization_ne)

private theorem tendsto_zero_of_limsup_small {u : ℕ → ℝ} (hu0 : ∀ j, 0 ≤ u j)
    (huAbove : IsBoundedUnder (· ≤ ·) atTop u)
    (hsmall : ∀ ε > (0 : ℝ), ∃ B, B < ε ∧ limsup u atTop ≤ B) :
    Tendsto u atTop (𝓝 0) := by
  have huBelow : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall hu0)
  have hinf : 0 ≤ liminf u atTop :=
    le_liminf_of_le huAbove.isCoboundedUnder_ge (Eventually.of_forall hu0)
  have hsup : limsup u atTop ≤ 0 := by
    apply (limsup_le_iff huBelow.isCoboundedUnder_le huAbove).2
    intro b hb
    obtain ⟨B, hB, hBu⟩ := hsmall b hb
    exact eventually_lt_of_limsup_lt (hBu.trans_lt hB) huAbove
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup huAbove huBelow

/-- The leading masked traces have a uniform nonzero summed norm.  Mask
selection is instantiated at `2 * δ`, exactly the sharp mask in the annular
corollary at `δ`; the sharp/smooth sandwich passes the lower bound to the
smooth masked trace. -/
theorem oneHole_leading_masked_trace {M : NeutralMotif Λ}
    (G : GroundSequence M) (n : Cell → ℝ) (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ)
    (htrace : oneHole_harmonic_trace_asymptotics_statement)
    (hP : CrossRadiusPremises G n c ρ K m η) (hTangentTrace : TangentTraceLimit G n c m η)
    (hmask : crossRadiusMaskSelection_statement G n c ρ K m η) :
    ∃ δ > (0 : ℝ), ∃ a₀ > (0 : ℝ), ∃ j₀ : ℕ,
      (∀ j ≥ j₀, (a₀ / (4 * crossRadiusI m η)) ^ 2 ≤
        ∑ a : Fin (2 * m + 1),
          ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m a‖ ^ 2) ∧
      (∀ j ≥ j₀, ∃ a : Fin (2 * m + 1),
        a₀ / (4 * crossRadiusI m η * Real.sqrt (2 * (m : ℝ) + 1)) ≤
          ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m a‖) := by
  obtain ⟨r₁, r₂, hprofile⟩ := hP.profile
  let hη : OneHoleAnnularProfile η r₁ r₂ :=
    ⟨hprofile.smooth, hprofile.support, hprofile.inner_pos, hprofile.outer_le_one⟩
  have hI : 0 < crossRadiusI m η := crossRadiusI_pos_of_profile hprofile
  obtain ⟨s, a₀, hs, ha₀, δ₀, hδ₀, hselection⟩ := hmask hP hTangentTrace
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have h2δ : 2 * δ ≤ δ₀ := by dsimp [δ]; linarith
  have hc : OneHoleCentre M c (ρ / 4) (centreCharge M c) :=
    OneHoleCentre.of_chartSeparated M c (div_pos hP.separation_pos (by norm_num))
      (by convert hP.separated using 1 <;> ring)
  obtain ⟨r₀, C, Cη, L₀, hr₀, _, hC, hCη, hann⟩ :=
    oneHole_annular_moment_asymptotics_of_trace_asymptotics htrace
      M c (ρ / 4) (centreCharge M c) δ hc hδ m η r₁ r₂ hη
  let I : ℝ := crossRadiusI m η
  let N : ℝ := 2 * (m : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    dsimp [N]
    linarith
  let r : ℝ := min s (min r₀ (a₀ / (4 * (Cη + 1) * N)))
  have hr : 0 < r := by
    apply lt_min hs
    apply lt_min hr₀
    positivity
  have hrs : r ≤ s := min_le_left _ _
  have hr_r₀ : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_small : r ≤ a₀ / (4 * (Cη + 1) * N) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have herr : Cη * r ≤ a₀ / (4 * N) := by
    have hCN : 0 < Cη + 1 := by linarith
    have hfactor : Cη / (Cη + 1) ≤ 1 := (div_le_iff₀ hCN).2 (by linarith)
    calc
      Cη * r ≤ Cη * (a₀ / (4 * (Cη + 1) * N)) :=
        mul_le_mul_of_nonneg_left hr_small hCη
      _ = (Cη / (Cη + 1)) * (a₀ / (4 * N)) := by
        field_simp [hCN.ne', hN.ne']
        <;> ring
      _ ≤ 1 * (a₀ / (4 * N)) :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = a₀ / (4 * N) := one_mul _
  have herrsq : 2 * N * (Cη * r) ^ 2 ≤ a₀ ^ 2 / 8 := by
    have herr0 : 0 ≤ Cη * r := mul_nonneg hCη hr.le
    have h1 := pow_le_pow_left₀ herr0 herr 2
    calc
      2 * N * (Cη * r) ^ 2 ≤ 2 * N * (a₀ / (4 * N)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = a₀ ^ 2 / (8 * N) := by
        field_simp [hN.ne']
        <;> ring
      _ ≤ a₀ ^ 2 / 8 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [hN1])
  let z := fun j a => oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m a
  let U := fun j a => oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
    (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c) (2 * (δ / (G.size j : ℝ)))
    (G.crossRadiusMoment c m η j a r)
  have hev : ∀ᶠ j in atTop, a₀ ^ 2 / 2 ≤ ∑ a, ‖U j a‖ ^ 2 ∧
      ∀ a, ‖U j a‖ ≤ I * ‖z j a‖ + Cη * r := by
    filter_upwards [G.size_tendsto.eventually_ge_atTop L₀,
      (hselection (2 * δ) (by positivity) h2δ).2 r hr hrs] with j hL hHj
    have hcp : greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c =
        Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c := rfl
    have hH : a₀ ^ 2 / 2 ≤ ∑ a, ‖U j a‖ ^ 2 := by
      unfold GroundSequence.crossRadiusMaskedH at hHj
      simp only [mul_div_assoc] at hHj
      exact hHj
    refine ⟨hH, fun a => ?_⟩
    have hsharp := (hann (G.size j) (G.size_pos j) hL (G.ensemble j) a).2.2 r ⟨hr, hr_r₀⟩ |>.2
    change ‖U j a - I • oneHoleMask (Λ.supercell (G.size j) (G.size_pos j))
      (spectators M (G.size j)) (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c)
      (2 * (δ / (G.size j : ℝ))) (z j a)‖ ≤ Cη * r at hsharp
    have hδred : 0 < δ / (G.size j : ℝ) := by
      have hl : (0 : ℝ) < G.size j := by exact_mod_cast G.size_pos j
      exact div_pos hδ hl
    have hbz : ‖oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
        (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c)
        (2 * (δ / (G.size j : ℝ))) (z j a)‖ ≤ ‖z j a‖ := by
      calc _ ≤ ‖oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
            (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c)
            (2 * (δ / (G.size j : ℝ)))‖ * ‖z j a‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖z j a‖ :=
          mul_le_mul_of_nonneg_right (norm_oneHoleMask_le _ _ _ _) (norm_nonneg _)
        _ = ‖z j a‖ := one_mul _
    calc
      ‖U j a‖ ≤ ‖U j a - I • oneHoleMask (Λ.supercell (G.size j) (G.size_pos j))
          (spectators M (G.size j)) (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c)
          (2 * (δ / (G.size j : ℝ))) (z j a)‖ +
          ‖I • oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
          (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c)
          (2 * (δ / (G.size j : ℝ))) (z j a)‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (U j a - I • oneHoleMask (Λ.supercell (G.size j) (G.size_pos j))
            (spectators M (G.size j)) (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c)
            (2 * (δ / (G.size j : ℝ))) (z j a))
          (I • oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
            (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c)
            (2 * (δ / (G.size j : ℝ))) (z j a))
      _ ≤ Cη * r + I * ‖oneHoleMask (Λ.supercell (G.size j) (G.size_pos j))
          (spectators M (G.size j)) (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c)
          (2 * (δ / (G.size j : ℝ))) (z j a)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hI.le]
        exact add_le_add hsharp le_rfl
      _ ≤ Cη * r + I * ‖z j a‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hbz (show 0 ≤ I from hI.le))
      _ = I * ‖z j a‖ + Cη * r := by ring
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hev
  refine ⟨δ, hδ, a₀, ha₀, j₀, ?_, ?_⟩
  · intro j hj
    obtain ⟨hH, htri⟩ := hj₀ j hj
    have hsquare (a : Fin (2 * m + 1)) : ‖U j a‖ ^ 2 ≤
        2 * I ^ 2 * ‖z j a‖ ^ 2 + 2 * (Cη * r) ^ 2 := by
      calc
        ‖U j a‖ ^ 2 ≤ (I * ‖z j a‖ + Cη * r) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (htri a) 2
        _ ≤ 2 * I ^ 2 * ‖z j a‖ ^ 2 + 2 * (Cη * r) ^ 2 := by
          nlinarith [sq_nonneg (I * ‖z j a‖ - Cη * r)]
    have hsum : (∑ a, ‖U j a‖ ^ 2) ≤
        2 * I ^ 2 * (∑ a, ‖z j a‖ ^ 2) + 2 * N * (Cη * r) ^ 2 := by
      calc
        (∑ a, ‖U j a‖ ^ 2) ≤ ∑ a, (2 * I ^ 2 * ‖z j a‖ ^ 2 + 2 * (Cη * r) ^ 2) :=
          Finset.sum_le_sum fun a _ => hsquare a
        _ = 2 * I ^ 2 * (∑ a, ‖z j a‖ ^ 2) + 2 * N * (Cη * r) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]
          push_cast
          ring
    have hZI : a₀ ^ 2 / 16 ≤ I ^ 2 * ∑ a, ‖z j a‖ ^ 2 := by
      nlinarith [sq_nonneg a₀, sq_nonneg I]
    have hZbase : a₀ ^ 2 / (16 * I ^ 2) ≤ ∑ a, ‖z j a‖ ^ 2 :=
      (div_le_iff₀ (by positivity)).2 (by nlinarith)
    change (a₀ / (4 * I)) ^ 2 ≤ ∑ a, ‖z j a‖ ^ 2
    rw [div_pow, show (4 * I) ^ 2 = 16 * I ^ 2 by ring]
    exact hZbase
  · intro j hj
    obtain ⟨hH, htri⟩ := hj₀ j hj
    have hsquare (a : Fin (2 * m + 1)) : ‖U j a‖ ^ 2 ≤
        2 * I ^ 2 * ‖z j a‖ ^ 2 + 2 * (Cη * r) ^ 2 := by
      calc
        ‖U j a‖ ^ 2 ≤ (I * ‖z j a‖ + Cη * r) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (htri a) 2
        _ ≤ 2 * I ^ 2 * ‖z j a‖ ^ 2 + 2 * (Cη * r) ^ 2 := by
          nlinarith [sq_nonneg (I * ‖z j a‖ - Cη * r)]
    have hsum : (∑ a, ‖U j a‖ ^ 2) ≤
        2 * I ^ 2 * (∑ a, ‖z j a‖ ^ 2) + 2 * N * (Cη * r) ^ 2 := by
      calc
        (∑ a, ‖U j a‖ ^ 2) ≤ ∑ a, (2 * I ^ 2 * ‖z j a‖ ^ 2 + 2 * (Cη * r) ^ 2) :=
          Finset.sum_le_sum fun a _ => hsquare a
        _ = 2 * I ^ 2 * (∑ a, ‖z j a‖ ^ 2) + 2 * N * (Cη * r) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]
          push_cast
          ring
    have hZI : a₀ ^ 2 / 16 ≤ I ^ 2 * ∑ a, ‖z j a‖ ^ 2 := by
      nlinarith [sq_nonneg a₀, sq_nonneg I]
    have hZbase : a₀ ^ 2 / (16 * I ^ 2) ≤ ∑ a, ‖z j a‖ ^ 2 :=
      (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have hex : ∃ a, (∑ b, ‖z j b‖ ^ 2) / N ≤ ‖z j a‖ ^ 2 := by
      by_contra hn
      push Not at hn
      have hlt : (∑ a, ‖z j a‖ ^ 2) < ∑ _a : Fin (2 * m + 1), (∑ b, ‖z j b‖ ^ 2) / N :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hn a)
      have hlt' : (∑ a, ‖z j a‖ ^ 2) < N * ((∑ a, ‖z j a‖ ^ 2) / N) := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N,
          Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hlt
      rw [mul_div_cancel₀ _ hN.ne'] at hlt'
      exact lt_irrefl _ hlt'
    obtain ⟨a, ha⟩ := hex
    let c₀ : ℝ := a₀ / (4 * I * Real.sqrt N)
    have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
    change ∃ a, c₀ ≤ ‖z j a‖
    refine ⟨a, (sq_le_sq₀ hc₀ (norm_nonneg _)).mp ?_⟩
    have hc₀sq : c₀ ^ 2 = a₀ ^ 2 / (16 * I ^ 2) / N := by
      dsimp [c₀]
      simp only [div_pow, mul_pow, Real.sq_sqrt hN.le]
      ring
    rw [hc₀sq]
    exact (div_le_div_of_nonneg_right hZbase hN.le).trans ha

end ThermalCrystals.Ground


namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

/-- Every lower-degree masked trace tends to zero.  The annular asymptotics
are used with the smooth mask, while `crossRadiusLowerMoment` controls the
unmasked annular moment. -/
theorem oneHole_lower_masked_trace_tendsto {M : NeutralMotif Λ}
    (G : GroundSequence M) (n : Cell → ℝ) (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ)
    (htrace : oneHole_harmonic_trace_asymptotics_statement)
    (hP : CrossRadiusPremises G n c ρ K m η) (hTangentTrace : TangentTraceLimit G n c m η)
    (hAlimit : crossRadiusALimit_statement G n c ρ K m η)
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hkm : k < m) (a : Fin (2 * k + 1)) :
    Tendsto (fun j => ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ k a‖)
      atTop (𝓝 0) := by
  obtain ⟨r₁, r₂, hprofile⟩ := hP.profile
  have hprofilek := hprofile.change_degree k
  let hη : OneHoleAnnularProfile η r₁ r₂ :=
    ⟨hprofile.smooth, hprofile.support, hprofile.inner_pos, hprofile.outer_le_one⟩
  have hI : 0 < crossRadiusI k η := crossRadiusI_pos_of_profile hprofilek
  have hc : OneHoleCentre M c (ρ / 4) (centreCharge M c) :=
    OneHoleCentre.of_chartSeparated M c (div_pos hP.separation_pos (by norm_num))
      (by convert hP.separated using 1 <;> ring)
  obtain ⟨r₀, C, Cη, L₀, hr₀, _, hC, hCη, hann⟩ :=
    oneHole_annular_moment_asymptotics_of_trace_asymptotics htrace
      M c (ρ / 4) (centreCharge M c) δ hc hδ k η r₁ r₂ hη
  obtain ⟨C₀, hC₀, r₁low, hr₁low, hlower⟩ := crossRadiusLowerMoment G n c ρ K m η hP hTangentTrace
  obtain ⟨A₀, hA₀, lo, hi, hlo, hhi, hAbounds, hA⟩ := hAlimit hP hTangentTrace
  let I : ℝ := crossRadiusI k η
  let A : ℝ → ℝ := crossRadiusLimitA Λ n c m
  let B : ℝ → ℝ := fun t =>
    2 / I ^ 2 * (C₀ * A t * t ^ (2 * (m - k))) + 2 / I ^ 2 * (Cη * t) ^ 2
  have hpow : Tendsto (fun t : ℝ => t ^ (2 * (m - k))) (𝓝[>] 0) (𝓝 0) := by
    have hpos : 0 < 2 * (m - k) := Nat.mul_pos (by norm_num) (Nat.sub_pos_of_lt hkm)
    have hc : ContinuousAt (fun t : ℝ => t ^ (2 * (m - k))) 0 := (continuous_pow _).continuousAt
    simpa [zero_pow hpos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hterm : Tendsto (fun t => C₀ * A t * t ^ (2 * (m - k))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hA.const_mul C₀).mul hpow
  have herr : Tendsto (fun t : ℝ => (Cη * t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont := ((continuous_const_mul Cη).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using hcont.pow 2
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa only [B, mul_zero, add_zero] using
      (hterm.const_mul (2 / I ^ 2)).add (herr.const_mul (2 / I ^ 2))
  let z := fun j => oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ k a
  have hzAbove : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖z j‖ ^ 2) := by
    apply isBoundedUnder_of_eventually_le (a := C ^ 2)
    filter_upwards [G.size_tendsto.eventually_ge_atTop L₀] with j hL
    have hz := (hann (G.size j) (G.size_pos j) hL (G.ensemble j) a).1
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hlimsup (t : ℝ) (ht : 0 < t) (htr₀ : t ≤ r₀) (htlow : t ≤ r₁low) :
      limsup (fun j => ‖z j‖ ^ 2) atTop ≤ B t := by
    obtain ⟨huAbove, huBound⟩ := hlower k hkm a t ht htlow
    have huAbove' : IsBoundedUnder (· ≤ ·) atTop
        (fun j => ‖G.crossRadiusMoment c k η j a t‖ ^ 2) := by
      simpa only [crossRadiusU_norm] using huAbove
    have huBound' : limsup (fun j => ‖G.crossRadiusMoment c k η j a t‖ ^ 2) atTop ≤
        C₀ * A t * t ^ (2 * (m - k)) := by
      simpa only [crossRadiusU_norm, A] using huBound
    have hfactor : 0 ≤ 2 / I ^ 2 := div_nonneg (by norm_num) (sq_nonneg I)
    have hev : ∀ᶠ j in atTop, ‖z j‖ ^ 2 ≤
        2 / I ^ 2 * ‖G.crossRadiusMoment c k η j a t‖ ^ 2 + 2 / I ^ 2 * (Cη * t) ^ 2 := by
      filter_upwards [G.size_tendsto.eventually_ge_atTop L₀] with j hL
      have hsharp := (hann (G.size j) (G.size_pos j) hL (G.ensemble j) a).2.2 t ⟨ht, htr₀⟩ |>.1
      let U := G.crossRadiusMoment c k η j a t
      let bU := oneHoleSmoothMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
        (Transport.cellPoint (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ)) U
      change ‖bU - I • z j‖ ≤ Cη * t at hsharp
      have htri : I * ‖z j‖ ≤ ‖U‖ + Cη * t := by
        calc
          I * ‖z j‖ = ‖I • z j‖ := by rw [norm_smul, Real.norm_of_nonneg hI.le]
          _ ≤ ‖I • z j - bU‖ + ‖bU‖ := by
            simpa only [sub_add_cancel] using norm_add_le (I • z j - bU) bU
          _ = ‖bU - I • z j‖ + ‖bU‖ := by rw [norm_sub_rev]
          _ ≤ Cη * t + ‖U‖ := by
            apply add_le_add hsharp
            exact norm_oneHoleSmoothMask_apply_le _ _ _ _ _
          _ = ‖U‖ + Cη * t := by ring
      have hs : I ^ 2 * ‖z j‖ ^ 2 ≤ 2 * ‖U‖ ^ 2 + 2 * (Cη * t) ^ 2 := by
        calc
          I ^ 2 * ‖z j‖ ^ 2 = (I * ‖z j‖) ^ 2 := by ring
          _ ≤ (‖U‖ + Cη * t) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hI.le (norm_nonneg _)) htri 2
          _ ≤ 2 * ‖U‖ ^ 2 + 2 * (Cη * t) ^ 2 := by
            nlinarith [sq_nonneg (‖U‖ - Cη * t)]
      calc
        ‖z j‖ ^ 2 = (I ^ 2 * ‖z j‖ ^ 2) / I ^ 2 := by
          exact (mul_div_cancel_left₀ (‖z j‖ ^ 2) (pow_ne_zero 2 hI.ne')).symm
        _ ≤ (2 * ‖U‖ ^ 2 + 2 * (Cη * t) ^ 2) / I ^ 2 :=
          div_le_div_of_nonneg_right hs (sq_nonneg I)
        _ = 2 / I ^ 2 * ‖U‖ ^ 2 + 2 / I ^ 2 * (Cη * t) ^ 2 := by ring
    have hzBelow : IsBoundedUnder (· ≥ ·) atTop (fun j => ‖z j‖ ^ 2) :=
      isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => sq_nonneg _)
    have huBelow' : IsBoundedUnder (· ≥ ·) atTop
        (fun j => ‖G.crossRadiusMoment c k η j a t‖ ^ 2) :=
      isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => sq_nonneg _)
    obtain ⟨D, hD⟩ := huAbove'.eventually_le
    have hvAbove : IsBoundedUnder (· ≤ ·) atTop
        (fun j => 2 / I ^ 2 * ‖G.crossRadiusMoment c k η j a t‖ ^ 2 + 2 / I ^ 2 * (Cη * t) ^ 2) :=
      isBoundedUnder_of_eventually_le (a := 2 / I ^ 2 * D + 2 / I ^ 2 * (Cη * t) ^ 2)
        (hD.mono fun j hj => by
        have := mul_le_mul_of_nonneg_left hj hfactor
        linarith)
    have hls := limsup_le_limsup hev hzBelow.isCoboundedUnder_le hvAbove
    have hvlim : limsup (fun j => 2 / I ^ 2 * ‖G.crossRadiusMoment c k η j a t‖ ^ 2 +
        2 / I ^ 2 * (Cη * t) ^ 2) atTop =
        2 / I ^ 2 * limsup (fun j => ‖G.crossRadiusMoment c k η j a t‖ ^ 2) atTop +
          2 / I ^ 2 * (Cη * t) ^ 2 := by
      have hmap := Monotone.map_limsSup_of_continuousAt
        (F := atTop.map (fun j => ‖G.crossRadiusMoment c k η j a t‖ ^ 2))
        (f := fun x => 2 / I ^ 2 * x + 2 / I ^ 2 * (Cη * t) ^ 2)
        (fun _ _ h => by dsimp; gcongr) (by fun_prop) huAbove' huBelow'.isCoboundedUnder_le
      exact hmap.symm
    rw [hvlim] at hls
    have hmul := mul_le_mul_of_nonneg_left huBound' hfactor
    refine hls.trans ?_
    simp only [B, A]
    linarith
  have hsq : Tendsto (fun j => ‖z j‖ ^ 2) atTop (𝓝 0) := by
    apply tendsto_zero_of_limsup_small (fun _ => sq_nonneg _) hzAbove
    intro ε hε
    obtain ⟨t, hBt, ht⟩ := ((hB.eventually (gt_mem_nhds hε)).and
      (Ioo_mem_nhdsGT (lt_min hr₀ hr₁low))).exists
    refine ⟨B t, hBt, hlimsup t ht.1 (ht.2.le.trans (min_le_left _ _))
      (ht.2.le.trans (min_le_right _ _))⟩
  simpa only [z, Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Coefficient step (e).  The first two conclusions give the summed leading
lower bound and a channel with a uniform lower bound suitable for the contact argument;
the third is the lower-degree decay. -/
theorem oneHole_coefficient_step {M : NeutralMotif Λ}
    (G : GroundSequence M) (n : Cell → ℝ) (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ)
    (htrace : oneHole_harmonic_trace_asymptotics_statement)
    (hP : CrossRadiusPremises G n c ρ K m η) (hTangentTrace : TangentTraceLimit G n c m η)
    (hmask : crossRadiusMaskSelection_statement G n c ρ K m η)
    (hAlimit : crossRadiusALimit_statement G n c ρ K m η) :
    ∃ δ > (0 : ℝ), ∃ a₀ > (0 : ℝ), ∃ j₀ : ℕ,
      (∀ j ≥ j₀, (a₀ / (4 * crossRadiusI m η)) ^ 2 ≤
        ∑ a : Fin (2 * m + 1),
          ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m a‖ ^ 2) ∧
      (∀ j ≥ j₀, ∃ a : Fin (2 * m + 1),
        a₀ / (4 * crossRadiusI m η * Real.sqrt (2 * (m : ℝ) + 1)) ≤
          ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m a‖) ∧
      (∀ (k : ℕ), k < m → ∀ a : Fin (2 * k + 1),
        Tendsto (fun j => ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ k a‖)
          atTop (𝓝 0)) := by
  obtain ⟨δ, hδ, a₀, ha₀, j₀, hsum, hchannel⟩ :=
    oneHole_leading_masked_trace G n c ρ K m η htrace hP hTangentTrace hmask
  refine ⟨δ, hδ, a₀, ha₀, j₀, hsum, hchannel, ?_⟩
  intro k hkm a
  exact oneHole_lower_masked_trace_tendsto G n c ρ K m η htrace hP hTangentTrace hAlimit hδ hkm a

end ThermalCrystals.Ground

