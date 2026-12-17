import ThermalCrystals.Ground.TangentGaussianMass
import ThermalCrystals.Ground.AngularHardy
import ThermalCrystals.Ground.TangentColumnData

set_option maxHeartbeats 2000000

/-!
# Assembly of the physical `TangentTraceLimit`

The physical tangent column has tangent data after a fixed tail shift
(`tangentColumn_tangentData`), so the chain below is stated for shifted tangent data
(`ShiftTangent`) and closed with the physical theorem.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator KHTInterface TangentPhysical

private def tiiRadialBump (x : Phys) : ℝ := expNegInvGlue (1 / 16 - ‖x‖ ^ 2)

private theorem tiiRadialBump_smooth : ContDiff ℝ ∞ tiiRadialBump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem tiiRadialBump_support :
    Function.support tiiRadialBump = ball (0 : Phys) (1 / 4) := by
  ext x
  rw [Function.mem_support, tiiRadialBump, mem_ball, dist_zero_right]
  constructor
  · intro h
    have hx := lt_of_not_ge fun hx => h (expNegInvGlue.zero_iff_nonpos.2 hx)
    nlinarith [norm_nonneg x]
  · intro h hz
    have hx := expNegInvGlue.zero_iff_nonpos.1 hz
    nlinarith [sq_nonneg (‖x‖ - 1 / 4), norm_nonneg x]

private theorem tiiRadialBump_compact : HasCompactSupport tiiRadialBump := by
  rw [HasCompactSupport, tsupport, tiiRadialBump_support,
    closure_ball _ (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  exact isCompact_closedBall _ _

private theorem tiiRadialBump_integral_pos : 0 < ∫ x, tiiRadialBump x := by
  rw [integral_pos_iff_support_of_nonneg
    (fun x => show 0 ≤ tiiRadialBump x from expNegInvGlue.nonneg _)
    (tiiRadialBump_smooth.continuous.integrable_of_hasCompactSupport tiiRadialBump_compact),
    tiiRadialBump_support]
  exact measure_ball_pos volume 0 (by norm_num)

private def tiiMollifier : Mollifier where
  profile := fun x => tiiRadialBump x / ∫ y, tiiRadialBump y
  smooth := tiiRadialBump_smooth.div_const _
  compact := tiiRadialBump_compact.comp_left
    (g := fun y => y / ∫ x, tiiRadialBump x) (zero_div _)
  nonneg := fun _ => div_nonneg (expNegInvGlue.nonneg _) tiiRadialBump_integral_pos.le
  radial := by intro x y h; simp [tiiRadialBump, h]
  mass := by rw [integral_div, div_self tiiRadialBump_integral_pos.ne']

private theorem crossRadiusProfile_compact {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (h : CrossRadiusProfile m η r₁ r₂) : HasCompactSupport η :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans h.support)

private theorem crossRadiusProfile_support_pos {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (h : CrossRadiusProfile m η r₁ r₂) : tsupport η ⊆ Ioi 0 := fun _ ht =>
  h.inner_pos.trans_le (h.support ht).1

private theorem crossRadiusTest_isTest_aux {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioi 0)
    (m : ℕ) (a : Fin (2 * m + 1)) : IsTest (crossRadiusTest m η a) := by
  let θ : ℝ → ℝ := fun t => (t ^ m)⁻¹ * η t
  have hθs : ContDiff ℝ ∞ θ := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : t = 0
    · subst t
      obtain ⟨r₁, r₂, hr₁, hsub⟩ := exists_Icc_of_compact_Ioi hηc hηs
      have hev : θ =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [ball_mem_nhds (0 : ℝ) hr₁] with y hy
        have hy' : y < r₁ := lt_of_le_of_lt (le_abs_self y) (by simpa [Real.dist_eq] using hy)
        have hzero : η y = 0 := image_eq_zero_of_notMem_tsupport fun hyη =>
          absurd (hsub hyη).1 (not_le.2 hy')
        simp [θ, hzero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact ((contDiff_id.pow m).contDiffAt.inv (pow_ne_zero m ht)).mul hη.contDiffAt
  have hθc : HasCompactSupport θ := hηc.mul_left
  have hθsupp : tsupport θ ⊆ Ioi 0 := tsupport_mul_subset_right.trans hηs
  have heq : crossRadiusTest m η a = fun x =>
      ((radTest θ (sphHarmPoly m a) x : ℝ) : ℂ) := by
    funext x
    simp only [crossRadiusTest, radTest, θ]
    rw [crossRadiusY_eq]
    push_cast
    ring_nf
    rfl
  rw [heq]
  exact ⟨Complex.ofRealCLM.contDiff.comp (contDiff_radTest hθs hθsupp hθc _),
    (hasCompactSupport_radTest hθsupp hθc _).comp_left Complex.ofReal_zero⟩

/-- A diagonal pair form is the corresponding normalized cross-radius Gram term. -/
theorem pairForm_tangentColumn_crossRadiusTest_re {Λ : Lattice} {M : NeutralMotif Λ}
    (G : GroundSequence M) (c : Phys) (m : ℕ) (η : ℝ → ℝ) (j : ℕ) {r : ℝ} (hr : 0 < r)
    (a : Fin (2 * m + 1)) :
    (pairForm (G.tangentColumn c (fun _ => r) (fun _ => j) 0)
      (crossRadiusTest m η a) (crossRadiusTest m η a)).re =
      (G.crossRadiusA c m j r)⁻¹ * ‖G.crossRadiusU c m η j a r‖ ^ 2 := by
  let E := G.ensemble j
  let v : ColumnSpace (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j)) :=
    ∫ x, crossRadiusTest m η a x • E.chartColumn c (r • x)
  let s : ℂ := ((Real.sqrt (r ^ 3 / (E.gaussMass c r).toReal) : ℝ) : ℂ)
  have hint (φ : Phys → ℂ) :
      (∫ x, φ x • (s • E.chartColumn c (r • x))) = s • ∫ x, φ x • E.chartColumn c (r • x) := by
    calc
      _ = ∫ x, s • (φ x • E.chartColumn c (r • x)) :=
        integral_congr_ae (ae_of_all _ fun x => smul_comm _ _ _)
      _ = _ := integral_smul s _
  change (SlotHarmonic.pairForm (G.tangentColumn c (fun _ => r) (fun _ => j) 0)
    (crossRadiusTest m η a) (crossRadiusTest m η a)).re = _
  rw [tangentColumn_pairForm]
  change (inner ℂ (∫ x, crossRadiusTest m η a x • (s • E.chartColumn c (r • x)))
    (∫ x, crossRadiusTest m η a x • (s • E.chartColumn c (r • x)))).re = _
  rw [hint, inner_smul_left, inner_smul_right]
  change (starRingEnd ℂ s * (s * inner ℂ v v)).re = _
  have hs : starRingEnd ℂ s * s = ((r ^ 3 / G.mass c j r : ℝ) : ℂ) := by
    simp only [s, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    exact Real.mul_self_sqrt (div_nonneg (pow_pos hr 3).le (G.mass_pos c j hr).le)
  rw [← mul_assoc, hs]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change r ^ 3 / G.mass c j r * RCLike.re (inner ℂ v v) = _
  rw [inner_self_eq_norm_sq]
  have hU : ‖G.crossRadiusU c m η j a r‖ = ‖G.crossRadiusMoment c m η j a r‖ := by
    exact lp.norm_single (by norm_num) j _
  have hmoment : ‖G.crossRadiusMoment c m η j a r‖ = (r ^ m)⁻¹ * ‖v‖ := by
    rw [GroundSequence.crossRadiusMoment, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hr.le _))]
  rw [hU, hmoment]
  unfold GroundSequence.crossRadiusA
  change r ^ 3 / G.mass c j r * ‖v‖ ^ 2 =
    (G.mass c j r / r ^ (3 + 2 * m))⁻¹ * (((r ^ m)⁻¹ * ‖v‖) ^ 2)
  have hm := G.mass_pos c j hr
  field_simp [hm.ne', hr.ne']
  ring

/-- The sum of diagonal pair forms is the normalized summed Gram norm. -/
theorem sum_pairForm_tangentColumn_crossRadiusTest_re {Λ : Lattice} {M : NeutralMotif Λ}
    (G : GroundSequence M) (c : Phys) (m : ℕ) (η : ℝ → ℝ) (r : ℕ → ℝ) (j : ℕ → ℕ)
    (i : ℕ) (hr : 0 < r i) :
    (∑ a, (pairForm (G.tangentColumn c r j i)
      (crossRadiusTest m η a) (crossRadiusTest m η a)).re) =
      (G.crossRadiusA c m (j i) (r i))⁻¹ * G.crossRadiusH c m η (j i) (r i) := by
  rw [GroundSequence.crossRadiusH, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  convert pairForm_tangentColumn_crossRadiusTest_re G c m η (j i) hr a using 1
  rfl

/-- A `KHTPackage` limit form determines the normalized Gram limit on its subsequence. -/
theorem tendsto_normalized_crossRadiusH_of_limit {Λ : Lattice} {M : NeutralMotif Λ}
    {G : GroundSequence M} {n : Cell → ℝ} {c : Phys} {m : ℕ} {η : ℝ → ℝ}
    {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ} (hd : G.TangentDiagonal c ℓ r j)
    {σ : ℕ → ℕ} {Λf : (Phys → ℂ) → (Phys → ℂ) → ℂ}
    (lim : ∀ φ h, IsTest φ → IsTest h →
      Tendsto (fun k => pairForm (G.tangentColumn c r j (σ k)) φ h) atTop (𝓝 (Λf φ h)))
    (htest : ∀ a, IsTest (crossRadiusTest m η a))
    (htrace : (∑ a, (Λf (crossRadiusTest m η a) (crossRadiusTest m η a)).re) =
      crossRadiusTangentConstant m η) :
    Tendsto (fun k => (G.crossRadiusA c m (j (σ k)) (r (σ k)))⁻¹ *
      G.crossRadiusH c m η (j (σ k)) (r (σ k))) atTop (𝓝 (crossRadiusTangentConstant m η)) := by
  have hsum : Tendsto (fun k => ∑ a, (pairForm (G.tangentColumn c r j (σ k))
      (crossRadiusTest m η a) (crossRadiusTest m η a)).re) atTop
      (𝓝 (∑ a, (Λf (crossRadiusTest m η a) (crossRadiusTest m η a)).re)) :=
    tendsto_finsetSum _ fun a _ =>
      (Complex.continuous_re.tendsto _).comp (lim _ _ (htest a) (htest a))
  rw [htrace] at hsum
  refine hsum.congr fun k => ?_
  exact sum_pairForm_tangentColumn_crossRadiusTest_re G c m η r j (σ k)
    (hd.radius_pos (σ k))

/-- Combining the normalized limit of `KHTPackage` with the mass bridge. -/
theorem tendsto_crossRadiusH_div_limit_of_limit {Λ : Lattice} {M : NeutralMotif Λ}
    {G : GroundSequence M} {n : Cell → ℝ} {c : Phys} {m : ℕ} {η : ℝ → ℝ}
    {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ} (hd : G.TangentDiagonal c ℓ r j)
    (hn : TendstoUniformly G.density n atTop) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hmass : Tendsto (fun i => G.mass c (j i) (r i) / densityGaussMass Λ n c (r i))
      atTop (𝓝 1))
    (hnorm : Tendsto (fun k => (G.crossRadiusA c m (j (σ k)) (r (σ k)))⁻¹ *
      G.crossRadiusH c m η (j (σ k)) (r (σ k))) atTop (𝓝 (crossRadiusTangentConstant m η))) :
    Tendsto (fun k => G.crossRadiusH c m η (j (σ k)) (r (σ k)) /
      crossRadiusLimitA Λ n c m (r (σ k))) atTop (𝓝 (crossRadiusTangentConstant m η)) := by
  have hAratio : Tendsto (fun k => G.crossRadiusA c m (j (σ k)) (r (σ k)) /
      crossRadiusLimitA Λ n c m (r (σ k))) atTop (𝓝 1) := by
    refine (hmass.comp hσ.tendsto_atTop).congr fun k => ?_
    simp only [Function.comp_apply]
    unfold GroundSequence.crossRadiusA crossRadiusLimitA
    have hr := hd.radius_pos (σ k)
    have hp : r (σ k) ^ (3 + 2 * m) ≠ 0 := pow_ne_zero _ hr.ne'
    have hm := (G.mass_pos c (j (σ k)) hr).ne'
    have hM := (densityGaussMass_pos_of_tendstoUniformly hn c hr).ne'
    field_simp [hp, hm, hM]
  have hmul := hAratio.mul hnorm
  rw [one_mul] at hmul
  refine hmul.congr fun k => ?_
  have hr := hd.radius_pos (σ k)
  have hA : G.crossRadiusA c m (j (σ k)) (r (σ k)) ≠ 0 := by
    exact div_ne_zero (G.mass_pos c (j (σ k)) hr).ne' (pow_ne_zero _ hr.ne')
  have hAlim : crossRadiusLimitA Λ n c m (r (σ k)) ≠ 0 := by
    exact div_ne_zero (densityGaussMass_pos_of_tendstoUniformly hn c hr).ne'
      (pow_ne_zero _ hr.ne')
  field_simp

/-- A tangent diagonal can simultaneously realize prescribed fixed-radius extremal values. -/
theorem exists_tangentDiagonal_extremal {Λ : Lattice} {M : NeutralMotif Λ}
    (G : GroundSequence M) {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop)
    (c : Phys) {m : ℕ} {η : ℝ → ℝ} {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) {r : ℕ → ℝ}
    (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0)) (L : ℝ → ℝ)
    (hselect : ∀ i, ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun k => G.crossRadiusH c m η (q k) (r i)) atTop (𝓝 (L (r i)))) :
    ∃ j : ℕ → ℕ, G.TangentDiagonal c ℓ r j ∧
      Tendsto (fun i => G.mass c (j i) (r i) / densityGaussMass Λ n c (r i)) atTop (𝓝 1) ∧
      ∀ i, dist (G.crossRadiusH c m η (j i) (r i) / crossRadiusLimitA Λ n c m (r i))
        (L (r i) / crossRadiusLimitA Λ n c m (r i)) < 1 / ((i : ℝ) + 1) := by
  choose q hq hHq using hselect
  set N := frequency (densityGaussMass Λ n c)
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).1 (freq_tendsto G n hn c)
  have hev : ∀ i : ℕ, ∀ᶠ k in atTop, i ≤ q i k ∧
      ((∀ t ∈ Icc (r i / ((i : ℝ) + 1)) (((i : ℝ) + 1) * r i),
        dist (N t) (G.freq c (q i k) t) < 1 / ((i : ℝ) + 1)) ∧
      (dist (G.mass c (q i k) (r i) / densityGaussMass Λ n c (r i)) 1 <
        1 / ((i : ℝ) + 1) ∧
      dist (G.crossRadiusH c m η (q i k) (r i) / crossRadiusLimitA Λ n c m (r i))
        (L (r i) / crossRadiusLimitA Λ n c m (r i)) < 1 / ((i : ℝ) + 1))) := by
    intro i
    have hK : Icc (r i / ((i : ℝ) + 1)) (((i : ℝ) + 1) * r i) ⊆ Ioi 0 := fun t ht =>
      lt_of_lt_of_le (div_pos (hr i) (by positivity)) ht.1
    have hfi := Metric.tendstoUniformlyOn_iff.1 (hU _ hK isCompact_Icc)
      (1 / ((i : ℝ) + 1)) (by positivity)
    have hHi := (hHq i).div_const (crossRadiusLimitA Λ n c m (r i)) |>.eventually
      (ball_mem_nhds (L (r i) / crossRadiusLimitA Λ n c m (r i))
        (by positivity : 0 < 1 / ((i : ℝ) + 1)))
    exact (hq i).eventually (eventually_ge_atTop i) |>.and
      ((hq i).eventually hfi |>.and (((mass_ratio_tendsto hn c (hr i)).comp (hq i)).eventually
        (ball_mem_nhds 1 (by positivity : 0 < 1 / ((i : ℝ) + 1))) |>.and hHi))
  choose k hk using fun i => (hev i).exists
  let j : ℕ → ℕ := fun i => q i (k i)
  have hd : G.TangentDiagonal c ℓ r j := by
    refine ⟨tendsto_atTop_mono (fun i => (hk i).1) tendsto_id, hr, hr0, fun s hs => ?_⟩
    have hsr : Tendsto (fun i => s * r i) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i => mul_pos hs (hr i)⟩
      simpa using hr0.const_mul s
    have hN : Tendsto (fun i => N (s * r i)) atTop (𝓝 ℓ) := hℓ.comp hsr
    obtain ⟨i₀, hi₀⟩ := exists_nat_gt (max s s⁻¹)
    have hsmall : ∀ᶠ i in atTop,
        ‖G.freq c (j i) (s * r i) - N (s * r i)‖ ≤ 1 / ((i : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop i₀] with i hi
      have hi' : (i₀ : ℝ) ≤ i := by exact_mod_cast hi
      have hs1 : s < (i : ℝ) + 1 := by linarith [le_max_left s s⁻¹]
      have hs2 : s⁻¹ < (i : ℝ) + 1 := by linarith [le_max_right s s⁻¹]
      have hs3 : 1 < s * ((i : ℝ) + 1) := by
        have h := mul_lt_mul_of_pos_left hs2 hs
        rwa [mul_inv_cancel₀ hs.ne'] at h
      have hri := hr i
      have hmem : s * r i ∈ Icc (r i / ((i : ℝ) + 1)) (((i : ℝ) + 1) * r i) := by
        constructor
        · rw [div_le_iff₀ (by positivity)]
          nlinarith
        · nlinarith
      have h := ((hk i).2.1 _ hmem).le
      rwa [dist_comm, dist_eq_norm] at h
    have hdiff : Tendsto (fun i => G.freq c (j i) (s * r i) - N (s * r i)) atTop (𝓝 0) :=
      squeeze_zero_norm' hsmall tendsto_one_div_add_atTop_nhds_zero_nat
    have h := hN.add hdiff
    rw [add_zero] at h
    exact h.congr fun i => by ring
  have hmass : Tendsto (fun i => G.mass c (j i) (r i) / densityGaussMass Λ n c (r i))
      atTop (𝓝 1) := tangentDiagonal_mass_ratio_of_thin hd fun i => (hk i).2.2.1
  exact ⟨j, hd, hmass, fun i => (hk i).2.2.2⟩

private theorem tangent_norm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Phys → E} {g : Phys → ℝ} {s : Set Phys} (hs : MeasurableSet s)
    (hf : AEStronglyMeasurable f volume) (hg : IntegrableOn g s)
    (hfg : ∀ᵐ x, ‖f x‖ ≤ s.indicator g x) : ‖∫ x, f x‖ ≤ ∫ x in s, g x := by
  have hgi : Integrable (s.indicator g) := hg.integrable_indicator hs
  calc ‖∫ x, f x‖ ≤ ∫ x, ‖f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, s.indicator g x :=
      integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) hgi hfg
    _ = ∫ x in s, g x := integral_indicator hs

private theorem tangent_norm_integral_test_smul_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : Phys → H) (hF : StronglyMeasurable F)
    {ψ : Phys → ℂ} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) {B : ℝ} (hB : 0 < B)
    (hsupp : tsupport ψ ⊆ ball (0 : Phys) B) (hlocal : IntegrableOn (fun x => ‖F x‖ ^ 2) (ball (0 : Phys) B)) :
    ‖∫ x, ψ x • F x‖ ^ 2 ≤
      C ^ 2 * (volume.real (ball (0 : Phys) B) * ∫ x in ball (0 : Phys) B, ‖F x‖ ^ 2) := by
  have hC0 : 0 ≤ C := (norm_nonneg (ψ 0)).trans (hC 0)
  obtain ⟨hsn, hsnle⟩ := slotPairing_integral_sqrt_le measurableSet_ball measure_ball_lt_top
    hlocal (fun _ _ => sq_nonneg _)
  have hnorm0 := tangent_norm_integral_le measurableSet_ball
    (hψ.aestronglyMeasurable.smul hF.aestronglyMeasurable) (hsn.const_mul C)
    (ae_of_all _ fun x => ?_)
  · rw [integral_const_mul] at hnorm0
    have hnorm : ‖∫ x, ψ x • F x‖ ≤
        C * Real.sqrt (volume.real (ball (0 : Phys) B) * ∫ x in ball (0 : Phys) B, ‖F x‖ ^ 2) :=
      hnorm0.trans (mul_le_mul_of_nonneg_left hsnle hC0)
    have hI : 0 ≤ volume.real (ball (0 : Phys) B) * ∫ x in ball (0 : Phys) B, ‖F x‖ ^ 2 :=
      mul_nonneg measureReal_nonneg
        (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
    nlinarith [mul_self_le_mul_self (norm_nonneg _) hnorm, Real.sq_sqrt hI]
  · change ‖ψ x • F x‖ ≤ _
    by_cases hx : x ∈ ball (0 : Phys) B
    · rw [indicator_of_mem hx, Real.sqrt_sq (norm_nonneg _), norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h),
        zero_smul, norm_zero]

private theorem tangent_chartColumn_sq_scale {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) {r B : ℝ} (hr : 0 < r) (hB : 0 < B) :
    (∫ x in ball (0 : Phys) B, ‖E.chartColumn c (r • x)‖ ^ 2) =
      (r ^ 3)⁻¹ * ∫ y in ball (0 : Phys) (B * r), ‖E.chartColumn c y‖ ^ 2 := by
  let f : Phys → ℝ := (ball (0 : Phys) (B * r)).indicator fun y => ‖E.chartColumn c y‖ ^ 2
  have hmem (x : Phys) : r • x ∈ ball (0 : Phys) (B * r) ↔ x ∈ ball (0 : Phys) B := by
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    constructor <;> intro h <;> nlinarith
  have hfun : (fun x => f (r • x)) =
      (ball (0 : Phys) B).indicator (fun x => ‖E.chartColumn c (r • x)‖ ^ 2) := by
    funext x
    simp only [f]
    by_cases hx : x ∈ ball (0 : Phys) B
    · rw [indicator_of_mem ((hmem x).2 hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h => hx ((hmem x).1 h)), indicator_of_notMem hx]
  have hcomp := Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le)
  have hd : Module.finrank ℝ Phys = 3 := by simp
  rw [hd] at hcomp
  calc
    _ = ∫ x, (ball (0 : Phys) B).indicator (fun x => ‖E.chartColumn c (r • x)‖ ^ 2) x :=
      (integral_indicator measurableSet_ball).symm
    _ = ∫ x, f (r • x) := integral_congr_ae (ae_of_all _ fun x => (congrFun hfun x).symm)
    _ = (r ^ 3)⁻¹ * ∫ y, f y := by simpa only [smul_eq_mul] using hcomp
    _ = _ := by rw [integral_indicator measurableSet_ball]

/-- A squared scaled moment is bounded by a constant times Gaussian mass, uniformly in the cell. -/
theorem crossRadiusMoment_norm_sq_le {Λ : Lattice} {M : NeutralMotif Λ}
    (c : Phys) (m : ℕ) (η : ℝ → ℝ) (a : Fin (2 * m + 1)) {r : ℝ} (hr : 0 < r)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioi 0) :
    ∃ D ≥ (0 : ℝ), ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl),
      ‖(((r ^ m)⁻¹ : ℝ) : ℂ) •
        ∫ x, crossRadiusTest m η a x • E.chartColumn c (r • x)‖ ^ 2 ≤
          D * (E.gaussMass c r).toReal := by
  let ψ := crossRadiusTest m η a
  have hψ : IsTest ψ := crossRadiusTest_isTest_aux hη hηc hηs m a
  obtain ⟨R, hR⟩ := hψ.2.isCompact.isBounded.subset_ball (0 : Phys)
  obtain ⟨C, hC⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  let B := max R 1
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsupp : tsupport ψ ⊆ ball (0 : Phys) B := hR.trans (ball_subset_ball (le_max_left _ _))
  let D := ((r ^ m)⁻¹) ^ 2 *
    (C ^ 2 * (volume.real (ball (0 : Phys) B) * ((r ^ 3)⁻¹ * Real.exp (B ^ 2 / 2))))
  refine ⟨D, by positivity, fun {l} {hl} E => ?_⟩
  have hlocal0 := (ball_mass_le_gauss E c B r hr).1
  have hlocal : IntegrableOn (fun x => ‖E.chartColumn c (r • x)‖ ^ 2) (ball (0 : Phys) B) := by
    let f : Phys → ℝ := (ball (0 : Phys) (B * r)).indicator fun y => ‖E.chartColumn c y‖ ^ 2
    have hmem (x : Phys) : r • x ∈ ball (0 : Phys) (B * r) ↔ x ∈ ball (0 : Phys) B := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      constructor <;> intro h <;> nlinarith
    have hfun : (fun x => f (r • x)) =
        (ball (0 : Phys) B).indicator (fun x => ‖E.chartColumn c (r • x)‖ ^ 2) := by
      funext x
      simp only [f]
      by_cases hx : x ∈ ball (0 : Phys) B
      · rw [indicator_of_mem ((hmem x).2 hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (fun h => hx ((hmem x).1 h)), indicator_of_notMem hx]
    have hi := (hlocal0.integrable_indicator measurableSet_ball).comp_smul (R := r) hr.ne'
    change Integrable (fun x => f (r • x)) at hi
    rw [hfun] at hi
    exact (integrable_indicator_iff measurableSet_ball).1 hi
  have hbound := tangent_norm_integral_test_smul_sq_le (fun x => E.chartColumn c (r • x))
    ((E.chartColumn_stronglyMeasurable c).comp_measurable (measurable_const_smul r)) hψ.1.continuous
    hC hB hsupp hlocal
  have hmass := (ball_mass_le_gauss E c B r hr).2
  have hscale := tangent_chartColumn_sq_scale E c hr hB
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hr.le _))]
  calc
    _ = ((r ^ m)⁻¹) ^ 2 * ‖∫ x, ψ x • E.chartColumn c (r • x)‖ ^ 2 := by ring
    _ ≤ ((r ^ m)⁻¹) ^ 2 *
        (C ^ 2 * (volume.real (ball (0 : Phys) B) * ∫ x in ball (0 : Phys) B, ‖E.chartColumn c (r • x)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ ≤ ((r ^ m)⁻¹) ^ 2 * (C ^ 2 * (volume.real (ball (0 : Phys) B) *
        ((r ^ 3)⁻¹ * (Real.exp (B ^ 2 / 2) * (E.gaussMass c r).toReal)))) := by
      rw [hscale]
      gcongr
      exact hmass
    _ = D * (E.gaussMass c r).toReal := by
      simp only [D]
      ring_nf

/-- The summed cross-radius Gram norm is nonnegative. -/
theorem crossRadiusH_nonneg {Λ : Lattice} {M : NeutralMotif Λ} (G : GroundSequence M)
    (c : Phys) (m : ℕ) (η : ℝ → ℝ) (j : ℕ) (r : ℝ) :
    0 ≤ G.crossRadiusH c m η j r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- At each positive fixed radius the Gram sequence is bounded above and below. -/
theorem crossRadiusH_bounded {Λ : Lattice} {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (c : Phys) {m : ℕ}
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioi 0) {r : ℝ} (hr : 0 < r) :
    IsBoundedUnder (· ≤ ·) atTop (fun j => G.crossRadiusH c m η j r) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun j => G.crossRadiusH c m η j r) := by
  have hmoment (a : Fin (2 * m + 1)) := crossRadiusMoment_norm_sq_le (M := M)
    c m η a hr hη hηc hηs
  choose D hD hbound using hmoment
  have hnorm (j : ℕ) (a : Fin (2 * m + 1)) :
      ‖G.crossRadiusU c m η j a r‖ = ‖G.crossRadiusMoment c m η j a r‖ := by
    exact lp.norm_single (by norm_num) j _
  have hmass_lim := mass_tendsto_densityGaussMass hn c hr
  have hmass_ev : ∀ᶠ j in atTop, G.mass c j r ≤ densityGaussMass Λ n c r + 1 :=
    hmass_lim.eventually (eventually_le_nhds (lt_add_one _))
  constructor
  · apply isBoundedUnder_of_eventually_le
    filter_upwards [hmass_ev] with j hj
    calc
      G.crossRadiusH c m η j r = ∑ a, ‖G.crossRadiusMoment c m η j a r‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hnorm]
      _ ≤ ∑ a, D a * G.mass c j r := Finset.sum_le_sum fun a _ => hbound a (G.ensemble j)
      _ = (∑ a, D a) * G.mass c j r := by rw [Finset.sum_mul]
      _ ≤ (∑ a, D a) * (densityGaussMass Λ n c r + 1) :=
        mul_le_mul_of_nonneg_left hj (Finset.sum_nonneg fun a _ => hD a)
  · exact isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun j => crossRadiusH_nonneg G c m η j r)

/-- Tangent data for every tangent diagonal after a tail shift depending on the diagonal. -/
def ShiftTangent {Λ : Lattice} {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys) : Prop :=
  ∀ {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}, G.TangentDiagonal c ℓ r j →
    ∃ N : ℕ, TangentData (fun i => G.tangentColumn c r j (i + N)) ℓ

/-- Data version: KHT and slot harmonicity give the normalized Gram limit at the tangent degree. -/
theorem kht_crossRadiusH_div_limit_data {Λ : Lattice} {M : NeutralMotif Λ}
    {G : GroundSequence M} {n : Cell → ℝ} {m : ℕ} {η : ℝ → ℝ}
    (K : KHTPackage.{0, 0, 0}) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) {c₀ : Phys} {a : ℝ} (ha : 0 < a)
    (hsep : ChartSeparated M c₀ a) (hanc : G.Anchored c₀ (a / 96))
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioi 0)
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (hd : G.TangentDiagonal c₀ ℓ r j) (hℓ : ℓ = (m : ℝ))
    (hdata : TangentData (fun i => G.tangentColumn c₀ r j i) ℓ)
    (hmass : Tendsto (fun i => G.mass c₀ (j i) (r i) / densityGaussMass Λ n c₀ (r i))
      atTop (𝓝 1)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k => G.crossRadiusH c₀ m η (j (σ k)) (r (σ k)) /
        crossRadiusLimitA Λ n c₀ m (r (σ k))) atTop (𝓝 (crossRadiusTangentConstant m η)) := by
  obtain ⟨σ, hσ, Λf, hform, lim⟩ := K.exists_tangent_limit (H := ↥G.ColumnHilbert)
    (F := fun i => G.tangentColumn c₀ r j i) (ℓ := ℓ) hdata
  have harm := slot_harmonic_harm hmom hH hT ha hsep hanc hd hσ lim
  obtain ⟨m', hℓm, hpoly, hharm, -, hgauss⟩ :=
    K.scalar_harmonic_tangent (H := ↥G.ColumnHilbert)
    (F := fun i => G.tangentColumn c₀ r j i) (ℓ := ℓ)
    hdata hσ hform lim harm tiiMollifier
  have hmm : m' = m := by exact_mod_cast (hℓm.symm.trans hℓ)
  subst m'
  have spec := K.tangentKernel_spec hform harm tiiMollifier
  have htest : ∀ b, IsTest (crossRadiusTest m η b) := fun b =>
    crossRadiusTest_isTest_aux hη hηc hηs m b
  have htrace := TangentPhysical.sum_tangentForm_crossRadiusTest_re Λf tiiMollifier η
    hpoly hharm spec.1 spec.2.1 spec.2.2.2.2.2 hgauss htest
  have hnorm := tendsto_normalized_crossRadiusH_of_limit (n := n) hd lim htest htrace
  exact ⟨σ, hσ, tendsto_crossRadiusH_div_limit_of_limit hd hn hσ hmass hnorm⟩


/-- The same limit from tangent data after a tail shift. -/
theorem kht_crossRadiusH_div_limit {Λ : Lattice} {M : NeutralMotif Λ}
    {G : GroundSequence M} {n : Cell → ℝ} {m : ℕ} {η : ℝ → ℝ}
    (K : KHTPackage.{0, 0, 0}) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) {c₀ : Phys} {a : ℝ} (ha : 0 < a)
    (hsep : ChartSeparated M c₀ a) (hanc : G.Anchored c₀ (a / 96))
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioi 0)
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (hd : G.TangentDiagonal c₀ ℓ r j) (hℓ : ℓ = (m : ℝ))
    (hTangent : ShiftTangent G c₀)
    (hmass : Tendsto (fun i => G.mass c₀ (j i) (r i) / densityGaussMass Λ n c₀ (r i))
      atTop (𝓝 1)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k => G.crossRadiusH c₀ m η (j (σ k)) (r (σ k)) /
        crossRadiusLimitA Λ n c₀ m (r (σ k))) atTop (𝓝 (crossRadiusTangentConstant m η)) := by
  obtain ⟨N, hN⟩ := hTangent hd
  have hd' := tangentDiagonal_shift hd N
  have hmass' : Tendsto (fun i => G.mass c₀ (j (i + N)) (r (i + N)) /
      densityGaussMass Λ n c₀ (r (i + N))) atTop (𝓝 1) :=
    hmass.comp (tendsto_add_atTop_nat N)
  obtain ⟨σ, hσ, hlim⟩ := kht_crossRadiusH_div_limit_data K hmom hH hT ha hsep hanc hη hηc hηs hn
    (r := fun i => r (i + N)) (j := fun i => j (i + N)) hd' hℓ hN hmass'
  exact ⟨fun k => σ k + N, fun a b h => Nat.add_lt_add_right (hσ h) N, hlim⟩

/-- The selected fixed-radius extremal ratios have a subsequence with the KHT trace limit. -/
theorem exists_extremal_ratio_subseq {Λ : Lattice} {M : NeutralMotif Λ}
    {G : GroundSequence M} {n : Cell → ℝ} (K : KHTPackage.{0, 0, 0})
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a)
    (hanc : G.Anchored c (a / 96)) {m : ℕ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioi 0)
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ))
    (hℓm : ℓ = (m : ℝ)) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0))
    (L : ℝ → ℝ)
    (hselect : ∀ i, ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun k => G.crossRadiusH c m η (q k) (r i)) atTop (𝓝 (L (r i))))
    (hTangent : ShiftTangent G c) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k => L (r (σ k)) / crossRadiusLimitA Λ n c m (r (σ k))) atTop
        (𝓝 (crossRadiusTangentConstant m η)) := by
  obtain ⟨j, hd, hmass, happrox⟩ := exists_tangentDiagonal_extremal G hn c hℓ hr hr0 L hselect
  obtain ⟨σ, hσ, hlim⟩ := kht_crossRadiusH_div_limit K hmom hH hT ha hsep hanc
    hη hηc hηs hn hd hℓm hTangent hmass
  have hsmall : ∀ k, ‖L (r (σ k)) / crossRadiusLimitA Λ n c m (r (σ k)) -
      G.crossRadiusH c m η (j (σ k)) (r (σ k)) / crossRadiusLimitA Λ n c m (r (σ k))‖ ≤
        1 / ((k : ℝ) + 1) := by
    intro k
    have h := (happrox (σ k)).le
    rw [Real.dist_eq] at h
    calc
      _ ≤ 1 / ((σ k : ℝ) + 1) := by
        simpa only [Real.norm_eq_abs, abs_sub_comm] using h
      _ ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (StrictMono.le_apply hσ) 1)
  have herr : Tendsto (fun k => L (r (σ k)) / crossRadiusLimitA Λ n c m (r (σ k)) -
      G.crossRadiusH c m η (j (σ k)) (r (σ k)) / crossRadiusLimitA Λ n c m (r (σ k)))
      atTop (𝓝 0) := squeeze_zero_norm' (Eventually.of_forall hsmall)
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hadd := hlim.add herr
  rw [add_zero] at hadd
  exact ⟨σ, hσ, hadd.congr fun k => by ring⟩

/-- The selected fixed-radius extremal ratios have the KHT trace limit. -/
theorem extremal_ratio_tendsto {Λ : Lattice} {M : NeutralMotif Λ}
    {G : GroundSequence M} {n : Cell → ℝ} (K : KHTPackage.{0, 0, 0})
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a)
    (hanc : G.Anchored c (a / 96)) {m : ℕ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioi 0)
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ))
    (hℓm : ℓ = (m : ℝ)) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0))
    (L : ℝ → ℝ)
    (hselect : ∀ i, ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun k => G.crossRadiusH c m η (q k) (r i)) atTop (𝓝 (L (r i))))
    (hTangent : ShiftTangent G c) :
    Tendsto (fun i => L (r i) / crossRadiusLimitA Λ n c m (r i)) atTop
      (𝓝 (crossRadiusTangentConstant m η)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hbad
  push Not at hbad
  have hex : ∀ N, ∃ q > N, ε ≤ dist (L (r q) / crossRadiusLimitA Λ n c m (r q))
      (crossRadiusTangentConstant m η) := by
    intro N
    obtain ⟨q, hq, hdist⟩ := hbad (N + 1)
    exact ⟨q, (Nat.lt_succ_self N).trans_le hq, hdist⟩
  obtain ⟨φ, hφ, hφbound⟩ := Nat.exists_strictMono_subsequence hex
  let rφ : ℕ → ℝ := fun i => r (φ i)
  have hrφ : ∀ i, 0 < rφ i := fun i => hr (φ i)
  have hr0φ : Tendsto rφ atTop (𝓝 0) := hr0.comp hφ.tendsto_atTop
  have hselectφ : ∀ i, ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun k => G.crossRadiusH c m η (q k) (rφ i)) atTop (𝓝 (L (rφ i))) :=
    fun i => hselect (φ i)
  obtain ⟨σ, hσ, hlim⟩ := exists_extremal_ratio_subseq K hmom hH hT ha hsep hanc
    hη hηc hηs hn hℓ hℓm hrφ hr0φ L hselectφ hTangent
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  exact (not_lt_of_ge (hφbound (σ N))) (hN N le_rfl)

/-- Sequential assembly of an arbitrary fixed-radius extremal selection. -/
theorem extremal_ratio_filter {Λ : Lattice} {M : NeutralMotif Λ}
    {G : GroundSequence M} {n : Cell → ℝ} (K : KHTPackage.{0, 0, 0})
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a)
    (hanc : G.Anchored c (a / 96)) {m : ℕ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioi 0)
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ))
    (hℓm : ℓ = (m : ℝ)) (L : ℝ → ℝ)
    (hselect : ∀ r, 0 < r → ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun k => G.crossRadiusH c m η (q k) r) atTop (𝓝 (L r)))
    (hTangent : ShiftTangent G c) :
    Tendsto (fun r => L r / crossRadiusLimitA Λ n c m r) (𝓝[>] 0)
      (𝓝 (crossRadiusTangentConstant m η)) := by
  apply Filter.tendsto_of_seq_tendsto
  intro r hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually self_mem_nhdsWithin)
  let r' : ℕ → ℝ := fun i => r (i + N)
  have hr' : ∀ i, 0 < r' i := fun i => hN (i + N) (Nat.le_add_left N i)
  have hr0' : Tendsto r' atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.1 hr).1.comp (tendsto_add_atTop_nat N)
  have hselect' : ∀ i, ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun k => G.crossRadiusH c m η (q k) (r' i)) atTop (𝓝 (L (r' i))) :=
    fun i => hselect (r' i) (hr' i)
  have htail := extremal_ratio_tendsto K hmom hH hT ha hsep hanc hη hηc hηs hn hℓ hℓm
    hr' hr0' L hselect' hTangent
  have hfull := (tendsto_add_atTop_iff_nat N
    (f := fun i => L (r i) / crossRadiusLimitA Λ n c m (r i))).mp htail
  simpa only [Function.comp_def, r'] using hfull

/-- The fixed-radius limsup Gram ratio tends to the trace constant at zero. -/
theorem limsup_crossRadiusH_ratio {Λ : Lattice} {M : NeutralMotif Λ}
    {G : GroundSequence M} {n : Cell → ℝ} (K : KHTPackage.{0, 0, 0})
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a)
    (hanc : G.Anchored c (a / 96)) {m : ℕ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioi 0)
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ))
    (hℓm : ℓ = (m : ℝ))
    (hbound : ∀ r, 0 < r →
      IsBoundedUnder (· ≤ ·) atTop (fun j => G.crossRadiusH c m η j r) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun j => G.crossRadiusH c m η j r))
    (hTangent : ShiftTangent G c) :
    Tendsto (fun r => limsup (fun j => G.crossRadiusH c m η j r) atTop /
      crossRadiusLimitA Λ n c m r) (𝓝[>] 0) (𝓝 (crossRadiusTangentConstant m η)) := by
  apply extremal_ratio_filter K hmom hH hT ha hsep hanc hη hηc hηs hn hℓ hℓm _ _ hTangent
  intro r hr
  obtain ⟨q, hlim, hq⟩ := exists_seq_tendsto_limsup
    (hbound r hr).2.isCoboundedUnder_le (hbound r hr).1
  exact ⟨q, hq, by simpa only [Function.comp_def] using hlim⟩

/-- The fixed-radius liminf Gram ratio tends to the trace constant at zero. -/
theorem liminf_crossRadiusH_ratio {Λ : Lattice} {M : NeutralMotif Λ}
    {G : GroundSequence M} {n : Cell → ℝ} (K : KHTPackage.{0, 0, 0})
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a)
    (hanc : G.Anchored c (a / 96)) {m : ℕ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ioi 0)
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ))
    (hℓm : ℓ = (m : ℝ))
    (hbound : ∀ r, 0 < r →
      IsBoundedUnder (· ≤ ·) atTop (fun j => G.crossRadiusH c m η j r) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun j => G.crossRadiusH c m η j r))
    (hTangent : ShiftTangent G c) :
    Tendsto (fun r => liminf (fun j => G.crossRadiusH c m η j r) atTop /
      crossRadiusLimitA Λ n c m r) (𝓝[>] 0) (𝓝 (crossRadiusTangentConstant m η)) := by
  apply extremal_ratio_filter K hmom hH hT ha hsep hanc hη hηc hηs hn hℓ hℓm _ _ hTangent
  intro r hr
  obtain ⟨q, hlim, hq⟩ := exists_seq_tendsto_liminf
    (hbound r hr).1.isCoboundedUnder_ge (hbound r hr).2
  exact ⟨q, hq, by simpa only [Function.comp_def] using hlim⟩

/-- The physical producer of Consequence (T-ii), with the degree supplied by KHT Target D. -/
theorem exists_tiiLimit_of_shift {Λ : Lattice} {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (P : CrossRadiusPremises G n c ρ K m η) (hkht : KHTPackage.{0, 0, 0})
    (hTangent : ShiftTangent G c) :
    ∃ m' : ℕ, TangentTraceLimit G n c m' η := by
  obtain ⟨r₁, r₂, hprof⟩ := P.profile
  have hη := hprof.smooth
  have hηc := crossRadiusProfile_compact hprof
  have hηs := crossRadiusProfile_support_pos hprof
  obtain ⟨ℓ, -, hℓ, hdiag⟩ := exists_tangentDiagonal M P.countMoment P.uniformH2
    P.uniformTagKinetic c ρ P.separation_pos P.separated G P.anchored n P.density_limit
  let r : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hr : ∀ i, 0 < r i := fun i => by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j₀, hd₀⟩ := hdiag r hr hr0
  obtain ⟨N, hN⟩ := hTangent hd₀
  have hd := tangentDiagonal_shift hd₀ N
  obtain ⟨σ, hσ, Λf, hform, lim⟩ := hkht.exists_tangent_limit (H := ↥G.ColumnHilbert)
    (F := fun i => G.tangentColumn c (fun i => r (i + N)) (fun i => j₀ (i + N)) i) (ℓ := ℓ) hN
  have harm := slot_harmonic_harm P.countMoment P.uniformH2 P.uniformTagKinetic
    P.separation_pos P.separated P.anchored hd hσ lim
  obtain ⟨m', hℓm, -⟩ := hkht.scalar_harmonic_tangent (H := ↥G.ColumnHilbert)
    (F := fun i => G.tangentColumn c (fun i => r (i + N)) (fun i => j₀ (i + N)) i) (ℓ := ℓ)
    hN hσ hform lim harm tiiMollifier
  refine ⟨m', {
    fixedRadius_bounded := fun r hr => crossRadiusH_bounded P.density_limit c hη hηc hηs hr
    limsup_ratio := limsup_crossRadiusH_ratio hkht P.countMoment P.uniformH2
      P.uniformTagKinetic P.separation_pos P.separated P.anchored hη hηc hηs P.density_limit
      hℓ hℓm (fun r hr => crossRadiusH_bounded P.density_limit c hη hηc hηs hr) hTangent
    liminf_ratio := liminf_crossRadiusH_ratio hkht P.countMoment P.uniformH2
      P.uniformTagKinetic P.separation_pos P.separated P.anchored hη hηc hηs P.density_limit
      hℓ hℓm (fun r hr => crossRadiusH_bounded P.density_limit c hη hηc hηs hr) hTangent
    frequency_degree := by simpa only [hℓm] using hℓ }⟩


/-- Unconditional physical producer of Consequence (T-ii): the tangent data comes from the
physical column. -/
theorem exists_tiiLimit_physical {Λ : Lattice} {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (P : CrossRadiusPremises G n c ρ K m η) (hkht : KHTPackage.{0, 0, 0}) :
    ∃ m' : ℕ, TangentTraceLimit G n c m' η :=
  exists_tiiLimit_of_shift P hkht fun hd =>
    tangentColumn_tangentData P.countMoment P.uniformH2 P.uniformTagKinetic
      P.separation_pos P.separated P.anchored hd

/-- The physical producer of Consequence (T-ii) under the cross-radius premises alone: the
harmonic-tangent package and the tangent data are both proved. -/
theorem exists_tiiLimit_unconditional {Λ : Lattice} {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (P : CrossRadiusPremises G n c ρ K m η) :
    ∃ m' : ℕ, TangentTraceLimit G n c m' η :=
  exists_tiiLimit_physical P KHTInterface.khtPackage

end ThermalCrystals.Ground
