module

public import ThermalCrystals.Ground.BallCover
public import ThermalCrystals.Ground.TransportedFieldDivergence

/-!
# The energy of smeared charges moved by a flow

Let a flow act in a ball of radius `R` about `c`, with `ε = exp(K|t|) - 1 ≤ 1`. If the electrons
move with the flow for the time `t`, their energy changes by at most `C ε F + C ε √(F Q) + C ε²
Q`, where `F` is the field energy in the ball of radius `R + a`, `Q` the integral of the squared
number of electrons within `r` of a point of this ball, and `C` depends on the smearing density
only.

The transported field plus `4π` times the correction field has the divergence of the moved
charges, so by the minimum-field principle `(8π)⁻¹` times its squared norm bounds the new energy.
Outside the ball of radius `R + a` it equals the original field.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-! ## Scalar and measure-theoretic lemmas -/

/-- Cauchy–Schwarz for real functions: `∫ f g ≤ sqrt (∫ f²) sqrt (∫ g²)`. -/
private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure Phys} {f g : Phys → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ x, f x ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∫ x, g x ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∫ x, f x * g x ∂μ := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hC]
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact integral_nonneg fun x => sq_nonneg _
  have hquad : ∀ s : ℝ, 0 ≤ B * (s * s) + -(2 * C) * s + A := by
    intro s
    have h0 : 0 ≤ ∫ x, (f x - s * g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h1 : ∫ x, (f x - s * g x) ^ 2 ∂μ = A - 2 * s * C + s ^ 2 * B := by
      have e : (fun x => (f x - s * g x) ^ 2) = fun x =>
          f x ^ 2 - 2 * s * (f x * g x) + s ^ 2 * g x ^ 2 := by
        funext x
        ring
      have hi1 : Integrable (fun x => 2 * s * (f x * g x)) μ := hfg.const_mul _
      have hi2 : Integrable (fun x => f x ^ 2 - 2 * s * (f x * g x)) μ := hf.sub hi1
      have hi3 : Integrable (fun x => s ^ 2 * g x ^ 2) μ := hg.const_mul _
      rw [e, integral_add hi2 hi3, integral_sub hf hi1, integral_const_mul, integral_const_mul,
        ← hA, ← hB, ← hC]
    rw [h1] at h0
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hC2 : C ^ 2 ≤ A * B := by nlinarith
  calc C ≤ |C| := le_abs_self C
    _ ≤ Real.sqrt (A * B) := Real.abs_le_sqrt hC2
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA0 B

/-- An integral over a centred ball of displacements is the integral over the ball about `c`. -/
private lemma setIntegral_closedBall_add (f : Phys → ℝ) (c : Phys) (ρ : ℝ) :
    ∫ u in closedBall (0 : Phys) ρ, f (c + u) = ∫ x in closedBall c ρ, f x := by
  have h := (measurePreserving_add_left (volume : Measure Phys) c).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft c).measurableEmbedding f (closedBall c ρ)
  have hpre : (fun u => c + u) ⁻¹' closedBall c ρ = closedBall (0 : Phys) ρ := by
    ext u
    simp [mem_closedBall, dist_eq_norm]
  rwa [hpre] at h

/-! ## The energy of the trial field -/

section Energy

variable {n : ℕ} {v : Phys → Phys} {φ : ℝ → Phys → Phys} {K K₂ : ℝ} {c : Phys} {R a : ℝ}
  {η : NeutralSmear} {S : Lattice} {G : Cell → ℝ}

/-- The field energy in a centred ball of displacements is the energy of the lifted field in the
ball about `c`. -/
private lemma localFieldEnergy_eq_ball (hG : IsPeriodicGreen S G) (η : NeutralSmear) (c : Phys)
    (ρ : ℝ) (q : Fin n → Cell × Fin 2) :
    localFieldEnergy S G η c (closedBall 0 ρ) q =
      ∫ x in closedBall c ρ, ‖S.lift (neutralField S G η (electronCharges q)) x‖ ^ 2 := by
  rw [localFieldEnergy_eq_field S G hG η c _ n q]
  exact setIntegral_closedBall_add
    (fun x => ‖S.lift (neutralField S G η (electronCharges q)) x‖ ^ 2) c ρ

/-- **The energy of the trial field.** The transported field equals the original field outside the
ball of radius `R + a`, and its energy inside grows by at most the factor `(1 + ε)²`. The mixed
term is bounded by the Cauchy–Schwarz inequality on the ball, where the correction field is
supported. -/
theorem trialField_energy (hη : GreenSmear a η.profile) (hG : IsPeriodicGreen S G)
    (h : LocalFlow c R K K₂ v φ) (hR : 0 ≤ R) (hfit : ChartFits S (R + a)) (t : ℝ)
    (q : Fin n → Cell × Fin 2) :
    ∫ θ, ‖trialField S G η c v φ t q θ‖ ^ 2 ∂cellMeasure S ≤
      (∫ θ, ‖neutralField S G η (electronCharges q) θ‖ ^ 2 ∂cellMeasure S) +
      ((1 + distortion K t) ^ 2 - 1) * localFieldEnergy S G η c (closedBall 0 (R + a)) q +
      8 * Real.pi * (1 + distortion K t) *
        Real.sqrt (localFieldEnergy S G η c (closedBall 0 (R + a)) q) *
        Real.sqrt (∫ y, ‖smearCorrection η.profile v φ t
          (fun i => chartPoint S c (q i).1) y‖ ^ 2) +
      16 * Real.pi ^ 2 * ∫ y, ‖smearCorrection η.profile v φ t
        (fun i => chartPoint S c (q i).1) y‖ ^ 2 := by
  have ha := hη.radius_pos
  have hv := h.isField
  have hφ := h.isFlow
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set Phys, Ω = hardyChartRegion S (centredChart S c) := ⟨_, rfl⟩
  have hΩm : MeasurableSet Ω := by
    rw [hΩ]
    exact measurableSet_chartRegion S c
  have hBΩ : closedBall c (R + a) ⊆ Ω := by
    rw [hΩ]
    exact (closedBall_subset_closedBall (by linarith)).trans
      (closedBall_subset_chartRegion hfit c)
  obtain ⟨E, hEdef⟩ : ∃ E : Phys → Phys,
      E = S.lift (neutralField S G η (electronCharges q)) := ⟨_, rfl⟩
  have hE : Continuous E := by
    rw [hEdef]
    exact continuous_lift_neutralField S hG η _
  obtain ⟨p, hpdef⟩ : ∃ p : Phys → Phys,
      p = smearCorrection η.profile v φ t (fun i => chartPoint S c (q i).1) := ⟨_, rfl⟩
  have hp : Continuous p := by
    rw [hpdef]
    exact smearCorrection_continuous hη h t _
  have hp0 : ∀ y, y ∉ closedBall c (R + a) → p y = 0 := fun y hy => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    rw [hpdef]
    exact smearCorrection_eq_zero hη h t _ hy.le
  obtain ⟨W, hWdef⟩ : ∃ W : Phys → Phys, W = piolaTransform φ t E := ⟨_, rfl⟩
  have hW : Continuous W := by
    rw [hWdef]
    exact piolaTransform_continuous hv hφ t hE
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = distortion K t := ⟨_, rfl⟩
  have hε1 : 0 < 1 + ε := by
    rw [hε, distortion]
    have := Real.exp_pos (K * |t|)
    linarith
  -- the statement on the fundamental region about `c`
  have hT : ∫ θ, ‖trialField S G η c v φ t q θ‖ ^ 2 ∂cellMeasure S =
      ∫ x in Ω, ‖W x + (4 * Real.pi) • p x‖ ^ 2 := by
    rw [hΩ, hWdef, hEdef, hpdef]
    exact integral_comp_chartPoint S c (f := fun x => ‖trialFieldChart S G η c v φ t q x‖ ^ 2)
      ((trialFieldChart_continuous hη hG h t q).norm.pow 2)
  have hE0 : ∫ θ, ‖neutralField S G η (electronCharges q) θ‖ ^ 2 ∂cellMeasure S =
      ∫ x in Ω, ‖E x‖ ^ 2 := by
    rw [hΩ, ← integral_comp_chartPoint S c (f := fun x => ‖E x‖ ^ 2) (hE.norm.pow 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    rw [hEdef]
    change _ = ‖neutralField S G η (electronCharges q) (reducePosition S (chartPoint S c θ))‖ ^ 2
    rw [reducePosition_chartPoint]
  have hF : localFieldEnergy S G η c (closedBall 0 (R + a)) q =
      ∫ x in closedBall c (R + a), ‖E x‖ ^ 2 := by
    rw [hEdef]
    exact localFieldEnergy_eq_ball hG η c (R + a) q
  rw [hT, hE0, hF, ← hpdef, ← hε]
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = ∫ x in closedBall c (R + a), ‖E x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = ∫ y, ‖p y‖ ^ 2 := ⟨_, rfl⟩
  rw [← hFdef, ← hPdef]
  have iΩ : ∀ {f : Phys → ℝ}, Continuous f → IntegrableOn f Ω := fun hf => by
    rw [hΩ]
    exact integrableOn_chartRegion S _ hf
  have iB : ∀ {f : Phys → ℝ}, Continuous f → IntegrableOn f (closedBall c (R + a)) := fun hf =>
    hf.continuousOn.integrableOn_compact (isCompact_closedBall c (R + a))
  -- expansion of the square
  have hstepa : ∫ x in Ω, ‖W x + (4 * Real.pi) • p x‖ ^ 2 ≤
      (∫ x in Ω, ‖W x‖ ^ 2) + 8 * Real.pi * (∫ x in Ω, ‖W x‖ * ‖p x‖) +
        16 * Real.pi ^ 2 * ∫ x in Ω, ‖p x‖ ^ 2 := by
    have i1 : IntegrableOn (fun x => ‖W x‖ ^ 2) Ω := iΩ (hW.norm.pow 2)
    have i2 : IntegrableOn (fun x => 8 * Real.pi * (‖W x‖ * ‖p x‖)) Ω :=
      iΩ (continuous_const.mul (hW.norm.mul hp.norm))
    have i12 : IntegrableOn (fun x => ‖W x‖ ^ 2 + 8 * Real.pi * (‖W x‖ * ‖p x‖)) Ω := i1.add i2
    have i3 : IntegrableOn (fun x => 16 * Real.pi ^ 2 * ‖p x‖ ^ 2) Ω :=
      iΩ (continuous_const.mul (hp.norm.pow 2))
    have hrhs : (∫ x in Ω, ‖W x‖ ^ 2) + 8 * Real.pi * (∫ x in Ω, ‖W x‖ * ‖p x‖) +
        16 * Real.pi ^ 2 * ∫ x in Ω, ‖p x‖ ^ 2 =
        ∫ x in Ω, (‖W x‖ ^ 2 + 8 * Real.pi * (‖W x‖ * ‖p x‖) +
          16 * Real.pi ^ 2 * ‖p x‖ ^ 2) := by
      rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
    have hWp : Continuous fun x => W x + (4 * Real.pi) • p x :=
      hW.add (hp.const_smul (4 * Real.pi))
    have i0 : IntegrableOn (fun x => ‖W x + (4 * Real.pi) • p x‖ ^ 2) Ω := iΩ (hWp.norm.pow 2)
    rw [hrhs]
    refine setIntegral_mono_on i0 (i12.add i3) hΩm fun x _ => ?_
    have h1 : ‖W x + (4 * Real.pi) • p x‖ ≤ ‖W x‖ + 4 * Real.pi * ‖p x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ‖W x + (4 * Real.pi) • p x‖ ^ 2 ≤ (‖W x‖ + 4 * Real.pi * ‖p x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖W x‖ ^ 2 + 8 * Real.pi * (‖W x‖ * ‖p x‖) + 16 * Real.pi ^ 2 * ‖p x‖ ^ 2 := by ring
  -- the correction field lives in the ball
  have hzp : ∀ x, x ∉ closedBall c (R + a) → ‖p x‖ ^ 2 = 0 := fun x hx => by
    rw [hp0 x hx, norm_zero]
    norm_num
  have hstepb : ∫ x in Ω, ‖p x‖ ^ 2 = P := by
    rw [hPdef]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzp x fun hB => hx (hBΩ hB)
  have hPB : ∫ x in closedBall c (R + a), ‖p x‖ ^ 2 = P := by
    rw [hPdef]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hzp
  -- the energy of the transported field on the ball of radius `R + a`
  have hD8 := (piola_energy h t hE).2 (R + a) (by linarith)
  rw [← hWdef, ← hε, ← hFdef] at hD8
  -- the mixed term
  have hstepc : ∫ x in Ω, ‖W x‖ * ‖p x‖ ≤ (1 + ε) * Real.sqrt F * Real.sqrt P := by
    have hz : ∀ x, x ∉ closedBall c (R + a) → ‖W x‖ * ‖p x‖ = 0 := fun x hx => by
      rw [hp0 x hx, norm_zero, mul_zero]
    have e1 : ∫ x in Ω, ‖W x‖ * ‖p x‖ = ∫ x in closedBall c (R + a), ‖W x‖ * ‖p x‖ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hz x fun hB => hx (hBΩ hB)]
    have hcs := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (closedBall c (R + a)))
      (f := fun x => ‖W x‖) (g := fun x => ‖p x‖) (iB (hW.norm.pow 2)) (iB (hp.norm.pow 2))
      (iB (hW.norm.mul hp.norm))
    rw [e1]
    refine hcs.trans ?_
    rw [hPB]
    have h2 : Real.sqrt (∫ x in closedBall c (R + a), ‖W x‖ ^ 2) ≤ (1 + ε) * Real.sqrt F := by
      calc Real.sqrt (∫ x in closedBall c (R + a), ‖W x‖ ^ 2)
          ≤ Real.sqrt ((1 + ε) ^ 2 * F) := Real.sqrt_le_sqrt hD8
        _ = (1 + ε) * Real.sqrt F := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε1.le]
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  -- the transported field
  have hstepd : ∫ x in Ω, ‖W x‖ ^ 2 ≤ (∫ x in Ω, ‖E x‖ ^ 2) + ((1 + ε) ^ 2 - 1) * F := by
    have iW : IntegrableOn (fun x => ‖W x‖ ^ 2) Ω := iΩ (hW.norm.pow 2)
    have iE : IntegrableOn (fun x => ‖E x‖ ^ 2) Ω := iΩ (hE.norm.pow 2)
    have hd1 := setIntegral_sdiff measurableSet_closedBall iW hBΩ
    have hd2 := setIntegral_sdiff measurableSet_closedBall iE hBΩ
    have hd3 : ∫ x in Ω \ closedBall c (R + a), ‖W x‖ ^ 2 =
        ∫ x in Ω \ closedBall c (R + a), ‖E x‖ ^ 2 :=
      setIntegral_congr_fun (hΩm.diff measurableSet_closedBall) fun x hx => by
        have hx2 : R ≤ ‖x - c‖ := by
          have hx3 := hx.2
          rw [mem_closedBall, dist_eq_norm, not_le] at hx3
          linarith
        change ‖W x‖ ^ 2 = ‖E x‖ ^ 2
        rw [hWdef, (piola_energy h t hE).1 x hx2]
    rw [hd3, hd2, ← hFdef] at hd1
    linarith
  have h8 : 0 ≤ 8 * Real.pi := by positivity
  have hc8 := mul_le_mul_of_nonneg_left hstepc h8
  rw [hstepb] at hstepa
  linarith

end Energy

/-! ## Counts in space and on the torus -/

section Counts

variable {n : ℕ}

/-- The number of electrons in the image of a ball is a measurable function of the centre of the
ball. -/
lemma measurable_electronCount_center (S : Lattice) (r : ℝ) (q : Fin n → Cell × Fin 2) :
    Measurable fun x : Phys => electronCount (torusBall S x r) q := by
  have he : (fun x : Phys => electronCount (torusBall S x r) q) = fun x =>
      ∑ i, (torusBall S 0 r).indicator (fun _ => (1 : ℝ)) ((q i).1 - reducePosition S x) := by
    funext x
    rw [electronCount_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (q i).1 ∈ torusBall S x r
    · rw [indicator_of_mem hi, indicator_of_mem ((LocalEnergy.mem_radialCoreBall_iff_sub S x r _).mp hi)]
    · rw [indicator_of_notMem hi,
        indicator_of_notMem fun h' => hi ((LocalEnergy.mem_radialCoreBall_iff_sub S x r _).mpr h')]
  rw [he]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator (measurableSet_radialCoreBall S 0 r)).comp
      (measurable_const.sub (measurable_reducePosition S))

/-- The integral of the squared count of the representatives near `c` is at most that of the count
on the torus. -/
private lemma ballCount_sq_le_localCountSq (S : Lattice) (c : Phys) (ρ r : ℝ)
    (q : Fin n → Cell × Fin 2) :
    ∫ x in closedBall c ρ, ballCount (fun i => chartPoint S c (q i).1) x r ^ 2 ≤
      localCountSq S c (closedBall 0 ρ) r q := by
  have hfin : volume (closedBall c ρ) ≠ ⊤ := (isCompact_closedBall c ρ).measure_lt_top.ne
  have i1 : IntegrableOn (fun x => ballCount (fun i => chartPoint S c (q i).1) x r ^ 2)
      (closedBall c ρ) := by
    refine Measure.integrableOn_of_bounded (M := (n : ℝ) ^ 2) hfin
      ((measurable_ballCount _ r).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (ballCount_nonneg _ x r) (ballCount_le_card _ x r) 2
  have i2 : IntegrableOn (fun x => electronCount (torusBall S x r) q ^ 2)
      (closedBall c ρ) := by
    refine Measure.integrableOn_of_bounded (M := (n : ℝ) ^ 2) hfin
      ((measurable_electronCount_center S r q).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (electronCount_nonneg _ q) (electronCount_le_card _ q) 2
  rw [localCountSq, setIntegral_closedBall_add
    (fun x => electronCount (torusBall S x r) q ^ 2) c ρ]
  exact setIntegral_mono_on i1 i2 measurableSet_closedBall fun x _ =>
    pow_le_pow_left₀ (ballCount_nonneg _ x r) (ballCount_le_electronCount S c x r n q) 2

end Counts

/-! ## The change of the energy -/

/-- **The energy of smeared charges moved by a flow**, for every configuration. With `ε =
exp(K|t|) - 1 ≤ 1`, `O` the ball of radius `R + a` about `c` and `r ≥ a exp(K|t|)` the energy
changes by at most `C ε F_O + C ε sqrt(F_O Q_O) + C ε² Q_O`, with `C` depending on the smearing
density only. -/
theorem transportedField_comparison (a : ℝ) (η : NeutralSmear) (hη : GreenSmear a η.profile) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : Lattice) (G : Cell → ℝ), IsPeriodicGreen S G →
    ∀ (c : Phys) (R K K₂ : ℝ) (v : Phys → Phys) (φ : ℝ → Phys → Phys),
    LocalFlow c R K K₂ v φ → 0 ≤ R → ChartFits S (R + a) →
    ∀ (t r : ℝ), distortion K t ≤ 1 → a * Real.exp (K * |t|) ≤ r →
    ∀ (n : ℕ) (q : Fin n → Cell × Fin 2),
      smearEnergy S G η (configPush S c (φ t) q) - smearEnergy S G η q ≤
        C * distortion K t * localFieldEnergy S G η c (closedBall 0 (R + a)) q +
        C * distortion K t * Real.sqrt (localFieldEnergy S G η c (closedBall 0 (R + a)) q *
          localCountSq S c (closedBall 0 (R + a)) r q) +
        C * distortion K t ^ 2 * localCountSq S c (closedBall 0 (R + a)) r q := by
  have ha := hη.radius_pos
  obtain ⟨B, hB⟩ := η.compact.exists_bound_of_continuous η.smooth.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hBη : ∀ x, η.profile x ≤ B := fun x => (Real.le_norm_self _).trans (hB x)
  have hpi := Real.pi_pos
  have haB : 0 ≤ a * B := mul_nonneg ha.le hB0
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 3 / (8 * Real.pi) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 4 * (a * B) := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = 4 * Real.pi * (a * B) ^ 2 := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hc₂0 : 0 ≤ c₂ := by
    rw [hc₂]
    positivity
  have hc₃0 : 0 ≤ c₃ := by
    rw [hc₃]
    positivity
  refine ⟨c₁ + c₂ + c₃, by linarith, ?_⟩
  intro S G hG c R K K₂ v φ h hR hfit t r ht hr n q
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = distortion K t := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hε, distortion]
    have := Real.one_le_exp (mul_nonneg h.isField.nonneg (abs_nonneg t))
    linarith
  have hε1 : ε ≤ 1 := by
    rw [hε]
    exact ht
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = localFieldEnergy S G η c (closedBall 0 (R + a)) q := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = localCountSq S c (closedBall 0 (R + a)) r q := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∫ y, ‖smearCorrection η.profile v φ t
      (fun i => chartPoint S c (q i).1) y‖ ^ 2 := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by
    rw [hF, localFieldEnergy_eq]
    exact integral_nonneg fun _ => sq_nonneg _
  have hQ0 : 0 ≤ Q := by
    rw [hQ, localCountSq]
    exact integral_nonneg fun _ => sq_nonneg _
  -- the correction field against the squared count
  have hPQ : P ≤ 2 * (a * B) ^ 2 * ε ^ 2 * Q := by
    rw [hP, hε, hQ]
    exact (smearCorrection_bound hη hBη h ht hr (fun i => chartPoint S c (q i).1)).trans
      (mul_le_mul_of_nonneg_left (ballCount_sq_le_localCountSq S c (R + a) r q) (by positivity))
  -- the minimum-field principle with the trial field, then its energy
  obtain ⟨hmem, hdiv⟩ := trialField_admissible hη hG h hR hfit t q
  have hB3 := smearEnergy_le S G hG η n (configPush S c (φ t) q) _ hmem hdiv
  have hD11 := trialField_energy hη hG h hR hfit t q
  rw [← hF, ← hP, ← hε] at hD11
  have hmain : smearEnergy S G η (configPush S c (φ t) q) - smearEnergy S G η q ≤
      (8 * Real.pi)⁻¹ * (((1 + ε) ^ 2 - 1) * F) +
        (8 * Real.pi)⁻¹ * (8 * Real.pi * (1 + ε) * Real.sqrt F * Real.sqrt P) +
        (8 * Real.pi)⁻¹ * (16 * Real.pi ^ 2 * P) := by
    have h1 : smearEnergy S G η q = (8 * Real.pi)⁻¹ *
        ∫ θ, ‖neutralField S G η (electronCharges q) θ‖ ^ 2 ∂cellMeasure S := rfl
    have h2 := mul_le_mul_of_nonneg_left hD11 (by positivity : (0 : ℝ) ≤ (8 * Real.pi)⁻¹)
    rw [h1]
    linarith [hB3.trans h2]
  -- arithmetic with `0 ≤ ε ≤ 1`
  have hsP : Real.sqrt P ≤ 2 * (a * B) * ε * Real.sqrt Q := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hQ0]
    nlinarith [hPQ, mul_nonneg (mul_nonneg (sq_nonneg (a * B)) (sq_nonneg ε)) hQ0]
  have t1 : (8 * Real.pi)⁻¹ * (((1 + ε) ^ 2 - 1) * F) ≤ c₁ * ε * F := by
    have h3 : (1 + ε) ^ 2 - 1 ≤ 3 * ε := by nlinarith
    have h4 : ((1 + ε) ^ 2 - 1) * F ≤ 3 * ε * F := mul_le_mul_of_nonneg_right h3 hF0
    calc (8 * Real.pi)⁻¹ * (((1 + ε) ^ 2 - 1) * F) ≤ (8 * Real.pi)⁻¹ * (3 * ε * F) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = c₁ * ε * F := by
          rw [hc₁]
          ring
  have t2 : (8 * Real.pi)⁻¹ * (8 * Real.pi * (1 + ε) * Real.sqrt F * Real.sqrt P) ≤
      c₂ * ε * (Real.sqrt F * Real.sqrt Q) := by
    have e : (8 * Real.pi)⁻¹ * (8 * Real.pi * (1 + ε) * Real.sqrt F * Real.sqrt P) =
        (1 + ε) * Real.sqrt F * Real.sqrt P := by
      field_simp
    rw [e]
    calc (1 + ε) * Real.sqrt F * Real.sqrt P
        ≤ 2 * Real.sqrt F * (2 * (a * B) * ε * Real.sqrt Q) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg F)) hsP
            (Real.sqrt_nonneg P) (by positivity)
      _ = c₂ * ε * (Real.sqrt F * Real.sqrt Q) := by
          rw [hc₂]
          ring
  have t3 : (8 * Real.pi)⁻¹ * (16 * Real.pi ^ 2 * P) ≤ c₃ * ε ^ 2 * Q := by
    have e : (8 * Real.pi)⁻¹ * (16 * Real.pi ^ 2 * P) = 2 * Real.pi * P := by
      field_simp
      ring
    rw [e, hc₃]
    nlinarith [mul_le_mul_of_nonneg_left hPQ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [← hε, ← hF, ← hQ, Real.sqrt_mul hF0 Q]
  have hsFQ : 0 ≤ Real.sqrt F * Real.sqrt Q := mul_nonneg (Real.sqrt_nonneg F) (Real.sqrt_nonneg Q)
  have n1 : 0 ≤ (c₂ + c₃) * (ε * F) := mul_nonneg (by linarith) (mul_nonneg hε0 hF0)
  have n2 : 0 ≤ (c₁ + c₃) * (ε * (Real.sqrt F * Real.sqrt Q)) :=
    mul_nonneg (by linarith) (mul_nonneg hε0 hsFQ)
  have n3 : 0 ≤ (c₁ + c₂) * (ε ^ 2 * Q) := mul_nonneg (by linarith) (mul_nonneg (sq_nonneg ε) hQ0)
  linarith

end Transport

end ThermalCrystals.Ground
