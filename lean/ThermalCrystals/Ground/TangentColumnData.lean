import ThermalCrystals.Ground.HarmonicTangent.Basic
import ThermalCrystals.Ground.SlotLocalBounds
import ThermalCrystals.Ground.TangentDiagonalExists
import ThermalCrystals.Ground.SlotHarmonicInterface
import ThermalCrystals.Ground.HilbertHardyMollification
import Common.Analysis.OneElectronH0
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Tangent data for the physical scaled tangent column
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology Function
open scoped ENNReal InnerProductSpace ContDiff Convolution Pointwise Interval Manifold


namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

variable {Λ : Lattice}

private def tangentSingleIsometry {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)] (k : ι) :
    G k →ₗᵢ[ℂ] lp G 2 where
  toLinearMap := lp.lsingle 2 k
  norm_map' := lp.norm_single (by norm_num) k

private theorem scaledColumn_stronglyMeasurable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (r : ℝ) : StronglyMeasurable (E.scaledColumn c r) := by
  change StronglyMeasurable (fun x =>
    (((Real.sqrt (r ^ 3 / (E.gaussMass c r).toReal) : ℝ) : ℂ) • E.chartColumn c (r • x)))
  exact StronglyMeasurable.const_smul
    ((E.chartColumn_stronglyMeasurable c).comp_measurable (measurable_const_smul r))
    (((Real.sqrt (r ^ 3 / (E.gaussMass c r).toReal) : ℝ) : ℂ) )

private theorem tangentColumn_stronglyMeasurable {M : NeutralMotif Λ} (G : GroundSequence M)
    (c : Phys) (r : ℕ → ℝ) (j : ℕ → ℕ) (i : ℕ) :
    StronglyMeasurable (G.tangentColumn c r j i) := by
  exact (tangentSingleIsometry _ (j i)).continuous.comp_stronglyMeasurable
    (scaledColumn_stronglyMeasurable (G.ensemble (j i)) c (r i))

private theorem tangentColumn_norm {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (r : ℕ → ℝ) (j : ℕ → ℕ) (i : ℕ) (x : Space) :
    ‖G.tangentColumn c r j i x‖ = ‖(G.ensemble (j i)).scaledColumn c (r i) x‖ := by
  exact lp.norm_single (by norm_num) _ _

private theorem tangentColumn_enorm {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (r : ℕ → ℝ) (j : ℕ → ℕ) (i : ℕ) (x : Space) :
    ‖G.tangentColumn c r j i x‖ₑ = ‖(G.ensemble (j i)).scaledColumn c (r i) x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, tangentColumn_norm]

private theorem scaledColumn_norm_sq {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) (x : Space) :
    ‖E.scaledColumn c r x‖ ^ 2 =
      (r ^ 3 / (E.gaussMass c r).toReal) * ‖E.chartColumn c (r • x)‖ ^ 2 := by
  rw [GroundCell.scaledColumn, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt]
  exact div_nonneg (pow_pos hr 3).le ENNReal.toReal_nonneg

private theorem chartColumn_norm_sq {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (x : Phys) :
    ‖E.chartColumn c x‖ ^ 2 =
      E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) := rfl

/-- The finite-volume normalization gives the exact scaled Gaussian mass ratio. -/
theorem scaledColumn_gauss_integral {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∫ x : Space, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖E.scaledColumn c r x‖ ^ 2 =
      (E.gaussMass c (b * r)).toReal / (E.gaussMass c r).toReal := by
  have hbr : 0 < b * r := mul_pos hb hr
  have hsub := Measure.integral_comp_smul (volume : Measure Space)
    (fun x => gaussKernel (b * r) x * ‖E.chartColumn c x‖ ^ 2) r
  have hdim : Module.finrank ℝ Space = 3 := by simp
  rw [hdim, abs_of_pos (inv_pos.2 (pow_pos hr 3))] at hsub
  simp only [scaledColumn_norm_sq E c hr]
  have hpull : (fun x : Space => Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) *
      (r ^ 3 / (E.gaussMass c r).toReal * ‖E.chartColumn c (r • x)‖ ^ 2)) =
      fun x => (r ^ 3 / (E.gaussMass c r).toReal) *
        (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖E.chartColumn c (r • x)‖ ^ 2) := by
    funext x
    ring
  rw [hpull, integral_const_mul]
  have hfun : (fun x : Space => Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) *
      ‖E.chartColumn c (r • x)‖ ^ 2) =
      fun x => gaussKernel (b * r) (r • x) * ‖E.chartColumn c (r • x)‖ ^ 2 := by
    funext x
    unfold gaussKernel
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    congr 2
    field_simp
  rw [hfun, hsub]
  have hmass := E.gaussMass_toReal_eq_integral c hbr
  simp only [Lattice.lift, chartColumn_norm_sq] at hmass ⊢
  rw [hmass]
  have hm : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  simp only [smul_eq_mul]
  field_simp [hm.ne', hr.ne']
  rfl

private theorem setLIntegral_enorm_sq_eq_ofReal {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] {f : X → H} {μ : Measure X} {s : Set X}
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2) s μ) :
    ∫⁻ x in s, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x in s, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem scaledColumn_ball_integrable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r R : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => ‖E.scaledColumn c r x‖ ^ 2) (ball 0 R) := by
  let f : Space → ℝ := fun x => ‖E.chartColumn c x‖ ^ 2
  by_cases hR : 0 < R
  · have horig : IntegrableOn f (ball 0 (R * r)) := by
      simpa only [f, one_mul] using
        (ball_mass_le_gauss E c 1 (R * r) (mul_pos hR hr)).1.congr_fun
          (fun x _ => (chartColumn_norm_sq E c x).symm) measurableSet_ball
    have hi : Integrable ((ball 0 (R * r)).indicator f) volume :=
      (integrable_indicator_iff measurableSet_ball).2 horig
    have hc := hi.comp_smul hr.ne'
    have hmem (x : Space) : r • x ∈ ball 0 (R * r) ↔ x ∈ ball 0 R := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      constructor
      · intro h
        have h' : r * ‖x‖ < r * R := by nlinarith
        exact lt_of_mul_lt_mul_left h' hr.le
      · intro h
        have h' := mul_lt_mul_of_pos_left h hr
        nlinarith
    rw [← integrable_indicator_iff measurableSet_ball]
    refine (hc.const_mul (r ^ 3 / (E.gaussMass c r).toReal)).congr (ae_of_all _ fun x => ?_)
    change r ^ 3 / (E.gaussMass c r).toReal * (ball 0 (R * r)).indicator f (r • x) =
      (ball 0 R).indicator (fun x => ‖E.scaledColumn c r x‖ ^ 2) x
    by_cases hx : x ∈ ball 0 R
    · rw [indicator_of_mem ((hmem x).2 hx), indicator_of_mem hx, scaledColumn_norm_sq E c hr]
    · rw [indicator_of_notMem (fun hrx => hx ((hmem x).1 hrx)), indicator_of_notMem hx]
      simp
  · have hRe : ball (0 : Space) R = ∅ := Metric.ball_eq_empty.mpr (not_lt.mp hR)
    simp [hRe]

private theorem scaledColumn_ball_integral {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r R : ℝ} (hr : 0 < r) :
    ∫ x in ball 0 R, ‖E.scaledColumn c r x‖ ^ 2 =
      ((E.gaussMass c r).toReal)⁻¹ *
        ∫ x in ball 0 (R * r), ‖E.chartColumn c x‖ ^ 2 := by
  have hsub := Measure.setIntegral_comp_smul_of_pos (volume : Measure Space)
    (fun x => ‖E.chartColumn c x‖ ^ 2) (ball 0 R) hr
  have hball : r • ball (0 : Space) R = ball 0 (R * r) := by
    rw [_root_.smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_comm r R]
  rw [hball, show Module.finrank ℝ Space = 3 by simp, smul_eq_mul] at hsub
  simp only [scaledColumn_norm_sq E c hr]
  rw [integral_const_mul, hsub]
  have hr3 : r ^ 3 ≠ 0 := (pow_pos hr 3).ne'
  field_simp [hr3]

private theorem tangentColumn_ball_lintegral {M : NeutralMotif Λ} (G : GroundSequence M)
    (c : Phys) (r : ℕ → ℝ) (j : ℕ → ℕ) (i : ℕ) (R : ℝ) :
    ∫⁻ x in ball 0 R, ‖G.tangentColumn c r j i x‖ₑ ^ 2 =
      ∫⁻ x in ball 0 R, ‖(G.ensemble (j i)).scaledColumn c (r i) x‖ₑ ^ 2 := by
  refine lintegral_congr fun x => ?_
  rw [tangentColumn_enorm]

private theorem scaledColumn_ball_lintegral {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r R : ℝ} (hr : 0 < r) :
    ∫⁻ x in ball 0 R, ‖E.scaledColumn c r x‖ₑ ^ 2 =
      ENNReal.ofReal (((E.gaussMass c r).toReal)⁻¹ *
        ∫ x in ball 0 (R * r), ‖E.chartColumn c x‖ ^ 2) := by
  rw [setLIntegral_enorm_sq_eq_ofReal (scaledColumn_ball_integrable E c hr),
    scaledColumn_ball_integral E c hr]

private theorem uIcc_pos_bounds {b s : ℝ} (hb : 0 < b) (hs : s ∈ uIcc 1 b) :
    0 < s ∧ min 1 b ≤ s ∧ s ≤ max 1 b := by
  have hu := hs
  have hmin : min 1 b ≤ s := by
    rcases le_total 1 b with h | h
    · rw [uIcc_of_le h] at hu
      rw [min_eq_left h]
      exact hu.1
    · rw [uIcc_of_ge h] at hu
      rw [min_eq_right h]
      exact hu.1
  have hmax : s ≤ max 1 b := by
    rcases le_total 1 b with h | h
    · rw [uIcc_of_le h] at hu
      rw [max_eq_right h]
      exact hu.2
    · rw [uIcc_of_ge h] at hu
      rw [max_eq_left h]
      exact hu.2
  exact ⟨lt_min one_pos hb |>.trans_le hmin, hmin, hmax⟩

private theorem tangentColumn_log_deriv {M : NeutralMotif Λ} (G : GroundSequence M)
    (c : Phys) (r : ℕ → ℝ) (j : ℕ → ℕ) (i : ℕ) (hr : 0 < r i) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => Real.log (G.mass c (j i) (t * r i) / (t * r i) ^ 3))
      (2 * G.freq c (j i) (s * r i) / s) s := by
  have hsr : 0 < s * r i := mul_pos hs hr
  have hm : DifferentiableAt ℝ (G.mass c (j i)) (s * r i) :=
    (G.ensemble (j i)).hasDerivAt_gaussMass c hsr |>.differentiableAt
  have hp : 0 < G.mass c (j i) (s * r i) := G.mass_pos c _ hsr
  have hlog := Ground.freqLimit_hasDerivAt_log hm hp hsr
  have hcomp := hlog.comp s ((hasDerivAt_id s).mul_const (r i))
  convert hcomp using 1
  · rfl
  · symm
    simp only [one_mul, GroundSequence.freq]
    field_simp [hs.ne', hr.ne']

private theorem tangentColumn_mass_ratio {M : NeutralMotif Λ} (G : GroundSequence M)
    (c : Phys) (r : ℕ → ℝ) (j : ℕ → ℕ) (i : ℕ) (hr : 0 < r i) {b : ℝ} (hb : 0 < b) :
    G.mass c (j i) (b * r i) / G.mass c (j i) (r i) =
      b ^ 3 * Real.exp (∫ s in (1 : ℝ)..b, 2 * G.freq c (j i) (s * r i) / s) := by
  have hcont : ContinuousOn (fun s => 2 * G.freq c (j i) (s * r i) / s) (uIcc 1 b) := by
    intro s hs
    have hs0 : 0 < s := by
      have hu : s ∈ uIcc 1 b := hs
      rcases le_total 1 b with h | h
      · rw [uIcc_of_le h] at hu
        linarith [hu.1]
      · rw [uIcc_of_ge h] at hu
        linarith [hu.1, hb]
    obtain ⟨d, hd, -⟩ := (G.ensemble (j i)).hasDerivAt_frequency_gaussMass c (mul_pos hs0 hr)
    have hc : ContinuousAt (fun t => G.freq c (j i) (t * r i)) s := by
      change ContinuousAt ((G.freq c (j i)) ∘ fun y => y * r i) s
      exact (hd.comp s ((hasDerivAt_id s).mul_const (r i))).continuousAt
    exact (continuousAt_const.mul hc).div continuousAt_id hs0.ne' |>.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.log (G.mass c (j i) (s * r i) / (s * r i) ^ 3))
    (f' := fun s => 2 * G.freq c (j i) (s * r i) / s)
    (fun s hs => tangentColumn_log_deriv G c r j i hr (uIcc_pos_bounds hb hs).1)
    hcont.intervalIntegrable
  simp only [one_mul, one_pow, div_one] at hftc
  have hposb : 0 < G.mass c (j i) (b * r i) := G.mass_pos c _ (mul_pos hb hr)
  have hposr : 0 < G.mass c (j i) (r i) := G.mass_pos c _ hr
  apply Real.log_injOn_pos (mem_Ioi.2 (div_pos hposb hposr))
    (mem_Ioi.2 (mul_pos (pow_pos hb 3) (Real.exp_pos _)))
  rw [Real.log_mul (pow_pos hb 3).ne' (Real.exp_pos _).ne', Real.log_exp, hftc,
    Real.log_div hposb.ne' (pow_pos (mul_pos hb hr) 3).ne',
    Real.log_div hposr.ne' (pow_pos hr 3).ne', Real.log_pow, Real.log_pow]
  rw [Real.log_div hposb.ne' hposr.ne', Real.log_pow, Real.log_mul hb.ne' hr.ne']
  push_cast
  ring

/-- The Gaussian normalization along a tangent diagonal. -/
theorem tangentColumn_gauss {M : NeutralMotif Λ}
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a) {G : GroundSequence M}
    (hanc : G.Anchored c (a / 96)) {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (D : G.TangentDiagonal c ℓ r j) :
    ∀ b > (0 : ℝ), Tendsto (fun i => ∫ x,
      Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖G.tangentColumn c r j i x‖ ^ 2)
      atTop (𝓝 (b ^ (3 + 2 * ℓ))) := by
  obtain ⟨Ns, hNs, r₀, hr₀, m, hm, hF1⟩ := frequency_ceiling M hmom hH hT c a ha hsep G hanc
  intro b hb
  have hscaled (i : ℕ) : (∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) *
      ‖G.tangentColumn c r j i x‖ ^ 2) =
      G.mass c (j i) (b * r i) / G.mass c (j i) (r i) := by
    simp_rw [tangentColumn_norm]
    exact scaledColumn_gauss_integral (G.ensemble (j i)) c (D.radius_pos i) hb
  simp_rw [hscaled]
  have hsmall : Tendsto (fun i => max 1 b * r i) atTop (𝓝 0) := by
    simpa using D.radius_tendsto.const_mul (max 1 b)
  have hev : ∀ᶠ i in atTop,
      ((∀ t, 0 < t → t ≤ r₀ → G.freq c (j i) t ≤ Ns) ∧
        (∀ t s, 0 < t → 1 ≤ s → s * t ≤ r₀ →
          G.mass c (j i) (s * t) ≤ s ^ (3 + 2 * Ns) * G.mass c (j i) t) ∧
        (∀ t, 0 < t → t ≤ r₀ → m * t ^ (3 + 2 * Ns) ≤ G.mass c (j i) t)) ∧
      max 1 b * r i ≤ r₀ :=
    (D.index_tendsto.eventually hF1).and (hsmall.eventually (eventually_le_nhds hr₀))
  let K : ℝ := 2 * (Ns + 3 / 2) / min 1 b
  have hInt : Tendsto (fun i => ∫ s in (1 : ℝ)..b, 2 * G.freq c (j i) (s * r i) / s)
      atTop (𝓝 (2 * ℓ * Real.log b)) := by
    have hlimconst : (∫ s in (1 : ℝ)..b, 2 * ℓ / s) = 2 * ℓ * Real.log b := by
      have heq : (fun s : ℝ => 2 * ℓ / s) = fun s => (2 * ℓ) * s⁻¹ := by
        funext s
        ring
      rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos hb]
      simp
    rw [← hlimconst]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun i s => 2 * G.freq c (j i) (s * r i) / s) (f := fun s => 2 * ℓ / s)
      (fun _ => K) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with i hi
      have hcont : ContinuousOn (fun s => 2 * G.freq c (j i) (s * r i) / s) (Ι 1 b) := by
        intro s hs
        have hs0 := (uIcc_pos_bounds hb (uIoc_subset_uIcc hs)).1
        obtain ⟨d, hd, -⟩ := (G.ensemble (j i)).hasDerivAt_frequency_gaussMass c
          (mul_pos hs0 (D.radius_pos i))
        have hc : ContinuousAt (fun t => G.freq c (j i) (t * r i)) s := by
          change ContinuousAt ((G.freq c (j i)) ∘ fun y => y * r i) s
          exact (hd.comp s ((hasDerivAt_id s).mul_const (r i))).continuousAt
        exact (continuousAt_const.mul hc).div continuousAt_id hs0.ne' |>.continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hev] with i hi
      refine ae_of_all _ fun s hs => ?_
      have hs' := uIcc_pos_bounds hb (uIoc_subset_uIcc hs)
      have hsr : 0 < s * r i := mul_pos hs'.1 (D.radius_pos i)
      have hle : s * r i ≤ r₀ := by
        calc
          s * r i ≤ max 1 b * r i := mul_le_mul_of_nonneg_right hs'.2.2 (D.radius_pos i).le
          _ ≤ r₀ := hi.2
      have hu := hi.1.1 (s * r i) hsr hle
      have hl := (G.ensemble (j i)).freqEnergy_frequency_add_nonneg c hsr
      have habs : |G.freq c (j i) (s * r i)| ≤ Ns + 3 / 2 := by
        change G.freq c (j i) (s * r i) ≤ Ns at hu
        change 0 ≤ G.freq c (j i) (s * r i) + 3 / 2 at hl
        rw [abs_le]
        constructor <;> linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hs'.1]
      calc
        |2 * G.freq c (j i) (s * r i)| / s ≤ (2 * (Ns + 3 / 2)) / s := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity)) hs'.1.le
        _ ≤ K := by
          dsimp [K]
          exact div_le_div_of_nonneg_left (by positivity) (lt_min one_pos hb) hs'.2.1
    · refine ae_of_all _ fun s hs => ?_
      exact ((D.freq_tendsto s (uIcc_pos_bounds hb (uIoc_subset_uIcc hs)).1).const_mul 2).div_const s
  have hlogs : Tendsto (fun i => Real.log
      (G.mass c (j i) (b * r i) / G.mass c (j i) (r i))) atTop
      (𝓝 (3 * Real.log b + 2 * ℓ * Real.log b)) := by
    have heq (i : ℕ) : Real.log (G.mass c (j i) (b * r i) / G.mass c (j i) (r i)) =
        3 * Real.log b + ∫ s in (1 : ℝ)..b, 2 * G.freq c (j i) (s * r i) / s := by
      rw [tangentColumn_mass_ratio G c r j i (D.radius_pos i) hb]
      rw [Real.log_mul (pow_pos hb 3).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
      push_cast
      ring
    simp_rw [heq]
    exact tendsto_const_nhds.add hInt
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlogs
  have heq : (fun i => Real.exp (Real.log
      (G.mass c (j i) (b * r i) / G.mass c (j i) (r i)))) =
      (fun i => G.mass c (j i) (b * r i) / G.mass c (j i) (r i)) := by
    funext i
    exact Real.exp_log (div_pos (G.mass_pos c _ (mul_pos hb (D.radius_pos i)))
      (G.mass_pos c _ (D.radius_pos i)))
  rw [Function.comp_def, heq] at hexp
  have htarget : b ^ (3 + 2 * ℓ) = Real.exp (3 * Real.log b + 2 * ℓ * Real.log b) := by
    rw [Real.rpow_def_of_pos hb]
    congr 1
    ring
  rw [htarget]
  exact hexp

private theorem continuous_segment_path (x y : Space) : Continuous fun t : ℝ => x - t • y :=
  continuous_const.sub
    (Continuous.smul (continuous_id : Continuous fun t : ℝ => t)
      (continuous_const : Continuous fun _ : ℝ => y))

private theorem continuous_left_segment_path (y : Space) :
    Continuous (uncurry fun (x : Space) (t : ℝ) => x - t • y) := by
  fun_prop

private theorem continuous_joint_segment_path (x : Space) :
    Continuous (uncurry fun (y : Space) (t : ℝ) => x - t • y) := by
  exact continuous_const.sub
    (Continuous.smul (continuous_snd : Continuous fun p : Space × ℝ => p.2)
      (continuous_fst : Continuous fun p : Space × ℝ => p.1))

private theorem continuous_segment_deriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Space → H) (hf : ContDiff ℝ ∞ f) (x y : Space) :
    Continuous fun t : ℝ => fderiv ℝ f (x - t • y) :=
  (hf.continuous_fderiv (by simp)).comp (continuous_segment_path x y)

private theorem continuous_segment_norm_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Space → H) (hf : ContDiff ℝ ∞ f) (x y : Space) :
    Continuous fun t : ℝ => ‖fderiv ℝ f (x - t • y)‖ ^ 2 :=
  (continuous_segment_deriv f hf x y).norm.pow 2

private theorem smooth_segment_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (f : Space → H) (hf : ContDiff ℝ ∞ f) (x y : Space) :
    ‖f x - f y‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1,
      ‖fderiv ℝ f (y + t • (x - y))‖ ^ 2 * ‖x - y‖ ^ 2 := by
  let p : ℝ → Space := fun t => y + t • (x - y)
  have hpd (t : ℝ) : HasDerivAt p (x - y) t := by
    simpa [p] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hderiv (t : ℝ) : HasDerivAt (f ∘ p) (fderiv ℝ f (p t) (x - y)) t :=
    (hf.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t (hpd t)
  have hcont : Continuous fun t => fderiv ℝ f (p t) (x - y) :=
    (ContinuousLinearMap.apply ℝ H (x - y)).continuous.comp
      ((hf.continuous_fderiv (by simp)).comp (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := f ∘ p) (f' := fun t => fderiv ℝ f (p t) (x - y))
    (fun t _ => hderiv t) hcont.continuousOn.intervalIntegrable
  have hp0 : p 0 = y := by simp [p]
  have hp1 : p 1 = x := by simp [p]
  simp only [Function.comp_apply, hp0, hp1] at hftc
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  let a : ℝ → H := fun t => fderiv ℝ f (p t) (x - y)
  have hai : Integrable a (volume.restrict (Ioc 0 1)) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ha2i : Integrable (fun t => ‖a t‖ ^ 2) (volume.restrict (Ioc 0 1)) :=
    (hcont.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hJ := CoulombSystems.HoffmannOstenhof.ConfigAnalysis.norm_integral_sq_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (w := fun _ => (1 : ℝ)) (g := a)
    (integrable_const _) (by simp [Real.volume_Ioc]) (fun _ => zero_le_one)
    (by simpa using hai) (by simpa using ha2i)
  have hDcont : Continuous fun t => ‖fderiv ℝ f (p t)‖ ^ 2 :=
    (((hf.continuous_fderiv (by simp)).comp (by fun_prop)).norm.pow 2)
  have hDi : Integrable (fun t => ‖fderiv ℝ f (p t)‖ ^ 2) (volume.restrict (Ioc 0 1)) :=
    hDcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnormi : Integrable (fun t => ‖fderiv ℝ f (p t)‖ ^ 2 * ‖x - y‖ ^ 2)
      (volume.restrict (Ioc 0 1)) := hDi.mul_const _
  rw [← hftc]
  calc
    ‖∫ t in Ioc (0 : ℝ) 1, a t‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, ‖a t‖ ^ 2 := by
      simpa using hJ
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (p t)‖ ^ 2 * ‖x - y‖ ^ 2 := by
      refine integral_mono ha2i hnormi fun t => ?_
      have h := (fderiv ℝ f (p t)).le_opNorm (x - y)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h |>.trans_eq (by ring)
    _ = (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (p t)‖ ^ 2) * ‖x - y‖ ^ 2 := by
      rw [integral_mul_const]
  simp only [p]
  rw [integral_mul_const]

namespace HarmonicTangent

private theorem Mollifier.scaled_contDiff (θ : Mollifier) (δ : ℝ) :
    ContDiff ℝ ∞ (θ.scaled δ) :=
  contDiff_const.mul (θ.smooth.comp (contDiff_const_smul _))

private theorem Mollifier.scaled_compact (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (θ.scaled δ) :=
  (θ.compact.comp_smul (inv_ne_zero hδ.ne')).mul_left

private theorem Mollifier.scaled_nonneg (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) (x : Space) :
    0 ≤ θ.scaled δ x := mul_nonneg (by positivity) (θ.nonneg _)

private theorem Mollifier.scaled_mass (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, θ.scaled δ x = 1 := by
  have hsub := Measure.integral_comp_smul_of_nonneg (volume : Measure Space) θ.profile δ⁻¹
    (hR := (inv_pos.2 hδ).le)
  simp only [Mollifier.scaled, integral_const_mul]
  rw [hsub]
  simp only [show Module.finrank ℝ Space = 3 by simp, smul_eq_mul, θ.mass, mul_one]
  exact mul_inv_cancel₀ (pow_ne_zero 3 (inv_ne_zero hδ.ne'))

private theorem Mollifier.scaled_integrable (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (θ.scaled δ) :=
  (θ.scaled_contDiff δ).continuous.integrable_of_hasCompactSupport (θ.scaled_compact hδ)

end HarmonicTangent

set_option maxHeartbeats 800000 in
private theorem mollifier_sub_norm_sq_integrable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (K : Space → ℝ) (hKc : ContDiff ℝ ∞ K)
    (hKcompact : HasCompactSupport K) (hKi : Integrable K) (hK0 : ∀ y, 0 ≤ K y)
    (f : Space → H) (hf : ContDiff ℝ ∞ f) (x : Space) :
    Integrable (fun y => K y * ‖f x - f (x - y)‖ ^ 2) := by
  have hfc : Continuous f := hf.continuous
  have hsub : Continuous fun y : Space => x - y := continuous_const.sub continuous_id
  have hdiff : Continuous (fun y => f x - f (x - y)) := by
    fun_prop
  have hnc : Integrable (fun y => K y * ‖f (x - y)‖ ^ 2) :=
    hKcompact.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      hKc.continuous (hfc.norm.pow 2).locallyIntegrable x
  have hkc : Integrable (fun y => K y * ‖f x‖ ^ 2) := hKi.mul_const _
  refine ((hkc.add hnc).const_mul 2).mono'
    ((hKc.continuous.mul (hdiff.norm.pow 2)).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hK0 y) (sq_nonneg _))]
  have hn := norm_sub_le (f x) (f (x - y))
  have hsq : ‖f x - f (x - y)‖ ^ 2 ≤ 2 * (‖f x‖ ^ 2 + ‖f (x - y)‖ ^ 2) := by
    have hn2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
    nlinarith [sq_nonneg (‖f x‖ - ‖f (x - y)‖)]
  calc
    K y * ‖f x - f (x - y)‖ ^ 2 ≤ K y * (2 * (‖f x‖ ^ 2 + ‖f (x - y)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq (hK0 y)
    _ = 2 * (K y * ‖f x‖ ^ 2 + K y * ‖f (x - y)‖ ^ 2) := by ring

private theorem smooth_segment_scaled_path {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (f : Space → H) (hf : ContDiff ℝ ∞ f)
    (x y : Space) : ‖f x - f (x - y)‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1,
      ‖fderiv ℝ f (x - t • y)‖ ^ 2 * ‖y‖ ^ 2 := by
  have hseg0 := smooth_segment_bound f hf (x - y) x
  have hpath (t : ℝ) : x + t • (x - y - x) = x - t • y := by
    rw [show x - y - x = -y by abel]
    simp only [smul_neg]
    abel
  have hleft : ‖f x - f (x - y)‖ = ‖f (x - y) - f x‖ := norm_sub_rev _ _
  rw [hleft]
  refine hseg0.trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    dsimp only
    rw [hpath]
    simp

set_option maxHeartbeats 800000 in
private theorem mollifier_scaled_norm_le (θ : HarmonicTangent.Mollifier) {δ B : ℝ}
    (hδ : 0 < δ) (hB : ∀ y, θ.profile y ≠ 0 → ‖y‖ ≤ B) {y : Space}
    (hKy : θ.scaled δ y ≠ 0) : ‖y‖ ≤ δ * B := by
  have hp : θ.profile (δ⁻¹ • y) ≠ 0 := by
    intro hp
    exact hKy (by simp [HarmonicTangent.Mollifier.scaled, hp])
  have hb := hB _ hp
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), inv_mul_eq_div] at hb
  simpa [mul_comm] using (div_le_iff₀ hδ).1 hb

set_option maxHeartbeats 800000 in
private theorem smooth_segment_integral_norm_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (f : Space → H) (hf : ContDiff ℝ ∞ f)
    (x y : Space) {δ B : ℝ} (hy : ‖y‖ ≤ δ * B) :
    (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ ^ 2 * ‖y‖ ^ 2) ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ ^ 2 * (δ * B) ^ 2 := by
  have hc : Continuous fun t => ‖fderiv ℝ f (x - t • y)‖ ^ 2 :=
    continuous_segment_norm_sq f hf x y
  have hi : Integrable (fun t => ‖fderiv ℝ f (x - t • y)‖ ^ 2)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (hi.mul_const _)
    (ae_of_all _ fun t =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _))

set_option maxHeartbeats 800000 in
private theorem smooth_mollifier_weighted_segment {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (θ : HarmonicTangent.Mollifier) {δ B : ℝ}
    (hδ : 0 < δ) (hB : ∀ y, θ.profile y ≠ 0 → ‖y‖ ≤ B)
    (f : Space → H) (hf : ContDiff ℝ ∞ f) (x y : Space) :
    θ.scaled δ y * ‖f x - f (x - y)‖ ^ 2 ≤ δ ^ 2 * B ^ 2 *
      (θ.scaled δ y * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ ^ 2) := by
  by_cases hKy : θ.scaled δ y = 0
  · simp [hKy]
  have hy := mollifier_scaled_norm_le θ hδ hB hKy
  have hseg := smooth_segment_scaled_path f hf x y
  calc
    θ.scaled δ y * ‖f x - f (x - y)‖ ^ 2 ≤ θ.scaled δ y * ∫ t in Ioc (0 : ℝ) 1,
        ‖fderiv ℝ f (x - t • y)‖ ^ 2 * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hseg (θ.scaled_nonneg hδ _)
    _ ≤ θ.scaled δ y * ∫ t in Ioc (0 : ℝ) 1,
        ‖fderiv ℝ f (x - t • y)‖ ^ 2 * (δ * B) ^ 2 :=
      mul_le_mul_of_nonneg_left (smooth_segment_integral_norm_le f hf x y hy)
        (θ.scaled_nonneg hδ y)
    _ = δ ^ 2 * B ^ 2 * (θ.scaled δ y * ∫ t in Ioc (0 : ℝ) 1,
        ‖fderiv ℝ f (x - t • y)‖ ^ 2) := by rw [integral_mul_const]; ring

set_option maxHeartbeats 800000 in
private theorem mollifier_ofReal_pointwise_end {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (θ : HarmonicTangent.Mollifier) {δ B : ℝ} (hδ : 0 < δ)
    (f : Space → H) (hf : ContDiff ℝ ∞ f) (x : Space) :
    (∫⁻ y, ENNReal.ofReal (δ ^ 2 * B ^ 2 * (θ.scaled δ y *
        ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ ^ 2))) =
      ENNReal.ofReal (δ ^ 2 * B ^ 2) * ∫⁻ y, ENNReal.ofReal (θ.scaled δ y) *
        ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 := by
  have htime (y : Space) : ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1,
      ‖fderiv ℝ f (x - t • y)‖ ^ 2) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 := by
    have hc : Continuous fun t => ‖fderiv ℝ f (x - t • y)‖ ^ 2 :=
      continuous_segment_norm_sq f hf x y
    exact (setLIntegral_enorm_sq_eq_ofReal
      (X := ℝ) (H := Space →L[ℝ] H) (μ := volume) (s := Ioc (0 : ℝ) 1)
      (f := fun z => fderiv ℝ f (x - z • y))
      ((hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)).symm
  simp_rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg δ) (sq_nonneg B)),
    ENNReal.ofReal_mul (θ.scaled_nonneg hδ _), htime]
  have hcont : Continuous (uncurry fun (y : Space) (t : ℝ) => fderiv ℝ f (x - t • y)) :=
    (hf.continuous_fderiv (by simp)).comp (continuous_joint_segment_path x)
  have hG : Measurable (uncurry fun (y : Space) (t : ℝ) => ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2) :=
    hcont.stronglyMeasurable.eNorm.pow_const 2
  exact lintegral_const_mul (μ := volume)
    (f := fun y => ENNReal.ofReal (θ.scaled δ y) *
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2) _
    ((ENNReal.measurable_ofReal.comp (θ.scaled_contDiff δ).continuous.measurable).mul
      hG.lintegral_prod_right')

set_option maxHeartbeats 4000000 in
private theorem smooth_mollifier_pointwise {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (θ : HarmonicTangent.Mollifier) {δ B : ℝ} (hδ : 0 < δ)
    (hB : ∀ y, θ.profile y ≠ 0 → ‖y‖ ≤ B) (f : Space → H) (hf : ContDiff ℝ ∞ f) (x : Space) :
    ‖f x - (θ.scaled δ ⋆ f) x‖ₑ ^ 2 ≤ ENNReal.ofReal (δ ^ 2 * B ^ 2) *
      ∫⁻ y, ENNReal.ofReal (θ.scaled δ y) *
        ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 := by
  let K := θ.scaled δ
  let g : Space → H := fun y => f x - f (x - y)
  have hK0 : ∀ y, 0 ≤ K y := θ.scaled_nonneg hδ
  have hKi : Integrable K := θ.scaled_integrable hδ
  have hKm : ∫ y, K y = 1 := θ.scaled_mass hδ
  have hfc : Continuous f := hf.continuous
  have hconv : Integrable (fun y => K y • f (x - y)) :=
    (θ.scaled_compact hδ).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (θ.scaled_contDiff δ).continuous hfc.locallyIntegrable x
  have hconst : Integrable (fun y => K y • f x) := hKi.smul_const _
  have hg : Integrable (fun y => K y • g y) := by
    refine (hconst.sub hconv).congr (ae_of_all _ fun y => ?_)
    change K y • f x - K y • f (x - y) = K y • (f x - f (x - y))
    rw [smul_sub]
  have hg2 : Integrable (fun y => K y * ‖g y‖ ^ 2) := by
    exact mollifier_sub_norm_sq_integrable K (θ.scaled_contDiff δ)
      (θ.scaled_compact hδ) hKi hK0 f hf x
  have herror : f x - (K ⋆ f) x = ∫ y, K y • g y := by
    change f x - (∫ y, K y • f (x - y)) = _
    have hcint : ∫ y, K y • f x = f x := by rw [integral_smul_const, hKm, one_smul]
    rw [← hcint, ← integral_sub hconst hconv]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change K y • f x - K y • f (x - y) = K y • (f x - f (x - y))
      rw [smul_sub]
  have hJ : ‖∫ y, K y • g y‖ ^ 2 ≤ ∫ y, K y * ‖g y‖ ^ 2 :=
    CoulombSystems.HoffmannOstenhof.ConfigAnalysis.norm_integral_sq_le hKi hKm hK0 hg hg2
  have hreal (y : Space) : K y * ‖g y‖ ^ 2 ≤ δ ^ 2 * B ^ 2 *
      (K y * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ ^ 2) := by
    exact smooth_mollifier_weighted_segment θ hδ hB f hf x y
  rw [herror, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  calc
    ENNReal.ofReal (‖∫ y, K y • g y‖ ^ 2) ≤ ENNReal.ofReal (∫ y, K y * ‖g y‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal hJ
    _ = ∫⁻ y, ENNReal.ofReal (K y * ‖g y‖ ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal hg2 (ae_of_all _ fun _ => mul_nonneg (hK0 _) (sq_nonneg _))
    _ ≤ ∫⁻ y, ENNReal.ofReal (δ ^ 2 * B ^ 2 *
        (K y * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ ^ 2)) :=
      lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hreal y)
    _ = ENNReal.ofReal (δ ^ 2 * B ^ 2) * ∫⁻ y, ENNReal.ofReal (K y) *
        ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 :=
      mollifier_ofReal_pointwise_end θ hδ f hf x

set_option maxHeartbeats 800000 in
private theorem smooth_mollifier_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (θ : HarmonicTangent.Mollifier) {δ B : ℝ} (hδ : 0 < δ)
    (hB : ∀ y, θ.profile y ≠ 0 → ‖y‖ ≤ B) (f : Space → H) (hf : ContDiff ℝ ∞ f)
    (hG : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2) (R : ℝ) :
    ∫⁻ x in ball 0 R, ‖f x - (θ.scaled δ ⋆ f) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (δ ^ 2 * B ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2) := by
  let A := ENNReal.ofReal (δ ^ 2 * B ^ 2)
  let E := ∫⁻ z, ‖fderiv ℝ f z‖ₑ ^ 2
  have hGxy : Measurable (uncurry fun (x y : Space) =>
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2) := by
    have hp : Continuous (uncurry fun (p : Space × Space) (t : ℝ) => p.1 - t • p.2) := by
      fun_prop
    have hc : Continuous (uncurry fun (p : Space × Space) (t : ℝ) =>
        fderiv ℝ f (p.1 - t • p.2)) :=
      (hf.continuous_fderiv (by simp)).comp hp
    exact hc.stronglyMeasurable.eNorm.pow_const 2 |>.lintegral_prod_right'
  have h1 : Measurable (uncurry fun (x y : Space) => ENNReal.ofReal (θ.scaled δ y) *
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2) :=
    (ENNReal.measurable_ofReal.comp
      ((θ.scaled_contDiff δ).continuous.measurable.comp measurable_snd)).mul hGxy
  have h2 (y : Space) : Measurable (uncurry fun (x : Space) (t : ℝ) =>
      ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2) := by
    have hc : Continuous (uncurry fun (z : Space) (t : ℝ) => fderiv ℝ f (z - t • y)) :=
      (hf.continuous_fderiv (by simp)).comp (continuous_left_segment_path y)
    exact hc.stronglyMeasurable.eNorm.pow_const 2
  have htrans (y : Space) (t : ℝ) :
      (∫⁻ x in ball 0 R, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2) ≤ E := by
    calc
      _ ≤ ∫⁻ x, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
      _ = E := by
        simpa only [E] using lintegral_sub_right_eq_self
          (fun z => ‖fderiv ℝ f z‖ₑ ^ 2) (t • y)
  have hK1 : ∫⁻ y, ENNReal.ofReal (θ.scaled δ y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (θ.scaled_integrable hδ)
      (ae_of_all _ fun y => θ.scaled_nonneg hδ y), θ.scaled_mass hδ]
    rfl
  calc
    (∫⁻ x in ball 0 R, ‖f x - (θ.scaled δ ⋆ f) x‖ₑ ^ 2) ≤
        ∫⁻ x in ball 0 R, A * ∫⁻ y, ENNReal.ofReal (θ.scaled δ y) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 :=
      lintegral_mono fun x => smooth_mollifier_pointwise θ hδ hB f hf x
    _ = A * ∫⁻ x in ball 0 R, ∫⁻ y, ENNReal.ofReal (θ.scaled δ y) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 :=
      lintegral_const_mul _ h1.lintegral_prod_right'
    _ = A * ∫⁻ y, ∫⁻ x in ball 0 R, ENNReal.ofReal (θ.scaled δ y) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 := by
      congr 1
      exact lintegral_lintegral_swap h1.aemeasurable
    _ = A * ∫⁻ y, ENNReal.ofReal (θ.scaled δ y) * ∫⁻ t in Ioc (0 : ℝ) 1,
          ∫⁻ x in ball 0 R, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 := by
      congr 1
      refine lintegral_congr fun y => ?_
      calc
        _ = ENNReal.ofReal (θ.scaled δ y) * ∫⁻ x in ball 0 R,
            ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 :=
          by
            have hGy : Measurable (fun x => ∫⁻ t in Ioc (0 : ℝ) 1,
                ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2) := by
              simpa only [Function.comp_def, id_eq, uncurry] using
                hGxy.comp (measurable_id.prodMk measurable_const)
            exact lintegral_const_mul _ hGy
        _ = _ := by rw [lintegral_lintegral_swap (h2 y).aemeasurable]
    _ ≤ A * ∫⁻ y, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (θ.scaled δ y) * E := by
      refine mul_le_mul_of_nonneg_left (lintegral_mono fun y => ?_) (by positivity)
      calc
        ENNReal.ofReal (θ.scaled δ y) * ∫⁻ t in Ioc (0 : ℝ) 1,
            ∫⁻ x in ball 0 R, ‖fderiv ℝ f (x - t • y)‖ₑ ^ 2 ≤
            ENNReal.ofReal (θ.scaled δ y) * ∫⁻ _t in Ioc (0 : ℝ) 1, E :=
          mul_le_mul_of_nonneg_left (lintegral_mono fun t => htrans y t) (by positivity)
        _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (θ.scaled δ y) * E := by
          simp [Real.volume_Ioc]
    _ = A * E := by
      calc
        A * ∫⁻ y, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (θ.scaled δ y) * E =
            A * ∫⁻ y, ENNReal.ofReal (θ.scaled δ y) * E := by
          congr 1
          exact lintegral_congr fun y => by simp [Real.volume_Ioc]
        _ = A * ((∫⁻ y, ENNReal.ofReal (θ.scaled δ y)) * E) := by
          rw [lintegral_mul_const]
          exact ENNReal.measurable_ofReal.comp (θ.scaled_contDiff δ).continuous.measurable
        _ = A * E := by rw [hK1, one_mul]
    _ = ENNReal.ofReal (δ ^ 2 * B ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2) := by
      have hE : E = ENNReal.ofReal (∫ z, ‖fderiv ℝ f z‖ ^ 2) := by
        simpa only [Measure.restrict_univ] using
          (setLIntegral_enorm_sq_eq_ofReal (μ := volume) (s := univ)
            (f := fun z => fderiv ℝ f z)
            (by simpa only [IntegrableOn, Measure.restrict_univ] using hG))
      rw [hE, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg δ) (sq_nonneg B))]

private theorem clm_apply_eq_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : Space →L[ℝ] H) (x : Space) :
    L x = ∑ a, x a • L (EuclideanSpace.single a (1 : ℝ)) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
  simp [map_sum, map_smul]

private theorem clm_norm_sq_le_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : Space →L[ℝ] H) : ‖L‖ ^ 2 ≤ ∑ a, ‖L (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 := by
  have hpoint (x : Space) : ‖L x‖ ≤ ‖x‖ *
      Real.sqrt (∑ a, ‖L (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) := by
    rw [clm_apply_eq_sum]
    calc
      ‖∑ a, x a • L (EuclideanSpace.single a (1 : ℝ))‖ ≤
          ∑ a, ‖x a • L (EuclideanSpace.single a (1 : ℝ))‖ := norm_sum_le _ _
      _ = ∑ a, |x a| * ‖L (EuclideanSpace.single a (1 : ℝ))‖ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ a, x a ^ 2) *
          Real.sqrt (∑ a, ‖L (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) := by
        simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using
          Real.sum_sqrt_mul_sqrt_le Finset.univ (fun a => sq_nonneg (x a))
            (fun a => sq_nonneg ‖L (EuclideanSpace.single a (1 : ℝ))‖)
      _ = ‖x‖ * Real.sqrt (∑ a, ‖L (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) := by
        rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have h := L.opNorm_le_bound (Real.sqrt_nonneg (∑ a, ‖L (EuclideanSpace.single a (1 : ℝ))‖ ^ 2))
    (fun x => (hpoint x).trans_eq (mul_comm _ _))
  have h2 := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 h
  simpa only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using h2

private theorem mollifier_eLpNorm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : Space → ℝ) (hKc : HasCompactSupport K)
    (hKcont : Continuous K) (hK0 : ∀ x, 0 ≤ K x) (hK1 : ∫ x, K x = 1)
    {f : Space → H} (hf : MemLp f 2 volume) :
    eLpNorm (K ⋆ f) 2 volume ≤ eLpNorm f 2 volume := by
  obtain ⟨hm, he⟩ := hilbert_mollifier_norm_sq_le hKc hKcont hK0 hK1 hf
  rw [CoulombSystems.OneElectronH0.eLpNorm_two_eq_sqrt hm, CoulombSystems.OneElectronH0.eLpNorm_two_eq_sqrt hf]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt he)

set_option maxHeartbeats 800000 in
private theorem mollified_weak_gradient_energy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : Space → H) (g : Fin 3 → Space → H)
    (hf : MemLp f 2 volume) (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : HasHilbertWeakGradientN f g) (b : ContDiffBump (0 : Space)) :
    let F := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    Integrable (fun z => ‖fderiv ℝ F z‖ ^ 2) ∧
      (∫ z, ‖fderiv ℝ F z‖ ^ 2) ≤ ∑ a, ∫ z, ‖g a z‖ ^ 2 := by
  have hmem (a : Fin 3) := hilbert_mollifier_norm_sq_le b.hasCompactSupport_normed
    b.continuous_normed b.nonneg_normed b.integral_normed (hg a)
  have hsq (a : Fin 3) : Integrable (fun z =>
      ‖(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g a) z‖ ^ 2) :=
    (hmem a).1.integrable_norm_pow (by norm_num)
  have hsum : Integrable (fun z => ∑ a,
      ‖(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g a) z‖ ^ 2) :=
    integrable_finsetSum _ fun a _ => hsq a
  have hcomp (z : Space) : ‖fderiv ℝ
      (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z‖ ^ 2 ≤
      ∑ a, ‖(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g a) z‖ ^ 2 := by
    calc
      _ ≤ ∑ a, ‖fderiv ℝ (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z
          (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 := clm_norm_sq_le_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [HasHilbertWeakGradientN.partial_convolution hw
          (hf.locallyIntegrable (by norm_num)) b.contDiff_normed b.hasCompactSupport_normed]
  have hG : Integrable (fun z => ‖fderiv ℝ
      (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z‖ ^ 2) := by
    refine hsum.mono' ((measurable_fderiv ℝ _).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hcomp z
  refine ⟨hG, ?_⟩
  calc
    (∫ z, ‖fderiv ℝ (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z‖ ^ 2) ≤
        ∫ z, ∑ a, ‖(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g a) z‖ ^ 2 :=
      integral_mono hG hsum hcomp
    _ = ∑ a, ∫ z, ‖(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g a) z‖ ^ 2 := by
      rw [integral_finsetSum]
      intro a _
      exact hsq a
    _ ≤ ∑ a, ∫ z, ‖g a z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      exact (hmem a).2

set_option maxHeartbeats 800000 in
private theorem weak_mollifier_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : Space → H) (g : Fin 3 → Space → H)
    (hf : MemLp f 2 volume) (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : HasHilbertWeakGradientN f g)
    (θ : HarmonicTangent.Mollifier) {δ B : ℝ} (hδ : 0 < δ)
    (hB : ∀ y, θ.profile y ≠ 0 → ‖y‖ ≤ B) (R : ℝ) :
    ∫⁻ x in ball 0 R, ‖f x - (θ.scaled δ ⋆ f) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (δ ^ 2 * B ^ 2 * ∑ a, ∫ x, ‖g a x‖ ^ 2) := by
  let K := θ.scaled δ
  let b : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨1 / ((n : ℝ) + 2), 2 / ((n : ℝ) + 2), by positivity,
      div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
  have hb1 : ∀ n, (b n).rOut ≤ 1 := by
    intro n
    dsimp [b]
    rw [div_le_one (by positivity)]
    norm_num
  have hbr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1 + 1))) atTop (𝓝 (2 * 0)) :=
      (h.comp (tendsto_add_atTop_nat 1)).const_mul 2 |>.congr (fun k => by simp)
    rw [mul_zero] at h2
    refine h2.congr (fun k => ?_)
    dsimp [b]
    rw [add_assoc]
    norm_num
    ring
  let F : ℕ → Space → H := fun n => (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  let u : ℕ → Space → H := fun n => F n - K ⋆ F n
  let u0 : Space → H := f - K ⋆ f
  have hF (n : ℕ) : MemLp (F n) 2 volume :=
    (hilbert_mollifier_norm_sq_le (b n).hasCompactSupport_normed (b n).continuous_normed
      (b n).nonneg_normed (b n).integral_normed hf).1
  have hKF (n : ℕ) : MemLp (K ⋆ F n) 2 volume :=
    (hilbert_mollifier_norm_sq_le (θ.scaled_compact hδ) (θ.scaled_contDiff δ).continuous
      (θ.scaled_nonneg hδ) (θ.scaled_mass hδ) (hF n)).1
  have hu (n : ℕ) : MemLp (u n) 2 volume := (hF n).sub (hKF n)
  have hKf : MemLp (K ⋆ f) 2 volume :=
    (hilbert_mollifier_norm_sq_le (θ.scaled_compact hδ) (θ.scaled_contDiff δ).continuous
      (θ.scaled_nonneg hδ) (θ.scaled_mass hδ) hf).1
  have hu0 : MemLp u0 2 volume := hf.sub hKf
  have hFs (n : ℕ) : ContDiff ℝ ∞ (F n) :=
    (b n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (b n).contDiff_normed (hf.locallyIntegrable (by norm_num))
  have hbound (n : ℕ) : (∫⁻ x in ball 0 R, ‖u n x‖ₑ ^ 2) ≤
      ENNReal.ofReal (δ ^ 2 * B ^ 2 * ∑ a, ∫ x, ‖g a x‖ ^ 2) := by
    have hE := mollified_weak_gradient_energy f g hf hg hw (b n)
    calc
      _ ≤ ENNReal.ofReal (δ ^ 2 * B ^ 2 * ∫ z, ‖fderiv ℝ (F n) z‖ ^ 2) :=
        smooth_mollifier_bound θ hδ hB (F n) (hFs n) hE.1 R
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hE.2 (by positivity))
  have h1 : Tendsto (fun n => eLpNorm (F n - f) 2 volume) atTop (𝓝 0) := by
    simpa only [F] using CoulombSystems.OneElectronH0.mollify_L2_tendsto b hb1 hbr hf
  have hconv (n : ℕ) : K ⋆ F n - K ⋆ f = K ⋆ (F n - f) := by
    funext x
    simp only [convolution_def]
    change (∫ y, K y • F n (x - y)) - (∫ y, K y • f (x - y)) =
      ∫ y, K y • (F n - f) (x - y)
    rw [← integral_sub]
    · apply integral_congr_ae
      exact ae_of_all _ fun y => by simp only [Pi.sub_apply, smul_sub]
    · exact (θ.scaled_compact hδ).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (θ.scaled_contDiff δ).continuous ((hF n).locallyIntegrable (by norm_num)) x
    · exact (θ.scaled_compact hδ).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (θ.scaled_contDiff δ).continuous (hf.locallyIntegrable (by norm_num)) x
  have h2 : Tendsto (fun n => eLpNorm (K ⋆ F n - K ⋆ f) 2 volume) atTop (𝓝 0) := by
    have h1t : Tendsto (fun n => eLpNorm (F n - f) 2 volume) atTop (𝓝 0) := h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1t
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
    rw [hconv n]
    exact mollifier_eLpNorm_le K (θ.scaled_compact hδ) (θ.scaled_contDiff δ).continuous
      (θ.scaled_nonneg hδ) (θ.scaled_mass hδ) ((hF n).sub hf)
  have hL2 : Tendsto (fun n => eLpNorm (u n - u0) 2 volume) atTop (𝓝 0) := by
    have hsum := h1.add h2
    rw [add_zero] at hsum
    have hsumt : Tendsto (fun n => eLpNorm (F n - f) 2 volume +
        eLpNorm (K ⋆ F n - K ⋆ f) 2 volume) atTop (𝓝 0) := hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsumt
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
    have hdiff : u n - u0 = (F n - f) - (K ⋆ F n - K ⋆ f) := by
      funext x
      dsimp [u, u0]
      abel
    rw [hdiff]
    exact eLpNorm_sub_le (by norm_num)
  have htm : TendstoInMeasure volume u atTop u0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL2
  obtain ⟨σ, -, hσ⟩ := htm.exists_seq_tendsto_ae
  change (∫⁻ x in ball 0 R, ‖u0 x‖ₑ ^ 2) ≤ _
  calc
    (∫⁻ x in ball 0 R, ‖u0 x‖ₑ ^ 2) =
        ∫⁻ x in ball 0 R, liminf (fun n => ‖u (σ n) x‖ₑ ^ 2) atTop := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hσ] with x hx
      exact ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp hx.eNorm).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x in ball 0 R, ‖u (σ n) x‖ₑ ^ 2) atTop := by
      apply lintegral_liminf_le'
      intro n
      exact (hu (σ n)).aestronglyMeasurable.restrict.eNorm.pow_const 2
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hbound (σ n))

private theorem setLIntegral_centered (c : Phys) (ρ : ℝ) (F : Phys → ℝ≥0∞) :
    (∫⁻ x in ball c ρ, F x) = ∫⁻ x in ball 0 ρ, F (c + x) := by
  let f := (ball c ρ).indicator F
  have hmem (x : Phys) : c + x ∈ ball c ρ ↔ x ∈ ball 0 ρ := by
    simp [Metric.mem_ball, dist_eq_norm]
  calc
    (∫⁻ x in ball c ρ, F x) = ∫⁻ x, f x := by rw [lintegral_indicator measurableSet_ball]
    _ = ∫⁻ x, f (c + x) := (lintegral_add_left_eq_self _ c).symm
    _ = ∫⁻ x in ball 0 ρ, F (c + x) := by
      rw [← lintegral_indicator measurableSet_ball]
      apply lintegral_congr_ae
      exact ae_of_all _ fun x => by
        by_cases hx : x ∈ ball 0 ρ
        · simp only [f, indicator_of_mem ((hmem x).2 hx), indicator_of_mem hx]
        · simp only [f, indicator_of_notMem (fun h => hx ((hmem x).1 h)),
            indicator_of_notMem hx]

private theorem weak_mollifier_bound_centered {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : Phys → H) (g : Fin 3 → Phys → H)
    (hf : MemLp f 2 volume) (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : HasHilbertWeakGradientN f g)
    (θ : HarmonicTangent.Mollifier) {δ B R : ℝ} (hδ : 0 < δ)
    (hB : ∀ y, θ.profile y ≠ 0 → ‖y‖ ≤ B) (c : Phys) :
    ∫⁻ x in ball c R, ‖f x - (θ.scaled δ ⋆ f) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (δ ^ 2 * B ^ 2 * ∑ a, ∫ x, ‖g a x‖ ^ 2) := by
  let f' : Phys → H := fun x => f (c + x)
  let g' : Fin 3 → Phys → H := fun a x => g a (c + x)
  have hf' : MemLp f' 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_left volume c)
  have hg' : ∀ a, MemLp (g' a) 2 volume := fun a =>
    (hg a).comp_measurePreserving (measurePreserving_add_left volume c)
  have hw' : HasHilbertWeakGradientN f' g' := by
    intro φ hφ hφc v
    let ψ : Phys → ℝ := fun x => φ (x - c)
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
    have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.subRight c)
    have hdev (x : Phys) : fderiv ℝ ψ (c + x) v = fderiv ℝ φ x v := by
      simp only [ψ, fderiv_comp_sub, add_sub_cancel_left]
    have hleft : (∫ x, fderiv ℝ ψ (c + x) v • f (c + x)) =
        ∫ z, fderiv ℝ ψ z v • f z :=
      integral_add_left_eq_self (μ := volume) (fun z => fderiv ℝ ψ z v • f z) c
    have hright : (∫ x, ψ (c + x) • ∑ a, v a • g a (c + x)) =
        ∫ z, ψ z • ∑ a, v a • g a z :=
      integral_add_left_eq_self (μ := volume) (fun z => ψ z • ∑ a, v a • g a z) c
    calc
      (∫ x, fderiv ℝ φ x v • f' x) = ∫ x, fderiv ℝ ψ (c + x) v • f (c + x) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by simp only [f', hdev]
      _ = ∫ z, fderiv ℝ ψ z v • f z := hleft
      _ = -∫ z, ψ z • ∑ a, v a • g a z := hw ψ hψ hψc v
      _ = -∫ x, ψ (c + x) • ∑ a, v a • g a (c + x) := congrArg Neg.neg hright.symm
      _ = -∫ x, φ x • ∑ a, v a • g' a x := by simp only [ψ, g', add_sub_cancel_left]
  have hconv (x : Phys) : (θ.scaled δ ⋆ f') x = (θ.scaled δ ⋆ f) (c + x) := by
    simp only [convolution_def]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      apply congrArg ((ContinuousLinearMap.lsmul ℝ ℝ) (θ.scaled δ y))
      dsimp [f']
      congr 1
      abel
  have henergy : (∑ a, ∫ x, ‖g' a x‖ ^ 2) = ∑ a, ∫ x, ‖g a x‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    simpa only [g'] using integral_add_left_eq_self (fun x => ‖g a x‖ ^ 2) c
  rw [setLIntegral_centered]
  simpa only [hconv, henergy] using weak_mollifier_bound f' g' hf' hg' hw' θ hδ hB R

private theorem integrableOn_comp_smul_ball {H : Type*} [NormedAddCommGroup H]
    {f : Space → H} (hf : Integrable f) {r R : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => f (r • x)) (ball 0 R) := by
  have hi : Integrable ((ball 0 (R * r)).indicator f) volume :=
    (integrable_indicator_iff measurableSet_ball).2 hf.integrableOn
  have hc := hi.comp_smul hr.ne'
  have hmem (x : Space) : r • x ∈ ball 0 (R * r) ↔ x ∈ ball 0 R := by
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    constructor
    · intro h
      have h' : r * ‖x‖ < r * R := by nlinarith
      exact lt_of_mul_lt_mul_left h' hr.le
    · intro h
      have h' := mul_lt_mul_of_pos_left h hr
      nlinarith
  rw [← integrable_indicator_iff measurableSet_ball]
  refine hc.congr (ae_of_all _ fun x => ?_)
  change (ball 0 (R * r)).indicator f (r • x) = (ball 0 R).indicator (fun x => f (r • x)) x
  by_cases hx : x ∈ ball 0 R
  · rw [indicator_of_mem ((hmem x).2 hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun hrx => hx ((hmem x).1 hrx)), indicator_of_notMem hx]

set_option maxHeartbeats 800000 in
private theorem scaledColumn_mollifier_physical {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r δ R : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (θ : HarmonicTangent.Mollifier) (u : Phys → ColumnSpace (Λ.supercell l hl) (spectators M l))
    (hu : ∀ x ∈ ball (0 : Space) R, u (c + r • x) = E.chartColumn c (r • x))
    (huc : ∀ x ∈ ball (0 : Space) R, ∀ y, θ.scaled δ y ≠ 0 →
      u (c + r • (x - y)) = E.chartColumn c (r • (x - y))) (x : Space) (hx : x ∈ ball 0 R) :
    E.scaledColumn c r x - (θ.scaled δ ⋆ E.scaledColumn c r) x =
      (((Real.sqrt (r ^ 3 / (E.gaussMass c r).toReal) : ℝ) : ℂ) •
        (u (c + r • x) - (θ.scaled (r * δ) ⋆ u) (c + r • x))) := by
  let K := θ.scaled δ
  let Q := θ.scaled (r * δ)
  let α : ℂ := ((Real.sqrt (r ^ 3 / (E.gaussMass c r).toReal) : ℝ) : ℂ)
  have hrδ : 0 < r * δ := mul_pos hr hδ
  have hQ (y : Space) : Q (r • y) = (r ^ 3)⁻¹ * K y := by
    have harg : (r * δ)⁻¹ • (r • y) = δ⁻¹ • y := by
      rw [smul_smul]
      congr 1
      field_simp [hr.ne', hδ.ne']
    dsimp [Q, K, HarmonicTangent.Mollifier.scaled]
    rw [harg]
    field_simp [hr.ne', hδ.ne']
  have hsub := Measure.integral_comp_smul (volume : Measure Space)
    (fun z => Q z • u (c + r • x - z)) r
  have hdim : Module.finrank ℝ Space = 3 := by simp
  rw [hdim, abs_of_pos (inv_pos.2 (pow_pos hr 3))] at hsub
  have hsub' : (r ^ 3)⁻¹ • (∫ y, K y • u (c + r • (x - y))) =
      (r ^ 3)⁻¹ • ∫ z, Q z • u (c + r • x - z) := by
    calc
      _ = ∫ y, (r ^ 3)⁻¹ • (K y • u (c + r • (x - y))) := (integral_smul _ _).symm
      _ = ∫ y, Q (r • y) • u (c + r • x - r • y) := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change (r ^ 3)⁻¹ • (K y • u (c + r • (x - y))) =
            Q (r • y) • u (c + r • x - r • y)
          rw [hQ, smul_smul]
          congr 1
          simp only [smul_sub]
          abel
      _ = _ := hsub
  have hJ : (∫ y, K y • u (c + r • (x - y))) = ∫ z, Q z • u (c + r • x - z) := by
    exact smul_right_injective _ (inv_ne_zero (pow_ne_zero 3 hr.ne')) hsub'
  have hconv : (K ⋆ E.scaledColumn c r) x = α • (Q ⋆u) (c + r • x) := by
    change (∫ y, K y • E.scaledColumn c r (x - y)) = α • ∫ z, Q z • u (c + r • x - z)
    calc
      _ = ∫ y, K y • (α • u (c + r • (x - y))) := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          by_cases hy : K y = 0
          · simp [hy]
          · calc
              K y • E.scaledColumn c r (x - y) = K y • (α • E.chartColumn c (r • (x - y))) := rfl
              _ = K y • (α • u (c + r • (x - y))) := by rw [← huc x hx y hy]
      _ = α • ∫ y, K y • u (c + r • (x - y)) := by
        rw [← integral_smul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change K y • (α • u (c + r • (x - y))) = α • (K y • u (c + r • (x - y)))
          rw [smul_comm]
      _ = _ := by rw [hJ]
  change E.scaledColumn c r x - (K ⋆ E.scaledColumn c r) x = α • (u (c + r • x) - (Q ⋆u) (c + r • x))
  rw [hconv, hu x hx]
  exact (smul_sub α _ _).symm

private theorem setIntegral_centered (c : Phys) (ρ : ℝ) (F : Phys → ℝ) :
    (∫ x in ball c ρ, F x) = ∫ x in ball 0 ρ, F (c + x) := by
  let f := (ball c ρ).indicator F
  have hmem (x : Phys) : c + x ∈ ball c ρ ↔ x ∈ ball 0 ρ := by
    simp [Metric.mem_ball, dist_eq_norm]
  calc
    (∫ x in ball c ρ, F x) = ∫ x, f x := by rw [integral_indicator measurableSet_ball]
    _ = ∫ x, f (c + x) := (integral_add_left_eq_self f c).symm
    _ = ∫ x in ball 0 ρ, F (c + x) := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        by_cases hx : x ∈ ball 0 ρ
        · simp only [f, indicator_of_mem ((hmem x).2 hx), indicator_of_mem hx]
        · simp only [f, indicator_of_notMem (fun h => hx ((hmem x).1 h)),
            indicator_of_notMem hx]

private theorem setIntegral_affine_ball (c : Phys) {r R : ℝ} (hr : 0 < r)
    (F : Phys → ℝ) :
    (∫ x in ball 0 R, F (c + r • x)) = (r ^ 3)⁻¹ * ∫ z in ball c (R * r), F z := by
  have hsub := Measure.setIntegral_comp_smul_of_pos (volume : Measure Space)
    (fun z => F (c + z)) (ball 0 R) hr
  have hball : r • ball (0 : Space) R = ball 0 (R * r) := by
    rw [_root_.smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_comm r R]
  rw [hball, show Module.finrank ℝ Space = 3 by simp, smul_eq_mul] at hsub
  calc
    _ = (r ^ 3)⁻¹ * ∫ z in ball 0 (R * r), F (c + z) := hsub
    _ = _ := congrArg (fun z : ℝ => (r ^ 3)⁻¹ * z) (setIntegral_centered c (R * r) F).symm

set_option maxHeartbeats 800000 in
private theorem scaledColumn_mollifier_bound {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r δ R C B : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (θ : HarmonicTangent.Mollifier) (u : Phys → ColumnSpace (Λ.supercell l hl) (spectators M l))
    (gu : Fin 3 → Phys → ColumnSpace (Λ.supercell l hl) (spectators M l))
    (hfu : MemLp u 2 volume) (hgu : ∀ a, MemLp (gu a) 2 volume)
    (hwu : HasHilbertWeakGradient u gu)
    (hB : ∀ y, θ.profile y ≠ 0 → ‖y‖ ≤ B)
    (hu : ∀ x ∈ ball (0 : Space) R, u (c + r • x) = E.chartColumn c (r • x))
    (huc : ∀ x ∈ ball (0 : Space) R, ∀ y, θ.scaled δ y ≠ 0 →
      u (c + r • (x - y)) = E.chartColumn c (r • (x - y)))
    (hE : r ^ 2 * (∑ a, ∫ x, ‖gu a x‖ ^ 2) ≤ C * (E.gaussMass c r).toReal) :
    ∫⁻ x in ball 0 R, ‖E.scaledColumn c r x - (θ.scaled δ ⋆ E.scaledColumn c r) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((C * B ^ 2) * δ ^ 2) := by
  let Q := θ.scaled (r * δ)
  have hrδ : 0 < r * δ := mul_pos hr hδ
  have hQu : MemLp (Q ⋆u) 2 volume :=
    (hilbert_mollifier_norm_sq_le (θ.scaled_compact hrδ) (θ.scaled_contDiff _).continuous
      (θ.scaled_nonneg hrδ) (θ.scaled_mass hrδ) hfu).1
  have hErr : Integrable (fun z => ‖u z - (Q ⋆u) z‖ ^ 2) :=
    (hfu.sub hQu).integrable_norm_pow (by norm_num)
  have hErrOn : IntegrableOn (fun z => ‖u z - (Q ⋆u) z‖ ^ 2) (ball c (R * r)) :=
    hErr.integrableOn
  have hErrCenter : Integrable (fun z => ‖u (c + z) - (Q ⋆u) (c + z)‖ ^ 2) := by
    simpa only using hErr.comp_add_left c
  have hWeakReal : (∫ z in ball c (R * r), ‖u z - (Q ⋆u) z‖ ^ 2) ≤
      (r * δ) ^ 2 * B ^ 2 * ∑ a, ∫ x, ‖gu a x‖ ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    rw [← setLIntegral_enorm_sq_eq_ofReal hErrOn]
    exact weak_mollifier_bound_centered u gu hfu hgu hwu θ hrδ hB c
  have hnorm (x : Space) (hx : x ∈ ball 0 R) :
      ‖E.scaledColumn c r x - (θ.scaled δ ⋆ E.scaledColumn c r) x‖ ^ 2 =
        (r ^ 3 / (E.gaussMass c r).toReal) * ‖u (c + r • x) - (Q ⋆u) (c + r • x)‖ ^ 2 := by
    rw [scaledColumn_mollifier_physical E c hr hδ θ u hu huc x hx, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (pow_pos hr 3).le ENNReal.toReal_nonneg)]
  have hlocal : IntegrableOn (fun x =>
      ‖E.scaledColumn c r x - (θ.scaled δ ⋆ E.scaledColumn c r) x‖ ^ 2) (ball 0 R) := by
    refine IntegrableOn.congr_fun ((integrableOn_comp_smul_ball hErrCenter hr).const_mul
      (r ^ 3 / (E.gaussMass c r).toReal)) (fun x hx => ?_) measurableSet_ball
    exact (hnorm x hx).symm
  rw [setLIntegral_enorm_sq_eq_ofReal hlocal]
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  calc
    (∫ x in ball 0 R, ‖E.scaledColumn c r x - (θ.scaled δ ⋆ E.scaledColumn c r) x‖ ^ 2) =
        (r ^ 3 / (E.gaussMass c r).toReal) *
          ∫ x in ball 0 R, ‖u (c + r • x) - (Q ⋆u) (c + r • x)‖ ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_ball hnorm
    _ = ((E.gaussMass c r).toReal)⁻¹ * ∫ z in ball c (R * r), ‖u z - (Q ⋆u) z‖ ^ 2 := by
      have haff := setIntegral_affine_ball (R := R) c hr
        (fun z => ‖u z - (Q ⋆u) z‖ ^ 2)
      beta_reduce at haff
      rw [haff]
      field_simp [hr.ne']
    _ ≤ ((E.gaussMass c r).toReal)⁻¹ *
        ((r * δ) ^ 2 * B ^ 2 * ∑ a, ∫ x, ‖gu a x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hWeakReal (by positivity)
    _ ≤ (C * B ^ 2) * δ ^ 2 := by
      have hE0 : 0 ≤ ∑ a, ∫ x, ‖gu a x‖ ^ 2 := by positivity
      have hC : r ^ 2 * (∑ a, ∫ x, ‖gu a x‖ ^ 2) ≤ C * (E.gaussMass c r).toReal := hE
      calc
        ((E.gaussMass c r).toReal)⁻¹ * ((r * δ) ^ 2 * B ^ 2 * ∑ a, ∫ x, ‖gu a x‖ ^ 2) =
            δ ^ 2 * B ^ 2 * (r ^ 2 * (∑ a, ∫ x, ‖gu a x‖ ^ 2) /
              (E.gaussMass c r).toReal) := by ring
        _ ≤ δ ^ 2 * B ^ 2 * C := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (div_le_iff₀ hm).2 hC
        _ = (C * B ^ 2) * δ ^ 2 := by ring

set_option maxHeartbeats 800000 in
private theorem chart_gradient_component_integral_bound {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b) (a : Fin 3)
    (C D ρ : ℝ) (support : tsupport χ ⊆ ball c ρ) (hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hC : ∀ x a, ‖gradient χ x a‖ ≤ C) (hD : ∀ x, ‖χ x‖ ≤ D)
    (hmass : IntegrableOn (fun y => ‖(Λ.supercell l hl).lift E.column y‖ ^ 2) (ball c ρ))
    (hkin : IntegrableOn (fun y => (Λ.supercell l hl).lift E.rellichKinetic y) (ball c ρ)) :
    (∫ y, ‖gradient χ y a • (Λ.supercell l hl).lift E.column y +
        χ y • (Λ.supercell l hl).lift (E.columnGrad a) y‖ ^ 2) ≤
      2 * C ^ 2 * (∫ y in ball c ρ, ‖(Λ.supercell l hl).lift E.column y‖ ^ 2) +
        2 * D ^ 2 * (∫ y in ball c ρ, (Λ.supercell l hl).lift E.rellichKinetic y) := by
  let S := Λ.supercell l hl
  let F := S.lift E.column
  let G := S.lift (E.columnGrad a)
  let T := S.lift E.rellichKinetic
  have hleft : Integrable (fun y => ‖gradient χ y a • F y + χ y • G y‖ ^ 2) :=
    (E.column_chartGradient_memLp b χ smooth compact inside a).integrable_norm_pow (by norm_num)
  have hmi : Integrable ((ball c ρ).indicator fun y => ‖F y‖ ^ 2) :=
    (integrable_indicator_iff measurableSet_ball).2 hmass
  have hki : Integrable ((ball c ρ).indicator T) :=
    (integrable_indicator_iff measurableSet_ball).2 hkin
  have hdom : Integrable (fun y => 2 * C ^ 2 * (ball c ρ).indicator (fun y => ‖F y‖ ^ 2) y +
      2 * D ^ 2 * (ball c ρ).indicator T y) := (hmi.const_mul _).add (hki.const_mul _)
  calc
    _ ≤ ∫ y, (2 * C ^ 2 * (ball c ρ).indicator (fun y => ‖F y‖ ^ 2) y +
        2 * D ^ 2 * (ball c ρ).indicator T y) := by
      apply integral_mono hleft hdom
      intro y
      change ‖gradient χ y a • F y + χ y • G y‖ ^ 2 ≤
        2 * C ^ 2 * (ball c ρ).indicator (fun y => ‖F y‖ ^ 2) y +
          2 * D ^ 2 * (ball c ρ).indicator T y
      by_cases hy : y ∈ ball c ρ
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        have hA : ‖gradient χ y a • F y‖ ≤ C * ‖F y‖ := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hC y a) (norm_nonneg _)
        have hB : ‖χ y • G y‖ ≤ D * ‖G y‖ := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hD y) (norm_nonneg _)
        have hA2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hA
        have hB2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hB
        have hadd := norm_add_le (gradient χ y a • F y) (χ y • G y)
        have hadd2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hadd
        have hGT : ‖G y‖ ^ 2 ≤ T y := by
          change ‖E.columnGrad a (greenProjection S y)‖ ^ 2 ≤
            ∑ b : Fin 3, ‖E.columnGrad b (greenProjection S y)‖ ^ 2
          exact Finset.single_le_sum (fun b _ => sq_nonneg ‖E.columnGrad b (greenProjection S y)‖)
            (Finset.mem_univ a)
        nlinarith [sq_nonneg (C * ‖F y‖ - D * ‖G y‖),
          norm_nonneg (gradient χ y a • F y + χ y • G y)]
      · have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (support h)
        have hd0 : fderiv ℝ χ y = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hd
          exact hy (support (tsupport_fderiv_subset ℝ hd))
        simp [hχ0, gradient, hd0]
        have hm0 : 0 ≤ (ball c ρ).indicator (fun y => ‖F y‖ ^ 2) y :=
          indicator_nonneg (fun _ _ => sq_nonneg _) y
        have hk0 : 0 ≤ (ball c ρ).indicator T y :=
          indicator_nonneg (fun y _ => E.rellichKinetic_nonneg _) y
        positivity
    _ = 2 * C ^ 2 * (∫ y in ball c ρ, ‖F y‖ ^ 2) +
        2 * D ^ 2 * (∫ y in ball c ρ, T y) := by
      have h := integral_add (hmi.const_mul (2 * C ^ 2)) (hki.const_mul (2 * D ^ 2))
      rw [integral_const_mul, integral_const_mul, integral_indicator measurableSet_ball,
        integral_indicator measurableSet_ball] at h
      simpa only [mul_assoc] using h

private theorem gradient_scaled_sub (χ : Phys → ℝ) (r : ℝ) (c y : Phys) (a : Fin 3) :
    gradient (fun z => χ (r⁻¹ • (z - c))) y a =
      r⁻¹ * gradient χ (r⁻¹ • (y - c)) a := by
  have hsub : fderiv ℝ (fun z => χ (r⁻¹ • (z - c))) y =
      fderiv ℝ (fun w => χ (r⁻¹ • w)) (y - c) :=
    fderiv_comp_sub (𝕜 := ℝ) (f := fun w => χ (r⁻¹ • w)) c (x := y)
  have hsmul : fderiv ℝ (fun w => χ (r⁻¹ • w)) (y - c) =
      r⁻¹ • fderiv ℝ χ (r⁻¹ • (y - c)) :=
    fderiv_comp_smul (𝕜 := ℝ) (f := χ) (x := y - c) r⁻¹
  simp only [gradient, hsub, hsmul, map_smul]
  rfl

private theorem integrableOn_add_left_ball {H : Type*} [NormedAddCommGroup H]
    {f : Phys → H} {ρ : ℝ} (hf : IntegrableOn f (ball 0 ρ)) (c : Phys) :
    IntegrableOn (fun y => f (y - c)) (ball c ρ) := by
  have hi : Integrable ((ball 0 ρ).indicator f) volume :=
    (integrable_indicator_iff measurableSet_ball).2 hf
  have hc := hi.comp_add_left (-c)
  rw [← integrable_indicator_iff measurableSet_ball]
  refine hc.congr (ae_of_all _ fun y => ?_)
  change (ball 0 ρ).indicator f (-c + y) = (ball c ρ).indicator (fun y => f (y - c)) y
  have hmem : y + -c ∈ ball 0 ρ ↔ y ∈ ball c ρ := by
    simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
  have hmem' : -c + y ∈ ball 0 ρ ↔ y ∈ ball c ρ := by simpa only [add_comm] using hmem
  by_cases hy : y ∈ ball c ρ
  · rw [indicator_of_mem (hmem'.2 hy), indicator_of_mem hy]
    congr 1
    abel
  · rw [indicator_of_notMem (fun h => hy (hmem'.1 h)), indicator_of_notMem hy]

private theorem lpSingle_enorm {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ k, NormedAddCommGroup (G k)] (k : ι) (v : G k) :
    ‖lp.single 2 k v‖ₑ = ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, lp.norm_single (by norm_num)]

private theorem conv_lpSingle {ι : Type*} [DecidableEq ι] (Gf : ι → Type*)
    [∀ k, NormedAddCommGroup (Gf k)] [∀ k, InnerProductSpace ℂ (Gf k)]
    [∀ k, CompleteSpace (Gf k)] (k : ι) (K : Space → ℝ) (f : Space → Gf k) (x : Space) :
    (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => lp.single 2 k (f y)) x =
      lp.single 2 k ((K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) := by
  have h := (tangentSingleIsometry Gf k).integral_comp_comm (μ := volume) (fun y => K y • f (x - y))
  rw [convolution_def, convolution_def]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h
  exact (lp.single_smul 2 k (K y) _).symm

private theorem tangentColumn_mollifier_error {M : NeutralMotif Λ} (G : GroundSequence M)
    (c : Phys) (r : ℕ → ℝ) (j : ℕ → ℕ) (i : ℕ) (K : Space → ℝ) (x : Space) :
    G.tangentColumn c r j i x - (K ⋆ G.tangentColumn c r j i) x =
      lp.single 2 (j i) ((G.ensemble (j i)).scaledColumn c (r i) x -
        (K ⋆ (G.ensemble (j i)).scaledColumn c (r i)) x) := by
  have hconv := conv_lpSingle (Gf := fun k => ColumnSpace (Λ.supercell (G.size k) (G.size_pos k))
    (spectators M (G.size k))) (j i) K ((G.ensemble (j i)).scaledColumn c (r i)) x
  refine Eq.trans (congrArg (fun z => G.tangentColumn c r j i x - z) hconv) ?_
  exact (map_sub (lp.lsingle (𝕜 := ℂ) 2 (j i)) _ _).symm

private theorem hasHilbertWeakGradient_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f f' : Phys → H} {g g' : Fin 3 → Phys → H}
    (hw : HasHilbertWeakGradient f g) (hw' : HasHilbertWeakGradient f' g')
    (hf : LocallyIntegrable f volume) (hf' : LocallyIntegrable f' volume)
    (hg : ∀ a, LocallyIntegrable (g a) volume) (hg' : ∀ a, LocallyIntegrable (g' a) volume) :
    HasHilbertWeakGradient (fun x => f x + f' x) (fun a x => g a x + g' a x) := by
  intro φ hφ hc v
  have hA (u : Phys → H) (hu : LocallyIntegrable u volume) :
      Integrable (fun x => fderiv ℝ φ x v • u x) :=
    hu.integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have hB (G : Fin 3 → Phys → H) (hG : ∀ a, LocallyIntegrable (G a) volume) :
      Integrable (fun x => φ x • ∑ a, v a • G a x) := by
    apply LocallyIntegrable.integrable_smul_left_of_hasCompactSupport _ hφ.continuous hc
    apply locallyIntegrable_finsetSum
    exact fun a _ => (hG a).smul (v a)
  simp only [smul_add, Finset.sum_add_distrib, integral_add (hA f hf) (hA f' hf'),
    integral_add (hB g hg) (hB g' hg'), hw φ hφ hc v, hw' φ hφ hc v, neg_add]

private theorem hasHilbertWeakGradient_finsetSum {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : Finset ι)
    (u : ι → Phys → H) (g : ι → Fin 3 → Phys → H)
    (hu : ∀ q ∈ T, MemLp (u q) 2 volume) (hg : ∀ q ∈ T, ∀ a, MemLp (g q a) 2 volume)
    (hw : ∀ q ∈ T, HasHilbertWeakGradient (u q) (g q)) :
    HasHilbertWeakGradient (fun x => ∑ q ∈ T, u q x) (fun a x => ∑ q ∈ T, g q a x) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro φ hφ hc v; simp
  | @insert q T hq ih =>
    simp only [Finset.sum_insert hq]
    apply hasHilbertWeakGradient_add (hw q (Finset.mem_insert_self _ _))
      (ih (fun z hz => hu z (Finset.mem_insert_of_mem hz))
        (fun z hz => hg z (Finset.mem_insert_of_mem hz))
        (fun z hz => hw z (Finset.mem_insert_of_mem hz)))
    · exact (hu q (Finset.mem_insert_self _ _)).locallyIntegrable (by norm_num)
    · exact (memLp_finsetSum T fun z hz => hu z (Finset.mem_insert_of_mem hz)).locallyIntegrable
        (by norm_num)
    · exact fun a => (hg q (Finset.mem_insert_self _ _) a).locallyIntegrable (by norm_num)
    · exact fun a => (memLp_finsetSum T fun z hz =>
        hg z (Finset.mem_insert_of_mem hz) a).locallyIntegrable (by norm_num)

private theorem column_compactCutoff_weakGradient {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) :
    ∃ gu : Fin 3 → Phys → ColumnSpace (Λ.supercell l hl) (spectators M l),
      MemLp (fun y => χ y • (Λ.supercell l hl).lift E.column y) 2 volume ∧
      (∀ a, MemLp (gu a) 2 volume) ∧
      HasHilbertWeakGradient (fun y => χ y • (Λ.supercell l hl).lift E.column y) gu := by
  classical
  obtain ⟨ρ, hρ, hchart⟩ := supercell_chart_radius Λ
  choose b hb using fun q : Phys => hchart l hl q
  have coverAll : (Set.univ : Set Phys) ⊆ ⋃ q : Phys, ball q ρ :=
    fun x _ => mem_iUnion.2 ⟨x, mem_ball_self hρ⟩
  obtain ⟨T, hT⟩ := compact.elim_finite_subcover (fun q : Phys => ball q ρ)
    (fun _ => isOpen_ball) ((subset_univ _).trans coverAll)
  have covers : tsupport χ ⊆ ⋃ q : T, ball (q : Phys) ρ := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hqT, hxq⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨⟨q, hqT⟩, hxq⟩
  obtain ⟨π, hπ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Phys))
    (isClosed_tsupport χ) (fun q : T => ball (q : Phys) ρ) (fun _ => isOpen_ball) covers
  let ψ : T → Phys → ℝ := fun q => (π q : Phys → ℝ) * χ
  have hψs (q : T) : ContDiff ℝ ∞ (ψ q) :=
    (contMDiff_iff_contDiff.mp (π q).contMDiff).mul smooth
  have hψc (q : T) : HasCompactSupport (ψ q) := compact.mul_left
  have hψin (q : T) : tsupport (ψ q) ⊆ hardyChartRegion (Λ.supercell l hl) (b q) :=
    tsupport_mul_subset_left.trans ((hπ q).trans (hb q))
  let u : T → Phys → ColumnSpace (Λ.supercell l hl) (spectators M l) := fun q y =>
    ψ q y • (Λ.supercell l hl).lift E.column y
  let gu : T → Fin 3 → Phys → ColumnSpace (Λ.supercell l hl) (spectators M l) := fun q a y =>
    gradient (ψ q) y a • (Λ.supercell l hl).lift E.column y +
      ψ q y • (Λ.supercell l hl).lift (E.columnGrad a) y
  have hu (q : T) : MemLp (u q) 2 volume := E.column_chart_memLp (b q) (ψ q) (hψs q) (hψc q) (hψin q)
  have hgu (q : T) (a : Fin 3) : MemLp (gu q a) 2 volume :=
    E.column_chartGradient_memLp (b q) (ψ q) (hψs q) (hψc q) (hψin q) a
  have hw (q : T) : HasHilbertWeakGradient (u q) (gu q) :=
    E.column_chart_weakGradient (b q) (ψ q) (hψs q) (hψc q) (hψin q)
  let U : Phys → ColumnSpace (Λ.supercell l hl) (spectators M l) := fun y => ∑ q, u q y
  let G : Fin 3 → Phys → ColumnSpace (Λ.supercell l hl) (spectators M l) := fun a y =>
    ∑ q, gu q a y
  have hU : MemLp U 2 volume := memLp_finsetSum Finset.univ fun q _ => hu q
  have hG (a : Fin 3) : MemLp (G a) 2 volume := memLp_finsetSum Finset.univ fun q _ => hgu q a
  have hW : HasHilbertWeakGradient U G :=
    hasHilbertWeakGradient_finsetSum Finset.univ u gu (fun q _ => hu q)
      (fun q _ => hgu q) (fun q _ => hw q)
  have hsum : (fun y => ∑ q : T, ψ q y) = χ := by
    funext y
    by_cases hy : y ∈ tsupport χ
    · have eqn := π.sum_finsupport' y hy (Finset.subset_univ _)
      simp only [ψ, Pi.mul_apply, ← Finset.sum_mul, eqn, one_mul]
    · have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [ψ, hχ0]
  have hUeq : U = fun y => χ y • (Λ.supercell l hl).lift E.column y := by
    funext y
    change (∑ q : T, ψ q y • (Λ.supercell l hl).lift E.column y) = _
    rw [← Finset.sum_smul, show (∑ q : T, ψ q y) = χ y from congrFun hsum y]
  refine ⟨G, ?_, hG, ?_⟩
  · rw [← hUeq]
    exact hU
  · rw [← hUeq]
    exact hW

set_option maxHeartbeats 800000 in
private theorem scaled_cutoff_energy_bound {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    {r B C0 Ck p ρ : ℝ} (support : tsupport χ ⊆ ball c ρ) (hr : 0 < r) (hB : 0 < B) (hC0 : 0 ≤ C0) (hCk : 0 ≤ Ck)
    (hp : 0 ≤ p) (hC : ∀ x a, ‖gradient χ x a‖ ≤ C0 / r) (hD : ∀ x, ‖χ x‖ ≤ 1)
    (hmassI : IntegrableOn (fun y => ‖(Λ.supercell l hl).lift E.column y‖ ^ 2) (ball c ρ))
    (hkinI : IntegrableOn (fun y => (Λ.supercell l hl).lift E.rellichKinetic y) (ball c ρ))
    (hmass : (∫ y in ball c ρ, ‖(Λ.supercell l hl).lift E.column y‖ ^ 2) ≤
      Real.exp (1 / 2 : ℝ) * (E.gaussMass c (B * r)).toReal)
    (hdouble : (E.gaussMass c (B * r)).toReal ≤ B ^ p * (E.gaussMass c r).toReal)
    (hkin : r ^ 2 * ∫ y in ball c ρ, (Λ.supercell l hl).lift E.rellichKinetic y ≤
      Ck * (E.gaussMass c r).toReal) :
    r ^ 2 * (∑ a, ∫ y, ‖gradient χ y a • (Λ.supercell l hl).lift E.column y +
        χ y • (Λ.supercell l hl).lift (E.columnGrad a) y‖ ^ 2) ≤
      (6 * C0 ^ 2 * Real.exp (1 / 2 : ℝ) * B ^ p + 6 * Ck) * (E.gaussMass c r).toReal := by
  let S := Λ.supercell l hl
  let Mball := ∫ y in ball c ρ, ‖S.lift E.column y‖ ^ 2
  let Tball := ∫ y in ball c ρ, S.lift E.rellichKinetic y
  have hcomp (a : Fin 3) := chart_gradient_component_integral_bound E c b χ smooth compact inside a
    (C0 / r) 1 ρ support (by positivity) zero_le_one hC hD hmassI hkinI
  have hcomp' (a : Fin 3) : r ^ 2 * (∫ y, ‖gradient χ y a • S.lift E.column y +
      χ y • S.lift (E.columnGrad a) y‖ ^ 2) ≤ 2 * C0 ^ 2 * Mball + 2 * r ^ 2 * Tball := by
    have h := mul_le_mul_of_nonneg_left (hcomp a) (sq_nonneg r)
    calc
      _ ≤ r ^ 2 * (2 * (C0 / r) ^ 2 * Mball + 2 * (1 : ℝ) ^ 2 * Tball) := h
      _ = 2 * C0 ^ 2 * Mball + 2 * r ^ 2 * Tball := by
        field_simp [hr.ne']
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hcomp' a
  rw [← Finset.mul_sum] at hsum
  have hm : Mball ≤ Real.exp (1 / 2 : ℝ) * B ^ p * (E.gaussMass c r).toReal := by
    calc
      Mball ≤ Real.exp (1 / 2 : ℝ) * (E.gaussMass c (B * r)).toReal := hmass
      _ ≤ Real.exp (1 / 2 : ℝ) * (B ^ p * (E.gaussMass c r).toReal) :=
        mul_le_mul_of_nonneg_left hdouble (Real.exp_pos _).le
      _ = Real.exp (1 / 2 : ℝ) * B ^ p * (E.gaussMass c r).toReal := by ring
  calc
    _ ≤ ∑ _a : Fin 3, (2 * C0 ^ 2 * Mball + 2 * r ^ 2 * Tball) := hsum
    _ = 6 * C0 ^ 2 * Mball + 6 * r ^ 2 * Tball := by simp [Fin.sum_univ_three]; ring
    _ ≤ 6 * C0 ^ 2 * (Real.exp (1 / 2 : ℝ) * B ^ p * (E.gaussMass c r).toReal) +
        6 * (Ck * (E.gaussMass c r).toReal) := by
      have h1 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 6 * C0 ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hkin (by norm_num : (0 : ℝ) ≤ 6)
      convert add_le_add h1 h2 using 1 <;> ring
    _ = (6 * C0 ^ 2 * Real.exp (1 / 2 : ℝ) * B ^ p + 6 * Ck) *
        (E.gaussMass c r).toReal := by ring

set_option maxHeartbeats 800000 in
theorem tangentColumn_moll_tail {M : NeutralMotif Λ}
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a) {G : GroundSequence M}
    (hanc : G.Anchored c (a / 96)) {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (D : G.TangentDiagonal c ℓ r j) (θ : HarmonicTangent.Mollifier) (R : ℝ) :
    ∃ N : ℕ, ∃ C : ℝ, ∀ i : ℕ, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ∫⁻ x in ball 0 R, ‖G.tangentColumn c r j (i + N) x -
        (θ.scaled δ ⋆ G.tangentColumn c r j (i + N)) x‖ₑ ^ 2 ≤
          ENNReal.ofReal (C * δ ^ 2) := by
  obtain ⟨B0, hB0⟩ := θ.compact.isCompact.isBounded.subset_ball (0 : Space)
  let B := max B0 1
  have hBpos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB : ∀ y, θ.profile y ≠ 0 → ‖y‖ ≤ B := by
    intro y hy
    exact (mem_ball_zero_iff.1 (hB0 (subset_closure hy))).le.trans (le_max_left _ _)
  let A := |R| + B + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let χ0 : ContDiffBump (0 : Space) := ⟨A, A + 1, hA, by linarith⟩
  have hgradcont : Continuous (gradient χ0) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      ((χ0.contDiff (n := 1)).continuous_fderiv (by simp))
  have hgradcompact : HasCompactSupport (gradient χ0) :=
    (χ0.hasCompactSupport.fderiv ℝ).comp_left
      (by simp : (InnerProductSpace.toDual ℝ Space).symm 0 = 0)
  obtain ⟨C0, hC0bound⟩ := hgradcompact.exists_bound_of_continuous hgradcont
  have hC00 : 0 ≤ C0 := (norm_nonneg _).trans (hC0bound 0)
  obtain ⟨Ns, hNs, r₀, hr₀, m, hm, hF1⟩ := frequency_ceiling M hmom hH hT c a ha hsep G hanc
  let p := 3 + 2 * Ns
  let S0 := A + 2
  have hS0 : 0 < S0 := by dsimp [S0]; positivity
  obtain ⟨Ck, hCk, rk, hrk, hkin⟩ := scaled_kinetic M hmom hH hT c a ha hsep G hanc S0 hS0
  obtain ⟨L0, hchart⟩ := freqAsm_chart Λ 1
  have hsmall : Tendsto (fun i => S0 * r i) atTop (𝓝 0) := by
    simpa using D.radius_tendsto.const_mul S0
  have hev : ∀ᶠ i in atTop,
      (((∀ t, 0 < t → t ≤ r₀ → G.freq c (j i) t ≤ Ns) ∧
        (∀ t s, 0 < t → 1 ≤ s → s * t ≤ r₀ →
          G.mass c (j i) (s * t) ≤ s ^ (3 + 2 * Ns) * G.mass c (j i) t) ∧
        (∀ t, 0 < t → t ≤ r₀ → m * t ^ (3 + 2 * Ns) ≤ G.mass c (j i) t)) ∧
        (∀ t, 0 < t → t ≤ rk →
          IntegrableOn (fun x => (G.ensemble (j i)).rellichKinetic
            (greenProjection (Λ.supercell (G.size (j i)) (G.size_pos (j i))) (c + x)))
            (ball 0 (S0 * t)) ∧
          t ^ 2 * ∫ x in ball 0 (S0 * t), (G.ensemble (j i)).rellichKinetic
            (greenProjection (Λ.supercell (G.size (j i)) (G.size_pos (j i))) (c + x)) ≤
            Ck * G.mass c (j i) t)) ∧
      (L0 ≤ G.size (j i) ∧ S0 * r i ≤ min 1 (min r₀ rk)) :=
    by
      have h1 := D.index_tendsto.eventually hF1
      have h2 := D.index_tendsto.eventually hkin
      have h3 := (G.size_tendsto.comp D.index_tendsto).eventually_ge_atTop L0
      have h4 := hsmall.eventually
        (eventually_le_nhds (lt_min one_pos (lt_min hr₀ hrk)))
      filter_upwards [h1, h2, h3, h4] with i ha hb hc hd
      exact ⟨⟨ha, hb⟩, hc, hd⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let C := 6 * C0 ^ 2 * Real.exp (1 / 2 : ℝ) * S0 ^ p + 6 * Ck
  refine ⟨N, C * B ^ 2, fun i δ hδ => ?_⟩
  let k := i + N
  have hk := hN k (by omega)
  have hr : 0 < r k := D.radius_pos k
  have hδ0 : 0 < δ := hδ.1
  let E := G.ensemble (j k)
  let S := Λ.supercell (G.size (j k)) (G.size_pos (j k))
  obtain ⟨b, hchart⟩ := hchart (G.size (j k)) (G.size_pos (j k)) hk.2.1 c
  let χ : Phys → ℝ := fun y => χ0 ((r k)⁻¹ • (y - c))
  let u : Phys → ColumnSpace S (spectators M (G.size (j k))) := fun y => χ y • S.lift E.column y
  let gu : Fin 3 → Phys → ColumnSpace S (spectators M (G.size (j k))) := fun a y =>
    gradient χ y a • S.lift E.column y + χ y • S.lift (E.columnGrad a) y
  have hχs : ContDiff ℝ ∞ χ :=
    χ0.contDiff.comp ((contDiff_const_smul _).comp (contDiff_id.sub contDiff_const))
  have hχc : HasCompactSupport χ := by
    dsimp [χ]
    exact (χ0.hasCompactSupport.comp_smul (inv_ne_zero hr.ne')).comp_homeomorph
      (Homeomorph.subRight c)
  have hclosed : tsupport χ ⊆ closedBall c ((A + 1) * r k) := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hy0 : χ0 ((r k)⁻¹ • (y - c)) ≠ 0 := by
      intro hz
      exact hy (by simp [χ, hz])
    have hmem : (r k)⁻¹ • (y - c) ∈ closedBall 0 (A + 1) := by
      rw [← χ0.tsupport_eq]
      exact subset_closure hy0
    have hn : ‖(r k)⁻¹ • (y - c)‖ ≤ A + 1 := by
      rwa [mem_closedBall_zero_iff] at hmem
    have hn' : ‖y - c‖ / r k ≤ A + 1 := by
      simpa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div] using hn
    have hn'' := (div_le_iff₀ hr).1 hn'
    simpa [mem_closedBall, dist_eq_norm] using hn''
  have hsubball : tsupport χ ⊆ ball c (S0 * r k) := by
    refine hclosed.trans (closedBall_subset_ball ?_)
    dsimp [S0]
    exact mul_lt_mul_of_pos_right (by linarith) hr
  have hinside : tsupport χ ⊆ hardyChartRegion S b := by
    intro y hy
    apply hchart
    have hy' := hsubball hy
    rw [mem_closedBall]
    have h1 : S0 * r k ≤ 1 := hk.2.2.trans (min_le_left _ _)
    exact (mem_ball.1 hy').le.trans h1
  have hone {z : Space} (hz : ‖z‖ < A) : χ (c + r k • z) = 1 := by
    apply χ0.one_of_mem_closedBall
    simp only [χ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [mem_closedBall_zero_iff]
    exact hz.le
  have hu : ∀ x ∈ ball (0 : Space) R, u (c + r k • x) = E.chartColumn c (r k • x) := by
    intro x hx
    have hxA : ‖x‖ < A := by
      have hx' : ‖x‖ < R := mem_ball_zero_iff.1 hx
      exact hx'.trans (by dsimp [A]; linarith [le_abs_self R, hBpos])
    dsimp [u]
    rw [hone hxA, one_smul]
    rfl
  have huc : ∀ x ∈ ball (0 : Space) R, ∀ y, θ.scaled δ y ≠ 0 →
      u (c + r k • (x - y)) = E.chartColumn c (r k • (x - y)) := by
    intro x hx y hy
    have hyB : ‖y‖ ≤ B := by
      have hp : θ.profile (δ⁻¹ • y) ≠ 0 := by
        intro hp
        exact hy (by simp [HarmonicTangent.Mollifier.scaled, hp])
      have hb := hB _ hp
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ0.le), inv_mul_eq_div] at hb
      have hy' := (div_le_iff₀ hδ0).1 hb
      exact hy'.trans (by simpa [mul_comm] using mul_le_of_le_one_right hBpos.le hδ.2)
    have hxy : ‖x - y‖ < A := by
      have hx' : ‖x‖ < R := mem_ball_zero_iff.1 hx
      calc
        ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < A := by dsimp [A]; linarith [le_abs_self R, hBpos]
    dsimp [u]
    rw [hone hxy, one_smul]
    rfl
  have hfu : MemLp u 2 volume := E.column_chart_memLp b χ hχs hχc hinside
  have hgu : ∀ a, MemLp (gu a) 2 volume := fun a =>
    E.column_chartGradient_memLp b χ hχs hχc hinside a
  have hwu : HasHilbertWeakGradient u gu := E.column_chart_weakGradient b χ hχs hχc hinside
  have hC : ∀ x a, ‖gradient χ x a‖ ≤ C0 / r k := by
    intro x a
    rw [gradient_scaled_sub]
    have hcomp : ‖gradient χ0 ((r k)⁻¹ • (x - c)) a‖ ≤ C0 := by
      calc
        _ ≤ ‖gradient χ0 ((r k)⁻¹ • (x - c))‖ :=
          PiLp.norm_apply_le (gradient χ0 ((r k)⁻¹ • (x - c))) a
        _ ≤ C0 := hC0bound _
    calc
      ‖(r k)⁻¹ * gradient χ0 ((r k)⁻¹ • (x - c)) a‖ = (r k)⁻¹ * ‖gradient χ0 ((r k)⁻¹ • (x - c)) a‖ := by
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      _ ≤ (r k)⁻¹ * C0 := mul_le_mul_of_nonneg_left hcomp (inv_nonneg.2 hr.le)
      _ = C0 / r k := by ring
  have hD : ∀ x, ‖χ x‖ ≤ 1 := by
    intro x
    change ‖χ0 ((r k)⁻¹ • (x - c))‖ ≤ 1
    rw [Real.norm_of_nonneg χ0.nonneg]
    exact χ0.le_one
  have hrk0 : r k ≤ rk := by
    have h1 : 1 ≤ S0 := by dsimp [S0]; linarith
    calc
      r k ≤ S0 * r k := by nlinarith [hr.le]
      _ ≤ rk := hk.2.2.trans (min_le_right _ _ |>.trans (min_le_right _ _))
  have hmass0 := (ball_mass_le_gauss E c 1 (S0 * r k) (mul_pos hS0 hr)).1
  rw [one_mul] at hmass0
  have hcancel (y : Phys) : c + (y - c) = y := by abel
  have hmassI : IntegrableOn (fun y => ‖S.lift E.column y‖ ^ 2) (ball c (S0 * r k)) := by
    refine (integrableOn_add_left_ball hmass0 c).congr_fun (fun y _ => ?_) measurableSet_ball
    show E.rellichDensity (greenProjection S (c + (y - c))) = ‖S.lift E.column y‖ ^ 2
    rw [hcancel]
    rfl
  have hkinI : IntegrableOn (fun y => S.lift E.rellichKinetic y) (ball c (S0 * r k)) := by
    refine (integrableOn_add_left_ball (hk.1.2 (r k) hr hrk0).1 c).congr_fun
      (fun y _ => ?_) measurableSet_ball
    show E.rellichKinetic (greenProjection S (c + (y - c))) = S.lift E.rellichKinetic y
    rw [hcancel]
    rfl
  have hmass : (∫ y in ball c (S0 * r k), ‖S.lift E.column y‖ ^ 2) ≤
      Real.exp (1 / 2 : ℝ) * (E.gaussMass c (S0 * r k)).toReal := by
    rw [setIntegral_centered]
    have h := (ball_mass_le_gauss E c 1 (S0 * r k) (mul_pos hS0 hr)).2
    rw [one_mul, show (1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num] at h
    exact h
  have hdouble : (E.gaussMass c (S0 * r k)).toReal ≤ S0 ^ p * (E.gaussMass c (r k)).toReal := by
    exact hk.1.1.2.1 (r k) S0 hr (by dsimp [S0]; linarith)
      (hk.2.2.trans (min_le_right _ _ |>.trans (min_le_left _ _)))
  have hkin : r k ^ 2 * ∫ y in ball c (S0 * r k), S.lift E.rellichKinetic y ≤
      Ck * (E.gaussMass c (r k)).toReal := by
    rw [setIntegral_centered]
    exact (hk.1.2 (r k) hr hrk0).2
  have hE := scaled_cutoff_energy_bound E c b χ hχs hχc hinside hsubball hr hS0 hC00 hCk
    (by dsimp [p]; positivity) hC hD hmassI hkinI hmass hdouble hkin
  have hscaled := scaledColumn_mollifier_bound E c hr hδ0 θ u gu hfu hgu hwu hB hu huc hE
  calc
    _ = ∫⁻ x in ball 0 R, ‖E.scaledColumn c (r k) x -
        (θ.scaled δ ⋆ E.scaledColumn c (r k)) x‖ₑ ^ 2 := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro x hx
      simp only [tangentColumn_mollifier_error, lpSingle_enorm]
      rfl
    _ ≤ _ := hscaled

set_option maxHeartbeats 800000 in
private theorem tangentColumn_moll_single {M : NeutralMotif Λ} (G : GroundSequence M)
    (c : Phys) (r : ℕ → ℝ) (j : ℕ → ℕ) (i : ℕ) (hr : 0 < r i)
    (θ : HarmonicTangent.Mollifier) (R : ℝ) :
    ∃ C : ℝ, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ∫⁻ x in ball 0 R, ‖G.tangentColumn c r j i x -
        (θ.scaled δ ⋆ G.tangentColumn c r j i) x‖ₑ ^ 2 ≤ ENNReal.ofReal (C * δ ^ 2) := by
  obtain ⟨B0, hB0⟩ := θ.compact.isCompact.isBounded.subset_ball (0 : Space)
  let B := max B0 1
  have hBpos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB : ∀ y, θ.profile y ≠ 0 → ‖y‖ ≤ B := by
    intro y hy
    exact (mem_ball_zero_iff.1 (hB0 (subset_closure hy))).le.trans (le_max_left _ _)
  let A := |R| + B + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let χ0 : ContDiffBump (0 : Space) := ⟨A, A + 1, hA, by linarith⟩
  let E := G.ensemble (j i)
  let S := Λ.supercell (G.size (j i)) (G.size_pos (j i))
  let χ : Phys → ℝ := fun y => χ0 ((r i)⁻¹ • (y - c))
  let u : Phys → ColumnSpace S (spectators M (G.size (j i))) := fun y =>
    χ y • S.lift E.column y
  have hχs : ContDiff ℝ ∞ χ :=
    χ0.contDiff.comp ((contDiff_const_smul _).comp (contDiff_id.sub contDiff_const))
  have hχc : HasCompactSupport χ := by
    dsimp [χ]
    exact (χ0.hasCompactSupport.comp_smul (inv_ne_zero hr.ne')).comp_homeomorph
      (Homeomorph.subRight c)
  have hone {z : Space} (hz : ‖z‖ < A) : χ (c + r i • z) = 1 := by
    apply χ0.one_of_mem_closedBall
    simp only [χ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [mem_closedBall_zero_iff]
    exact hz.le
  have hu : ∀ x ∈ ball (0 : Space) R, u (c + r i • x) = E.chartColumn c (r i • x) := by
    intro x hx
    have hxA : ‖x‖ < A := by
      have hx' : ‖x‖ < R := mem_ball_zero_iff.1 hx
      exact hx'.trans (by dsimp [A]; linarith [le_abs_self R, hBpos])
    dsimp [u]
    rw [hone hxA, one_smul]
    rfl
  have huc (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
      ∀ x ∈ ball (0 : Space) R, ∀ y, θ.scaled δ y ≠ 0 →
        u (c + r i • (x - y)) = E.chartColumn c (r i • (x - y)) := by
    intro x hx y hy
    have hyB : ‖y‖ ≤ B := by
      have hp : θ.profile (δ⁻¹ • y) ≠ 0 := by
        intro hp
        exact hy (by simp [HarmonicTangent.Mollifier.scaled, hp])
      have hb := hB _ hp
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.1.le), inv_mul_eq_div] at hb
      have hy' := (div_le_iff₀ hδ.1).1 hb
      exact hy'.trans (by simpa [mul_comm] using mul_le_of_le_one_right hBpos.le hδ.2)
    have hxy : ‖x - y‖ < A := by
      have hx' : ‖x‖ < R := mem_ball_zero_iff.1 hx
      calc
        ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < A := by dsimp [A]; linarith [le_abs_self R, hBpos]
    dsimp [u]
    rw [hone hxy, one_smul]
    rfl
  obtain ⟨gu, hfu, hgu, hwu⟩ := column_compactCutoff_weakGradient E χ hχs hχc
  let C := r i ^ 2 * (∑ a, ∫ x, ‖gu a x‖ ^ 2) / (E.gaussMass c (r i)).toReal
  have hm : 0 < (E.gaussMass c (r i)).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c (r i)).ne' (E.gaussMass_lt_top c hr).ne
  have hE : r i ^ 2 * (∑ a, ∫ x, ‖gu a x‖ ^ 2) ≤ C * (E.gaussMass c (r i)).toReal := by
    dsimp [C]
    rw [div_mul_cancel₀ _ hm.ne']
  refine ⟨C * B ^ 2, fun δ hδ => ?_⟩
  have hscaled := scaledColumn_mollifier_bound E c hr hδ.1 θ u gu hfu hgu hwu hB hu (huc δ hδ) hE
  calc
    _ = ∫⁻ x in ball 0 R, ‖E.scaledColumn c (r i) x -
        (θ.scaled δ ⋆ E.scaledColumn c (r i)) x‖ₑ ^ 2 := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro x hx
      simp only [tangentColumn_mollifier_error, lpSingle_enorm]
      rfl
    _ ≤ _ := hscaled

/-- The mollifier estimate holds on the full diagonal, with a finite prefix absorbed into `C`. -/
theorem tangentColumn_moll {M : NeutralMotif Λ}
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a) {G : GroundSequence M}
    (hanc : G.Anchored c (a / 96)) {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (D : G.TangentDiagonal c ℓ r j) (θ : HarmonicTangent.Mollifier) (R : ℝ) :
    ∃ C : ℝ, ∀ i : ℕ, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ∫⁻ x in ball 0 R, ‖G.tangentColumn c r j i x -
        (θ.scaled δ ⋆ G.tangentColumn c r j i) x‖ₑ ^ 2 ≤ ENNReal.ofReal (C * δ ^ 2) := by
  obtain ⟨N, C, hC⟩ := tangentColumn_moll_tail hmom hH hT ha hsep hanc D θ R
  choose Cp hCp using fun i => tangentColumn_moll_single G c r j i (D.radius_pos i) θ R
  let C' := max C (∑ k ∈ Finset.range N, |Cp k|)
  refine ⟨C', fun i δ hδ => ?_⟩
  by_cases hi : i < N
  · refine (hCp i δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg δ)
    calc
      Cp i ≤ |Cp i| := le_abs_self _
      _ ≤ ∑ k ∈ Finset.range N, |Cp k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (Cp k)) (Finset.mem_range.2 hi)
      _ ≤ C' := le_max_right _ _
  · have ht := hC (i - N) δ hδ
    rw [Nat.sub_add_cancel (le_of_not_gt hi)] at ht
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg δ)

/-- Uniform polynomial local growth on an eventual tail of a tangent diagonal. -/
theorem tangentColumn_grow_tail {M : NeutralMotif Λ}
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a) {G : GroundSequence M}
    (hanc : G.Anchored c (a / 96)) {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (D : G.TangentDiagonal c ℓ r j) :
    ∃ N : ℕ, ∃ C p : ℝ, ∀ i : ℕ, ∀ R ≥ (1 : ℝ),
      ∫⁻ x in ball 0 R, ‖G.tangentColumn c r j (i + N) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (C * R ^ p) := by
  obtain ⟨Ns, hNs, r₀, hr₀, m, hm, hF1⟩ := frequency_ceiling M hmom hH hT c a ha hsep G hanc
  obtain ⟨B, hB, hceil⟩ := G.countBound_mass_le_cube hH
  have hev : ∀ᶠ i in atTop,
      ((∀ t, 0 < t → t ≤ r₀ → G.freq c (j i) t ≤ Ns) ∧
        (∀ t s, 0 < t → 1 ≤ s → s * t ≤ r₀ →
          G.mass c (j i) (s * t) ≤ s ^ (3 + 2 * Ns) * G.mass c (j i) t) ∧
        (∀ t, 0 < t → t ≤ r₀ → m * t ^ (3 + 2 * Ns) ≤ G.mass c (j i) t)) ∧
      (∀ (c' : Phys) (t : ℝ), 0 < t →
        G.mass c' (j i) t ≤ B * (2 * Real.pi) ^ (3 / 2 : ℝ) * t ^ 3) ∧ r i ≤ min r₀ 1 :=
    (D.index_tendsto.eventually hF1).and ((D.index_tendsto.eventually hceil).and
      (D.radius_tendsto.eventually (eventually_le_nhds (lt_min hr₀ one_pos))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let p := 3 + 2 * Ns
  let K := B * (2 * Real.pi) ^ (3 / 2 : ℝ)
  let C := Real.exp (1 / 2 : ℝ) * (1 + K / m * r₀ ^ (3 - p))
  refine ⟨N, C, p, fun i R hR => ?_⟩
  have hi := hN (i + N) (by omega)
  set k := i + N
  have hr : 0 < r k := D.radius_pos k
  have hmr : 0 < G.mass c (j k) (r k) := G.mass_pos c _ hr
  have hp : 3 ≤ p := by dsimp [p]; linarith
  have hlow : m * r k ^ p ≤ G.mass c (j k) (r k) :=
    hi.1.2.2 (r k) hr (hi.2.2.trans (min_le_left _ _))
  have hball : ∫ x in ball 0 (R * r k), ‖(G.ensemble (j k)).chartColumn c x‖ ^ 2 ≤
      Real.exp (1 / 2 : ℝ) * G.mass c (j k) (R * r k) := by
    have h := (ball_mass_le_gauss (G.ensemble (j k)) c 1 (R * r k)
      (mul_pos (by positivity) hr)).2
    rw [one_mul] at h
    change (∫ x in ball 0 (R * r k), (G.ensemble (j k)).rellichDensity
      (greenProjection (Λ.supercell (G.size (j k)) (G.size_pos (j k))) (c + x))) ≤ _
    convert h using 1 <;> norm_num [GroundSequence.mass]
  rw [tangentColumn_ball_lintegral, scaledColumn_ball_lintegral _ _ hr]
  apply ENNReal.ofReal_le_ofReal
  calc
    (G.mass c (j k) (r k))⁻¹ *
        ∫ x in ball 0 (R * r k), ‖(G.ensemble (j k)).chartColumn c x‖ ^ 2
      ≤ (G.mass c (j k) (r k))⁻¹ *
          (Real.exp (1 / 2 : ℝ) * G.mass c (j k) (R * r k)) :=
        mul_le_mul_of_nonneg_left hball (by positivity)
    _ = Real.exp (1 / 2 : ℝ) * (G.mass c (j k) (R * r k) /
          G.mass c (j k) (r k)) := by ring
    _ ≤ C * R ^ p := by
      by_cases hRr : R * r k ≤ r₀
      · have hd := hi.1.2.1 (r k) R hr hR hRr
        have hRpos : 0 < R := zero_lt_one.trans_le hR
        have hratio : G.mass c (j k) (R * r k) / G.mass c (j k) (r k) ≤ R ^ p := by
          rw [div_le_iff₀ hmr]
          exact hd
        have he := mul_le_mul_of_nonneg_left hratio (Real.exp_pos (1 / 2 : ℝ)).le
        refine he.trans ?_
        have hC : Real.exp (1 / 2 : ℝ) ≤ C := by
          dsimp [C]
          have : 0 ≤ K / m * r₀ ^ (3 - p) := by positivity
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hRpos.le _)
      · have hRpos : 0 < R := zero_lt_one.trans_le hR
        have hRrpos : 0 < R * r k := mul_pos hRpos hr
        have hu := hi.2.1 c (R * r k) hRrpos
        have hadd : r k ^ (3 - p) * r k ^ p = r k ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast (r k) 3, ← Real.rpow_add hr]
          congr 1
          ring
        have hratio : G.mass c (j k) (R * r k) / G.mass c (j k) (r k) ≤
            K / m * (R ^ 3 * r k ^ (3 - p)) := by
          rw [div_le_iff₀ hmr]
          calc
            G.mass c (j k) (R * r k) ≤ K * (R * r k) ^ 3 := hu
            _ = (K / m * (R ^ 3 * r k ^ (3 - p))) * (m * r k ^ p) := by
              calc
                K * (R * r k) ^ 3 = K * R ^ 3 * r k ^ (3 : ℕ) := by rw [mul_pow]; ring
                _ = K * R ^ 3 * (r k ^ (3 - p) * r k ^ p) := by rw [hadd]
                _ = (K / m * (R ^ 3 * r k ^ (3 - p))) * (m * r k ^ p) := by
                  field_simp [hm.ne']
            _ ≤ (K / m * (R ^ 3 * r k ^ (3 - p))) * G.mass c (j k) (r k) :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
        have hpow : R ^ 3 * r k ^ (3 - p) ≤ R ^ p * r₀ ^ (3 - p) := by
          have hr0lt : r₀ < R * r k := lt_of_not_ge hRr
          have hrr : r₀ / R ≤ r k := by
            rw [div_le_iff₀ hRpos]
            simpa [mul_comm] using hr0lt.le
          have hneg : 3 - p ≤ 0 := by linarith
          have hbase := Real.rpow_le_rpow_of_nonpos (by positivity) hrr hneg
          calc
            R ^ 3 * r k ^ (3 - p) ≤ R ^ 3 * (r₀ / R) ^ (3 - p) :=
              mul_le_mul_of_nonneg_left hbase (by positivity)
            _ = R ^ p * r₀ ^ (3 - p) := by
              rw [Real.div_rpow hr₀.le hRpos.le]
              calc
                R ^ 3 * (r₀ ^ (3 - p) / R ^ (3 - p)) =
                    (R ^ (3 : ℕ) / R ^ (3 - p)) * r₀ ^ (3 - p) := by ring
                _ = R ^ (3 - (3 - p)) * r₀ ^ (3 - p) := by
                  rw [← Real.rpow_natCast R 3, ← Real.rpow_sub hRpos]
                  norm_num
                _ = R ^ p * r₀ ^ (3 - p) := by congr 2; ring
        have hfinal := mul_le_mul_of_nonneg_left
          (hratio.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
          (Real.exp_pos (1 / 2 : ℝ)).le
        refine hfinal.trans ?_
        have hC : Real.exp (1 / 2 : ℝ) * (K / m * r₀ ^ (3 - p)) ≤ C := by
          dsimp [C]
          have he0 : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
          have hrest : 0 ≤ K / m * r₀ ^ (3 - p) := by positivity
          nlinarith
        calc
          _ = (Real.exp (1 / 2 : ℝ) * (K / m * r₀ ^ (3 - p))) * R ^ p := by ring
          _ ≤ C * R ^ p := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hRpos.le _)

theorem tangentDiagonal_shift {M : NeutralMotif Λ} {G : GroundSequence M}
    {c : Phys} {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (D : G.TangentDiagonal c ℓ r j) (N : ℕ) :
    G.TangentDiagonal c ℓ (fun i => r (i + N)) (fun i => j (i + N)) := by
  refine ⟨D.index_tendsto.comp (tendsto_add_atTop_nat N), fun i => D.radius_pos (i + N),
    D.radius_tendsto.comp (tendsto_add_atTop_nat N), ?_⟩
  intro s hs
  exact (D.freq_tendsto s hs).comp (tendsto_add_atTop_nat N)

/-- The physical tangent column supplies the tangent data of `KHTPackage` after one fixed tail shift. -/
theorem tangentColumn_tangentData {M : NeutralMotif Λ}
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a) {G : GroundSequence M}
    (hanc : G.Anchored c (a / 96)) {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (D : G.TangentDiagonal c ℓ r j) :
    ∃ N : ℕ, HarmonicTangent.TangentData (fun i => G.tangentColumn c r j (i + N)) ℓ := by
  obtain ⟨N, C, p, hgrow⟩ := tangentColumn_grow_tail hmom hH hT ha hsep hanc D
  refine ⟨N, {
    meas := fun i => (tangentColumn_stronglyMeasurable G c r j (i + N)).aestronglyMeasurable
    grow := ⟨C, p, hgrow⟩
    moll := ?_
    gauss := ?_
  }⟩
  · intro θ R
    exact tangentColumn_moll hmom hH hT ha hsep hanc (tangentDiagonal_shift D N) θ R
  · intro b hb
    exact ((tangentColumn_gauss hmom hH hT ha hsep hanc D) b hb).comp
      (tendsto_add_atTop_nat N)

end ThermalCrystals.Ground
