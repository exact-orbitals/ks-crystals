import ThermalCrystals.PassageFDContinuity
import Mathlib.Analysis.Calculus.DSlope

/-! Continuous spectral calculus for an anchored Fermi–Dirac divided difference on the
common shifted resolvent interval. The anchor may coincide with any eigenvalue. -/

noncomputable section
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal Polynomial

namespace ThermalCrystals.Passage

/-- The secant at a fixed energy as a function of shifted inverse energy.
Zero inverse energy represents the high-energy limit. -/
def fdSlopeResolventScalar (β μ e S x : ℝ) : ℝ :=
  if x = 0 then 0 else dslope (fd β μ) e (x⁻¹ - S)

theorem continuous_fdDslope (β μ e : ℝ) : Continuous (dslope (fd β μ) e) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y = e
  · subst y
    exact continuousAt_dslope_same.mpr (hasDerivAt_fd β μ e).differentiableAt
  · exact (continuousAt_dslope_of_ne hy).mpr (hasDerivAt_fd β μ y).continuousAt

theorem continuousOn_fdSlopeResolventScalar {β : ℝ} (hβ : 0 < β) (μ e S : ℝ) :
    ContinuousOn (fdSlopeResolventScalar β μ e S) (Set.Icc 0 1) := by
  intro x _
  by_cases h : x = 0
  · subst x
    suffices hh : ContinuousWithinAt (fdSlopeResolventScalar β μ e S) (Set.Ici 0) 0 from
      hh.mono Set.Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (fdSlopeResolventScalar β μ e S 0))
    rw [show fdSlopeResolventScalar β μ e S 0 = 0 by simp [fdSlopeResolventScalar]]
    have hi : Tendsto (fun x : ℝ => x⁻¹ - S) (𝓝[>] 0) atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right _ (-S) (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    have hlin : Tendsto (fun x : ℝ => β * ((x⁻¹-S)-μ)) (𝓝[>] 0) atTop := by
      apply Tendsto.const_mul_atTop hβ
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-μ) hi
    have hfd : Tendsto (fun x : ℝ => fd β μ (x⁻¹-S)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp hlin))
    have hden : Tendsto (fun x : ℝ => (x⁻¹-S)-e) (𝓝[>] 0) atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-e) hi
    apply ((hfd.sub_const (fd β μ e)).div_atTop hden).congr'
    filter_upwards [self_mem_nhdsWithin, hi.eventually (eventually_gt_atTop e)] with y hy he
    change (fd β μ (y⁻¹-S) - fd β μ e) / ((y⁻¹-S)-e) = fdSlopeResolventScalar β μ e S y
    simp [fdSlopeResolventScalar, (show 0 < y from hy).ne', dslope_of_ne _ he.ne', slope_def_field]
  · have hc := (continuous_fdDslope β μ e).continuousAt.comp
        ((continuousAt_id.inv₀ h).sub (continuousAt_const (y := S)))
    exact (hc.congr_of_eventuallyEq ((eventually_ne_nhds h).mono
      fun y hy => by simp [fdSlopeResolventScalar, hy])).continuousWithinAt

namespace ResolventCalculus
local notation "H" => Lp ℂ 2 μcell

private theorem inv_mem {a : ℝ} (ha : 1 ≤ a) : a⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(inv_pos.mpr (zero_lt_one.trans_le ha)).le, inv_le_one_of_one_le₀ ha⟩

private theorem scalarBound (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc 0 1, |f x| ≤ K := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max 0 C, le_max_left _ _, fun x hx =>
    (by simpa only [Real.norm_eq_abs] using hC x hx : |f x| ≤ C).trans (le_max_right _ _)⟩

/-- Continuous real functions of a shifted fibre resolvent in its actual eigenbasis. -/
def spectralFunction {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hg : ∀ i, 1 ≤ E.ε i + S)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) : H →L[ℂ] H :=
  basisMultiplier (Uniqueness.hilbertBasis E) (fun i => f (E.ε i + S)⁻¹)
    (scalarBound f hf).choose_spec.1
    (fun i => (scalarBound f hf).choose_spec.2 _ (inv_mem (hg i)))

theorem spectralFunction_basis {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hg : ∀ i, 1 ≤ E.ε i + S)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) (i : ℕ) :
    spectralFunction E S hg f hf (Uniqueness.hilbertBasis E i) =
      (f (E.ε i + S)⁻¹ : ℂ) • Uniqueness.hilbertBasis E i :=
  basisMultiplier_basis _ _ _ _ _

section Polynomial
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
local notation "Op" => V →L[ℂ] V

private def polynomialOperator (p : ℝ[X]) (R : Op) : Op :=
  ∑ n ∈ p.support, ((p.coeff n : ℝ) : ℂ) • R ^ n

private theorem power_sub_le (R T : Op) (hR : ‖R‖ ≤ 1) (hT : ‖T‖ ≤ 1) (n : ℕ) :
    ‖R ^ n - T ^ n‖ ≤ n * ‖R - T‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow (k : ℕ) : ‖T ^ k‖ ≤ 1 := by
      induction k with
      | zero => simpa only [pow_zero, ContinuousLinearMap.one_def] using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := V))
      | succ k hk =>
        rw [pow_succ]
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hT).trans hk)
    calc
      ‖R ^ (n + 1) - T ^ (n + 1)‖ = ‖(R ^ n - T ^ n) * R + T ^ n * (R - T)‖ := by
        congr 1
        noncomm_ring
      _ ≤ ‖R ^ n - T ^ n‖ * ‖R‖ + ‖T ^ n‖ * ‖R - T‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖R ^ n - T ^ n‖ + ‖R - T‖ :=
        add_le_add (mul_le_of_le_one_right (norm_nonneg _) hR)
          (mul_le_of_le_one_left (norm_nonneg _) (hpow n))
      _ ≤ _ := by push_cast; nlinarith

private theorem polynomialOperator_sub_le (p : ℝ[X]) (R T : Op) (hR : ‖R‖ ≤ 1) (hT : ‖T‖ ≤ 1) :
    ‖polynomialOperator p R - polynomialOperator p T‖ ≤
      (∑ n ∈ p.support, |p.coeff n| * (n : ℝ)) * ‖R - T‖ := by
  unfold polynomialOperator
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_sub_le R T hR hT n) (abs_nonneg _)

private theorem polynomialOperator_eigen (p : ℝ[X]) (R : Op) (x : V) (r : ℝ)
    (he : R x = (r : ℂ) • x) :
    polynomialOperator p R x = ((p.eval r : ℝ) : ℂ) • x := by
  have hp (n : ℕ) : (R ^ n) x = ((r : ℂ) ^ n) • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]
  unfold polynomialOperator
  rw [sum_apply, Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, smul_apply, hp, smul_smul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_smul]

end Polynomial

private theorem polynomialError {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hg : ∀ i, 1 ≤ E.ε i + S)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) (p : ℝ[X]) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - f x| ≤ δ) :
    ‖spectralFunction E S hg f hf - polynomialOperator p (spectralResolvent E S hg)‖ ≤ δ := by
  let b := Uniqueness.hilbertBasis E
  let r (i : ℕ) := (E.ε i + S)⁻¹
  let m (i : ℕ) := f (r i) - p.eval (r i)
  have hm (i : ℕ) : |m i| ≤ δ := by
    simpa [m, abs_sub_comm (f (r i))] using hp (r i) (inv_mem (hg i))
  have heq : spectralFunction E S hg f hf - polynomialOperator p (spectralResolvent E S hg) =
      basisMultiplier b m hδ hm := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    rintro _ ⟨i, rfl⟩
    change spectralFunction E S hg f hf (Uniqueness.hilbertBasis E i) -
        polynomialOperator p (spectralResolvent E S hg) (b i) = basisMultiplier b m hδ hm (b i)
    rw [spectralFunction_basis, polynomialOperator_eigen _ _ _ (r i) (spectralResolvent_basis E S hg i),
      basisMultiplier_basis]
    change ((f (r i) : ℝ) : ℂ) • b i - _ = _
    rw [← sub_smul]
    simp [m]
  rw [heq]
  exact basisMultiplier_norm_le _ _ _ _

/-- A single modulus for all fibres and eigenbases with the given common shift. -/
theorem spectralFunction_modulus (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (S ε : ℝ) (hε : 0 < ε) : ∃ η > (0 : ℝ), ∀ {L : Lattice} {v w : Cell → ℝ}
    {κ τ : Fin 3 → ℝ} (E : Eigenbasis L v κ) (F : Eigenbasis L w τ)
    (hgE : ∀ i, 1 ≤ E.ε i + S) (hgF : ∀ i, 1 ≤ F.ε i + S),
    ‖spectralResolvent E S hgE - spectralResolvent F S hgF‖ < η →
      ‖spectralFunction E S hgE f hf - spectralFunction F S hgF f hf‖ < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf (ε / 4) (by positivity)
  let C := ∑ n ∈ p.support, |p.coeff n| * (n : ℝ)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(ε / 4) / (C + 1), by positivity, ?_⟩
  intro L v w κ τ E F hgE hgF hclose
  let R := spectralResolvent E S hgE
  let T := spectralResolvent F S hgF
  let A := spectralFunction E S hgE f hf
  let B := spectralFunction F S hgF f hf
  have hEt : ‖A - polynomialOperator p R‖ ≤ ε / 4 :=
    polynomialError _ _ _ _ _ _ (by positivity) (fun x hx => (hp x hx).le)
  have hFt : ‖B - polynomialOperator p T‖ ≤ ε / 4 :=
    polynomialError _ _ _ _ _ _ (by positivity) (fun x hx => (hp x hx).le)
  have hP := polynomialOperator_sub_le p R T (spectralResolvent_norm_le _ _ _)
    (spectralResolvent_norm_le _ _ _)
  have hd : (C + 1) * ‖R - T‖ < ε / 4 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hclose
  have hP' : ‖polynomialOperator p R - polynomialOperator p T‖ < ε / 4 := by
    change _ ≤ C * ‖R - T‖ at hP
    nlinarith [norm_nonneg (R - T)]
  have h1 := dist_triangle A (polynomialOperator p R) B
  have h2 := dist_triangle (polynomialOperator p R) (polynomialOperator p T) B
  simp only [dist_eq_norm] at h1 h2
  rw [norm_sub_rev B] at hFt
  change ‖A - B‖ < ε
  linarith

end ResolventCalculus

local notation "H" => Lp ℂ 2 μcell

/-- FD slope with a fixed anchor, applied to the actual shifted fibre resolvent. -/
def fdSlopeOperator {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} (E : Eigenbasis L v κ)
    {β : ℝ} (hβ : 0 < β) (μ e S : ℝ) (hg : ∀ i, 1 ≤ E.ε i + S) : H →L[ℂ] H :=
  ResolventCalculus.spectralFunction E S hg (fdSlopeResolventScalar β μ e S)
    (continuousOn_fdSlopeResolventScalar hβ μ e S)

theorem fdSlopeOperator_coeff {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {β : ℝ} (hβ : 0 < β) (μ e S : ℝ)
    (hg : ∀ i, 1 ≤ E.ε i + S) (u : H) (i : ℕ) :
    (Uniqueness.hilbertBasis E).repr (fdSlopeOperator E hβ μ e S hg u) i =
      ((dslope (fd β μ) e (E.ε i) : ℝ) : ℂ) * (Uniqueness.hilbertBasis E).repr u i := by
  have ht : 0 < E.ε i + S := zero_lt_one.trans_le (hg i)
  simp [fdSlopeOperator, ResolventCalculus.spectralFunction, basisMultiplier_coeff,
    fdSlopeResolventScalar, ht.ne']

/-- Norm-resolvent convergence gives operator-norm convergence of anchored FD slopes,
including at repeated eigenvalues. The filter can be a punctured real neighbourhood. -/
theorem fdSlopeOperator_tendsto {ι : Type*} {l : Filter ι} {L : Lattice}
    {v : ι → Cell → ℝ} {w : Cell → ℝ} {κ : ι → Fin 3 → ℝ} {τ : Fin 3 → ℝ}
    (E : ∀ i, Eigenbasis L (v i) (κ i)) (F : Eigenbasis L w τ)
    {β : ℝ} (hβ : 0 < β) (μ e S : ℝ)
    (hgE : ∀ i n, 1 ≤ (E i).ε n + S) (hgF : ∀ n, 1 ≤ F.ε n + S)
    (hR : Tendsto (fun i => spectralResolvent (E i) S (hgE i)) l
      (𝓝 (spectralResolvent F S hgF))) :
    Tendsto (fun i => fdSlopeOperator (E i) hβ μ e S (hgE i)) l
      (𝓝 (fdSlopeOperator F hβ μ e S hgF)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := ResolventCalculus.spectralFunction_modulus _
    (continuousOn_fdSlopeResolventScalar hβ μ e S) S ε hε
  filter_upwards [Metric.tendsto_nhds.mp hR δ hδ] with i hi
  simpa only [dist_eq_norm, fdSlopeOperator] using
    hmod (E i) F (hgE i) hgF (by simpa only [dist_eq_norm] using hi)

end ThermalCrystals.Passage
