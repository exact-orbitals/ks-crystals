module

public import ThermalCrystals.SpectralLimitDensity
public import ThermalCrystals.SpectralLimitResolvent

/-! Continuous functions of the shifted resolvent of a Bloch fibre depend uniformly continuously on
the resolvent. The proof approximates the function by polynomials on `[0,1]`. The Fermi–Dirac
operator is the case of the Fermi–Dirac occupation as a function of the inverse energy. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal Polynomial

namespace ThermalCrystals.SpectralLimit

section Polynomial
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
local notation "Op" => V →L[ℂ] V

/-- The polynomial `p` evaluated at the operator `R`. -/
private def polynomialOperator (p : ℝ[X]) (R : Op) : Op :=
  ∑ n ∈ p.support, ((p.coeff n : ℝ) : ℂ) • R ^ n

theorem power_sub_le (R T : Op) (hR : ‖R‖ ≤ 1) (hT : ‖T‖ ≤ 1) (n : ℕ) :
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

namespace ResolventCalculus
local notation "H" => Lp ℂ 2 μcell

private theorem inv_mem {a : ℝ} (ha : 1 ≤ a) : a⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(inv_pos.mpr (zero_lt_one.trans_le ha)).le, inv_le_one_of_one_le₀ ha⟩

theorem exists_bound_on_unit (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc 0 1, |f x| ≤ K := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max 0 C, le_max_left _ _, fun x hx =>
    (by simpa only [Real.norm_eq_abs] using hC x hx : |f x| ≤ C).trans (le_max_right _ _)⟩

/-- The function `f` of the shifted resolvent of a fibre, defined in its eigenbasis. -/
def spectralFunction {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hg : ∀ i, 1 ≤ E.ε i + S)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) : H →L[ℂ] H :=
  basisMultiplier (Uniqueness.hilbertBasis E) (fun i => f (E.ε i + S)⁻¹)
    (exists_bound_on_unit f hf).choose_spec.1
    (fun i => (exists_bound_on_unit f hf).choose_spec.2 _ (by exact inv_mem (hg i)))

theorem spectralFunction_basis {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (S : ℝ) (hg : ∀ i, 1 ≤ E.ε i + S)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) (i : ℕ) :
    spectralFunction E S hg f hf (Uniqueness.hilbertBasis E i) =
      (f (E.ε i + S)⁻¹ : ℂ) • Uniqueness.hilbertBasis E i :=
  basisMultiplier_basis _ _ _ _ _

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

/-! ### The Fermi–Dirac operator -/

/-- The Fermi–Dirac occupation as a function of the inverse shifted energy `x`. The value at `x =
0` belongs to infinite energy. -/
def fdResolventScalar (β μ S x : ℝ) : ℝ := if x = 0 then 0 else fd β μ (x⁻¹ - S)

theorem continuousOn_fdResolventScalar {β : ℝ} (hβ : 0 < β) (μ S : ℝ) :
    ContinuousOn (fdResolventScalar β μ S) (Set.Icc 0 1) := by
  intro x hx
  by_cases h : x = 0
  · subst x
    suffices hh : ContinuousWithinAt (fdResolventScalar β μ S) (Set.Ici 0) 0 from
      hh.mono Set.Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (fdResolventScalar β μ S 0))
    rw [show fdResolventScalar β μ S 0 = 0 by simp [fdResolventScalar]]
    have hlin : Tendsto (fun y : ℝ => β * ((y⁻¹ - S) - μ)) (𝓝[>] 0) atTop :=
      by
        apply Tendsto.const_mul_atTop hβ
        simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-μ)
          (tendsto_atTop_add_const_right _ (-S) (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
    have hfd : Tendsto (fun y : ℝ => fd β μ (y⁻¹ - S)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp hlin))
    apply hfd.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [fdResolventScalar, (show 0 < y from hy).ne']
  · have hc : ContinuousAt (fun y : ℝ => fd β μ (y⁻¹ - S)) x :=
      (hasDerivAt_fd β μ _).continuousAt.comp ((continuousAt_id.inv₀ h).sub continuousAt_const)
    exact (hc.congr_of_eventuallyEq ((eventually_ne_nhds h).mono
      fun y hy => by simp [fdResolventScalar, hy])).continuousWithinAt

open ResolventCalculus in
private theorem fdMatrix_operator {β : ℝ} (hβ : 0 < β) (μ S : ℝ) {L : Lattice} {v : Cell → ℝ}
    {κ : Fin 3 → ℝ} (E : Eigenbasis L v κ) (hs : Summable fun i => fd β μ (E.ε i))
    (hg : ∀ i, 1 ≤ E.ε i + S) :
    (fdMatrix β μ E hs).operator =
      spectralFunction E S hg (fdResolventScalar β μ S) (continuousOn_fdResolventScalar hβ μ S) := by
  let b := Uniqueness.hilbertBasis E
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨i, rfl⟩
  have hb : b i = (fdMatrix β μ E hs).vector i := Uniqueness.hilbertBasis_apply E i
  have hf : fdResolventScalar β μ S (E.ε i + S)⁻¹ = fd β μ (E.ε i) := by
    simp [fdResolventScalar, (zero_lt_one.trans_le (hg i)).ne']
  rw [spectralFunction_basis, hf]
  change (fdMatrix β μ E hs).operator (b i) = (fd β μ (E.ε i) : ℂ) • b i
  rw [hb, DensityMatrix.operator_vector]
  rfl

/-- The Fermi–Dirac operators of two fibres are close in norm when their shifted resolvents are,
with one modulus of continuity for all lattices, potentials, fibres and eigenbases. -/
theorem fdOperator_modulus_of_shiftedResolvent {β : ℝ} (hβ : 0 < β) (μ S : ℝ)
    (ε : ℝ) (hε : 0 < ε) : ∃ η > (0 : ℝ), ∀ {L : Lattice} {v w : Cell → ℝ}
    {κ τ : Fin 3 → ℝ} (E : Eigenbasis L v κ) (F : Eigenbasis L w τ)
    (hsE : Summable fun i => fd β μ (E.ε i)) (hsF : Summable fun i => fd β μ (F.ε i))
    (hgE : ∀ i, 1 ≤ E.ε i + S) (hgF : ∀ i, 1 ≤ F.ε i + S),
    ‖spectralResolvent E S hgE - spectralResolvent F S hgF‖ < η →
      ‖(fdMatrix β μ E hsE).operator - (fdMatrix β μ F hsF).operator‖ < ε := by
  obtain ⟨η, hη, close⟩ := ResolventCalculus.spectralFunction_modulus (fdResolventScalar β μ S)
    (continuousOn_fdResolventScalar hβ μ S) S ε hε
  refine ⟨η, hη, fun E F hsE hsF hgE hgF h => ?_⟩
  rw [fdMatrix_operator hβ μ S E hsE hgE, fdMatrix_operator hβ μ S F hsF hgF]
  exact close E F hgE hgF h

end ThermalCrystals.SpectralLimit
