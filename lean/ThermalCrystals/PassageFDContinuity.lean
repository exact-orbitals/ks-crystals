import ThermalCrystals.PassageDensity
import ThermalCrystals.PassageResolvent

/-! Uniform FD functional calculus for shifted resolvents.
Polynomial approximation on a single compact scalar interval gives estimates independent
of the two eigenbases and their spectral gaps inside the finite bands. -/

noncomputable section
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal Polynomial

namespace ThermalCrystals.Passage

/-- The FD function of the shifted inverse energy. Infinite energy corresponds to zero. -/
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

/-- Uniform polynomial approximation in operator norm. The multiplier is the actual
FD density matrix, with the basis and occupations specified by the inverse witness. -/
private theorem fdMatrix_polynomial_error {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (β μ S : ℝ) (hs : Summable fun i => fd β μ (E.ε i))
    (hg : ∀ i, 1 ≤ E.ε i + S) (p : ℝ[X]) {e : ℝ} (he : 0 ≤ e)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - fdResolventScalar β μ S x| ≤ e) :
    ‖(fdMatrix β μ E hs).operator - polynomialOperator p (spectralResolvent E S hg)‖ ≤ e := by
  let b := Uniqueness.hilbertBasis E
  let r (i : ℕ) := (E.ε i + S)⁻¹
  let m (i : ℕ) := fd β μ (E.ε i) - p.eval (r i)
  have hm (i : ℕ) : |m i| ≤ e := by
    have ht : 0 < E.ε i + S := zero_lt_one.trans_le (hg i)
    have hr : r i ∈ Set.Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr ht).le, inv_le_one_of_one_le₀ (hg i)⟩
    have hf : fdResolventScalar β μ S (r i) = fd β μ (E.ε i) := by
      simp [fdResolventScalar, r, ht.ne']
    change |fd β μ (E.ε i) - p.eval (r i)| ≤ e
    rw [abs_sub_comm, ← hf]
    exact hp (r i) hr
  have heq : (fdMatrix β μ E hs).operator - polynomialOperator p (spectralResolvent E S hg) =
      basisMultiplier b m he hm := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    rintro _ ⟨i, rfl⟩
    have hb : b i = (fdMatrix β μ E hs).vector i := Uniqueness.hilbertBasis_apply E i
    have hγ : (fdMatrix β μ E hs).operator (b i) = (fd β μ (E.ε i) : ℂ) • b i := by
      rw [hb, DensityMatrix.operator_vector]
      rfl
    change (fdMatrix β μ E hs).operator (b i) - polynomialOperator p (spectralResolvent E S hg) (b i)
      = basisMultiplier b m he hm (b i)
    rw [hγ, polynomialOperator_eigen _ _ _ (r i) (spectralResolvent_basis E S hg i),
      basisMultiplier_basis, ← sub_smul]
    simp [m]
  rw [heq]
  exact basisMultiplier_norm_le _ _ _ _

/-- A single modulus works simultaneously for all quasi-momenta, grids and weak
eigenbases. Uniform convergence of the common shifted resolvents therefore gives uniform
operator-norm convergence of the actual FD matrices, including at band crossings. -/
theorem fdOperator_modulus_of_shiftedResolvent {β : ℝ} (hβ : 0 < β) (μ S : ℝ)
    (ε : ℝ) (hε : 0 < ε) : ∃ η > (0 : ℝ), ∀ {L : Lattice} {v w : Cell → ℝ}
    {κ τ : Fin 3 → ℝ} (E : Eigenbasis L v κ) (F : Eigenbasis L w τ)
    (hsE : Summable fun i => fd β μ (E.ε i)) (hsF : Summable fun i => fd β μ (F.ε i))
    (hgE : ∀ i, 1 ≤ E.ε i + S) (hgF : ∀ i, 1 ≤ F.ε i + S),
    ‖spectralResolvent E S hgE - spectralResolvent F S hgF‖ < η →
      ‖(fdMatrix β μ E hsE).operator - (fdMatrix β μ F hsF).operator‖ < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fdResolventScalar β μ S)
    (continuousOn_fdResolventScalar hβ μ S) (ε / 4) (by positivity)
  let C := ∑ n ∈ p.support, |p.coeff n| * (n : ℝ)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(ε / 4) / (C + 1), by positivity, ?_⟩
  intro L v w κ τ E F hsE hsF hgE hgF hclose
  let R := spectralResolvent E S hgE
  let T := spectralResolvent F S hgF
  let A := (fdMatrix β μ E hsE).operator
  let B := (fdMatrix β μ F hsF).operator
  have hEt : ‖A - polynomialOperator p R‖ ≤ ε / 4 :=
    fdMatrix_polynomial_error _ _ _ _ _ _ _ (by positivity) (fun x hx => (hp x hx).le)
  have hFt : ‖B - polynomialOperator p T‖ ≤ ε / 4 :=
    fdMatrix_polynomial_error _ _ _ _ _ _ _ (by positivity) (fun x hx => (hp x hx).le)
  have hP := polynomialOperator_sub_le p R T (spectralResolvent_norm_le _ _ _)
    (spectralResolvent_norm_le _ _ _)
  have hd : (C + 1) * ‖R - T‖ < ε / 4 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hclose
  have hP' : ‖polynomialOperator p R - polynomialOperator p T‖ < ε / 4 := by
    change _ ≤ C * ‖R - T‖ at hP
    nlinarith [norm_nonneg (R - T)]
  change ‖A - B‖ < ε
  have h1 := dist_triangle A (polynomialOperator p R) B
  have h2 := dist_triangle (polynomialOperator p R) (polynomialOperator p T) B
  simp only [dist_eq_norm] at h1 h2
  rw [norm_sub_rev B] at hFt
  linarith

/-- Indexed form of the modulus, ready for the kinetic-compression trace upgrade.
There is no restriction on the varying node sets. -/
theorem fdOperator_uniform_of_resolvent_uniform {L : Lattice} {β : ℝ} (hβ : 0 < β) (μ S : ℝ)
    {J : ℕ → Type*} {v w : ℕ → Cell → ℝ} {κ τ : (n : ℕ) → J n → Fin 3 → ℝ}
    (E : ∀ n j, Eigenbasis L (v n) (κ n j)) (F : ∀ n j, Eigenbasis L (w n) (τ n j))
    (hsE : ∀ n j, Summable fun i => fd β μ ((E n j).ε i))
    (hsF : ∀ n j, Summable fun i => fd β μ ((F n j).ε i))
    (hgE : ∀ n j i, 1 ≤ (E n j).ε i + S) (hgF : ∀ n j i, 1 ≤ (F n j).ε i + S)
    (hres : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ j,
      ‖spectralResolvent (E n j) S (hgE n j) - spectralResolvent (F n j) S (hgF n j)‖ < η) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j,
      ‖(fdMatrix β μ (E n j) (hsE n j)).operator -
        (fdMatrix β μ (F n j) (hsF n j)).operator‖ < ε := by
  intro ε hε
  obtain ⟨η, hη, hm⟩ := fdOperator_modulus_of_shiftedResolvent hβ μ S ε hε
  filter_upwards [hres η hη] with n hn
  exact fun j => hm (E n j) (F n j) (hsE n j) (hsF n j) (hgE n j) (hgF n j) (hn j)

end ThermalCrystals.Passage
