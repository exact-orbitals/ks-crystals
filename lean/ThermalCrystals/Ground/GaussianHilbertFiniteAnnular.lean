module

public import ThermalCrystals.Ground.GaussianHilbertCoefficients
public import ThermalCrystals.Ground.GaussianAnnularCoefficient
public import ThermalCrystals.Ground.HarmonicPolynomial

/-!
# One annular coefficient stays large

If the polynomials of degree at most `p` carry a fixed part of a field of mass at most one, then
after one annular cutoff the coefficient of one polynomial is bounded below, uniformly in the field
and the Hilbert space.
-/

@[expose] public noncomputable section
open MeasureTheory MvPolynomial
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground

/-- The dimension of the space of polynomials of degree at most p. -/
abbrev degreeDim (p : ℕ) := Module.finrank ℝ (gaussianDegreeSpace p)
local notation "μ" => degreeGaussianMeasure

private theorem gaussianMeasure_ne_zero : μ ≠ 0 := by
  intro hz
  have hm : AEMeasurable (fun x : Phys => ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2) / 2)))
      (volume : Measure Phys) := by fun_prop
  have h := (withDensity_eq_zero_iff hm).1 hz
  have hvol : (volume : Measure Phys) ≠ 0 := NeZero.ne _
  let : (ae (volume : Measure Phys)).NeBot := ae_neBot.2 hvol
  obtain ⟨x, hx⟩ := h.exists
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx

theorem gaussianDegreeSpace_finrank_pos (p : ℕ) : 0 < degreeDim p := by
  have h1 : (1 : Poly3) ∈ restrictTotalDegree (Fin 3) ℝ p :=
    (mem_restrictTotalDegree _ _ _).2 (by simp)
  refine Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨gaussianPolynomialLinear 1, Submodule.mem_map.mpr ⟨1, h1, rfl⟩⟩, ?_⟩
  intro he
  have he' : gaussianPolynomialLinear (1 : Poly3) = 0 :=
    congrArg (fun a : gaussianDegreeSpace p => (a : GaussianL2)) he
  have h : (gaussianPolynomialLinear (1 : Poly3) : Phys → ℝ) =ᵐ[μ] fun _ => 1 := by
    change (gaussianPolynomialVector (1 : Poly3) : Phys → ℝ) =ᵐ[μ] fun _ => 1
    simpa only [map_one] using gaussianPolynomialVector_coe (1 : Poly3)
  rw [he'] at h
  let : (ae μ).NeBot := ae_neBot.2 gaussianMeasure_ne_zero
  have hbad : ∀ᵐ x : Phys ∂μ, (0 : ℝ) = 1 := (Lp.coeFn_zero ℝ 2 μ).symm.trans h
  obtain ⟨x, hx⟩ := hbad.exists
  exact zero_ne_one hx

private theorem exists_large_coefficient {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ℝ} (hc : 0 < c) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : c ≤ ∑ i, f i ^ 2) : ∃ i, Real.sqrt (c / Fintype.card ι) ≤ f i := by
  classical
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : 0 ≤ c / (Fintype.card ι : ℝ) := div_nonneg hc.le hn.le
  by_contra! hn'
  have hsum : (∑ i, f i ^ 2) < ∑ _i : ι, c / (Fintype.card ι : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ?_)
    have hi := pow_lt_pow_left₀ (hn' i) (hf i) (by decide : (2 : ℕ) ≠ 0)
    rw [Real.sq_sqrt hs] at hi
    exact hi
  have heq : (∑ _i : ι, c / (Fintype.card ι : ℝ)) = c := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ c hn.ne' |>.trans (by ring)
  exact (not_lt_of_ge h) (hsum.trans_eq heq)

/-- The polynomial representatives and the annular cutoff are chosen once; for every field, one
cutoff coefficient is bounded below. -/
theorem gaussianHilbertFiniteAnnular_coefficient (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ q : Fin (degreeDim p) → Poly3,
      (∀ i, q i ∈ restrictTotalDegree (Fin 3) ℝ p) ∧
      (∀ i, gaussianPolynomialLinear (q i) = (gaussianOrthonormalPolynomials p i : GaussianL2)) ∧
      ∃ a b : ℝ, ∃ ψ : ℝ → ℝ, 0 < a ∧ a < b ∧ ContDiff ℝ ∞ ψ ∧
        tsupport ψ ⊆ Set.Icc a b ∧ (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
        ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
          {F : Phys → H}, MemLp F 2 μ → (∫ x, ‖F x‖ ^ 2 ∂μ) ≤ 1 →
          c ≤ ∑ i, ‖gaussianHilbertCoefficient (gaussianOrthonormalPolynomials p i : GaussianL2) F‖ ^ 2 →
          ∃ i, Real.sqrt (c / degreeDim p) / 2 <
            ‖∫ x, (ψ ‖x‖ * eval (fun k => x k) (q i)) • F x ∂μ‖ := by
  classical
  let e := gaussianOrthonormalPolynomials p
  have hq (i : Fin (degreeDim p)) : ∃ q : Poly3,
      q ∈ restrictTotalDegree (Fin 3) ℝ p ∧ gaussianPolynomialLinear q = (e i : GaussianL2) :=
    Submodule.mem_map.mp (e i).property
  choose q hqd hqe using hq
  let g (i : Fin (degreeDim p)) (x : Phys) := eval (fun k => x k) (q i)
  let δ := Real.sqrt (c / degreeDim p) / 2
  have hn := gaussianDegreeSpace_finrank_pos p
  let : Nonempty (Fin (degreeDim p)) := ⟨⟨0, hn⟩⟩
  have hn' : 0 < (degreeDim p : ℝ) := by exact_mod_cast hn
  have hδ : 0 < δ := div_pos (Real.sqrt_pos.2 (div_pos hc hn')) (by norm_num)
  obtain ⟨a,b,ψ,ha,hab,hψdiff,hψsupp,hψ,hApprox⟩ :=
    gaussianFiniteFamily_annular_coeffApprox (Finset.univ : Finset (Fin (degreeDim p))) g
      (fun i _ => gaussianPolynomial_memLp (q i)) hδ
  refine ⟨q,hqd,hqe,a,b,ψ,ha,hab,hψdiff,hψsupp,hψ,?_⟩
  intro H _ _ _ F hF hunit hfloor
  obtain ⟨i, hi⟩ := exists_large_coefficient hc
    (fun i => ‖gaussianHilbertCoefficient (e i : GaussianL2) F‖) (fun _ => norm_nonneg _) hfloor
  have hi' : Real.sqrt (c / degreeDim p) ≤ ‖gaussianHilbertCoefficient (e i : GaussianL2) F‖ := by
    simpa only [Fintype.card_fin] using hi
  have hqg : (e i : Phys → ℝ) =ᵐ[μ] g i := by
    rw [← hqe i]
    exact gaussianPolynomialVector_coe (q i)
  have hcoeff : gaussianHilbertCoefficient (e i : GaussianL2) F = ∫ x, g i x • F x ∂μ := by
    apply integral_congr_ae
    exact hqg.mono (fun x hx => congrArg (fun t : ℝ => t • F x) hx)
  have he := hApprox hF hunit i (Finset.mem_univ i)
  rw [← hcoeff] at he
  refine ⟨i, ?_⟩
  have hdist := norm_sub_norm_le (gaussianHilbertCoefficient (e i : GaussianL2) F)
    (∫ x, (ψ ‖x‖ * g i x) • F x ∂μ)
  change 0 < Real.sqrt (c / degreeDim p) / 2 at hδ
  change ‖gaussianHilbertCoefficient (e i : GaussianL2) F - _‖ < Real.sqrt (c / degreeDim p) / 2 at he
  linarith only [hi', he, hdist]

end ThermalCrystals.Ground
