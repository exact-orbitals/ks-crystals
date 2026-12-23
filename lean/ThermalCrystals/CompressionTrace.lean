module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Eigenvalue counts and traces of a compressed form are at most those of the full form. -/

@[expose] public noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open Set MeasureTheory

namespace ThermalCrystals.Compression

variable {K H ι κ : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace K] [CompleteSpace H] in
private lemma compressionTrace_diag_summable (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H)
    (a : ι → ℝ) (φ : HilbertBasis κ ℂ K) (μ : κ → ℝ) (k : κ)
    (hBd : (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ))
    (hμ : μ k ≠ 0) :
    Summable (fun n => (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2) := by
  have hc : ((∑' n, (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2 : ℝ) : ℂ) =
      (μ k : ℂ) := by
    rw [Complex.ofReal_tsum]
    convert hBd using 1
    apply tsum_congr
    intro n
    push_cast
    rw [Complex.conj_mul']
  have hr : (∑' n, (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2) = μ k :=
    Complex.ofReal_inj.mp hc
  by_contra hns
  rw [tsum_eq_zero_of_not_summable hns] at hr
  exact hμ hr.symm

omit [CompleteSpace K] [CompleteSpace H] in
private lemma compressionTrace_pair_summable (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H)
    (a : ι → ℝ) (ha : ∀ n, 0 < a n) (φ : HilbertBasis κ ℂ K) (k l : κ)
    (hk : Summable (fun n => (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2))
    (hl : Summable (fun n => (a n)⁻¹ * ‖inner ℂ (E n) (V (φ l))‖ ^ 2)) :
    Summable (fun n => ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l)))) := by
  apply Summable.of_norm_bounded (hk.add hl)
  intro n
  have hw : 0 ≤ (a n)⁻¹ := inv_nonneg.mpr (ha n).le
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha n),
    Complex.norm_conj]
  have huv : 0 ≤ (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ *
      ‖inner ℂ (E n) (V (φ l))‖ := by positivity
  have hsq : 0 ≤ (a n)⁻¹ *
      (‖inner ℂ (E n) (V (φ k))‖ - ‖inner ℂ (E n) (V (φ l))‖) ^ 2 := by positivity
  nlinarith

private lemma compressionTrace_encard_le_of_finset {α : Type*} (S : Set α) (b : ℕ∞)
    (h : ∀ T : Finset α, (T : Set α) ⊆ S → (T.card : ℕ∞) ≤ b) : S.encard ≤ b := by
  classical
  by_cases hb : b = ⊤
  · simp [hb]
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hb
  by_cases hS : S.Finite
  · have hh := h hS.toFinset (by simp)
    simpa only [hS.encard_eq_coe_toFinset_card] using hh
  · have hSi : S.Infinite := hS
    obtain ⟨T, hTS, hcard⟩ := hSi.exists_subset_card_eq (m + 1)
    have hh := h T hTS
    rw [hcard] at hh
    have : m + 1 ≤ m := by exact_mod_cast hh
    omega

omit [CompleteSpace K] [CompleteSpace H] in
/-- **Counting comparison (Cauchy interlacing, counting form).** At most as many
eigenvalues of the compressed form exceed `s ≥ 0` as weights `a_n⁻¹` do. -/
theorem compression_count_le (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∀ n, 0 < a n) (φ : HilbertBasis κ ℂ K) (μ : κ → ℝ)
    (hBd : ∀ k, (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ))
    (hBo : ∀ k k', k ≠ k' → (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k')))) = 0)
    (s : ℝ) (hs : 0 ≤ s) (T : Finset κ) (hT : ∀ k ∈ T, s < μ k) :
    (T.card : ℕ∞) ≤ {n | s < (a n)⁻¹}.encard := by
  classical
  let N : Set ι := {n | s < (a n)⁻¹}
  by_cases hNi : N.Infinite
  · change (T.card : ℕ∞) ≤ N.encard
    simp [hNi.encard_eq]
  have hN : N.Finite := Set.not_infinite.mp hNi
  change (T.card : ℕ∞) ≤ N.encard
  rw [hN.encard_eq_coe_toFinset_card]
  by_contra hcard
  have hcard' : hN.toFinset.card < T.card := by
    exact_mod_cast (lt_of_not_ge hcard)
  let : Fintype N := hN.fintype
  let W : (T → ℂ) →ₗ[ℂ] K :=
    ∑ k : T, (LinearMap.proj k).smulRight (φ k)
  have hW (d : T → ℂ) : W d = ∑ k : T, d k • φ k := by
    simp only [W, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  let G : (T → ℂ) →ₗ[ℂ] (N → ℂ) :=
    LinearMap.pi (fun n => (innerSL ℂ (E n)).toLinearMap.comp (V.toLinearMap.comp W))
  have hdim : Module.finrank ℂ (N → ℂ) < Module.finrank ℂ (T → ℂ) := by
    simp only [Module.finrank_pi, Fintype.card_coe]
    rwa [← hN.card_toFinset]
  have hker : LinearMap.ker G ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let w : K := W d
  have hon : Orthonormal ℂ (fun k : T => φ k) :=
    φ.orthonormal.comp (fun k : T => (k : κ)) Subtype.val_injective
  have hw : w ≠ 0 := by
    intro hw0
    apply hd0
    funext k
    exact Fintype.linearIndependent_iff.mp hon.linearIndependent d (by simpa [w, hW] using hw0) k
  have hcz (n : N) : inner ℂ (E n) (V w) = 0 := by
    have hh := congrFun (LinearMap.mem_ker.mp hd) n
    simpa only [G, LinearMap.pi_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, LinearIsometry.coe_toLinearMap, Pi.zero_apply, w] using hh
  have hdiag (k : T) :
      Summable (fun n => (a n)⁻¹ * ‖inner ℂ (E n) (V (φ k))‖ ^ 2) :=
    compressionTrace_diag_summable V E a φ μ k (hBd k)
      (ne_of_gt (hs.trans_lt (hT k k.property)))
  have hpair (k l : T) : Summable (fun n => ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l)))) :=
    compressionTrace_pair_summable V E a ha φ k l (hdiag k) (hdiag l)
  let C : T → T → ℂ := fun k l => ∑' n, ((a n)⁻¹ : ℂ) *
    (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l)))
  have hCdiag (k : T) : C k k = (μ k : ℂ) := hBd k
  have hCoff (k l : T) (hkl : k ≠ l) : C k l = 0 :=
    hBo k l (fun h => hkl (Subtype.ext h))
  have hcoeff (n : ι) : inner ℂ (E n) (V w) =
      ∑ k : T, d k * inner ℂ (E n) (V (φ k)) := by
    simp only [w, hW, map_sum, LinearIsometry.map_smul, inner_sum, inner_smul_right]
  have hpoint (n : ι) : ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V w)) * inner ℂ (E n) (V w)) =
      ∑ k : T, ∑ l : T, conj (d k) * d l * (((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l)))) := by
    rw [hcoeff]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hBexpand : (∑' n, ((a n)⁻¹ : ℂ) *
      (conj (inner ℂ (E n) (V w)) * inner ℂ (E n) (V w))) =
      ∑ k : T, ∑ l : T, conj (d k) * d l * C k l := by
    calc
      _ = ∑' n, ∑ k : T, ∑ l : T, conj (d k) * d l * (((a n)⁻¹ : ℂ) *
          (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l)))) :=
        tsum_congr hpoint
      _ = ∑ k : T, ∑' n, ∑ l : T, conj (d k) * d l * (((a n)⁻¹ : ℂ) *
          (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l)))) := by
        apply Summable.tsum_finsetSum
        intro k hk
        exact summable_sum (fun l hl => (hpair k l).mul_left _)
      _ = ∑ k : T, ∑ l : T, ∑' n, conj (d k) * d l * (((a n)⁻¹ : ℂ) *
          (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l)))) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Summable.tsum_finsetSum
        intro l hl
        exact (hpair k l).mul_left _
      _ = _ := by simp only [C, tsum_mul_left]
  have hBdiag : (∑ k : T, ∑ l : T, conj (d k) * d l * C k l) =
      ∑ k : T, (μ k : ℂ) * (‖d k‖ ^ 2 : ℂ) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_eq_single k]
    · rw [hCdiag, Complex.conj_mul']
      ring
    · intro l hl hkl
      rw [hCoff k l (Ne.symm hkl), mul_zero]
    · intro hk'
      exact (hk' (Finset.mem_univ k)).elim
  have hBcomplex := hBexpand.trans hBdiag
  have hBreal : (∑' n, (a n)⁻¹ * ‖inner ℂ (E n) (V w)‖ ^ 2) =
      ∑ k : T, μ k * ‖d k‖ ^ 2 := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_tsum]
    push_cast
    simpa only [Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow] using hBcomplex
  have hQ : Summable (fun n => (a n)⁻¹ * ‖inner ℂ (E n) (V w)‖ ^ 2) := by
    rw [← Complex.summable_ofReal]
    have hs : Summable (fun n => ∑ k : T, ∑ l : T, conj (d k) * d l * (((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ l))))) :=
      summable_sum (fun k hk => summable_sum (fun l hl => (hpair k l).mul_left _))
    apply hs.congr
    intro n
    push_cast
    rw [← Complex.conj_mul']
    exact (hpoint n).symm
  have hnorm : ‖w‖ ^ 2 = ∑ k : T, ‖d k‖ ^ 2 := by
    have hi := hon.inner_sum d d Finset.univ
    change ‖W d‖ ^ 2 = _
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hW, hi, map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Complex.conj_mul']
    norm_cast
  have hcoeff_sum : Summable (fun n => ‖inner ℂ (E n) (V w)‖ ^ 2) :=
    E.orthonormal.inner_products_summable (V w)
  have hparseval : (∑' n, ‖inner ℂ (E n) (V w)‖ ^ 2) = ‖w‖ ^ 2 := by
    have hp := E.tsum_inner_mul_inner (V w) (V w)
    have hp' : (∑' n, ((‖inner ℂ (E n) (V w)‖ ^ 2 : ℝ) : ℂ)) =
        inner ℂ (V w) (V w) := by
      convert hp using 1
      apply tsum_congr
      intro n
      rw [← inner_conj_symm (V w) (E n), Complex.conj_mul']
      norm_cast
    rw [← Complex.ofReal_tsum, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hp'
    norm_cast at hp'
    rw [V.norm_map] at hp'
    exact Complex.ofReal_inj.mp hp'
  have hupper : (∑' n, (a n)⁻¹ * ‖inner ℂ (E n) (V w)‖ ^ 2) ≤ s * ‖w‖ ^ 2 := by
    calc
      _ ≤ ∑' n, s * ‖inner ℂ (E n) (V w)‖ ^ 2 := by
        apply hQ.tsum_le_tsum _ (hcoeff_sum.mul_left s)
        intro n
        by_cases hn : n ∈ N
        · simp [hcz ⟨n, hn⟩]
        · exact mul_le_mul_of_nonneg_right (le_of_not_gt hn) (sq_nonneg _)
      _ = s * ∑' n, ‖inner ℂ (E n) (V w)‖ ^ 2 := tsum_mul_left
      _ = s * ‖w‖ ^ 2 := by rw [hparseval]
  obtain ⟨k0, hk0⟩ : ∃ k, d k ≠ 0 := by
    by_contra h
    push Not at h
    apply hd0
    funext k
    exact h k
  have hdk0 : 0 < ‖d k0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk0)
  have hstrict : (∑ k : T, s * ‖d k‖ ^ 2) < ∑ k : T, μ k * ‖d k‖ ^ 2 := by
    apply Finset.sum_lt_sum
    · intro k hk
      exact mul_le_mul_of_nonneg_right (hT k k.property).le (sq_nonneg _)
    · exact ⟨k0, Finset.mem_univ k0,
        mul_lt_mul_of_pos_right (hT k0 k0.property) hdk0⟩
  have hlower : s * ‖w‖ ^ 2 < ∑' n, (a n)⁻¹ * ‖inner ℂ (E n) (V w)‖ ^ 2 := by
    rw [hnorm, hBreal, Finset.mul_sum]
    exact hstrict
  exact (not_lt_of_ge hupper) hlower

omit [CompleteSpace K] [CompleteSpace H] in
/-- **Trace comparison.** For a continuous monotone `F ≥ 0` vanishing on `(-∞,0]`,
the `F`-trace of the compressed form is at most the `F`-trace of the weights. -/
theorem compression_trace_le (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∀ n, 1 ≤ a n)
    (φ : HilbertBasis κ ℂ K) (μ : κ → ℝ) (hμ : ∀ k, 0 < μ k)
    (hBd : ∀ k, (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k)))) = (μ k : ℂ))
    (hBo : ∀ k k', k ≠ k' → (∑' n, ((a n)⁻¹ : ℂ) *
        (conj (inner ℂ (E n) (V (φ k))) * inner ℂ (E n) (V (φ k')))) = 0)
    (F : ℝ → ℝ) (hF : Monotone F) (hFc : Continuous F) (hF0 : ∀ x ≤ 0, F x = 0) :
    (∑' k, ENNReal.ofReal (F (μ k))) ≤ ∑' n, ENNReal.ofReal (F (a n)⁻¹) := by
  classical
  have hpos (n : ι) : 0 < a n := zero_lt_one.trans_le (ha n)
  have hFnn (x : ℝ) : 0 ≤ F x := by
    by_cases hx : x ≤ 0
    · rw [hF0 x hx]
    · exact (hF0 0 le_rfl) ▸ hF (le_of_lt (lt_of_not_ge hx))
  have hlevel (t : ℝ) (ht : 0 < t) :
      {k | t < F (μ k)}.encard ≤ {n | t < F (a n)⁻¹}.encard := by
    apply compressionTrace_encard_le_of_finset
    intro S hS
    by_cases hSe : S.Nonempty
    · obtain ⟨k0, hk0, hmin⟩ := S.exists_min_image μ hSe
      have hopen : IsOpen {x : ℝ | t < F x} := isOpen_lt continuous_const hFc
      have hmem : t < F (μ k0) := hS hk0
      obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hmem)
      let r : ℝ := max 0 l
      have hr : 0 ≤ r := le_max_left 0 l
      have hrk : r < μ k0 := max_lt (hμ k0) hl
      have hST : ∀ k ∈ S, r < μ k := fun k hk => hrk.trans_le (hmin k hk)
      have hc := compression_count_le V E a hpos φ μ hBd hBo r hr S hST
      refine hc.trans (Set.encard_le_encard ?_)
      intro n hn
      change t < F (a n)⁻¹
      change r < (a n)⁻¹ at hn
      have hyl : l < (a n)⁻¹ := lt_of_le_of_lt (le_max_right 0 l) hn
      by_cases hyu : (a n)⁻¹ < u
      · exact hsub ⟨hyl, hyu⟩
      · exact hmem.trans_le (hF (hu.le.trans (le_of_not_gt hyu)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hSe]
  let : MeasurableSpace κ := ⊤
  let : MeasurableSingletonClass κ := ⟨fun _ => trivial⟩
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hκlayer : (∑' k, ENNReal.ofReal (F (μ k))) =
      ∫⁻ t in Ioi 0, {k | t < F (μ k)}.encard := by
    calc
      _ = ∫⁻ k, ENNReal.ofReal (F (μ k)) ∂Measure.count := (lintegral_count _).symm
      _ = ∫⁻ t in Ioi 0, Measure.count {k | t < F (μ k)} :=
        lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall (fun k => hFnn (μ k)))
          measurable_from_top.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro t
        rw [Measure.count_apply (by trivial)]
  have hιlayer : (∑' n, ENNReal.ofReal (F (a n)⁻¹)) =
      ∫⁻ t in Ioi 0, {n | t < F (a n)⁻¹}.encard := by
    calc
      _ = ∫⁻ n, ENNReal.ofReal (F (a n)⁻¹) ∂Measure.count := (lintegral_count _).symm
      _ = ∫⁻ t in Ioi 0, Measure.count {n | t < F (a n)⁻¹} :=
        lintegral_eq_lintegral_meas_lt _
          (Filter.Eventually.of_forall (fun n => hFnn (a n)⁻¹)) measurable_from_top.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro t
        rw [Measure.count_apply (by trivial)]
  rw [hκlayer, hιlayer]
  apply lintegral_mono_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact_mod_cast hlevel t ht

end ThermalCrystals.Compression
