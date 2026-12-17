import ThermalCrystals.GridH1Calculus
import ThermalCrystals.GridFejerInterface

/-!
# Fourier energy bounds for bounded densities with integrable Laplacian

The positive Fejer approximation justifies testing the distributional Laplacian by
the density. This supplies a target-class H¹ estimate for the feasibility witness.
-/

open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace ThermalCrystals.GridMinimizer

theorem coeff_real_neg (ρ : Cell → ℝ) (n : Fin 3 → ℤ) :
    coeff (fun θ => (ρ θ : ℂ)) (-n) = conj (coeff (fun θ => (ρ θ : ℂ)) n) := by
  rw [coeff, coeff, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => by
    simp only [neg_neg, UnitAddTorus.mFourier_neg, map_mul, conj_conj, conj_ofReal]

theorem lapSymbol_neg (L : Lattice) (n : Fin 3 → ℤ) : L.lapSymbol (-n) = L.lapSymbol n := by
  have hmom : L.momentum 0 (-n) = -L.momentum 0 n := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  simp [Lattice.lapSymbol, Lattice.kin, hmom]

/-- The kinetic Fourier sum controls the H¹ sum, with the lattice coercivity constant
and the low-frequency L² contribution displayed explicitly. -/
theorem memH1_of_kinetic_summable (L : Lattice) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (hk : Summable (fun n : Fin 3 → ℤ => L.kin 0 n * ‖coeff f n‖ ^ 2)) :
    MemH1 f ∧
      (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) ≤
        7 * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) +
          (kinCoercConst L)⁻¹ * (∑' n : Fin 3 → ℤ, L.kin 0 n * ‖coeff f n‖ ^ 2) := by
  have hκ : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
  have hc := kinCoercConst_pos L
  have hb (n : Fin 3 → ℤ) : (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2 ≤
      7 * ‖coeff f n‖ ^ 2 + (kinCoercConst L)⁻¹ * (L.kin 0 n * ‖coeff f n‖ ^ 2) := by
    have hl := kin_ge_of_mem_BZ L hκ n
    have hw : 1 + ∑ a : Fin 3, (n a : ℝ) ^ 2 ≤ 7 + (kinCoercConst L)⁻¹ * L.kin 0 n := by
      apply (mul_le_mul_iff_right₀ hc).mp
      field_simp
      nlinarith
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right hw (sq_nonneg ‖coeff f n‖)
  have hmajor := ((parseval hf).summable.mul_left 7).add (hk.mul_left (kinCoercConst L)⁻¹)
  have hs := Summable.of_nonneg_of_le (fun n => by positivity) hb hmajor
  refine ⟨⟨hf, hs⟩, ?_⟩
  have ht := hs.tsum_le_tsum hb hmajor
  simpa only [Summable.tsum_add ((parseval hf).summable.mul_left 7)
    (hk.mul_left (kinCoercConst L)⁻¹), tsum_mul_left, (parseval hf).tsum_eq] using ht

/-- Integration against a finite Fourier polynomial, with all integrability and
finite-support conditions carried explicitly. -/
theorem finite_fourier_test (ρ g φ : Cell → ℝ)
    (hg : Integrable g μcell)
    (w : (Fin 3 → ℤ) → ℝ) (hw : (Function.support w).Finite)
    (hφ : ∀ θ, (φ θ : ℂ) = ∑' n : Fin 3 → ℤ,
      ((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) * UnitAddTorus.mFourier n θ) :
    ((∫ θ, φ θ * g θ ∂μcell : ℝ) : ℂ) = ∑' n : Fin 3 → ℤ,
      ((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) * coeff (fun x => (g x : ℂ)) (-n) := by
  classical
  let S := hw.toFinset
  have hz (n : Fin 3 → ℤ) (hn : n ∉ S) : w n = 0 := by
    by_contra hne
    exact hn (hw.mem_toFinset.mpr hne)
  have hp (θ : Cell) : (φ θ : ℂ) = ∑ n ∈ S,
      ((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) * UnitAddTorus.mFourier n θ := by
    rw [hφ θ]
    apply tsum_eq_sum
    intro n hn
    rw [hz n hn]
    simp
  have hgC : Integrable (fun θ => (g θ : ℂ)) μcell := Complex.ofRealCLM.integrable_comp hg
  have hi (n : Fin 3 → ℤ) : Integrable (fun θ => UnitAddTorus.mFourier n θ * (g θ : ℂ)) μcell :=
    hgC.bdd_mul (UnitAddTorus.mFourier n).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ => (norm_mFourier_apply n θ).le)
  have hfn : (fun θ => ((φ θ * g θ : ℝ) : ℂ)) = fun θ => ∑ n ∈ S,
      ((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) *
        (UnitAddTorus.mFourier n θ * (g θ : ℂ)) := by
    funext θ
    rw [Complex.ofReal_mul, hp θ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    ring
  calc
    _ = ∫ θ, ((φ θ * g θ : ℝ) : ℂ) ∂μcell := integral_ofReal.symm
    _ = ∑ n ∈ S, ((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) *
        coeff (fun x => (g x : ℂ)) (-n) := by
      rw [hfn, integral_finsetSum S (fun n _ => (hi n).const_mul _)]
      apply Finset.sum_congr rfl
      intro n _
      rw [integral_const_mul]
      simp only [coeff, neg_neg]
    _ = _ := by
      symm
      apply tsum_eq_sum
      intro n hn
      rw [hz n hn]
      simp

theorem finite_laplacian_energy (L : Lattice) (ρ g φ : Cell → ℝ)
    (hlap : IsLaplacian L ρ g) (hφg : Integrable (fun θ => φ θ * g θ) μcell)
    (w : (Fin 3 → ℤ) → ℝ) (hw : (Function.support w).Finite)
    (hφ : ∀ θ, (φ θ : ℂ) = ∑' n : Fin 3 → ℤ,
      ((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) * UnitAddTorus.mFourier n θ) :
    Summable (fun n : Fin 3 → ℤ => w n * L.kin 0 n *
      ‖coeff (fun x => (ρ x : ℂ)) n‖ ^ 2) ∧
      (∫ θ, φ θ * g θ ∂μcell) = -2 * (∑' n : Fin 3 → ℤ,
        w n * L.kin 0 n * ‖coeff (fun x => (ρ x : ℂ)) n‖ ^ 2) := by
  classical
  have hz (n : Fin 3 → ℤ) (hn : n ∉ hw.toFinset) : w n = 0 := by
    by_contra hne
    exact hn (hw.mem_toFinset.mpr hne)
  have hs : Summable (fun n : Fin 3 → ℤ =>
      ((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) * coeff (fun x => (g x : ℂ)) (-n)) :=
    summable_of_ne_finset_zero (s := hw.toFinset) fun n hn => by rw [hz n hn]; simp
  have hEs : Summable (fun n : Fin 3 → ℤ => w n * L.kin 0 n *
      ‖coeff (fun x => (ρ x : ℂ)) n‖ ^ 2) :=
    summable_of_ne_finset_zero (s := hw.toFinset) fun n hn => by rw [hz n hn]; simp
  refine ⟨hEs, ?_⟩
  have ht := congrArg Complex.re (finite_fourier_test ρ g φ hlap.2.1 w hw hφ)
  change (∫ θ, φ θ * g θ ∂μcell) =
    (∑' n : Fin 3 → ℤ, ((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) *
      coeff (fun x => (g x : ℂ)) (-n)).re at ht
  calc
    _ = ∑' n : Fin 3 → ℤ, (((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) *
        coeff (fun x => (g x : ℂ)) (-n)).re := ht.trans (Complex.reCLM.map_tsum hs)
    _ = ∑' n : Fin 3 → ℤ, -2 * (w n * L.kin 0 n * ‖coeff (fun x => (ρ x : ℂ)) n‖ ^ 2) := by
      apply tsum_congr
      intro n
      rw [hlap.2.2 (-n), lapSymbol_neg, coeff_real_neg]
      have heq : ((w n : ℂ) * coeff (fun x => (ρ x : ℂ)) n) *
          ((L.lapSymbol n : ℂ) * conj (coeff (fun x => (ρ x : ℂ)) n)) =
          (w n : ℂ) * (L.lapSymbol n : ℂ) *
            (coeff (fun x => (ρ x : ℂ)) n * conj (coeff (fun x => (ρ x : ℂ)) n)) := by ring
      rw [heq, Complex.mul_conj]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.normSq_eq_norm_sq, Lattice.lapSymbol]
      ring
    _ = _ := tsum_mul_left

/-- A bounded real density with integrable distributional Laplacian has finite
Fourier kinetic energy, bounded using only the density bound and Laplacian L¹ norm. -/
theorem laplacian_kinetic_bound (L : Lattice) (ρ g : Cell → ℝ)
    (hlap : IsLaplacian L ρ g) {M : ℝ}
    (hρ : ∀ᵐ θ ∂μcell, |ρ θ| ≤ M) :
    Summable (fun n : Fin 3 → ℤ => L.kin 0 n * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) ∧
      (∑' n : Fin 3 → ℤ, L.kin 0 n * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) ≤
        (M / 2) * (∫ θ, |g θ| ∂μcell) := by
  obtain ⟨w, hw, hwlim, hwsupp, hpoly, _⟩ := fejer_spectral_weights
  have hρlo : ∀ᵐ θ ∂μcell, -M ≤ ρ θ := hρ.mono fun θ hθ => (abs_le.mp hθ).1
  have hρhi : ∀ᵐ θ ∂μcell, ρ θ ≤ M := hρ.mono fun θ hθ => (abs_le.mp hθ).2
  have hgj : Integrable (fun θ => |g θ|) μcell := by
    simpa only [Real.norm_eq_abs] using hlap.2.1.norm
  have hj (j : ℕ) :
      Summable (fun n : Fin 3 → ℤ => w j n * L.kin 0 n * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) ∧
      (∑' n : Fin 3 → ℤ, w j n * L.kin 0 n * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) ≤
        (M / 2) * (∫ θ, |g θ| ∂μcell) := by
    have hφb (θ : Cell) : |fejerMean j ρ θ| ≤ M :=
      abs_le.mpr (fejerMean_order_bounds j hlap.1 hρlo hρhi θ)
    have hφg : Integrable (fun θ => fejerMean j ρ θ * g θ) μcell :=
      hlap.2.1.bdd_mul (fejerMean_continuous j hlap.1).aestronglyMeasurable
        (Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs] using hφb θ)
    have hφgabs : Integrable (fun θ => |fejerMean j ρ θ * g θ|) μcell := by
      simpa only [Real.norm_eq_abs] using hφg.norm
    have he := finite_laplacian_energy L ρ g (fejerMean j ρ) hlap hφg (w j) (hwsupp j)
      (hpoly j ρ hlap.1)
    refine ⟨he.1, ?_⟩
    have hb : -(∫ θ, fejerMean j ρ θ * g θ ∂μcell) ≤ M * (∫ θ, |g θ| ∂μcell) := by
      calc
        _ ≤ |∫ θ, fejerMean j ρ θ * g θ ∂μcell| := neg_le_abs _
        _ ≤ ∫ θ, |fejerMean j ρ θ * g θ| ∂μcell := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun θ => fejerMean j ρ θ * g θ)
        _ ≤ ∫ θ, M * |g θ| ∂μcell :=
          integral_mono hφgabs (hgj.const_mul M) (fun θ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hφb θ) (abs_nonneg _))
        _ = _ := integral_const_mul _ _
    rw [he.2] at hb
    linarith
  have hfin (s : Finset (Fin 3 → ℤ)) :
      (∑ n ∈ s, L.kin 0 n * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) ≤
        (M / 2) * (∫ θ, |g θ| ∂μcell) := by
    have ht : Tendsto (fun j => ∑ n ∈ s, w j n * L.kin 0 n *
        ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) atTop
        (𝓝 (∑ n ∈ s, L.kin 0 n * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2)) :=
      tendsto_finsetSum s fun n _ => by
        simpa only [one_mul] using ((hwlim n).mul_const (L.kin 0 n)).mul_const
          (‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2)
    apply le_of_tendsto' ht
    intro j
    exact ((hj j).1.sum_le_tsum s (fun n _ => mul_nonneg
      (mul_nonneg (hw j n).1 (kin_nonneg L 0 n)) (sq_nonneg _))).trans (hj j).2
  have hn (n : Fin 3 → ℤ) : 0 ≤ L.kin 0 n * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2 :=
    mul_nonneg (kin_nonneg L 0 n) (sq_nonneg _)
  exact ⟨summable_of_sum_le hn hfin, Real.tsum_le_of_sum_le hn hfin⟩

theorem bounded_laplacian_memH1 (L : Lattice) (ρ g : Cell → ℝ)
    (hlap : IsLaplacian L ρ g) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ᵐ θ ∂μcell, |ρ θ| ≤ M) :
    MemH1 (fun θ => (ρ θ : ℂ)) ∧
      (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
        ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) ≤
        7 * M ^ 2 + (kinCoercConst L)⁻¹ * ((M / 2) * (∫ θ, |g θ| ∂μcell)) := by
  have hρC := Complex.ofRealCLM.integrable_comp hlap.1
  have hρ2 : MemLp (fun θ => (ρ θ : ℂ)) 2 μcell :=
    MemLp.of_bound hρC.aestronglyMeasurable M (by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hρ)
  have hk := laplacian_kinetic_bound L ρ g hlap hρ
  have hh := memH1_of_kinetic_summable L hρ2 hk.1
  have hmass : (∫ θ, ‖(ρ θ : ℂ)‖ ^ 2 ∂μcell) ≤ M ^ 2 := by
    calc
      _ ≤ ∫ _ : Cell, M ^ 2 ∂μcell := integral_mono_ae hρ2.norm.integrable_sq
        (integrable_const _) (hρ.mono fun θ hθ => by
          change ‖(ρ θ : ℂ)‖ ^ 2 ≤ M ^ 2
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hθ 2)
      _ = _ := by simp
  refine ⟨hh.1, hh.2.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hmass (by norm_num))
    (mul_le_mul_of_nonneg_left hk.2 (inv_nonneg.mpr (kinCoercConst_pos L).le))

/-- On the probability cell, an Lᵖ bound with p>1 bounds the Laplacian's L¹ norm.
The absolute value allows arbitrary real K in the fixed node statement. -/
theorem integral_abs_le_of_eLpNorm {g : Cell → ℝ} (hg : Integrable g μcell)
    {p K : ℝ} (hp : 1 < p) (hK : eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K) :
    (∫ θ, |g θ| ∂μcell) ≤ |K| := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have he : eLpNorm g 1 μcell ≤ ENNReal.ofReal |K| :=
    (eLpNorm_le_eLpNorm_of_exponent_le hp').trans
      (hK.trans (ENNReal.ofReal_le_ofReal (le_abs_self K)))
  have hi : (∫ θ, |g θ| ∂μcell) = (eLpNorm g 1 μcell).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs] using integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable
  rw [hi]
  simpa only [ENNReal.toReal_ofReal (abs_nonneg K)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top he

/-- Class-uniform H¹ size of a bounded target, with no smoothness constant hidden in
the bound. Only L, M and the prescribed Laplacian Lᵖ bound enter. -/
theorem target_h1_bound (L : Lattice) (ρ g : Cell → ℝ) (hlap : IsLaplacian L ρ g)
    {M p K : ℝ} (hM : 0 ≤ M) (hρ : ∀ᵐ θ ∂μcell, |ρ θ| ≤ M) (hp : 1 < p)
    (hK : eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K) :
    MemH1 (fun θ => (ρ θ : ℂ)) ∧
      (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
        ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) ≤
        7 * M ^ 2 + (kinCoercConst L)⁻¹ * ((M / 2) * |K|) := by
  have hh := bounded_laplacian_memH1 L ρ g hlap hM hρ
  refine ⟨hh.1, hh.2.trans ?_⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (kinCoercConst_pos L).le)
  exact mul_le_mul_of_nonneg_left (integral_abs_le_of_eLpNorm hlap.2.1 hp hK) (by positivity)

theorem h1_size_split {f : Cell → ℂ} (hf : MemH1 f) :
    (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) =
      (∫ θ, ‖f θ‖ ^ 2 ∂μcell) +
        ∑ a : Fin 3, ∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2 := by
  have hs := summable_sum (s := Finset.univ) (fun a _ => axis_summable hf a)
  calc
    _ = ∑' n : Fin 3 → ℤ, (‖coeff f n‖ ^ 2 +
        ∑ a : Fin 3, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2) := by
      apply tsum_congr
      intro n
      rw [add_mul, one_mul, Finset.sum_mul]
    _ = _ := by
      rw [Summable.tsum_add (parseval hf.1).summable hs, (parseval hf.1).tsum_eq,
        Summable.tsum_finsetSum (fun a _ => axis_summable hf a)]

/-- The square-root target has a class-uniform H¹ size, without any hidden bound on
the smooth representative's derivatives. -/
theorem target_root_h1_bound (L : Lattice) (ρ g : Cell → ℝ) (hlap : IsLaplacian L ρ g)
    {m M p K : ℝ} (hm : 0 < m) (hρ : ∀ θ, m ≤ ρ θ ∧ ρ θ ≤ M) (hp : 1 < p)
    (hK : eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K) :
    MemH1 (fun θ => (Real.sqrt (ρ θ) : ℂ)) ∧
      (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
        ‖coeff (fun θ => (Real.sqrt (ρ θ) : ℂ)) n‖ ^ 2) ≤
        M + (4 * m)⁻¹ * (7 * M ^ 2 + (kinCoercConst L)⁻¹ * ((M / 2) * |K|)) := by
  have hM : 0 ≤ M := hm.le.trans ((hρ 0).1.trans (hρ 0).2)
  have hρabs : ∀ᵐ θ ∂μcell, |ρ θ| ≤ M := Eventually.of_forall fun θ => by
    rw [abs_of_nonneg (hm.le.trans (hρ θ).1)]
    exact (hρ θ).2
  have hh := target_h1_bound L ρ g hlap hM hρabs hp hK
  have hr := sqrt_memH1 hh.1 hlap.1.aestronglyMeasurable hm
    (fun θ => (hρ θ).1) (fun θ => (hρ θ).2)
  have hmass : (∫ θ, ‖(Real.sqrt (ρ θ) : ℂ)‖ ^ 2 ∂μcell) ≤ M := by
    have heq : (fun θ => ‖(Real.sqrt (ρ θ) : ℂ)‖ ^ 2) = ρ := by
      funext θ
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hm.le.trans (hρ θ).1)]
    rw [heq]
    calc
      _ ≤ ∫ _ : Cell, M ∂μcell := integral_mono hlap.1 (integrable_const M) (fun θ => (hρ θ).2)
      _ = M := by simp
  have hDir : (∑ a : Fin 3, ∑' n : Fin 3 → ℤ,
      (n a : ℝ) ^ 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) ≤
      (∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) *
        ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) := by
    rw [h1_size_split hh.1]
    exact le_add_of_nonneg_left (integral_nonneg fun θ => sq_nonneg _)
  refine ⟨hr.1, ?_⟩
  rw [h1_size_split hr.1]
  calc
    _ ≤ M + ∑ a : Fin 3, (4 * m)⁻¹ *
        (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) :=
      add_le_add hmass (Finset.sum_le_sum fun a _ => hr.2 a)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDir.trans hh.2) (by positivity))

/-- Positive bounded profiles with integrable Laplacian have actual faithful capped
density-matrix witnesses with finite kinetic energy in every reduced fibre. -/
theorem profile_density_witness (L : Lattice) (ρ g : Cell → ℝ) (hlap : IsLaplacian L ρ g)
    {m M : ℝ} (hm : 0 < m) (hρ : ∀ θ, m ≤ ρ θ ∧ ρ θ ≤ M) :
    ∃ γ : DensityMatrix, γ.density =ᵐ[μcell] ρ ∧
      (∀ κ ∈ BZ, γ.FiniteKinetic L κ) ∧ (∀ i, 0 < γ.n i ∧ γ.n i < 1) ∧
      Function.Injective γ.operator ∧ γ.trace = ∫ θ, ρ θ ∂μcell := by
  have hM : 0 < M := hm.trans_le ((hρ 0).1.trans (hρ 0).2)
  have hρabs : ∀ᵐ θ ∂μcell, |ρ θ| ≤ M := Eventually.of_forall fun θ => by
    rw [abs_of_nonneg (hm.le.trans (hρ θ).1)]
    exact (hρ θ).2
  have hh := bounded_laplacian_memH1 L ρ g hlap hM.le hρabs
  have hr := (sqrt_memH1 hh.1 hlap.1.aestronglyMeasurable hm
    (fun θ => (hρ θ).1) (fun θ => (hρ θ).2)).1
  exact exists_finiteKinetic_density L (fun θ => hm.trans_le (hρ θ).1)
    hlap.1.aestronglyMeasurable hM (fun θ => (hρ θ).2) hr

end ThermalCrystals.GridMinimizer
