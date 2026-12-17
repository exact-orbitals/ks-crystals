import ThermalCrystals.GridRelativeProfile

/-! # Quantitative Fourier H1 control of relative variations -/
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- Squared Fourier H1 size; theorems using it carry MemH1 explicitly. -/
def profileH1Size (f : Cell → ℂ) : ℝ :=
  ∑' n : Fin 3 → ℤ, (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2

theorem profileH1Size_congr {f g : Cell → ℂ} (he : f =ᵐ[μcell] g) :
    profileH1Size f = profileH1Size g := by
  unfold profileH1Size
  simp only [coeff_congr_ae he]

theorem profileH1Size_add {f g : Cell → ℂ} (hf : MemH1 f) (hg : MemH1 g) :
    profileH1Size (f + g) ≤ 2 * profileH1Size f + 2 * profileH1Size g := by
  have hmaj := (hf.2.mul_left 2).add (hg.2.mul_left 2)
  have hh := (memH1_add hf hg).2.tsum_le_tsum (fun n => show
    (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff (f + g) n‖ ^ 2 ≤
      2 * ((1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) +
      2 * ((1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff g n‖ ^ 2) from by
        rw [coeff_add hf.1 hg.1]
        have hnorm : ‖coeff f n + coeff g n‖ ^ 2 ≤ 2 * ‖coeff f n‖ ^ 2 + 2 * ‖coeff g n‖ ^ 2 := by
          nlinarith [norm_add_le (coeff f n) (coeff g n),
            sq_nonneg (‖coeff f n‖ - ‖coeff g n‖), norm_nonneg (coeff f n + coeff g n)]
        have hm := mul_le_mul_of_nonneg_left hnorm
          (show 0 ≤ 1 + ∑ a : Fin 3, (n a : ℝ) ^ 2 by positivity)
        nlinarith) hmaj
  simpa only [(hf.2.mul_left 2).tsum_add (hg.2.mul_left 2), tsum_mul_left, profileH1Size] using hh

theorem profileH1Size_const (z : ℂ) : profileH1Size (fun _ : Cell => z) = ‖z‖ ^ 2 := by
  have he : (fun _ : Cell => z) = z • (fun θ => UnitAddTorus.mFourier (0 : Fin 3 → ℤ) θ) := by
    funext θ
    simp [UnitAddTorus.mFourier_zero]
  unfold profileH1Size
  rw [he]
  simp only [coeff_smul (memH1_mFourier 0).1, coeff_mFourier, mul_ite, mul_one, mul_zero,
    apply_ite norm, norm_zero, ite_pow, zero_pow (by norm_num : 2 ≠ 0), mul_ite]
  simp

/-- Physical Fourier derivatives bound the H1 size of a variation by its graph norm,
with a lattice-only constant. This bound is uniform over density profiles and grids. -/
theorem variation_h1_size_bound (L : Lattice) (u : VariationSpace L) :
    profileH1Size (boundedComplex u.1.1 : Cell → ℂ) ≤
      (7 + (3 / 2 : ℝ) * (kinCoercConst L)⁻¹) * ‖u‖ ^ 2 := by
  let f : Cell → ℂ := boundedComplex u.1.1
  have hgrad (i : Fin 3) : Summable (fun n : Fin 3 → ℤ =>
      (L.momentum 0 n i) ^ 2 * ‖coeff f n‖ ^ 2) ∧
      (∑' n : Fin 3 → ℤ, (L.momentum 0 n i) ^ 2 * ‖coeff f n‖ ^ 2) = ‖u.1.2 i‖ ^ 2 := by
    have hs := parseval (Lp.memLp (u.1.2 i))
    have he (n : Fin 3 → ℤ) : ‖coeff (u.1.2 i : Cell → ℂ) n‖ ^ 2 =
        (L.momentum 0 n i) ^ 2 * ‖coeff f n‖ ^ 2 := by
      rw [variation_equation L u]
      simp [f, mul_pow]
    refine ⟨by simpa only [he] using hs.summable, ?_⟩
    calc
      _ = ∫ θ, ‖u.1.2 i θ‖ ^ 2 ∂μcell := by simpa only [he] using hs.tsum_eq
      _ = _ := (cellHilbert_norm_sq _).symm
  have hks : Summable (fun n : Fin 3 → ℤ => L.kin 0 n * ‖coeff f n‖ ^ 2) := by
    convert (summable_sum (s := Finset.univ) (fun i _ => (hgrad i).1)).mul_left (1 / 2 : ℝ) using 1
    funext n
    simp [Lattice.kin, Finset.sum_mul, mul_assoc]
  have hkin : (∑' n : Fin 3 → ℤ, L.kin 0 n * ‖coeff f n‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ‖u.1.2 i‖ ^ 2 := by
    have he : (fun n : Fin 3 → ℤ => L.kin 0 n * ‖coeff f n‖ ^ 2) =
        fun n => (1 / 2 : ℝ) * ∑ i : Fin 3, (L.momentum 0 n i) ^ 2 * ‖coeff f n‖ ^ 2 := by
      funext n
      simp [Lattice.kin, Finset.sum_mul, mul_assoc]
    rw [he, tsum_mul_left, (Summable.tsum_finsetSum (fun i _ => (hgrad i).1))]
    simp only [(hgrad _).2]
  have hv : ‖variationValue L u‖ ≤ ‖u‖ := norm_fst_le u.1
  have hg (i : Fin 3) : ‖u.1.2 i‖ ≤ ‖u‖ :=
    (norm_le_pi_norm u.1.2 i).trans (norm_snd_le u.1)
  have hmass : (∫ θ, ‖f θ‖ ^ 2 ∂μcell) ≤ ‖u‖ ^ 2 := by
    calc
      _ ≤ ∫ _θ : Cell, ‖u‖ ^ 2 ∂μcell := by
        apply integral_mono_ae (Lp.memLp (boundedComplex u.1.1)).norm.integrable_sq (integrable_const _)
        filter_upwards [boundedComplex_coe u.1.1, bounded_real_ae_norm (variationValue L u)] with θ hθ hnorm
        change ‖boundedComplex u.1.1 θ‖ ^ 2 ≤ ‖u‖ ^ 2
        rw [hθ, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hnorm.trans hv) 2
      _ = _ := by simp
  have hgs : (∑ i : Fin 3, ‖u.1.2 i‖ ^ 2) ≤ 3 * ‖u‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hg i) 2
      _ = _ := by simp
  have hh := (memH1_of_kinetic_summable L (Lp.memLp (boundedComplex u.1.1)) hks).2
  rw [hkin] at hh
  have hc : 0 ≤ (kinCoercConst L)⁻¹ := inv_nonneg.mpr (kinCoercConst_pos L).le
  have hm := mul_le_mul_of_nonneg_left hgs hc
  change profileH1Size f ≤ _
  dsimp only [profileH1Size]
  nlinarith

theorem variationRep_h1_size_bound (L : Lattice) (u : VariationSpace L) :
    profileH1Size (fun θ => (variationRep u θ : ℂ)) ≤
      (7 + (3 / 2 : ℝ) * (kinCoercConst L)⁻¹) * ‖u‖ ^ 2 := by
  have he : (boundedComplex u.1.1 : Cell → ℂ) =ᵐ[μcell] fun θ => (variationRep u θ : ℂ) := by
    filter_upwards [boundedComplex_coe u.1.1, variationRep_ae u] with θ hθ hrep
    exact hθ.trans (congrArg Complex.ofReal hrep.symm)
  rw [← profileH1Size_congr he]
  exact variation_h1_size_bound L u

/-- A positive bounded H1 profile stays feasible under small full variations. The
square-root H1 size uses only the profile class bound and the variation graph norm. -/
theorem relative_root_size_bound (L : Lattice) {σ : Cell → ℝ}
    (hσm : AEStronglyMeasurable σ μcell) (hσ : MemH1 (fun θ => (σ θ : ℂ)))
    {m M R : ℝ} (hm : 0 < m) (hσb : ∀ θ, m ≤ σ θ ∧ σ θ ≤ M)
    (hR : profileH1Size (fun θ => (σ θ : ℂ)) ≤ R)
    (u : VariationSpace L) (hu : ‖variationValue L u‖ ≤ 1 / 2) :
    (∀ θ, m / 2 ≤ σ θ * (1 + variationRep u θ) ∧ σ θ * (1 + variationRep u θ) ≤ 2 * M) ∧
    MemH1 (fun θ => (Real.sqrt (σ θ * (1 + variationRep u θ)) : ℂ)) ∧
    profileH1Size (fun θ => (Real.sqrt (σ θ * (1 + variationRep u θ)) : ℂ)) ≤
      2 * M + (4 * (m / 2))⁻¹ *
        (2 * M ^ 2 * (2 + 2 * (7 + (3 / 2 : ℝ) * (kinCoercConst L)⁻¹) * ‖u‖ ^ 2) + 8 * R) := by
  have hM : 0 ≤ M := hm.le.trans ((hσb 0).1.trans (hσb 0).2)
  have hub (θ : Cell) : 1 / 2 ≤ 1 + variationRep u θ ∧ 1 + variationRep u θ ≤ 2 := by
    have hb := variationRep_bounds u θ
    constructor <;> linarith
  have hb (θ : Cell) : m / 2 ≤ σ θ * (1 + variationRep u θ) ∧ σ θ * (1 + variationRep u θ) ≤ 2 * M := by
    constructor
    · have hh := mul_le_mul (hσb θ).1 (hub θ).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (hm.le.trans (hσb θ).1)
      nlinarith
    · have hh := mul_le_mul (hσb θ).2 (hub θ).2 (by linarith [(hub θ).1]) hM
      nlinarith
  have hone : MemH1 (fun _ : Cell => (1 : ℂ)) := by
    simpa [UnitAddTorus.mFourier_zero] using memH1_mFourier (0 : Fin 3 → ℤ)
  have huH := variationRep_memH1 u
  let g : Cell → ℂ := fun θ => 1 + (variationRep u θ : ℂ)
  have hg : MemH1 g := memH1_add hone huH
  have hgsize : profileH1Size g ≤ 2 + 2 *
      (7 + (3 / 2 : ℝ) * (kinCoercConst L)⁻¹) * ‖u‖ ^ 2 := by
    have hh := profileH1Size_add hone huH
    rw [profileH1Size_const] at hh
    norm_num at hh
    have hv := variationRep_h1_size_bound L u
    change profileH1Size g ≤ _ at hh
    linarith
  have hfb (θ : Cell) : ‖(σ θ : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm.le.trans (hσb θ).1)]
    exact (hσb θ).2
  have hgb (θ : Cell) : ‖g θ‖ ≤ 2 := by
    have he : g θ = ((1 + variationRep u θ : ℝ) : ℂ) := by simp [g]
    rw [he]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hub θ).1])]
    exact (hub θ).2
  have hp := product_memH1 hσ hg hfb hgb
  let τ : Cell → ℝ := fun θ => σ θ * (1 + variationRep u θ)
  have he (θ : Cell) : (τ θ : ℂ) = (σ θ : ℂ) * g θ := by
    simp only [τ, g, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  have hτ : MemH1 (fun θ => (τ θ : ℂ)) := by simpa only [he] using hp.1
  have hrepM : AEStronglyMeasurable (variationRep u) μcell :=
    (Lp.aestronglyMeasurable (variationValue L u)).congr (variationRep_ae u).symm
  have hτm : AEStronglyMeasurable τ μcell := hσm.mul (aestronglyMeasurable_const.add hrepM)
  have hr := sqrt_memH1 hτ hτm (half_pos hm) (fun θ => (hb θ).1) (fun θ => (hb θ).2)
  have hmass : (∫ θ, ‖(Real.sqrt (τ θ) : ℂ)‖ ^ 2 ∂μcell) ≤ 2 * M := by
    calc
      _ = ∫ θ, τ θ ∂μcell := by
        apply integral_congr_ae
        exact Eventually.of_forall fun θ => by
          change ‖(Real.sqrt (τ θ) : ℂ)‖ ^ 2 = τ θ
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt ((half_pos hm).le.trans (hb θ).1)]
      _ ≤ ∫ _θ : Cell, 2 * M ∂μcell := by
        apply integral_mono (hτ.1.integrable (by norm_num)).re (integrable_const _)
        exact fun θ => (hb θ).2
      _ = _ := by simp
  have hDir (f : Cell → ℂ) (hf : MemH1 f) :
      (∑ a : Fin 3, ∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2) ≤ profileH1Size f := by
    unfold profileH1Size
    rw [h1_size_split hf]
    exact le_add_of_nonneg_left (integral_nonneg fun θ => sq_nonneg _)
  have hprod : (∑ a : Fin 3, ∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff (fun θ => (τ θ : ℂ)) n‖ ^ 2) ≤
      2 * M ^ 2 * profileH1Size g + 8 * profileH1Size (fun θ => (σ θ : ℂ)) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hp.2 a)
    simp only [← he] at hh
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
    norm_num at hh
    exact hh.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hDir g hg) (by positivity))
      (mul_le_mul_of_nonneg_left (hDir _ hσ) (by norm_num)))
  have hroot := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hr.2 a)
  rw [← Finset.mul_sum] at hroot
  refine ⟨hb, hr.1, ?_⟩
  unfold profileH1Size
  rw [h1_size_split hr.1]
  have hprod' : (∑ a : Fin 3, ∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff (fun θ => (τ θ : ℂ)) n‖ ^ 2) ≤
      2 * M ^ 2 * (2 + 2 * (7 + (3 / 2 : ℝ) * (kinCoercConst L)⁻¹) * ‖u‖ ^ 2) + 8 * R :=
    hprod.trans (add_le_add (mul_le_mul_of_nonneg_left hgsize (by positivity))
      (mul_le_mul_of_nonneg_left hR (by norm_num)))
  have hh := mul_le_mul_of_nonneg_left hprod' (by positivity : 0 ≤ (4 * (m / 2))⁻¹)
  linarith

end ThermalCrystals.GridMinimizer
