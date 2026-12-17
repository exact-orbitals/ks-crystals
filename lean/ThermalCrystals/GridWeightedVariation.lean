import ThermalCrystals.GridVariationSpace
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The density-weighted norm on the full variation space

The profile σ is normalized for the probability measure on the cell. For a physical
density ρ the choice is σ = L.vol * ρ. Thus the gradient term below is precisely
the physical weighted L² norm, including the cell volume.
-/

open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

noncomputable section

namespace ThermalCrystals.GridMinimizer

/-- Multiplication by √σ on L², with boundedness proved from the profile bound. -/
def rootMultiplier (σ : Cell → ℝ) (hσm : AEStronglyMeasurable σ μcell)
    (M : ℝ) (hM : ∀ θ, σ θ ≤ M) : CellHilbert →L[ℝ] CellHilbert :=
  ({ toFun := fun f => (root_mul_memLp hσm hM (Lp.memLp f)).toLp
        (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ)
     map_add' := by
       intro f g
       apply Lp.ext
       filter_upwards [(root_mul_memLp hσm hM (Lp.memLp (f + g))).coeFn_toLp,
         Lp.coeFn_add f g,
         Lp.coeFn_add
           ((root_mul_memLp hσm hM (Lp.memLp f)).toLp _)
           ((root_mul_memLp hσm hM (Lp.memLp g)).toLp _),
         (root_mul_memLp hσm hM (Lp.memLp f)).coeFn_toLp,
         (root_mul_memLp hσm hM (Lp.memLp g)).coeFn_toLp] with θ hfg ha hb hf hg
       simp only [Pi.add_apply] at ha hb
       rw [hfg, ha, hb, hf, hg]
       exact mul_add _ _ _
     map_smul' := by
       intro c f
       simp only [RingHom.id_apply]
       apply Lp.ext
       filter_upwards [(root_mul_memLp hσm hM (Lp.memLp (c • f))).coeFn_toLp,
         Lp.coeFn_smul c f,
         Lp.coeFn_smul c ((root_mul_memLp hσm hM (Lp.memLp f)).toLp _),
         (root_mul_memLp hσm hM (Lp.memLp f)).coeFn_toLp] with θ hcf ha hb hf
       rw [hcf, ha, hb]
       simp only [Pi.smul_apply]
       rw [hf]
       simp [mul_left_comm] } : CellHilbert →ₗ[ℝ] CellHilbert).mkContinuous
    (Real.sqrt M) (fun f => by
      change ‖(root_mul_memLp hσm hM (Lp.memLp f)).toLp
        (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ)‖ ≤ Real.sqrt M * ‖f‖
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(root_mul_memLp hσm hM (Lp.memLp f)).coeFn_toLp] with θ hθ
      rw [hθ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM θ)) (norm_nonneg _))

theorem rootMultiplier_coe (σ : Cell → ℝ) (hσm : AEStronglyMeasurable σ μcell)
    (M : ℝ) (hM : ∀ θ, σ θ ≤ M) (f : CellHilbert) :
    (rootMultiplier σ hσm M hM f : Cell → ℂ) =ᵐ[μcell]
      fun θ => (Real.sqrt (σ θ) : ℂ) * f θ :=
  (root_mul_memLp hσm hM (Lp.memLp f)).coeFn_toLp

theorem rootMultiplier_norm_le (σ : Cell → ℝ) (hσm : AEStronglyMeasurable σ μcell)
    (M : ℝ) (hM : ∀ θ, σ θ ≤ M) (f : CellHilbert) :
    ‖rootMultiplier σ hσm M hM f‖ ≤ Real.sqrt M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [rootMultiplier_coe σ hσm M hM f] with θ hθ
  rw [hθ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM θ)) (norm_nonneg _)

theorem cellHilbert_norm_sq (f : CellHilbert) :
    ‖f‖ ^ 2 = ∫ θ, ‖f θ‖ ^ 2 ∂μcell := by
  calc
    _ = (inner ℂ f f).re := norm_sq_eq_re_inner (𝕜 := ℂ) f
    _ = ∫ θ, (inner ℂ (f θ) (f θ)).re ∂μcell := by
      rw [L2.inner_def]
      exact (integral_re (L2.integrable_inner (𝕜 := ℂ) f f)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => (norm_sq_eq_re_inner (𝕜 := ℂ) (f θ)).symm

theorem rootMultiplier_norm_sq (σ : Cell → ℝ) (hσ0 : ∀ θ, 0 ≤ σ θ)
    (hσm : AEStronglyMeasurable σ μcell) (M : ℝ) (hM : ∀ θ, σ θ ≤ M)
    (f : CellHilbert) :
    ‖rootMultiplier σ hσm M hM f‖ ^ 2 = ∫ θ, σ θ * ‖f θ‖ ^ 2 ∂μcell := by
  rw [cellHilbert_norm_sq]
  apply integral_congr_ae
  filter_upwards [rootMultiplier_coe σ hσm M hM f] with θ hθ
  rw [hθ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hσ0 θ)]

/-- The three weighted derivatives in their Euclidean product Hilbert space. -/
def weightedGradient (L : Lattice) (σ : Cell → ℝ)
    (hσm : AEStronglyMeasurable σ μcell) (M : ℝ) (hM : ∀ θ, σ θ ≤ M) :
    VariationSpace L →L[ℝ] PiLp 2 (fun _ : Fin 3 => CellHilbert) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => CellHilbert)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (rootMultiplier σ hσm M hM).comp (variationGradient L i))

/-- The full weighted variation norm; constants are retained by the L∞ term. -/
def weightedVariationNorm (L : Lattice) (σ : Cell → ℝ)
    (hσm : AEStronglyMeasurable σ μcell) (M : ℝ) (hM : ∀ θ, σ θ ≤ M)
    (u : VariationSpace L) : ℝ :=
  ‖variationValue L u‖ + ‖weightedGradient L σ hσm M hM u‖

theorem weightedVariationNorm_nonneg (L : Lattice) (σ : Cell → ℝ)
    (hσm : AEStronglyMeasurable σ μcell) (M : ℝ) (hM : ∀ θ, σ θ ≤ M)
    (u : VariationSpace L) : 0 ≤ weightedVariationNorm L σ hσm M hM u := by
  exact add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- A positive density floor controls each unweighted derivative. -/
theorem rootMultiplier_lower (σ : Cell → ℝ) (hσm : AEStronglyMeasurable σ μcell)
    (M : ℝ) (hM : ∀ θ, σ θ ≤ M) {m : ℝ} (hm : 0 < m)
    (hlo : ∀ θ, m ≤ σ θ) (f : CellHilbert) :
    ‖f‖ ≤ (Real.sqrt m)⁻¹ * ‖rootMultiplier σ hσm M hM f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [rootMultiplier_coe σ hσm M hM f] with θ hθ
  rw [hθ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hr : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs : Real.sqrt m ≤ Real.sqrt (σ θ) := Real.sqrt_le_sqrt (hlo θ)
  have hmul := mul_le_mul_of_nonneg_right hs (norm_nonneg (f θ))
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    Real.sqrt m * ‖f θ‖ ≤ Real.sqrt (σ θ) * ‖f θ‖ := hmul
    _ = Real.sqrt m * ((Real.sqrt m)⁻¹ * (Real.sqrt (σ θ) * ‖f θ‖)) := by
      field_simp

/-- The graph norm is controlled by the required weighted norm, uniformly in every
grid parameter. This is the direction used to transfer the Hahn–Banach bound. -/
theorem variation_norm_le_weighted (L : Lattice) (σ : Cell → ℝ)
    (hσm : AEStronglyMeasurable σ μcell) (M : ℝ) (hM : ∀ θ, σ θ ≤ M)
    {m : ℝ} (hm : 0 < m) (hlo : ∀ θ, m ≤ σ θ) (u : VariationSpace L) :
    ‖u‖ ≤ (1 + (Real.sqrt m)⁻¹) * weightedVariationNorm L σ hσm M hM u := by
  let W := weightedVariationNorm L σ hσm M hM u
  have hW : 0 ≤ W := weightedVariationNorm_nonneg L σ hσm M hM u
  have hm0 : 0 ≤ (Real.sqrt m)⁻¹ := by positivity
  have hv : ‖variationValue L u‖ ≤ W := le_add_of_nonneg_right (norm_nonneg _)
  have hw : ‖weightedGradient L σ hσm M hM u‖ ≤ W :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hcomp (i : Fin 3) : ‖variationGradient L i u‖ ≤ (Real.sqrt m)⁻¹ * W := by
    apply (rootMultiplier_lower σ hσm M hM hm hlo _).trans
    apply mul_le_mul_of_nonneg_left _ hm0
    exact (PiLp.norm_apply_le (weightedGradient L σ hσm M hM u) i).trans hw
  change ‖u.1‖ ≤ (1 + (Real.sqrt m)⁻¹) * W
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖variationValue L u‖ ≤ _
    nlinarith
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) hW)).mpr
    intro i
    change ‖variationGradient L i u‖ ≤ _
    have hi := hcomp i
    nlinarith

/-- The converse norm comparison uses only the density upper bound, so its constant
is uniform over profiles in the same bounded class and over all finite grids. -/
theorem weightedVariationNorm_le (L : Lattice) (σ : Cell → ℝ)
    (hσm : AEStronglyMeasurable σ μcell) (M : ℝ) (hM : ∀ θ, σ θ ≤ M)
    (u : VariationSpace L) :
    weightedVariationNorm L σ hσm M hM u ≤ (1 + 3 * Real.sqrt M) * ‖u‖ := by
  have hval : ‖variationValue L u‖ ≤ ‖u‖ := norm_fst_le u.1
  have hgrad (i : Fin 3) : ‖variationGradient L i u‖ ≤ ‖u‖ :=
    (norm_le_pi_norm u.1.2 i).trans (norm_snd_le u.1)
  let s := Real.sqrt M * ‖u‖
  have hs : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg u)
  have hcomp (i : Fin 3) :
      ‖(weightedGradient L σ hσm M hM u) i‖ ≤ s :=
    (rootMultiplier_norm_le σ hσm M hM _).trans
      (mul_le_mul_of_nonneg_left (hgrad i) (Real.sqrt_nonneg M))
  have hsum : ‖weightedGradient L σ hσm M hM u‖ ^ 2 ≤ 3 * s ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Fin 3, s ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
      _ = _ := by simp
  have hn := norm_nonneg (weightedGradient L σ hσm M hM u)
  have hbound : ‖weightedGradient L σ hσm M hM u‖ ≤ 3 * s := by
    nlinarith [sq_nonneg s]
  unfold weightedVariationNorm
  dsimp only [s] at hbound
  nlinarith

end ThermalCrystals.GridMinimizer
