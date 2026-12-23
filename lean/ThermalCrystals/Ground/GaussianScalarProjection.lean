module

public import ThermalCrystals.Ground.GaussianPolynomialGreen
public import ThermalCrystals.Ground.GaussianPolynomialBand
public import ThermalCrystals.Ground.GaussianProjectionWindow

/-!
# The degree gap of a scalar function

A function in Gaussian `L²` with a weak gradient in Gaussian `L²` has Dirichlet energy at least `p +
1` times the squared norm of its part outside degree at most `p`.
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial RealAnalysis.WeakGradient Filter
open scoped InnerProductSpace Topology

namespace ThermalCrystals.Ground

/-- If the increasing subspaces `U n` have dense union, a bound for the bands `U n ⊖ U p` that is
uniform in `n` passes to the whole complement of `U p`. -/
theorem degreeProjection_gap_of_finiteBands {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U : ℕ → Submodule ℝ E)
    [∀ n, (U n).HasOrthogonalProjection] (hU : Monotone U)
    (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure)
    (f : E) (p : ℕ) (b energy : ℝ)
    (hfinite : ∀ n ≥ p,
      b * ‖(U n).starProjection f - (U p).starProjection f‖ ^ 2 ≤ energy) :
    b * ‖f - (U p).starProjection f‖ ^ 2 ≤ energy := by
  have H := (Submodule.starProjection_tendsto_self U hU f hdense).sub tendsto_const_nhds
    (b := (U p).starProjection f)
  exact le_of_tendsto ((H.norm.pow 2).const_mul b) <|
    (eventually_ge_atTop p).mono fun n hn => hfinite n hn

/-- Square-integrable Cartesian vector fields for the Gaussian measure. -/
private abbrev D := Lp Phys 2 degreeGaussianMeasure
local notation "P" => gaussianPolynomialLinear
local notation "G" => gaussianPolynomialGenerator
local notation "U" => gaussianDegreeSpace

/-- The polynomial gradient regarded as a Gaussian square-integrable vector field. -/
private def gaussianGradientVector (q : Poly3) : D :=
  (gaussianPolynomial_gradient_memLp q).toLp (gradient (peval q))

private theorem gaussianGradientVector_inner {df : Phys → Phys}
    (hd : MemLp df 2 degreeGaussianMeasure) (q : Poly3) :
    ⟪hd.toLp df, gaussianGradientVector q⟫_ℝ =
      ∫ x : Phys, ∑ i : Fin 3, df x i * peval (pderiv i q) x ∂degreeGaussianMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hd.coeFn_toLp, (gaussianPolynomial_gradient_memLp q).coeFn_toLp] with x hd' hq'
  change ⟪(hd.toLp df) x, (gaussianGradientVector q) x⟫_ℝ =
    ∑ i : Fin 3, df x i * peval (pderiv i q) x
  change (gaussianGradientVector q) x = gradient (peval q) x at hq'
  rw [hd', hq']
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, gaussianPolynomial_gradient_coordinate, mul_comm]

private theorem gaussianPolynomial_pair {f : Phys → ℝ}
    (hf : MemLp f 2 degreeGaussianMeasure) (q : Poly3) :
    ⟪hf.toLp f, P q⟫_ℝ = ∫ x : Phys, f x * peval q x ∂degreeGaussianMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, gaussianPolynomialVector_coe q] with x hf' hq'
  change ⟪(hf.toLp f) x, gaussianPolynomialVector q x⟫_ℝ = f x * peval q x
  rw [hf', hq']
  simp [RCLike.inner_apply, peval, mul_comm]

private theorem gaussianGradientVector_normsq (q : Poly3) :
    ‖gaussianGradientVector q‖ ^ 2 = ⟪P q, P (G q)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(gaussianPolynomial_gradient_memLp q).toLp (gradient (peval q)),
      gaussianGradientVector q⟫_ℝ = _
  rw [gaussianGradientVector_inner, gaussianPolynomial_dirichletPairing]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [gaussianPolynomial_gradient_coordinate]

private theorem gaussianGenerator_band_preserved {q : Poly3} {p n : ℕ}
    (hq : q ∈ restrictTotalDegree (Fin 3) ℝ n)
    (ho : P q ∈ (U p)ᗮ) :
    P (G q) ∈ U n ∧ P (G q) ∈ (U p)ᗮ := by
  refine ⟨gaussianDegreeSpace_generator_mem hq, (Submodule.mem_orthogonal (U p) (P (G q))).2 ?_⟩
  intro v hv
  obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hv
  rw [gaussianPolynomial_generator_symmetric]
  exact (Submodule.mem_orthogonal (U p) (P q)).1 ho _ (gaussianDegreeSpace_generator_mem hr)

private theorem gaussianScalar_finiteBand {f : Phys → ℝ} {df : Phys → Phys}
    (hw : HasWeakGradient f df) (hfl : LocallyIntegrable f (volume : Measure Phys))
    (hdl : LocallyIntegrable df (volume : Measure Phys))
    (hf : MemLp f 2 degreeGaussianMeasure) (hd : MemLp df 2 degreeGaussianMeasure)
    {p n : ℕ} (hpn : p ≤ n) :
    ((p : ℝ) + 1) * ‖gaussianProjectionWindow (hf.toLp f) p n‖ ^ 2 ≤ ‖hd.toLp df‖ ^ 2 := by
  let F : GaussianL2 := hf.toLp f
  let d : D := hd.toLp df
  obtain ⟨q, hq, hQ⟩ := gaussianProjectionWindow_represented F hpn
  have ho : P q ∈ (U p)ᗮ := by rw [hQ]; exact gaussianProjectionWindow_lower_orthogonal F hpn
  have hBand := gaussianPolynomial_degreeBand_quadratic
    (fun m r hr hor => gaussianPolynomial_generator_on_degreeBlock hr hor) p n q hq ho
  obtain ⟨hGN, hGP⟩ := gaussianGenerator_band_preserved hq ho
  have hProj : ⟪F, P (G q)⟫_ℝ = ⟪P q, P (G q)⟫_ℝ := by
    rw [hQ]
    exact gaussianProjectionWindow_pair F hGN hGP
  have hGreen : ⟪d, gaussianGradientVector q⟫_ℝ = ⟪F, P (G q)⟫_ℝ := by
    change ⟪hd.toLp df, gaussianGradientVector q⟫_ℝ = ⟪hf.toLp f, P (G q)⟫_ℝ
    rw [gaussianGradientVector_inner, gaussianPolynomial_pair]
    exact ((gaussianWeakGreen hw hfl hdl hf hd q).2.2).symm
  have hMatch : ⟪d, gaussianGradientVector q⟫_ℝ = ‖gaussianGradientVector q‖ ^ 2 :=
    hGreen.trans (hProj.trans (gaussianGradientVector_normsq q).symm)
  have hCost : ‖gaussianGradientVector q‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    have h := sq_nonneg ‖d - gaussianGradientVector q‖
    rw [norm_sub_sq_real, hMatch] at h
    linarith
  rw [← hQ]
  exact hBand.trans ((gaussianGradientVector_normsq q).ge.trans hCost)

/-- The degree gap outside the degrees up to `p`, for a weak gradient. -/
theorem gaussianScalar_projectionGap {f : Phys → ℝ} {df : Phys → Phys}
    (hw : HasWeakGradient f df) (hfl : LocallyIntegrable f (volume : Measure Phys))
    (hdl : LocallyIntegrable df (volume : Measure Phys))
    (hf : MemLp f 2 degreeGaussianMeasure) (hd : MemLp df 2 degreeGaussianMeasure) (p : ℕ) :
    ((p : ℝ) + 1) * ‖hf.toLp f - (U p).starProjection (hf.toLp f)‖ ^ 2 ≤ ‖hd.toLp df‖ ^ 2 := by
  apply degreeProjection_gap_of_finiteBands U gaussianDegreeSpace_mono
    gaussianDegreeSpace_iSup_dense
  intro n hn
  exact gaussianScalar_finiteBand hw hfl hdl hf hd hn

end ThermalCrystals.Ground
