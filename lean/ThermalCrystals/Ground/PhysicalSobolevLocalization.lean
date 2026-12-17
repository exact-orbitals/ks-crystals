import ThermalCrystals.Ground.SpectatorTracePhysicalHolder

/-!
# Fixed-scale localization of the physical `H^t` norm (integer `t`, smooth case)

The bridges in `SpectatorTracePhysicalHolder.lean` take the premise
`physicalSpectatorSobolevNormSq S t z ≤ B` for the probability-normalized Fourier coefficients
`z : (Fin 3 → ℤ) → H` of a cut-off function on the supercell `S = Λ.supercell l hl`. This file
supplies that premise for integer `t`, a fixed smooth cutoff `χ` with
`tsupport χ ⊆ closedBall 0 (2 r₀)`, a supercell at which `r₀` fits the chart
(`Transport.ChartFits S r₀`), and `v : Phys → H` of class `C^t` on an open neighbourhood of
`closedBall x₀ (2 r₀)`, `H` a complex Hilbert space. The coefficients are Mathlib's torus Fourier
coefficients `UnitAddTorus.mFourierCoeff` (Haar probability measure `μcell`) of the cell function
`θ ↦ χ (chartPoint S x₀ θ - x₀) • v (chartPoint S x₀ θ)`.

1. `physLoc_bessel`: Bessel inequality on the cell for `H`-valued square-integrable functions.

Only the Bessel inequality is used; the Parseval equality is not needed for an upper bound.
Weakly differentiable `v` is not treated here.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

local notation "Modes" => Fin 3 → ℤ

private theorem physLoc_isProbabilityMeasure_μcell : IsProbabilityMeasure μcell := by
  unfold μcell
  infer_instance

attribute [local instance] physLoc_isProbabilityMeasure_μcell

private theorem mFourierCoeff_eq_μcell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Cell → E) (m : Modes) :
    UnitAddTorus.mFourierCoeff f m = ∫ θ, UnitAddTorus.mFourier (-m) θ • f θ ∂μcell := rfl

private theorem integral_conj_mFourier_mul (m n : Modes) :
    ∫ θ, conj (UnitAddTorus.mFourier m θ) * UnitAddTorus.mFourier n θ ∂μcell =
      if m = n then 1 else 0 :=
  inner2_mFourier m n

private theorem integrable_continuous_μcell {E : Type*} [NormedAddCommGroup E]
    {f : Cell → E} (hf : Continuous f) : Integrable f μcell :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_norm_sq_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  MemLp.integrable_norm_pow (p := 2) (by simpa using hf) two_ne_zero

/-- Finite Bessel inequality on the cell, with the coefficients `a` and the truncation `g` given
by their defining equations. -/
private theorem bessel_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : Cell → H) (hu : MemLp u 2 μcell) (F : Finset Modes) (a : Modes → H)
    (ha : ∀ m, ∫ θ, UnitAddTorus.mFourier (-m) θ • u θ ∂μcell = a m) (g : Cell → H)
    (hg_def : ∀ θ, g θ = ∑ m ∈ F, UnitAddTorus.mFourier m θ • a m) :
    ∑ m ∈ F, ‖a m‖ ^ 2 ≤ ∫ θ, ‖u θ‖ ^ 2 ∂μcell := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = ∑ m ∈ F, ‖a m‖ ^ 2 := ⟨_, rfl⟩
  rw [← hs_def]
  have hg_eq : g = fun θ => ∑ m ∈ F, UnitAddTorus.mFourier m θ • a m := funext hg_def
  have hg_cont : Continuous g := by
    rw [hg_eq]
    exact continuous_finsetSum _ fun m _ =>
      (UnitAddTorus.mFourier m).continuous.smul continuous_const
  have hu1 : Integrable u μcell := hu.integrable one_le_two
  have heu : ∀ m : Modes, Integrable (fun θ => UnitAddTorus.mFourier (-m) θ • u θ) μcell := by
    intro m
    refine hu1.mono ((UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable.smul
      hu1.aestronglyMeasurable) (ae_of_all _ fun θ => ?_)
    rw [norm_smul, norm_mFourier_apply, one_mul]
  have hself : ∀ m : Modes, (⟪a m, a m⟫_ℂ) = ((‖a m‖ ^ 2 : ℝ) : ℂ) := by
    intro m
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  -- the cross term
  have hcross_pt : ∀ θ, ⟪g θ, u θ⟫_ℂ =
      ∑ m ∈ F, ⟪a m, UnitAddTorus.mFourier (-m) θ • u θ⟫_ℂ := by
    intro θ
    rw [hg_def, sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, inner_smul_right, UnitAddTorus.mFourier_neg]
  have hcross : ∫ θ, ⟪g θ, u θ⟫_ℂ ∂μcell = ((s : ℝ) : ℂ) := by
    simp_rw [hcross_pt]
    rw [integral_finsetSum _ fun m _ => Integrable.const_inner (𝕜 := ℂ) (a m) (heu m)]
    have h1 : ∀ m ∈ F, ∫ θ, ⟪a m, UnitAddTorus.mFourier (-m) θ • u θ⟫_ℂ ∂μcell =
        ((‖a m‖ ^ 2 : ℝ) : ℂ) := by
      intro m _
      rw [integral_inner (heu m) (a m), ha m, hself]
    rw [Finset.sum_congr rfl h1, hs_def]
    push_cast
    rfl
  -- the square of the truncation
  have hgg_pt : ∀ θ, ⟪g θ, g θ⟫_ℂ = ∑ m ∈ F, ∑ n ∈ F,
      (conj (UnitAddTorus.mFourier m θ) * UnitAddTorus.mFourier n θ) * ⟪a m, a n⟫_ℂ := by
    intro θ
    rw [hg_def, sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_left, inner_smul_right]
    ring
  have hgg : ∫ θ, ⟪g θ, g θ⟫_ℂ ∂μcell = ((s : ℝ) : ℂ) := by
    simp_rw [hgg_pt]
    have hint : ∀ m n : Modes, Integrable (fun θ =>
        (conj (UnitAddTorus.mFourier m θ) * UnitAddTorus.mFourier n θ) * ⟪a m, a n⟫_ℂ) μcell :=
      fun m n => integrable_continuous_μcell
        ((((UnitAddTorus.mFourier m).continuous.star).mul
          (UnitAddTorus.mFourier n).continuous).mul continuous_const)
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hint m n]
    have h1 : ∀ m ∈ F, ∫ θ, ∑ n ∈ F, (conj (UnitAddTorus.mFourier m θ) *
        UnitAddTorus.mFourier n θ) * ⟪a m, a n⟫_ℂ ∂μcell = ((‖a m‖ ^ 2 : ℝ) : ℂ) := by
      intro m hm
      rw [integral_finsetSum _ fun n _ => hint m n]
      simp_rw [integral_mul_const, integral_conj_mFourier_mul]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hm, ite_true]
      exact hself m
    rw [Finset.sum_congr rfl h1, hs_def]
    push_cast
    rfl
  -- integrability of the three real terms
  have hg2 : MemLp g 2 μcell :=
    hg_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_ug : Integrable (fun θ => ‖u θ - g θ‖ ^ 2) μcell :=
    integrable_norm_sq_of_memLp (hu.sub hg2)
  have hI_u : Integrable (fun θ => ‖u θ‖ ^ 2) μcell := integrable_norm_sq_of_memLp hu
  have hI_g : Integrable (fun θ => ‖g θ‖ ^ 2) μcell :=
    integrable_continuous_μcell (hg_cont.norm.pow 2)
  have hI_gu : Integrable (fun θ => ⟪g θ, u θ⟫_ℂ) μcell := by
    simp_rw [hcross_pt]
    exact integrable_finsetSum _ fun m _ => Integrable.const_inner (𝕜 := ℂ) (a m) (heu m)
  have hI_gg : Integrable (fun θ => ⟪g θ, g θ⟫_ℂ) μcell :=
    integrable_continuous_μcell (hg_cont.inner hg_cont)
  have hI_re : Integrable (fun θ => RCLike.re ⟪u θ, g θ⟫_ℂ) μcell := by
    simp_rw [inner_re_symm (u _)]
    exact hI_gu.re
  have hre : ∫ θ, RCLike.re ⟪u θ, g θ⟫_ℂ ∂μcell = s := by
    simp_rw [inner_re_symm (u _)]
    rw [integral_re hI_gu, hcross]
    simp
  have hnormg : ∫ θ, ‖g θ‖ ^ 2 ∂μcell = s := by
    simp_rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [integral_re hI_gg, hgg]
    simp
  have hexp : ∀ θ, ‖u θ - g θ‖ ^ 2 = ‖u θ‖ ^ 2 - 2 * RCLike.re ⟪u θ, g θ⟫_ℂ + ‖g θ‖ ^ 2 :=
    fun θ => norm_sub_sq _ _
  have h0 : 0 ≤ ∫ θ, ‖u θ - g θ‖ ^ 2 ∂μcell := integral_nonneg fun θ => sq_nonneg _
  have h1 : Integrable (fun θ => ‖u θ‖ ^ 2 - 2 * RCLike.re ⟪u θ, g θ⟫_ℂ) μcell :=
    hI_u.sub (hI_re.const_mul 2)
  have hsplit : ∫ θ, ‖u θ - g θ‖ ^ 2 ∂μcell = ∫ θ, ‖u θ‖ ^ 2 ∂μcell - 2 * s + s := by
    rw [integral_congr_ae (ae_of_all _ hexp), integral_add h1 hI_g,
      integral_sub hI_u (hI_re.const_mul 2), integral_const_mul, hre, hnormg]
  linarith

private theorem bessel_finset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : Cell → H) (hu : MemLp u 2 μcell) (F : Finset Modes) :
    ∑ m ∈ F, ‖UnitAddTorus.mFourierCoeff u m‖ ^ 2 ≤ ∫ θ, ‖u θ‖ ^ 2 ∂μcell :=
  bessel_core u hu F _ (fun m => (mFourierCoeff_eq_μcell u m).symm) _ (fun _ => rfl)

/-- **Bessel inequality on the cell, `H`-valued.** For a square-integrable `u : Cell → H` with `H`
a complex Hilbert space, the squared norms of the torus Fourier coefficients are summable and
their sum is at most `∫ ‖u‖² dμcell`. -/
theorem physLoc_bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : Cell → H) (hu : MemLp u 2 μcell) :
    Summable (fun m : Modes => ‖UnitAddTorus.mFourierCoeff u m‖ ^ 2) ∧
    ∑' m : Modes, ‖UnitAddTorus.mFourierCoeff u m‖ ^ 2 ≤ ∫ θ, ‖u θ‖ ^ 2 ∂μcell :=
  ⟨summable_of_sum_le (fun _ => sq_nonneg _) (bessel_finset u hu),
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (bessel_finset u hu)⟩

end ThermalCrystals.Ground
