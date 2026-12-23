module

public import ThermalCrystals.Ground.LocalDerivative
public import ThermalCrystals.Ground.TagCoordinates

/-! # Cutoffs for annuli in the first tag

A pair of nested cutoffs, localized to `R ≤ ‖x‖ ≤ 2 R` in the first tag and to a fixed ball in the
second, whose derivatives cost `R⁻¹`. The pair for the radius `R` is the pair for the radius `1`
composed with the dilation of the first tag.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

/-- The neighbourhood `R / 2 < ‖x‖ < 4 R`, `‖y‖ < σ` of an annulus in the first tag. -/
def tagAnnulus (R σ : ℝ) : Set (Euclid 6) :=
  {z | (R / 2 < ‖tagX z‖ ∧ ‖tagX z‖ < 4 * R) ∧ ‖tagY z‖ < σ}

theorem isOpen_tagAnnulus (R σ : ℝ) : IsOpen (tagAnnulus R σ) :=
  ((isOpen_lt continuous_const tagX.continuous.norm).inter
    (isOpen_lt tagX.continuous.norm continuous_const)).inter
      (isOpen_lt tagY.continuous.norm continuous_const)

/-- The dilation of the first tag by `R⁻¹`. -/
private def dilation {R : ℝ} (hR : R ≠ 0) : Euclid 6 ≃L[ℝ] Euclid 6 :=
  jointTagCoords.trans
      (((ContinuousLinearEquiv.smulLeft (Units.mk0 R hR)⁻¹ : Phys ≃L[ℝ] Phys).prodCongr
    (ContinuousLinearEquiv.refl ℝ Phys)).trans jointTagCoords.symm)

private theorem tagX_dilation {R : ℝ} (hR : R ≠ 0) (z : Euclid 6) :
    tagX (dilation hR z) = R⁻¹ • tagX z := by
  change (jointTagCoords (jointTagCoords.symm _)).1 = _
  rw [jointTagCoords.apply_symm_apply]
  rfl

private theorem tagY_dilation {R : ℝ} (hR : R ≠ 0) (z : Euclid 6) :
    tagY (dilation hR z) = tagY z := by
  change (jointTagCoords (jointTagCoords.symm _)).2 = _
  rw [jointTagCoords.apply_symm_apply]
  rfl

private theorem tag_ext {z z' : Euclid 6} (hx : tagX z = tagX z') (hy : tagY z = tagY z') : z = z' :=
  jointTagCoords.injective (Prod.ext hx hy)

/-- The cutoff composed with the dilation of the first tag by `R⁻¹`. -/
private def Cutoff.dilate {R : ℝ} (hR : R ≠ 0) (φ : Cutoff 6) : Cutoff 6 :=
  ⟨fun z => φ (dilation hR z), φ.contDiff.comp (dilation hR).contDiff,
    φ.hasCompactSupport.comp_homeomorph (dilation hR).toHomeomorph, fun _ _ => trivial⟩

private theorem tsupport_dilate {R : ℝ} (hR : R ≠ 0) (φ : Cutoff 6) :
    tsupport (⇑(Cutoff.dilate hR φ)) = dilation hR ⁻¹' tsupport (⇑φ) :=
  tsupport_comp_eq_preimage (⇑φ) (dilation hR).toHomeomorph

private theorem slope_dilate {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) (φ : Cutoff 6) {M : ℝ}
    (hM : ∀ i z, |cutDeriv i φ z| ≤ M) (i : Fin 6) (z : Euclid 6) :
    |cutDeriv i (Cutoff.dilate hR.ne' φ) z| ≤ M * R⁻¹ := by
  have inv : 1 ≤ R⁻¹ := (one_le_inv₀ hR).mpr hR₁
  have M₀ : 0 ≤ M := (abs_nonneg _).trans (hM i z)
  have chain : cutDeriv i (Cutoff.dilate hR.ne' φ) z =
      fderiv ℝ φ (dilation hR.ne' z) (dilation hR.ne' (EuclideanSpace.single i (1:ℝ))) := by
    rw [cutDeriv_apply]
    change fderiv ℝ (φ ∘ dilation hR.ne') z _ = _
    rw [fderiv_comp z (φ.contDiff.differentiable (by simp) _)
      (dilation hR.ne').differentiableAt, ContinuousLinearEquiv.fderiv]
    rfl
  have bound := hM i (dilation hR.ne' z)
  rw [cutDeriv_apply] at bound
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases i
  · have : dilation hR.ne' (EuclideanSpace.single (letterX k) (1:ℝ)) =
        R⁻¹ • EuclideanSpace.single (letterX k) (1:ℝ) := by
      refine tag_ext ?_ ?_
      · rw [tagX_dilation, map_smul]
      · rw [tagY_dilation, map_smul, tagY_single_letterX, smul_zero]
    rw [chain, this, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hR), mul_comm]
    exact mul_le_mul_of_nonneg_right bound (inv_pos.mpr hR).le
  · have : dilation hR.ne' (EuclideanSpace.single (letterY k) (1:ℝ)) =
        EuclideanSpace.single (letterY k) (1:ℝ) := by
      refine tag_ext ?_ (tagY_dilation _ _)
      rw [tagX_dilation, tagX_single_letterY, smul_zero]
    rw [chain, this]
    exact bound.trans (le_mul_of_one_le_right M₀ inv)

/-- The derivatives of a cutoff are bounded. -/
theorem Cutoff.exists_slope {n : ℕ} (φ : Cutoff n) : ∃ M : ℝ, ∀ i z, |cutDeriv i φ z| ≤ M := by
  choose M hM using fun i =>
    (cutDeriv i φ).continuous.bounded_above_of_compact_support (cutDeriv i φ).hasCompactSupport
  refine ⟨∑ i, |M i|, fun i z => ((hM i z).trans (le_abs_self _)).trans ?_⟩
  exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- For every radius `R ≤ 1` there are nested cutoffs `χ` and `ψ` with values in `[0, 1]`: `χ` is
`1` where `R ≤ ‖x‖ ≤ 2 R` and `‖y‖ ≤ σ₀`, `ψ` is `1` near the support of `χ`, and the first
derivatives of both are at most `M / R`, with `M` independent of `R`. -/
theorem exists_annular_cutoffs {σ₀ σ₁ : ℝ} (h : σ₀ < σ₁) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∃ χ ψ : Cutoff 6,
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
      (∀ z, R ≤ ‖tagX z‖ → ‖tagX z‖ ≤ 2 * R → ‖tagY z‖ ≤ σ₀ → χ z = 1) ∧
      (∃ W : Set (Euclid 6), IsOpen W ∧ tsupport (⇑χ) ⊆ W ∧ ∀ z ∈ W, ψ z = 1) ∧
      tsupport (⇑ψ) ⊆ tagAnnulus R σ₁ ∧
      (∀ i z, |cutDeriv i χ z| ≤ M * R⁻¹) ∧ ∀ i z, |cutDeriv i ψ z| ≤ M * R⁻¹ := by
  set K : Set (Euclid 6) := {z | (1 ≤ ‖tagX z‖ ∧ ‖tagX z‖ ≤ 2) ∧ ‖tagY z‖ ≤ σ₀} with hK
  have compact : IsCompact K := by
    have box : IsCompact (jointTagCoords ⁻¹' (closedBall (0 : Phys) 2 ×ˢ closedBall (0 : Phys)
        σ₀)) :=
      jointTagCoords.toHomeomorph.isCompact_preimage.mpr
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    refine box.of_isClosed_subset (((isClosed_le continuous_const tagX.continuous.norm).inter
      (isClosed_le tagX.continuous.norm continuous_const)).inter
        (isClosed_le tagY.continuous.norm continuous_const)) fun z hz => ?_
    exact ⟨mem_closedBall_zero_iff.mpr hz.1.2, mem_closedBall_zero_iff.mpr hz.2⟩
  obtain ⟨χ, hχ, rχ, V, -, subV, oneV⟩ := Cutoff.exists_plateau compact (isOpen_tagAnnulus 1 σ₁)
    fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2.trans_lt h⟩
  obtain ⟨ψ, hψ, rψ, W, openW, subW, oneW⟩ :=
    Cutoff.exists_plateau χ.hasCompactSupport (isOpen_tagAnnulus 1 σ₁) hχ
  obtain ⟨M, hM⟩ := χ.exists_slope
  obtain ⟨M', hM'⟩ := ψ.exists_slope
  refine ⟨max 1 (max M M'), le_max_left _ _, fun R hR hR₁ => ?_⟩
  have norm (z : Euclid 6) : ‖tagX (dilation hR.ne' z)‖ = ‖tagX z‖ / R := by
    rw [tagX_dilation, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div]
  refine ⟨Cutoff.dilate hR.ne' χ, Cutoff.dilate hR.ne' ψ, fun z => rχ _, fun z => rψ _,
    fun z low high second => ?_, ⟨dilation hR.ne' ⁻¹' W,
        openW.preimage (dilation hR.ne').continuous,
      ?_, fun z hz => oneW _ hz⟩, ?_, slope_dilate hR hR₁ χ fun i z => (hM i z).trans ?_,
    slope_dilate hR hR₁ ψ fun i z => (hM' i z).trans ?_⟩
  · refine oneV _ (subV ⟨⟨?_, ?_⟩, ?_⟩)
    · rwa [norm, le_div_iff₀ hR, one_mul]
    · rwa [norm, div_le_iff₀ hR]
    · rwa [tagY_dilation]
  · rw [tsupport_dilate]
    exact preimage_mono subW
  · rw [tsupport_dilate]
    intro z hz
    obtain ⟨⟨low, high⟩, second⟩ := hψ hz
    rw [norm, lt_div_iff₀ hR] at low
    rw [norm, div_lt_iff₀ hR] at high
    rw [tagY_dilation] at second
    exact ⟨⟨by linarith, by linarith⟩, second⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end ThermalCrystals.Ground.LiftRegularity
