import ThermalCrystals.Probes

/-!
# Thermal crystals: smooth functions on the cell

Smooth cell functions form an algebra and contain the Fourier modes. Their periodic lifts descend
to continuous functions on the cell, and compactness gives a uniform norm bound.
-/

open Topology
open scoped ContDiff

noncomputable section

namespace ThermalCrystals

/-- Addition of smooth cell functions, in any real normed vector space. -/
theorem isSmoothCell_add {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f g : Cell → β} (hf : IsSmoothCell f) (hg : IsSmoothCell g) :
    IsSmoothCell fun θ => f θ + g θ := by
  unfold IsSmoothCell at *
  exact hf.add hg

/-- Multiplication of smooth cell functions in a real normed algebra. -/
theorem isSmoothCell_mul {β : Type*} [NormedRing β] [NormedAlgebra ℝ β]
    {f g : Cell → β} (hf : IsSmoothCell f) (hg : IsSmoothCell g) :
    IsSmoothCell fun θ => f θ * g θ := by
  unfold IsSmoothCell at *
  exact hf.mul hg

/-- Scalar multiplication of smooth cell functions. -/
theorem isSmoothCell_smul {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {c : Cell → ℝ} {f : Cell → β} (hc : IsSmoothCell c) (hf : IsSmoothCell f) :
    IsSmoothCell fun θ => c θ • f θ := by
  unfold IsSmoothCell at *
  exact hc.smul hf

/-- Every multivariate Fourier mode is a smooth cell function. -/
theorem isSmoothCell_mFourier (n : Fin 3 → ℤ) :
    IsSmoothCell (fun θ => UnitAddTorus.mFourier n θ) := by
  unfold IsSmoothCell
  change ContDiff ℝ ∞ (fun y : Fin 3 → ℝ =>
    ∏ i, fourier (n i) ((y i : ℝ) : UnitAddCircle))
  simp_rw [fourier_coe_apply]
  apply contDiff_prod
  intro i hi
  have hcoord : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => ((y i : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i)
  have hsmooth := (contDiff_const
    (c := 2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)).mul hcoord).cexp
  convert hsmooth using 1
  funext y
  congr 1
  push_cast
  ring

/-- The real part of every multivariate Fourier mode is a smooth cell function. -/
theorem isSmoothCell_mFourier_re (n : Fin 3 → ℤ) :
    IsSmoothCell (fun θ => (UnitAddTorus.mFourier n θ).re) := by
  unfold IsSmoothCell
  exact Complex.reCLM.contDiff.comp (isSmoothCell_mFourier n)

/-- A smooth cell function is continuous: continuity of its lift descends through the coordinate
quotient map from `ℝ³` to the cell. -/
theorem continuous_of_isSmoothCell {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f : Cell → β} (hf : IsSmoothCell f) : Continuous f := by
  let q : (Fin 3 → ℝ) → Cell := fun y i => (y i : UnitAddCircle)
  have hq : IsOpenQuotientMap q := by
    change IsOpenQuotientMap (Pi.map fun _ : Fin 3 => ((↑) : ℝ → UnitAddCircle))
    exact IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  apply hq.isQuotientMap.continuous_iff.mpr
  exact hf.continuous

/-- A smooth cell function has a uniform norm bound because the cell is compact. -/
theorem bounded_of_isSmoothCell {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f : Cell → β} (hf : IsSmoothCell f) : ∃ M, ∀ θ, ‖f θ‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_isSmoothCell hf).continuousOn
  exact ⟨M, fun θ => hM θ (Set.mem_univ θ)⟩

end ThermalCrystals
