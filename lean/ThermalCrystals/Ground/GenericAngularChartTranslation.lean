import ThermalCrystals.Ground.GenericAngularCuspEquation

/-! # Physical translations of the Hilbert-valued Cartesian weak chart -/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
private abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The weak derivative in displacement coordinates is the translate of the
original physical derivative. Both test classes include the displaced pole. -/
theorem weakGradient_translate (R : X n) {u : X n → H} {g : Fin n → X n → H}
    (w : HasHilbertWeakGradientN u g) : HasHilbertWeakGradientN (fun y => u (y+R)) (fun i y => g i (y+R)) := by
  intro φ sm hc v
  let ψ := fun x => φ (x+ -R)
  have sψ : ContDiff ℝ ∞ ψ := sm.comp (contDiff_id.add contDiff_const)
  have cψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addRight (-R))
  have df (x : X n) : fderiv ℝ ψ x = fderiv ℝ φ (x+ -R) := by
    change fderiv ℝ (φ ∘ (fun z => z+ -R)) x=_
    have h := (sm.differentiable (by simp) (x+ -R)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (-R))
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h.fderiv
  have h := w ψ sψ cψ v
  rw [←integral_add_right_eq_self (fun x => fderiv ℝ ψ x v • u x) R,
    ←integral_add_right_eq_self (fun x => ψ x • ∑ i, v i • g i x) R] at h
  simpa only [df,ψ,add_neg_cancel_right] using h

end ThermalCrystals.Ground.ColumnEngine
