import ThermalCrystals.PhysicalSpectatorRankOne
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Physical labelled insertion for arbitrary normalization -/

noncomputable section
open MeasureTheory NormedSpace
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
variable {S : Lattice} {n : ℕ}
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

/-- Labelled insertion of an arbitrarily normalized physical space-spin orbital. -/
def insertMode (S : Lattice) (n : ℕ) (f : Mode S) : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S (n+1) := by
  classical
  exact if h : f = 0 then 0 else (‖f‖ : ℂ) • (tagInsertion S 0 (normalize f) (norm_normalize h)).toContinuousLinearMap

theorem insertMode_ae (S : Lattice) (f : Mode S) (z : SpaceSpinL2 S n) :
    ⇑(insertMode S n f z) =ᵐ[fermionConfigMeasure S (n+1)] fun q => f (q 0) * z (q ∘ Fin.succ) := by
  have dis := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := Measure.quasiMeasurePreserving_fst.comp dis.quasiMeasurePreserving
  by_cases hf : f = 0
  · subst f
    simp only [insertMode]
    filter_upwards [Lp.coeFn_zero (μ := fermionConfigMeasure S (n+1)) ℂ 2,
      head.ae_eq_comp (Lp.coeFn_zero (μ := spaceSpinMeasure S) ℂ 2)] with q hq ht
    change (0 : Mode S) (q 0) = 0 at ht
    change (0 : SpaceSpinL2 S (n+1)) q = (0 : Mode S) (q 0) * _
    rw [hq, ht, zero_mul]
    rfl
  · let u := normalize f
    have hu := norm_normalize hf
    have scaled := Lp.coeFn_smul ‖f‖ u
    rw [show ‖f‖ • u = f from norm_smul_normalize f] at scaled
    simp only [insertMode, dite_eq_right hf, smul_apply, LinearIsometry.coe_toContinuousLinearMap]
    filter_upwards [Lp.coeFn_smul (‖f‖ : ℂ) (tagInsertion S (0 : Fin (n+1)) u hu z),
      tagInsertion_ae S (0 : Fin (n+1)) u hu z, head.ae_eq_comp scaled] with q hq hv ht
    change f (q 0) = (‖f‖ : ℂ) * u (q 0) at ht
    change ((‖f‖ : ℂ) • tagInsertion S 0 u hu z) q = (‖f‖ : ℂ) * tagInsertion S 0 u hu z q at hq
    simp only [Fin.succAbove_zero] at hv
    rw [hq, hv, ht, mul_assoc]

theorem insertMode_add (f g : Mode S) : insertMode S n (f+g) = insertMode S n f + insertMode S n g := by
  have dis := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := Measure.quasiMeasurePreserving_fst.comp dis.quasiMeasurePreserving
  ext1 z
  apply Lp.ext
  filter_upwards [insertMode_ae S (f+g) z, insertMode_ae S f z, insertMode_ae S g z,
    Lp.coeFn_add (insertMode S n f z) (insertMode S n g z), head.ae_eq_comp (Lp.coeFn_add f g)] with q h₁ h₂ h₃ h₄ h₅
  change (f+g) (q 0) = f (q 0) + g (q 0) at h₅
  change (insertMode S n f z + insertMode S n g z) q = insertMode S n f z q + insertMode S n g z q at h₄
  change insertMode S n (f+g) z q = (insertMode S n f z + insertMode S n g z) q
  rw [h₁,h₄,h₂,h₃,h₅,add_mul]

theorem insertMode_smul (c : ℂ) (f : Mode S) : insertMode S n (c • f) = c • insertMode S n f := by
  have dis := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := Measure.quasiMeasurePreserving_fst.comp dis.quasiMeasurePreserving
  ext1 z
  apply Lp.ext
  filter_upwards [insertMode_ae S (c • f) z, insertMode_ae S f z, Lp.coeFn_smul c (insertMode S n f z),
    head.ae_eq_comp (Lp.coeFn_smul c f)] with q h₁ h₂ h₃ h₄
  change (c • f) (q 0) = c * f (q 0) at h₄
  change (c • insertMode S n f z) q = c * insertMode S n f z q at h₃
  change insertMode S n (c • f) z q = (c • insertMode S n f z) q
  rw [h₁,h₃,h₂,h₄,mul_assoc]

end ThermalCrystals.PhysicalSpectator
