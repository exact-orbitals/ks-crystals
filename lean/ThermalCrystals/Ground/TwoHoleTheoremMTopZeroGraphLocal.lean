import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox
import ThermalCrystals.Ground.LiftSupported
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Identify the last ambient X row using only a bottom chart identity -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground.LiftRegularity
open private weak_slices from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem weak_on_open {Ω : Set (Space n)} (ho : IsOpen Ω)
    {f g : Column n H} {df dg : Fin n → Column n H}
    (hf : HasHilbertWeakGradientN f (fun j => df j))
    (hg : HasHilbertWeakGradientN g (fun j => dg j))
    (eq : ⇑f =ᵐ[volume.restrict Ω] ⇑g) (i : Fin n) :
    ⇑(df i) =ᵐ[volume.restrict Ω] ⇑(dg i) := by
  let v : Space n := EuclideanSpace.single i 1
  have hv (b : Fin n → H) : (∑ j, v j • b j) = b i := by
    simp [v, EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq']
  have fi := (Lp.memLp (df i)).locallyIntegrable (by norm_num)
  have gi := (Lp.memLp (dg i)).locallyIntegrable (by norm_num)
  have hz := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((fi.sub gi).locallyIntegrableOn (s := Ω)) (by
      intro φ hs hc inside
      have sub := (tsupport_fderiv_apply_subset (f := φ) ℝ v).trans inside
      have same : (∫ x, fderiv ℝ φ x v • f x) = ∫ x, fderiv ℝ φ x v • g x :=
        integral_congr_ae (smul_of_local ho.measurableSet sub eq)
      have a := hf φ hs hc v
      have b := hg φ hs hc v
      simp only [hv] at a b
      have test := neg_injective (a.symm.trans (same.trans b))
      change (∫ x, φ x • (df i x - dg i x)) = 0
      simp only [smul_sub, integral_sub
        (fi.integrable_smul_left_of_hasCompactSupport hs.continuous hc)
        (gi.integrable_smul_left_of_hasCompactSupport hs.continuous hc), test, sub_self])
  rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
  exact hz.mono fun x hx ix => sub_eq_zero.mp (hx ix)

/-- Local agreement of the roots determines every word for which both
families provide the preceding weak gradients. -/
theorem weak_word_on_open {Ω : Set (Space n)} (ho : IsOpen Ω)
    (f g : List (Fin n) → Column n H) (w : List (Fin n))
    (hf : ∀ b, b.length < w.length → HasHilbertWeakGradientN (f b) (fun j => f (j :: b)))
    (hg : ∀ b, b.length < w.length → HasHilbertWeakGradientN (g b) (fun j => g (j :: b)))
    (eq : ⇑(f []) =ᵐ[volume.restrict Ω] ⇑(g [])) :
    ⇑(f w) =ᵐ[volume.restrict Ω] ⇑(g w) := by
  induction w with
  | nil => exact eq
  | cons i b ih =>
    have lt : b.length < (i :: b).length := by simp
    exact weak_on_open ho (hf b lt) (hg b lt)
      (ih (fun a ha => hf a (ha.trans lt)) (fun a ha => hg a (ha.trans lt))) i

end ThermalCrystals.Ground.LiftRegularity
