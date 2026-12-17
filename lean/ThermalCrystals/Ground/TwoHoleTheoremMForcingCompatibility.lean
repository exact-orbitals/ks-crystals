import ThermalCrystals.Ground.TwoHoleTheoremMAxisForcing
import ThermalCrystals.Ground.TwoHoleMixedPointValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Theorem M: forcing compatibility follows from chart base compatibility -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

section Mixed

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [CompleteSpace K]

/-- Restriction to an open chart commutes with identification of a weak
first-tag derivative. Only base agreement on the chart is required. -/
private theorem mixed_weakX_congr_on {O : Set (Euc n × Euc m)} (ho : IsOpen O)
    {f f' : Euc n × Euc m → K} {g g' : Fin n → Euc n × Euc m → K}
    (h : HasMixedWeakGradientX f g) (h' : HasMixedWeakGradientX f' g')
    (hg : ∀ j, LocallyIntegrable (g j) volume) (hg' : ∀ j, LocallyIntegrable (g' j) volume)
    (he : f =ᵐ[volume.restrict O] f') (i : Fin n) :
    g i =ᵐ[volume.restrict O] g' i := by
  let v : Euc n := EuclideanSpace.single i 1
  have hv (b : Fin n → K) : (∑ j, v j • b j) = b i := by
    simp [v, EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq']
  have hae := (ae_restrict_iff' ho.measurableSet).mp he
  have hi := ((hg i).sub (hg' i)).locallyIntegrableOn (s := O)
  have hor := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi (by
    intro φ hφ hc hsub
    have hderiv : tsupport (fun z => fderiv ℝ φ z (v, (0 : Euc m))) ⊆ O :=
      (tsupport_fderiv_apply_subset (f := φ) ℝ (v, (0 : Euc m))).trans hsub
    have eq : (∫ z, (fderiv ℝ φ z (v, (0 : Euc m))) • f z) =
        ∫ z, (fderiv ℝ φ z (v, (0 : Euc m))) • f' z := by
      apply integral_congr_ae
      filter_upwards [hae] with z hz
      by_cases hzO : z ∈ O
      · rw [hz hzO]
      · have hz0 := image_eq_zero_of_notMem_tsupport (fun hz' => hzO (hderiv hz'))
        rw [hz0, zero_smul, zero_smul]
    have h1 := h φ hφ hc v
    have h2 := h' φ hφ hc v
    simp only [hv] at h1 h2
    have heq := neg_injective (h1.symm.trans (eq.trans h2))
    change (∫ z, φ z • (g i z - g' i z)) = 0
    simp only [smul_sub, integral_sub
      ((hg i).integrable_smul_left_of_hasCompactSupport hφ.continuous hc)
      ((hg' i).integrable_smul_left_of_hasCompactSupport hφ.continuous hc), heq, sub_self])
  rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
  exact hor.mono fun z hz hmem => sub_eq_zero.mp (hz hmem)

/-- All first-tag words agree on an open chart once the base at the fixed
receiver order agrees there. No agreement outside the chart is used. -/
theorem mixed_jet_X_congr_on {a a' b b' : ℕ}
    {J J' : List (Fin n) → List (Fin m) → Euc n × Euc m → K}
    (hJ : IsMixedSobolevJet a b J) (hJ' : IsMixedSobolevJet a' b' J')
    {O : Set (Euc n × Euc m)} (ho : IsOpen O)
    (v : List (Fin m)) (hv : v.length ≤ b) (hv' : v.length ≤ b')
    (he : J [] v =ᵐ[volume.restrict O] J' [] v)
    (w : List (Fin n)) (hw : w.length ≤ a) (hw' : w.length ≤ a') :
    J w v =ᵐ[volume.restrict O] J' w v := by
  induction w with
  | nil => exact he
  | cons i w ih =>
    have hwa : w.length < a := by simpa using hw
    have hwa' : w.length < a' := by simpa using hw'
    exact mixed_weakX_congr_on ho (hJ.weakX w v hwa hv) (hJ'.weakX w v hwa' hv')
      (fun j => (hJ.memLp (j :: w) v (by simpa using hw) hv).locallyIntegrable (by norm_num))
      (fun j => (hJ'.memLp (j :: w) v (by simpa using hw') hv').locallyIntegrable (by norm_num))
      (ih hwa.le hwa'.le) i

end Mixed

universe u v

end ThermalCrystals.Ground
