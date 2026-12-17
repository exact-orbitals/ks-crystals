import ThermalCrystals.Ground.TwoHoleTheoremMSphereRestriction
import ThermalCrystals.Ground.TwoHoleLogShellTrace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Uniqueness and replacement of local receiver jets -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open private memLp_locallyIntegrableOn integrable_test_smul_on from ThermalCrystals.Ground.TwoHoleLogShellTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U : Set Phys} {J T : List (Fin 3) → Phys → H}

/-- Replace jointly measurable levels on the open receiver ball. -/
theorem theoremM_local_jet_congr (ho : IsOpen U) (h : IsHilbertSobolevJetOn U 2 J)
    (e : ∀ w : List (Fin 3), w.length ≤ 2 → J w =ᵐ[volume.restrict U] T w) :
    IsHilbertSobolevJetOn U 2 T := by
  refine ⟨fun w hw => (h.memLp w hw).ae_eq (e w hw), ?_⟩
  intro w hw φ hs hc sub v
  have dx := (tsupport_fderiv_apply_subset (f := φ) ℝ v).trans sub
  refine Eq.trans ?_ ((h.weak w hw φ hs hc sub v).trans ?_)
  · apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp (e w hw.le)] with y ey
    by_cases hy : y ∈ U
    · rw [ey hy]
    · rw [image_eq_zero_of_notMem_tsupport (fun a => hy (dx a)), zero_smul, zero_smul]
  · congr 1
    apply integral_congr_ae
    have all : ∀ᵐ y ∂(volume : Measure Phys), ∀ i, y ∈ U → J (i::w) y = T (i::w) y :=
      ae_all_iff.mpr fun i => (ae_restrict_iff' ho.measurableSet).mp
        (e (i::w) (by simp only [List.length_cons]; omega))
    filter_upwards [all] with y ey
    by_cases hy : y ∈ U
    · exact congrArg (fun z : H => φ y • z)
        (Finset.sum_congr rfl fun i _ => congrArg (fun z : H => v i • z) (ey i hy))
    · rw [image_eq_zero_of_notMem_tsupport (fun a => hy (sub a)), zero_smul, zero_smul]

private theorem local_eq (ho : IsOpen U) (h : IsHilbertSobolevJetOn U 2 J)
    (t : IsHilbertSobolevJetOn U 2 T) (eq : J [] =ᵐ[volume.restrict U] T []) :
    ∀ w : List (Fin 3), w.length ≤ 2 → J w =ᵐ[volume.restrict U] T w := by
  intro w
  induction w with
  | nil => exact fun _ => eq
  | cons i w ih =>
    intro le
    have lt : w.length < 2 := by simp only [List.length_cons] at le; omega
    have base := (ae_restrict_iff' ho.measurableSet).mp (ih lt.le)
    let v : Phys := EuclideanSpace.single i 1
    have hv (b : Fin 3 → H) : (∑ j, v j • b j) = b i := by
      simp [v, EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq']
    have fi := memLp_locallyIntegrableOn (h.memLp (i::w) le)
    have gi := memLp_locallyIntegrableOn (t.memLp (i::w) le)
    have hz := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (fi.sub gi) (by
      intro φ hs hc sub
      have dx := (tsupport_fderiv_apply_subset (f := φ) ℝ v).trans sub
      have same : (∫ x, fderiv ℝ φ x v • J w x) = ∫ x, fderiv ℝ φ x v • T w x := by
        apply integral_congr_ae
        filter_upwards [base] with x ex
        by_cases hx : x ∈ U
        · rw [ex hx]
        · rw [image_eq_zero_of_notMem_tsupport (fun a => hx (dx a)), zero_smul, zero_smul]
      have a := h.weak w lt φ hs hc sub v
      have b := t.weak w lt φ hs hc sub v
      simp only [hv] at a b
      have test := neg_injective (a.symm.trans (same.trans b))
      change (∫ x, φ x • (J (i::w) x - T (i::w) x)) = 0
      simp only [smul_sub, integral_sub (integrable_test_smul_on fi hs.continuous hc sub)
        (integrable_test_smul_on gi hs.continuous hc sub), test, sub_self])
    rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
    exact hz.mono fun x hx ix => sub_eq_zero.mp (hx ix)

/-- The original sphere budget transfers without changing its constant. -/
theorem theoremM_local_norm_eq (ho : IsOpen U) (h : IsHilbertSobolevJetOn U 2 J)
    (t : IsHilbertSobolevJetOn U 2 T) (eq : J [] =ᵐ[volume.restrict U] T []) :
    localJetNormSq U J 2 = localJetNormSq U T 2 := by
  have same := local_eq ho h t eq
  have each : ∀ (k : ℕ) (w : List (Fin 3)), k + w.length ≤ 2 →
      localJetIntegral U J k w = localJetIntegral U T k w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simp only [localJetIntegral]
      exact integral_congr_ae ((same w (by omega)).mono fun _ he => by simp only [he])
    | succ k ih =>
      intro w hw
      simp only [localJetIntegral]
      exact Finset.sum_congr rfl fun i _ => ih (i::w) (by simp only [List.length_cons]; omega)
  exact Finset.sum_congr rfl fun k hk => each k [] (by
    have := Finset.mem_range.mp hk
    simp only [List.length_nil]
    omega)

end ThermalCrystals.Ground
