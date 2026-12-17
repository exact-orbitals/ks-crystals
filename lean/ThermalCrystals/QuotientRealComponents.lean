import ThermalCrystals.QuotientLocalGauge
import ThermalCrystals.LocalSobolevOperations

/-!
# The real scalar equations of the local gauged quotient

A real-linear component acts on the un-conjugated orbital and its actual
distributional derivatives. Applying the component after conjugation to the
project's complex test equation accounts for the sign of the imaginary part.
-/

open MeasureTheory Set Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

private theorem project_pairing {B : Set Phys} (hB : IsOpen B)
    {a t : Phys → ℝ} (ha : MemLp a ∞ (volume.restrict B))
    {z : Phys → ℂ} (hz : MemLp z 2 (volume.restrict B))
    (ht : Continuous t) (hc : HasCompactSupport t) (hs : tsupport t ⊆ B)
    (T : ℂ →L[ℝ] ℝ) :
    Integrable (fun x => a x * (T (z x) * t x)) ∧
      (T.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))
        (∫ x, (a x : ℂ) * (conj (z x) * (t x : ℂ))) =
        ∫ x, a x * (T (z x) * t x) := by
  let P := T.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have he (x : Phys) : (a x : ℂ) * (conj (z x) * (t x : ℂ)) =
      t x • a x • conj (z x) := by simp only [Complex.real_smul]; ring
  have hp (x : Phys) : P (t x • a x • conj (z x)) = a x * (T (z x) * t x) := by
    rw [P.map_smul, P.map_smul]
    have hcj : P (conj (z x)) = T (z x) := by change T (conj (conj (z x))) = _; simp
    rw [hcj]; change t x * (a x * T (z x)) = _; ring
  have hZ : MemLp (fun x => conj (z x)) 2 (volume.restrict B) :=
    hz.continuousLinearMap_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hweighted : MemLp (a • (fun x => conj (z x))) 2 (volume.restrict B) :=
    ha.smul (p := ∞) (q := 2) (r := 2) hZ
  have hI : Integrable (fun x => t x • a x • conj (z x)) :=
    integrable_local_test (𝕜 := ℂ) (f := a • (fun x => conj (z x))) (φ := t) hB hweighted ht hc hs
  have hsource : (fun x => (a x : ℂ) * (conj (z x) * (t x : ℂ))) =
      (fun x => t x • a x • conj (z x)) := funext he
  have hdest : (fun x => a x * (T (z x) * t x)) =
      (fun x => P (t x • a x • conj (z x))) := funext fun x => (hp x).symm
  rw [hsource, hdest]
  exact ⟨P.integrable_comp hI, (P.integral_comp_comm hI).symm⟩

/-- Projection to any continuous real-linear component, including real and
imaginary parts. Every tested flux and right-hand side is integrable. -/
theorem real_component_weak_equation {B : Set Phys} (hB : IsOpen B)
    {a : Phys → ℝ} (ha : MemLp a ∞ (volume.restrict B)) {d : ℝ}
    {U : Phys → ℂ} {D : Fin 3 → Phys → ℂ}
    (hU : MemLp U 2 (volume.restrict B))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict B))
    (hweak : ∀ (φ : Phys → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∀ i, (∫ x, conj (D i x) * φ x) = -(∫ x, conj (U x) * physicalPartial φ i x)) ∧
      (∑ i, ∫ x, (a x : ℂ) * (conj (D i x) * physicalPartial φ i x)) =
        2 * (d : ℂ) * ∫ x, (a x : ℂ) * (conj (U x) * φ x))
    (T : ℂ →L[ℝ] ℝ) :
    (∀ i, HasWeakPartialOn (fun x => T (U x)) (fun x => T (D i x)) B i) ∧
      ∀ (η : Phys → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ B →
        (∀ i, Integrable (fun x => a x * (T (D i x) * fderiv ℝ η x (EuclideanSpace.single i 1)))) ∧
        Integrable (fun x => a x * (T (U x) * η x)) ∧
        (∑ i, ∫ x, a x * (T (D i x) * fderiv ℝ η x (EuclideanSpace.single i 1))) =
          2 * d * ∫ x, a x * (T (U x) * η x) := by
  let P := T.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have test (η : Phys → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
      (hs : tsupport η ⊆ B) :
      let δη i x := fderiv ℝ η x (EuclideanSpace.single i 1)
      (∀ i, (∫ x, T (D i x) * η x) = -(∫ x, T (U x) * δη i x)) ∧
      (∀ i, Integrable (fun x => a x * (T (D i x) * δη i x))) ∧
      Integrable (fun x => a x * (T (U x) * η x)) ∧
      (∑ i, ∫ x, a x * (T (D i x) * δη i x)) = 2*d*∫ x, a x * (T (U x) * η x) := by
    let δη i x := fderiv ℝ η x (EuclideanSpace.single i 1)
    let φ : Phys → ℂ := fun x => (η x : ℂ)
    have hcφ : HasCompactSupport φ := hc.comp_left (g := Complex.ofRealCLM) (map_zero _)
    have hsφ : tsupport φ ⊆ B := (tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) η).trans hs
    have hdφ (i : Fin 3) (x : Phys) : physicalPartial φ i x = (δη i x : ℂ) := by
      exact congrArg (fun L : Phys →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
        ((Complex.ofRealCLM.hasFDerivAt.comp x ((hη.differentiable (by simp) x).hasFDerivAt)).fderiv)
    obtain ⟨hw, hpde⟩ := hweak φ (Complex.ofRealCLM.contDiff.comp hη) hcφ hsφ
    simp_rw [hdφ] at hw hpde
    have ht (i : Fin 3) : Continuous (δη i) :=
      ((hη.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := EuclideanSpace.single i 1))).continuous
    have hOne : MemLp (fun _ : Phys => (1:ℝ)) ∞ (volume.restrict B) := memLp_top_const _
    have pdu (i : Fin 3) := project_pairing hB hOne hU (ht i)
      (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs) T
    have pd (i : Fin 3) := project_pairing hB hOne (hD i) hη.continuous hc hs T
    have pu := project_pairing hB ha hU hη.continuous hc hs T
    have pj (i : Fin 3) := project_pairing hB ha (hD i) (ht i)
      (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs) T
    dsimp only
    refine ⟨?_, fun i => (pj i).1, pu.1, ?_⟩
    · intro i
      have e := congrArg P (hw i)
      simp only [map_neg, φ] at e
      have heD := (pd i).2
      have heU := (pdu i).2
      simp only [Complex.ofReal_one, one_mul] at heD heU
      exact heD.symm.trans (e.trans (congrArg Neg.neg heU))
    · have heq := congrArg P hpde
      have hr (z : ℂ) : P (2 * (d : ℂ) * z) = 2 * d * P z := by
        calc
          _ = P ((2*d : ℝ) • z) := by simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
          _ = _ := P.map_smul (2*d) z
      simp only [map_sum, hr] at heq
      calc
        _ = ∑ i, P (∫ x, (a x : ℂ) * (conj (D i x) * (δη i x : ℂ))) :=
          Finset.sum_congr rfl fun i _ => (pj i).2.symm
        _ = _ := heq.trans (congrArg (fun q => 2*d*q) pu.2)
  refine ⟨fun i => ⟨hU.continuousLinearMap_comp T, (hD i).continuousLinearMap_comp T, ?_⟩,
    fun η hη hc hs => (test η hη hc hs).2⟩
  intro η hη hc hs
  have eq := (test η hη hc hs).1 i
  simpa only [EuclideanSpace.basisFun_apply, smul_eq_mul, mul_comm, neg_neg] using
    (congrArg Neg.neg eq).symm

end ThermalCrystals.Quotient
