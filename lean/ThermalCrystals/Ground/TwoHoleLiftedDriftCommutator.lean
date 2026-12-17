import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.LiftDriftSubcritical

/-!
# Puncture removal and the lifted radial-drift commutator
-/

noncomputable section


open MeasureTheory Set Metric Filter Module
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground

open private splits splits_length term chartCutoffJet_cons from
  ThermalCrystals.Ground.HilbertSobolevCutoff
open private liftCoefficient_extension liftProduct_germ from
  ThermalCrystals.Ground.LiftRegularityPuncture
open private coeff_measurable from ThermalCrystals.Ground.LiftDriftSubcritical
open private sobolevMixedReflect sobolevMixedReflect_apply sobolevMixedReflect_measurePreserving from
  ThermalCrystals.Ground.SobolevTraceMixed

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem liftedDrift_iterated_mixed_identity {n p : ℕ} {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] {J : List (Fin n) → List (Fin 3) → Euc n × Phys → K}
    (hJ : IsMixedSobolevJet p 0 J) (w u : List (Fin n))
    (hw : w.length + u.length ≤ p) (φ : Euc n × Phys → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (-1 : ℝ) ^ w.length • ∫ z, mixedTestDerivX w φ z • J u [] z =
      ∫ z, φ z • J (w ++ u) [] z := by
  induction w generalizing u φ with
  | nil => simp [mixedTestDerivX]
  | cons i w ih =>
    let e : Euc n := EuclideanSpace.single i (1 : ℝ)
    let ψ : Euc n × Phys → ℝ := fun z => fderiv ℝ φ z (e, 0)
    have hψ : ContDiff ℝ ∞ ψ := (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hψc : HasCompactSupport ψ := hc.fderiv_apply ℝ (e, 0)
    have hw' : w.length + u.length ≤ p := by
      simp only [List.length_cons] at hw
      omega
    have hlt : (w ++ u).length < p := by
      simp only [List.length_cons, List.length_append] at hw ⊢
      omega
    have hbase : (∫ z, ψ z • J (w ++ u) [] z) =
        -∫ z, φ z • J (i :: (w ++ u)) [] z := by
      have h := hJ.weakX (w ++ u) [] hlt (Nat.zero_le _) φ hφ hc e
      simpa only [e, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply, ite_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, one_smul, zero_smul, Finset.sum_const_zero,
        add_zero] using h
    calc
      (-1 : ℝ) ^ (i :: w).length • ∫ z, mixedTestDerivX (i :: w) φ z • J u [] z =
          -((-1 : ℝ) ^ w.length • ∫ z, mixedTestDerivX w ψ z • J u [] z) := by
        simp only [List.length_cons, mixedTestDerivX, pow_succ, ψ, e]
        module
      _ = -∫ z, ψ z • J (w ++ u) [] z := by rw [ih u hw' ψ hψ hψc]
      _ = ∫ z, φ z • J (i :: (w ++ u)) [] z := by rw [hbase, neg_neg]
      _ = ∫ z, φ z • J ((i :: w) ++ u) [] z := by rfl

private theorem liftedDrift_base_le_mixedJetIntegral {n m : ℕ} {K : Type*} [NormedAddCommGroup K]
    (U : List (Fin n) → List (Fin m) → Euc n × Euc m → K) :
    ∀ (i l : ℕ) (w : List (Fin n)) (v : List (Fin m)) (z : List (Fin n)) (t : List (Fin m)),
      w.length = i → v.length = l →
        mixedJetIntegral U 0 0 (w ++ z) (v ++ t) ≤ mixedJetIntegral U i l z t := by
  intro i
  induction i with
  | zero =>
    intro l
    induction l with
    | zero =>
      intro w v z t hw hv
      have hw' : w = [] := List.length_eq_zero_iff.mp hw
      have hv' : v = [] := List.length_eq_zero_iff.mp hv
      subst w
      subst v
      simp
    | succ l ih =>
      intro w v z t hw hv
      have hw' : w = [] := List.length_eq_zero_iff.mp hw
      subst w
      induction v using List.reverseRecOn with
      | nil => simp at hv
      | append_singleton v j =>
        have hv' : v.length = l := by simp only [List.length_append, List.length_singleton] at hv; omega
        conv_rhs => rw [mixedJetIntegral]
        have heq : (v ++ [j]) ++ t = v ++ (j :: t) := by simp
        rw [List.nil_append, heq]
        exact (ih [] v z (j :: t) rfl hv').trans (Finset.single_le_sum
          (f := fun k => mixedJetIntegral U 0 l z (k :: t))
          (fun k _ => mixedJetIntegral_nonneg U 0 l z (k :: t)) (Finset.mem_univ j))
  | succ i ih =>
    intro l w v z t hw hv
    induction w using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton w j =>
      have hw' : w.length = i := by simp only [List.length_append, List.length_singleton] at hw; omega
      conv_rhs => rw [mixedJetIntegral]
      have heq : (w ++ [j]) ++ z = w ++ (j :: z) := by simp
      rw [heq]
      exact (ih l w v (j :: z) t hw' hv).trans (Finset.single_le_sum
        (f := fun k => mixedJetIntegral U i l (k :: z) t)
        (fun k _ => mixedJetIntegral_nonneg U i l (k :: z) t) (Finset.mem_univ j))

private theorem liftedDrift_word_energy_le_mixedNorm {n m a b : ℕ} {K : Type*} [NormedAddCommGroup K]
    (U : List (Fin n) → List (Fin m) → Euc n × Euc m → K)
    (w : List (Fin n)) (v : List (Fin m)) (hw : w.length ≤ a) (hv : v.length ≤ b) :
    (∫ z, ‖U w v z‖ ^ 2) ≤ mixedJetNormSq U a b := by
  have h := liftedDrift_base_le_mixedJetIntegral U w.length v.length w v [] [] rfl rfl
  simp only [List.append_nil, mixedJetIntegral] at h
  exact h.trans (mixedJetIntegral_le_mixedJetNormSq U hw hv)

private theorem liftedDrift_real_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hp : ∀ x, 0 ≤ f x) {D : ℝ≥0∞} (hc : D ≠ ⊤)
    {B : ℝ} (hB : 0 ≤ B) (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ D * ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ D.toReal * B := by
  have hi : Integrable f μ := ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).2
    (h.trans_lt (ENNReal.mul_lt_top hc.lt_top ENNReal.ofReal_lt_top))⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)] at h
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal (integral_nonneg hp)]
    using And.intro hi hh

private theorem liftedDrift_hardy_top_even_integral (k : ℕ) {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K]
    {J : List (Fin (2 * k + 3)) → Euc (2 * k + 3) → K}
    (hJ : IsHilbertSobolevJet (k + 3) J) (he : ∀ᵐ x ∂volume, J [] (-x) = J [] x) :
    Integrable (fun x => (∑ j, ‖J [j] x‖ ^ 2) * ‖x‖ ^ (-(2 * ((k : ℝ) + 2)))) volume ∧
      (∫ x, (∑ j, ‖J [j] x‖ ^ 2) * ‖x‖ ^ (-(2 * ((k : ℝ) + 2)))) ≤
        (4 * hardyIterationConstant (2 * k + 3) (k + 1)).toReal * hardyJetIntegral J (k + 3) [] := by
  let D := fun x : Euc (2 * k + 3) => ∑ j, ‖J [j] x‖ ^ 2
  let W := fun x : Euc (2 * k + 3) => ‖x‖ ^ (-(2 * ((k : ℝ) + 2)))
  have hm : AEStronglyMeasurable (fun x => D x * W x) volume := by
    apply AEStronglyMeasurable.mul
    · exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
        ((hJ.memLp [j] (by simp)).aestronglyMeasurable.norm.pow 2)
    · exact (show Measurable W from measurable_norm.pow_const _).aestronglyMeasurable
  have hbound := hilbert_hardy_gradient_top_even k hJ he
  rw [hJ.energy_eq_ofReal (k + 3) [] (by simp)] at hbound
  exact liftedDrift_real_bound (μ := (volume : Measure (Euc (2 * k + 3)))) hm (fun x => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _))
    (ENNReal.mul_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) (hardyIterationConstant_ne_top _ _))
    (hardyJetIntegral_nonneg _ _ _) hbound


private theorem liftedDrift_norm_toLp_sq {n : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {f : Euc n × Phys → K} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

end ThermalCrystals.Ground
