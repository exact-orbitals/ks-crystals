import ThermalCrystals.Ground.G1RungTwoDyadicWeakGlueStatements
import ThermalCrystals.Ground.G1MixedShellSuccessor
import ThermalCrystals.Ground.TwoHoleLogShellTrace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Glue the actual physical pair before passing to logarithmic radius -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology Manifold

universe u

namespace ThermalCrystals.Ground
open ColumnEngine DyadicAssembly

open private g1_T2_slice_memLp_local from ThermalCrystals.Ground.G1MixedShellSuccessor
open private integrable_test_smul_on angCoeff_log_euler from ThermalCrystals.Ground.TwoHoleLogShellTrace

private theorem g1_openDyadic_cover {R : ℝ} (hR : 0 < R) :
    (ball (0 : Phys) R \ {0}) ⊆ ⋃ n, g1RungTwoAnnulus (dyadicShellRadius R n) := by
  intro x hx
  have hx₀ : x ≠ 0 := fun e => hx.2 (by simp [e])
  have hxR := (mem_ball_zero_iff.mp hx.1).le
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iUnion_dyadicShell hx₀ hxR)
  let t := dyadicShellRadius R n
  have ht : 0 < t := dyadicShellRadius_pos hR n
  have hlo : t/2 ≤ ‖x‖ := by simpa only [dyadicShellRadius_succ,t] using hn.1
  have hhi : ‖x‖ ≤ t := hn.2
  by_cases h : t/2 < ‖x‖
  · exact mem_iUnion.mpr ⟨n, h, by linarith only [hhi,ht]⟩
  · have e : ‖x‖ = t/2 := le_antisymm (le_of_not_gt h) hlo
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    change dyadicShellRadius R (n+1)/2 < ‖x‖ ∧ ‖x‖ < 2*dyadicShellRadius R (n+1)
    rw [dyadicShellRadius_succ]
    change (t/2)/2 < ‖x‖ ∧ ‖x‖ < 2*(t/2)
    rw [e]
    exact ⟨by linarith only [ht],by linarith only [ht]⟩

private theorem g1_locallyIntegrableOn_cover {H : Type u} [NormedAddCommGroup H]
    {O : ℕ → Set Phys} {U : Set Phys} (hO : ∀ n, IsOpen (O n)) (hU : U ⊆ ⋃ n, O n)
    {f : Phys → H} (hf : ∀ n, LocallyIntegrableOn f (O n) volume) :
    LocallyIntegrableOn f U volume := by
  intro x hx
  obtain ⟨n,hxn⟩ := mem_iUnion.mp (hU hx)
  exact ((hf n) x hxn).filter_mono (by rw [(hO n).nhdsWithin_eq hxn]; exact nhdsWithin_le_nhds)

private theorem g1_dilation_of_open_cover {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {O : ℕ → Set Phys} {U : Set Phys}
    (hO : ∀ n, IsOpen (O n)) (hU : U ⊆ ⋃ n, O n) {f g : Phys → H}
    (hf : ∀ n, LocallyIntegrableOn f (O n) volume)
    (hg : ∀ n, LocallyIntegrableOn g (O n) volume)
    (hw : ∀ n, ConormalGenerator.dilation.WeakDerivativeOn (O n) f g) :
    ConormalGenerator.dilation.WeakDerivativeOn U f g := by
  classical
  intro φ hφ hc hs
  simp only [ConormalGenerator.testDerivative_dilation,ConormalGenerator.div_dilation]
  obtain ⟨T,hT⟩ := hc.elim_finite_subcover O hO (hs.trans hU)
  have hcover : tsupport φ ⊆ ⋃ n : T, O n := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hnT,hxn⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨⟨n,hnT⟩,hxn⟩
  obtain ⟨π,hπ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Phys))
    (isClosed_tsupport φ) (fun n : T => O n) (fun n => hO n) hcover
  let ψ (n : T) (x : Phys) := (π n : Phys → ℝ) x * φ x
  let A (n : T) (x : Phys) := fderiv ℝ (ψ n) x x + 3 * ψ n x
  have hψ (n : T) : ContDiff ℝ ∞ (ψ n) := ((contMDiff_iff_contDiff.mp (π n).contMDiff)).mul hφ
  have hcψ (n : T) : HasCompactSupport (ψ n) := hc.mul_left
  have hsψ (n : T) : tsupport (ψ n) ⊆ O n := tsupport_mul_subset_left.trans (hπ n)
  have hv (n : T) : tsupport (A n) ⊆ tsupport (ψ n) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    exact hx (by simp only [A,fderiv_of_notMem_tsupport ℝ h,ContinuousLinearMap.zero_apply,
      image_eq_zero_of_notMem_tsupport h,mul_zero,add_zero])
  have iF (n : T) : Integrable (fun x => A n x • f x) := by
    apply integrable_test_smul_on (hf n)
    · exact (((hψ n).continuous_fderiv (by simp)).clm_apply continuous_id).add
        (continuous_const.mul (hψ n).continuous)
    · exact (hcψ n).of_isClosed_subset (isClosed_tsupport _) (hv n)
    · exact (hv n).trans (hsψ n)
  have iG (n : T) : Integrable (fun x => ψ n x • g x) :=
    integrable_test_smul_on (hg n) (hψ n).continuous (hcψ n) (hsψ n)
  have eψ : (fun x => ∑ n : T, ψ n x) = φ := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · have hπsum := π.sum_finsupport' x hx (Finset.subset_univ _)
      simp only [ψ,Pi.mul_apply,← Finset.sum_mul,hπsum,one_mul]
    · simp [ψ,image_eq_zero_of_notMem_tsupport hx]
  have eD (x : Phys) : fderiv ℝ φ x x = ∑ n : T, fderiv ℝ (ψ n) x x := by
    conv_lhs => rw [← eψ]
    simp only [fderiv_fun_sum (fun n _ => (hψ n).differentiable (by simp) x),
      ContinuousLinearMap.sum_apply]
  have eA (x : Phys) : fderiv ℝ φ x x + 3 * φ x = ∑ n : T, A n x := by
    rw [eD, ← congrFun eψ x]
    simp only [A,Finset.sum_add_distrib,Finset.mul_sum]
  calc
    _ = ∫ x, ∑ n : T, A n x • f x := by simp_rw [eA,Finset.sum_smul]
    _ = ∑ n : T, ∫ x, A n x • f x := integral_finsetSum _ (fun n _ => iF n)
    _ = -∑ n : T, ∫ x, ψ n x • g x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun n _ => by
        simpa only [A,ConormalGenerator.testDerivative_dilation,ConormalGenerator.div_dilation]
          using hw n (ψ n) (hψ n) (hcψ n) (hsψ n))
    _ = -(∫ x, ∑ n : T, ψ n x • g x) := by rw [integral_finsetSum _ (fun n _ => iG n)]
    _ = _ := by simp_rw [← Finset.sum_smul,congrFun eψ]

theorem g1_rungTwo_dyadic_weak_glue_holds : g1_rungTwo_dyadic_weak_glue_statement.{u} := by
  intro H _ _ _ R hR Y f g O U hL hw
  have hO (n : ℕ) : IsOpen (O n) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU : U ⊆ ⋃ n, O n := g1_openDyadic_cover hR
  have hUV : U ×ˢ Y ⊆ ⋃ n, O n ×ˢ Y := by
    intro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hU hz.1)
    exact mem_iUnion.mpr ⟨n,hn,hz.2⟩
  have hμ := Measure.restrict_mono_set (volume : Measure (Phys × Phys)) hUV
  have hfJ := (aestronglyMeasurable_iUnion_iff.mpr
    (fun n => (hL n).1.aestronglyMeasurable)).mono_measure hμ
  have hgJ := (aestronglyMeasurable_iUnion_iff.mpr
    (fun n => (hL n).2.aestronglyMeasurable)).mono_measure hμ
  refine ⟨hfJ,hgJ,?_⟩
  have hf := ae_all_iff.2 (fun n => g1_T2_slice_memLp_local (O n) Y f (hL n).1)
  have hg := ae_all_iff.2 (fun n => g1_T2_slice_memLp_local (O n) Y g (hL n).2)
  have hwa := ae_all_iff.2 hw
  filter_upwards [hf,hg,hwa] with y hyf hyg hyw
  have hlF (n : ℕ) := locallyIntegrableOn_of_locallyIntegrable_restrict ((hyf n).locallyIntegrable (by norm_num))
  have hlG (n : ℕ) := locallyIntegrableOn_of_locallyIntegrable_restrict ((hyg n).locallyIntegrable (by norm_num))
  have hF := g1_locallyIntegrableOn_cover hO hU hlF
  have hG := g1_locallyIntegrableOn_cover hO hU hlG
  have hW := g1_dilation_of_open_cover hO hU hlF hlG hyw
  refine ⟨hF,hG,hW,?_⟩
  intro k φ hφ hc hs
  refine angCoeff_log_euler hR hF hG ?_ k φ hφ hc ?_
  · intro ψ hψ hψc hψs
    simpa only [ConormalGenerator.testDerivative_dilation,ConormalGenerator.div_dilation] using
      hW ψ hψ hψc hψs
  · intro s hs'
    exact ⟨Real.exp_pos _, (Real.exp_lt_exp.mpr (hs hs')).trans_eq (Real.exp_log hR)⟩

end ThermalCrystals.Ground
