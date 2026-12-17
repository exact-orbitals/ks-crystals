import ThermalCrystals.Ground.G2TopJointRow
import ThermalCrystals.Ground.G2TopCurriedDilation

/-! # Test an ordered top derivative against a joint compact test -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open DyadicAssembly
open private g2_top_slice_test from ThermalCrystals.Ground.G2TopCurriedDilation

variable {n : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

private theorem g2_top_section_compact {φ : Space n × Phys → ℝ}
    (hc : HasCompactSupport φ) (t : Phys) : HasCompactSupport (fun x => φ (x,t)) := by
  apply (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hc.image continuous_fst).isClosed
  exact fun x hx => ⟨(x,t),subset_tsupport _ hx,rfl⟩

/-- Vary a frozen receiver parameter continuously, with the actual
receiver still integrated against the restricted measure. -/
private theorem g2_top_joint_pairing {r s : ℝ}
    {G : Space n → Lp K 2 ((volume : Measure Phys).restrict (ball 0 s))}
    {f : Space n × Phys → K} (hf : MemLp f 2 volume)
    (hread : ∀ᵐ x ∂(volume : Measure (Space n)).restrict (ball 0 r),
      ⇑(G x) =ᵐ[volume.restrict (ball 0 s)] fun y => f (x,y))
    {φ : Space n × Phys → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball (0 : Space n) r ×ˢ ball (0 : Phys) s) :
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    let F (t y : Phys) := ∫ x in ball (0 : Space n) r, φ (x,t) • f (x,y)
    (∀ᵐ y ∂ν, Continuous (fun t => F t y)) ∧
    (∀ t : Phys, ⇑(∫ x, φ (x,t) • G x) =ᵐ[ν] F t) ∧
    (∫ z, φ z • f z) = ∫ y, F y y ∂ν := by
  intro ν F
  let μ := (volume : Measure (Space n)).restrict (ball 0 r)
  let U := ball (0 : Space n) r ×ˢ ball (0 : Phys) s
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hprod : (volume : Measure (Space n × Phys)).restrict U = μ.prod ν := by
    dsimp only [U,μ,ν]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm : MemLp f 2 (μ.prod ν) := hprod ▸ hf.restrict U
  refine ⟨?_,?_,?_⟩
  · obtain ⟨D,hD⟩ := hφ.bounded_above_of_compact_support hc
    filter_upwards [(hm.integrable (by norm_num)).prod_left_ae] with y hy
    unfold F
    apply continuous_of_dominated (bound := fun x => D * ‖f (x,y)‖)
    · intro t
      have ct : Continuous (fun x => φ (x,t)) := hφ.comp (continuous_id.prodMk continuous_const)
      exact ct.aestronglyMeasurable.smul hy.aestronglyMeasurable
    · intro t
      filter_upwards with x
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hD (x,t)) (norm_nonneg _)
    · exact hy.norm.const_mul D
    · filter_upwards with x
      have ct : Continuous (fun t => φ (x,t)) := hφ.comp (continuous_const.prodMk continuous_id)
      exact ct.smul continuous_const
  · intro t
    let V (x : Space n) := g2TopSlice ν (fun y => f (x,y))
    have he : (∫ x, φ (x,t) • G x) = ∫ x, φ (x,t) • V x ∂μ := by
      have hglobal : (∫ x in ball (0 : Space n) r, φ (x,t) • G x) = ∫ x, φ (x,t) • G x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (show (x,t) ∉ tsupport φ from
          fun h => hx (hs h).1),zero_smul]
      rw [← hglobal]
      apply integral_congr_ae
      filter_upwards [hread,(g2_top_slice_mass hm).2.2] with x hx hv
      exact congrArg (φ (x,t) • ·) (Lp.ext (hx.trans hv.symm))
    rw [he]
    exact g2_top_slice_test (a := fun x => φ (x,t)) hm (hφ.comp (continuous_id.prodMk continuous_const))
      (g2_top_section_compact hc t)
  · have hi : Integrable (fun z => φ z • f z) (μ.prod ν) := by
      rw [← hprod]
      exact ((hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ hc).restrict
    have he : (∫ z in U, φ z • f z) = ∫ z, φ z • f z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from fun h => hz (hs h)),zero_smul]
    rw [← he,hprod,integral_prod_symm _ hi] <;> rfl

private theorem g2_top_iterated_section {p : ℕ} {r s : ℝ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {G : List (Fin n) → Space n → H}
    (hG : IsHilbertSobolevJetOn (ball 0 r) p G)
    (w : List (Fin n)) (hw : w.length ≤ p)
    {φ : Space n × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball (0 : Space n) r ×ˢ ball (0 : Phys) s) :
    ContDiff ℝ ∞ (mixedTestDerivX w φ) ∧ HasCompactSupport (mixedTestDerivX w φ) ∧
    tsupport (mixedTestDerivX w φ) ⊆ ball (0 : Space n) r ×ˢ ball (0 : Phys) s ∧
    ∀ t : Phys, (-1 : ℝ)^w.length • (∫ x, mixedTestDerivX w φ (x,t) • G [] x) =
      ∫ x, φ (x,t) • G w x := by
  induction w generalizing φ with
  | nil => exact ⟨hφ,hc,hs,fun _ => by simp [mixedTestDerivX]⟩
  | cons i w ih =>
    let e : Space n := EuclideanSpace.single i 1
    let ψ := fun z => fderiv ℝ φ z (e,0)
    have hd : ContDiff ℝ ∞ ψ := (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hlt : w.length < p := by simpa using hw
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih hlt.le hd (hc.fderiv_apply ℝ (e,0))
      ((tsupport_fderiv_apply_subset ℝ _).trans hs)
    refine ⟨h₁,h₂,h₃,?_⟩
    intro t
    let a := fun x => φ (x,t)
    have ha : ContDiff ℝ ∞ a := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hsupport : tsupport a ⊆ ball 0 r := by
      intro x hx
      have h : (x,t) ∈ tsupport φ :=
        tsupport_comp_subset_preimage φ (f := fun z => (z,t)) (continuous_id.prodMk continuous_const) hx
      exact (hs h).1
    have he (x : Space n) : fderiv ℝ a x e = ψ (x,t) := by
      have h := ((hφ.differentiable (by simp) (x,t)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
      exact congrArg (fun L : Space n →L[ℝ] ℝ => L e) h
    have hstep : (∫ x, ψ (x,t) • G w x) = -∫ x, φ (x,t) • G (i :: w) x := by
      have h := hG.weak w hlt a ha (g2_top_section_compact hc t) hsupport e
      simp_rw [he] at h
      simpa [e,a,ite_smul] using h
    change (-1 : ℝ)^(w.length+1) • (∫ x, mixedTestDerivX w ψ (x,t) • G [] x) = _
    rw [pow_succ',mul_smul,h₄ t,hstep,neg_one_smul,neg_neg]

/-- A global L² representative of the physical base is only required to
agree on the chart. The row has global L² cost, and the weak identity is
tested locally. Receiver-dependent test sections are handled by continuity
from a countable dense set of frozen parameters. -/
theorem g2_top_joint_test {p : ℕ} {r s C : ℝ}
    {G : List (Fin n) → Space n → Lp K 2 ((volume : Measure Phys).restrict (ball 0 s))}
    (hG : IsHilbertSobolevJetOn (ball 0 r) p G)
    (hC : localJetIntegral (ball 0 r) G p [] ≤ C)
    {F : Space n × Phys → K} (hF : MemLp F 2 volume)
    (hbase : ∀ᵐ x ∂(volume : Measure (Space n)).restrict (ball 0 r),
      ⇑(G [] x) =ᵐ[volume.restrict (ball 0 s)] fun y => F (x,y))
    (w : List (Fin n)) (hw : w.length = p) :
    ∃ f : Space n × Phys → K, MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ C ∧
      ∀ φ : Space n × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball (0 : Space n) r ×ˢ ball (0 : Phys) s →
        (-1 : ℝ)^w.length • (∫ z, mixedTestDerivX w φ z • F z) = ∫ z, φ z • f z := by
  obtain ⟨f,hf,hcost,hread⟩ := g2_top_joint_word hG hC w hw
  refine ⟨f,hf,hcost,?_⟩
  intro φ hφ hc hs
  obtain ⟨hd,hdc,hds,ident⟩ := g2_top_iterated_section hG w hw.le hφ hc hs
  obtain ⟨contF,testF,diagF⟩ := g2_top_joint_pairing hF hbase hd.continuous hdc hds
  obtain ⟨contf,testf,diagf⟩ := g2_top_joint_pairing hf hread hφ.continuous hc hs
  let ν := (volume : Measure Phys).restrict (ball 0 s)
  let a := (-1 : ℝ)^w.length
  let A (t y : Phys) := ∫ x in ball (0 : Space n) r, mixedTestDerivX w φ (x,t) • F (x,y)
  let B (t y : Phys) := ∫ x in ball (0 : Space n) r, φ (x,t) • f (x,y)
  have step (t : Phys) : ∀ᵐ y ∂ν, a • A t y = B t y := by
    let V := ∫ x, mixedTestDerivX w φ (x,t) • G [] x
    have hv : a • V = ∫ x, φ (x,t) • G w x := ident t
    have ht := testf t
    rw [← hv] at ht
    filter_upwards [Lp.coeFn_smul a V,testF t,ht] with y hy h₁ h₂
    exact (congrArg (a • ·) h₁.symm).trans (hy.symm.trans h₂)
  obtain ⟨d,hden⟩ := TopologicalSpace.exists_dense_seq Phys
  rw [diagF,diagf,← integral_smul]
  apply integral_congr_ae
  filter_upwards [contF,contf,ae_all_iff.mpr (fun j : ℕ => step (d j))] with y h₁ h₂ h
  have eq : (fun t => a • A t y) = (fun t => B t y) :=
    hden.equalizer (continuous_const.smul h₁) h₂ (funext h)
  exact congrFun eq y

end ThermalCrystals.Ground
