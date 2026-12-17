import ThermalCrystals.Ground.HarmonicTangent.MollifierHarmonic
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
set_option maxHeartbeats 800000
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

attribute [local instance] Measure.Subtype.measureSpace

def supportedTests (B : Set Space) : Submodule ℂ (Lp ℂ 2 (volume : Measure B)) where
  carrier := {f | ∃ g : Space → ℂ, IsTest g ∧ tsupport g ⊆ B ∧
    f =ᵐ[volume] (fun x : B => g x.1)}
  zero_mem' := by
    refine ⟨0, IsTest.zero, by simp, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure B)] with x hx
    exact hx
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, hs₁, he₁⟩ ⟨g₂, hg₂, hs₂, he₂⟩
    refine ⟨g₁ + g₂, hg₁.add hg₂, (tsupport_add _ _).trans (union_subset hs₁ hs₂), ?_⟩
    exact (Lp.coeFn_add f₁ f₂).trans (he₁.add he₂)
  smul_mem' := by
    rintro c f ⟨g, hg, hs, he⟩
    refine ⟨c • g, hg.smul c, (tsupport_smul_subset_right (fun _ : Space => c) g).trans hs, ?_⟩
    exact (Lp.coeFn_smul c f).trans (he.const_smul c)

lemma ae_restrict_of_subtype {B : Set Space} (hB : MeasurableSet B) {φ ψ : Space → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ᵐ x : B, φ x.1 = ψ x.1) : φ =ᵐ[volume.restrict B] ψ := by
  have hm : Measure.map (Subtype.val : B → Space) (volume : Measure B) = volume.restrict B :=
    (measurePreserving_subtype_coe hB).map_eq
  rw [← hm]
  exact (ae_map_iff (by fun_prop)
    (measurableSet_eq_fun hφ.measurable hψ.measurable)).mpr h

def supportedRep {B : Set Space} (f : supportedTests B) : Space → ℂ := Classical.choose f.property

lemma supportedRep_test {B : Set Space} (f : supportedTests B) : IsTest (supportedRep f) :=
  (Classical.choose_spec f.property).1

lemma supportedRep_support {B : Set Space} (f : supportedTests B) :
    tsupport (supportedRep f) ⊆ B := (Classical.choose_spec f.property).2.1

lemma supportedRep_ae {B : Set Space} (f : supportedTests B) :
    f.1 =ᵐ[volume] (fun x : B => supportedRep f x.1) := (Classical.choose_spec f.property).2.2

lemma tangent_congr_of_ae {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    {B : Set Space} (hB : MeasurableSet B) {h : Space → ℂ} (hh : IsTest h) {φ ψ : Space → ℂ}
    (hφ : IsTest φ) (hψ : IsTest ψ) (hφs : tsupport φ ⊆ B) (hψs : tsupport ψ ⊆ B)
    (hφψ : φ =ᵐ[volume.restrict B] ψ) : Λ φ h = Λ ψ h := by
  obtain ⟨RB, hRB⟩ := (hφ.2.isCompact.isBounded.union hψ.2.isCompact.isBounded).subset_closedBall 0
  have hφRB : tsupport φ ⊆ Metric.closedBall 0 RB := subset_union_left.trans hRB
  have hψRB : tsupport ψ ⊆ Metric.closedBall 0 RB := subset_union_right.trans hRB
  obtain ⟨Rh, hRh⟩ := hh.2.isCompact.isBounded.subset_closedBall (0 : Space)
  let R := max RB Rh
  obtain ⟨C, hC⟩ := hΛ.bound R
  have hn : eLpNorm (φ - ψ) 2 volume = 0 := by
    have he : φ - ψ =ᵐ[volume] 0 := by
      apply ae_of_ae_restrict_of_ae_restrict_compl B
      · filter_upwards [hφψ] with x hx
        simp [hx]
      · apply ae_restrict_of_forall_mem hB.compl
        intro x hx
        have hxφ : x ∉ tsupport φ := fun h => hx (hφs h)
        have hxψ : x ∉ tsupport ψ := fun h => hx (hψs h)
        simp [image_eq_zero_of_notMem_tsupport hxφ, image_eq_zero_of_notMem_tsupport hxψ]
    calc
      eLpNorm (φ - ψ) 2 volume = eLpNorm (0 : Space → ℂ) 2 volume := eLpNorm_congr_ae he
      _ = 0 := by simp
  have hb := hC (φ - ψ) h (hφ.sub hψ) hh
    ((tsupport_sub _ _).trans (union_subset (hφRB.trans (Metric.closedBall_subset_closedBall
      (le_max_left _ _))) (hψRB.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))))
    (hRh.trans (Metric.closedBall_subset_closedBall (le_max_right _ _)))
  have hz : Λ (φ - ψ) h = 0 := by
    have hb' : ‖Λ (φ - ψ) h‖ ≤ max C 0 * (eLpNorm (φ - ψ) 2 volume).toReal *
        (eLpNorm h 2 volume).toReal := hb.trans (by gcongr; exact le_max_left _ _)
    rw [hn] at hb'
    simp at hb'
    exact hb'
  rw [hΛ.sub_left φ ψ h hφ hψ hh] at hz
  exact sub_eq_zero.mp hz

def supportedFunctional {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    {B : Set Space} (hB : MeasurableSet B) (h : Space → ℂ) (hh : IsTest h) : supportedTests B →ₗ[ℂ] ℂ where
  toFun f := Λ (supportedRep f) h
  map_add' := by
    intro f g
    have he : supportedRep (f + g) =ᵐ[volume.restrict B] supportedRep f + supportedRep g := by
      apply ae_restrict_of_subtype hB (supportedRep_test (f + g)).1.continuous
        ((supportedRep_test f).add (supportedRep_test g)).1.continuous
      exact (supportedRep_ae (f + g)).symm.trans <| (Lp.coeFn_add f.1 g.1).trans <|
        (supportedRep_ae f).add (supportedRep_ae g)
    rw [tangent_congr_of_ae hΛ hB hh (supportedRep_test (f + g))
      ((supportedRep_test f).add (supportedRep_test g)) (supportedRep_support _)
      ((tsupport_add _ _).trans (union_subset (supportedRep_support f) (supportedRep_support g))) he]
    exact hΛ.add_left _ _ h (supportedRep_test f) (supportedRep_test g) hh
  map_smul' := by
    intro c f
    have he : supportedRep (c • f) =ᵐ[volume.restrict B] c • supportedRep f := by
      apply ae_restrict_of_subtype hB (supportedRep_test (c • f)).1.continuous
        ((supportedRep_test f).smul c).1.continuous
      exact (supportedRep_ae (c • f)).symm.trans <| (Lp.coeFn_smul c f.1).trans <|
        (supportedRep_ae f).const_smul c
    rw [tangent_congr_of_ae hΛ hB hh (supportedRep_test (c • f))
      ((supportedRep_test f).smul c) (supportedRep_support _)
      ((tsupport_smul_subset_right (fun _ : Space => c) (supportedRep f)).trans (supportedRep_support f)) he]
    exact hΛ.smul_left c _ h (supportedRep_test f) hh

def supportedClosure (B : Set Space) := (supportedTests B).topologicalClosure

def supportedInclusion (B : Set Space) : supportedTests B →ₗ[ℂ] supportedClosure B :=
  (supportedTests B).inclusion (supportedTests B).le_topologicalClosure

lemma supportedInclusion_dense (B : Set Space) : DenseRange (supportedInclusion B) := by
  rw [denseRange_iff_closure_range]
  apply eq_univ_of_forall
  intro y
  change y ∈ closure (Set.range (supportedInclusion B))
  rw [closure_subtype]
  have himage : (Subtype.val '' Set.range (supportedInclusion B)) = supportedTests B := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact z.property
    · intro hx
      exact ⟨⟨x, subset_closure hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  rw [himage]
  exact y.property

lemma extendedTangent {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    {B : Set Space} {h : Space → ℂ} (hh : IsTest h) (hB : Bornology.IsBounded B)
    (hBm : MeasurableSet B) (hhs : tsupport h ⊆ B) :
    ∃ L : supportedClosure B →L[ℂ] ℂ, ∀ f : supportedTests B,
      L (supportedInclusion B f) = Λ (supportedRep f) h := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : Space)
  obtain ⟨C, hC⟩ := hΛ.bound R
  let f := supportedFunctional hΛ hBm h hh
  have hnorm : ∃ K : ℝ, ∀ x : supportedTests B,
      ‖f x‖ ≤ K * ‖supportedInclusion B x‖ := by
    refine ⟨max C 0 * (eLpNorm h 2 volume).toReal, fun x => ?_⟩
    have hb := hC (supportedRep x) h (supportedRep_test x) hh
      ((supportedRep_support x).trans hR) (hhs.trans hR)
    have hb' : ‖Λ (supportedRep x) h‖ ≤ max C 0 * (eLpNorm (supportedRep x) 2 volume).toReal *
        (eLpNorm h 2 volume).toReal := hb.trans (by gcongr; exact le_max_left _ _)
    have he : (eLpNorm (supportedRep x) 2 volume).toReal = ‖x.1‖ := by
      rw [Lp.norm_def, ← eLpNorm_restrict_eq_of_support_subset
        (supportedRep_test x).1.continuous.aestronglyMeasurable
        (subset_tsupport _ |>.trans (supportedRep_support x))]
      rw [← eLpNorm_comp_measurePreserving (p := 2)
        (supportedRep_test x).1.continuous.aestronglyMeasurable
        (measurePreserving_subtype_coe hBm)]
      congr 1
      exact eLpNorm_congr_ae (supportedRep_ae x).symm
    change ‖Λ (supportedRep x) h‖ ≤ _
    rw [show ‖supportedInclusion B x‖ = ‖x.1‖ from rfl, ← he]
    convert hb' using 1 <;> ring
  exact ⟨f.extendOfNorm (supportedInclusion B), fun x =>
    LinearMap.extendOfNorm_eq (supportedInclusion_dense B) hnorm x⟩

end ThermalCrystals.Ground.HarmonicTangent
