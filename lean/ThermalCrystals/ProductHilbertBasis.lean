module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import ThermalCrystals.L2Norm

/-! The products of the members of two Hilbert bases form a Hilbert basis of `L²` of the product
space. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Submodule TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace symmDiff Topology

namespace ThermalCrystals.ProductHilbertBasis

variable {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] [SigmaFinite ν] in
lemma memLp_mul_prod {f : X → ℂ} {g : Y → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun z => f z.1 * g z.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z => f z.1 * g z.2) (μ.prod ν) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [norm_mul, mul_pow] using hf.norm.integrable_sq.mul_prod hg.norm.integrable_sq

/-- The pointwise product of two square-integrable functions, as an element of product `L²`. -/
noncomputable def prodLp (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (memLp_mul_prod (Lp.memLp f) (Lp.memLp g)).toLp _

omit [SigmaFinite μ] [SigmaFinite ν] in
lemma prodLp_ae (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ⇑(prodLp f g) =ᵐ[μ.prod ν] fun z => f z.1 * g z.2 :=
  (memLp_mul_prod (Lp.memLp f) (Lp.memLp g)).coeFn_toLp

lemma norm_prodLp (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ‖prodLp f g‖ = ‖f‖ * ‖g‖ := by
  have hsq : ‖prodLp f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    rw [← integral_norm_sq_Lp]
    calc
      (∫ z, ‖prodLp f g z‖ ^ 2 ∂μ.prod ν) =
          ∫ z, (‖f z.1‖ ^ 2) * (‖g z.2‖ ^ 2) ∂μ.prod ν := by
        apply integral_congr_ae
        filter_upwards [prodLp_ae f g] with z hz
        rw [hz, norm_mul, mul_pow]
      _ = (∫ x, ‖f x‖ ^ 2 ∂μ) * ∫ y, ‖g y‖ ^ 2 ∂ν :=
        integral_prod_mul (μ := μ) (ν := ν) (fun x => ‖f x‖ ^ 2) (fun y => ‖g y‖ ^ 2)
      _ = _ := by rw [integral_norm_sq_Lp, integral_norm_sq_Lp, mul_pow]
  nlinarith [norm_nonneg (prodLp f g), norm_nonneg f, norm_nonneg g,
    mul_nonneg (norm_nonneg f) (norm_nonneg g)]

omit [SigmaFinite μ] [SigmaFinite ν] in
lemma prodLp_add_left (f₁ f₂ : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    prodLp (f₁ + f₂) g = prodLp f₁ g + prodLp f₂ g := by
  apply Lp.ext
  filter_upwards [prodLp_ae (f₁ + f₂) g, prodLp_ae f₁ g, prodLp_ae f₂ g,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add f₁ f₂),
    Lp.coeFn_add (prodLp f₁ g) (prodLp f₂ g)] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₅]
  change (f₁ + f₂) z.1 * g z.2 = prodLp f₁ g z + prodLp f₂ g z
  rw [h₂, h₃]
  change (f₁ + f₂) z.1 = f₁ z.1 + f₂ z.1 at h₄
  rw [h₄]
  ring

omit [SigmaFinite μ] [SigmaFinite ν] in
lemma prodLp_smul_left (c : ℂ) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    prodLp (c • f) g = c • prodLp f g := by
  apply Lp.ext
  filter_upwards [prodLp_ae (c • f) g, prodLp_ae f g,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c f),
    Lp.coeFn_smul c (prodLp f g)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change (c • f) z.1 * g z.2 = c * prodLp f g z
  rw [h₂]
  change (c • f) z.1 = c * f z.1 at h₃
  rw [h₃]
  ring

omit [SigmaFinite μ] [SigmaFinite ν] in
lemma prodLp_add_right (f : Lp ℂ 2 μ) (g₁ g₂ : Lp ℂ 2 ν) :
    prodLp f (g₁ + g₂) = prodLp f g₁ + prodLp f g₂ := by
  apply Lp.ext
  filter_upwards [prodLp_ae f (g₁ + g₂), prodLp_ae f g₁, prodLp_ae f g₂,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add g₁ g₂),
    Lp.coeFn_add (prodLp f g₁) (prodLp f g₂)] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₅]
  change f z.1 * (g₁ + g₂) z.2 = prodLp f g₁ z + prodLp f g₂ z
  rw [h₂, h₃]
  change (g₁ + g₂) z.2 = g₁ z.2 + g₂ z.2 at h₄
  rw [h₄]
  ring

omit [SigmaFinite μ] [SigmaFinite ν] in
lemma prodLp_smul_right (c : ℂ) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    prodLp f (c • g) = c • prodLp f g := by
  apply Lp.ext
  filter_upwards [prodLp_ae f (c • g), prodLp_ae f g,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul c g),
    Lp.coeFn_smul c (prodLp f g)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change f z.1 * (c • g) z.2 = c * prodLp f g z
  rw [h₂]
  change (c • g) z.2 = c * g z.2 at h₃
  rw [h₃]
  ring

/-- Product with a fixed right factor, as a continuous linear map. -/
noncomputable def prodLpLeft (g : Lp ℂ 2 ν) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun f => prodLp f g
      map_add' := fun f₁ f₂ => prodLp_add_left f₁ f₂ g
      map_smul' := fun c f => prodLp_smul_left c f g }
    ‖g‖ fun f => by
      change ‖prodLp f g‖ ≤ ‖g‖ * ‖f‖
      rw [norm_prodLp, mul_comm]

@[simp] lemma prodLpLeft_apply (g : Lp ℂ 2 ν) (f : Lp ℂ 2 μ) :
    prodLpLeft g f = prodLp f g := rfl

/-- Product with a fixed left factor, as a continuous linear map. -/
noncomputable def prodLpRight (f : Lp ℂ 2 μ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun g => prodLp f g
      map_add' := fun g₁ g₂ => prodLp_add_right f g₁ g₂
      map_smul' := fun c g => prodLp_smul_right c f g }
    ‖f‖ fun g => by
      change ‖prodLp f g‖ ≤ ‖f‖ * ‖g‖
      rw [norm_prodLp]

@[simp] lemma prodLpRight_apply (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    prodLpRight f g = prodLp f g := rfl

lemma prodLp_mem_closure_span (u : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (v : HilbertBasis κ ℂ (Lp ℂ 2 ν)) (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    prodLp f g ∈ (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure := by
  let K := (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure
  have hleft (j : κ) : prodLp f (v j) ∈ K := by
    have hs := (u.hasSum_repr f).mapL (prodLpLeft (v j))
    have hs' : HasSum (fun i => u.repr f i • prodLp (u i) (v j)) (prodLp f (v j)) := by
      simpa only [map_smul, prodLpLeft_apply] using hs
    apply (span ℂ (Set.range fun p : ι × κ =>
      prodLp (u p.1) (v p.2))).isClosed_topologicalClosure.mem_of_tendsto hs'
    exact Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨(i, j), rfl⟩))
  have hs := (v.hasSum_repr g).mapL (prodLpRight f)
  have hs' : HasSum (fun j => v.repr g j • prodLp f (v j)) (prodLp f g) := by
    simpa only [map_smul, prodLpRight_apply] using hs
  apply (span ℂ (Set.range fun p : ι × κ =>
    prodLp (u p.1) (v p.2))).isClosed_topologicalClosure.mem_of_tendsto hs'
  exact Eventually.of_forall fun s => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (hleft j)

lemma prodLp_orthonormal (u : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (v : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    Orthonormal ℂ (fun p : ι × κ => prodLp (u p.1) (v p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [L2.inner_def]
  calc
    (∫ z, inner ℂ (prodLp (u i) (v j) z) (prodLp (u i') (v j') z) ∂μ.prod ν) =
        ∫ z, (inner ℂ (u i z.1) (u i' z.1)) * (inner ℂ (v j z.2) (v j' z.2)) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [prodLp_ae (u i) (v j), prodLp_ae (u i') (v j')] with z h₁ h₂
      rw [h₁, h₂]
      simp only [RCLike.inner_apply, map_mul]
      ring
    _ = (∫ x, inner ℂ (u i x) (u i' x) ∂μ) * ∫ y, inner ℂ (v j y) (v j' y) ∂ν :=
      integral_prod_mul (μ := μ) (ν := ν)
        (fun x => inner ℂ (u i x) (u i' x)) (fun y => inner ℂ (v j y) (v j' y))
    _ = inner ℂ (u i) (u i') * inner ℂ (v j) (v j') := by rw [← L2.inner_def, ← L2.inner_def]
    _ = (if i = i' then 1 else 0) * (if j = j' then 1 else 0) := by
      rw [orthonormal_iff_ite.mp u.orthonormal, orthonormal_iff_ite.mp v.orthonormal]
    _ = if (i, j) = (i', j') then 1 else 0 := by
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, Prod.ext_iff]

lemma indicator_prod_mem_closure_span (u : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (v : HilbertBasis κ ℂ (Lp ℂ 2 ν)) {s : Set X} {t : Set Y}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : (μ.prod ν) (s ×ˢ t) ≠ ∞) (c : ℂ) :
    indicatorConstLp 2 (hs.prod ht) hst c ∈
      (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure := by
  let K := (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure
  by_cases hμs : μ s = ∞
  · have hνt : ν t = 0 := by
      by_contra hn
      exact hst (by simp [Measure.prod_prod, hμs, hn])
    have hzero : (μ.prod ν) (s ×ˢ t) = 0 := by simp [Measure.prod_prod, hμs, hνt]
    have hi : indicatorConstLp 2 (hs.prod ht) hst c = 0 := by
      apply norm_eq_zero.mp
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp [measureReal_def, hzero]
    rw [hi]
    exact K.zero_mem
  · by_cases hνt : ν t = ∞
    · have hμs0 : μ s = 0 := by
        by_contra hn
        exact hst (by simp [Measure.prod_prod, hνt, hn])
      have hzero : (μ.prod ν) (s ×ˢ t) = 0 := by simp [Measure.prod_prod, hμs0, hνt]
      have hi : indicatorConstLp 2 (hs.prod ht) hst c = 0 := by
        apply norm_eq_zero.mp
        rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
        simp [measureReal_def, hzero]
      rw [hi]
      exact K.zero_mem
    · have hi : indicatorConstLp 2 (hs.prod ht) hst c =
          c • prodLp (indicatorConstLp 2 hs hμs 1) (indicatorConstLp 2 ht hνt 1) := by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (μ := μ.prod ν) (p := 2)
            (hs := hs.prod ht) (hμs := hst) (c := c),
          Measure.quasiMeasurePreserving_fst.ae_eq_comp
            (indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℂ))),
          Measure.quasiMeasurePreserving_snd.ae_eq_comp
            (indicatorConstLp_coeFn (μ := ν) (p := 2) (hs := ht) (hμs := hνt) (c := (1 : ℂ))),
          prodLp_ae (indicatorConstLp 2 hs hμs 1) (indicatorConstLp 2 ht hνt 1),
          Lp.coeFn_smul c (prodLp (indicatorConstLp 2 hs hμs 1)
            (indicatorConstLp 2 ht hνt 1))] with z h hs' ht' hp hc
        change indicatorConstLp 2 hs hμs (1 : ℂ) z.1 = s.indicator (fun _ => 1) z.1 at hs'
        change indicatorConstLp 2 ht hνt (1 : ℂ) z.2 = t.indicator (fun _ => 1) z.2 at ht'
        rw [h, hc]
        change (s ×ˢ t).indicator (fun _ => c) z = c *
          prodLp (indicatorConstLp 2 hs hμs 1) (indicatorConstLp 2 ht hνt 1) z
        rw [hp, hs', ht']
        by_cases hz₁ : z.1 ∈ s <;> by_cases hz₂ : z.2 ∈ t <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz₁, hz₂]
      rw [hi]
      exact K.smul_mem _ (prodLp_mem_closure_span u v _ _)

lemma indicatorConstLp_biUnion {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (S : Finset (Set Z)) (hm : ∀ s ∈ S, MeasurableSet s) (hf : ∀ s ∈ S, ρ s ≠ ∞)
    (hd : (S : Set (Set Z)).PairwiseDisjoint id) (c : ℂ) :
    indicatorConstLp 2 (S.measurableSet_biUnion hm)
        (measure_biUnion_lt_top S.finite_toSet fun s hs => (hf s hs).lt_top).ne c =
      ∑ s : {s // s ∈ S}, indicatorConstLp 2 (hm s s.2) (hf s s.2) c := by
  classical
  apply Lp.ext
  have h₁ := indicatorConstLp_coeFn (μ := ρ) (p := 2)
    (hs := S.measurableSet_biUnion hm)
    (hμs := (measure_biUnion_lt_top S.finite_toSet fun s hs => (hf s hs).lt_top).ne) (c := c)
  have h₂ := Lp.coeFn_fun_finsetSum Finset.univ
    (fun s : {s // s ∈ S} => indicatorConstLp 2 (hm s s.2) (hf s s.2) c)
  have h₃ := eventuallyEq_sum (s := Finset.univ) fun (s : {s // s ∈ S}) _ =>
    indicatorConstLp_coeFn (μ := ρ) (p := 2) (hs := hm s s.2) (hμs := hf s s.2) (c := c)
  filter_upwards [h₁, h₂, h₃] with z hz₁ hz₂ hz₃
  rw [hz₁, hz₂]
  simp only [Finset.sum_apply] at hz₃
  rw [hz₃]
  exact (Finset.indicator_biUnion_apply S id hd z).trans
    (Finset.sum_attach S (fun s => s.indicator (fun _ => c) z)).symm

lemma isSetSemiring_measurableRectangles :
    IsSetSemiring (image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}) := by
  let C := image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}
  have hempty : (∅ : Set (X × Y)) ∈ C := by
    exact ⟨∅, MeasurableSet.empty, ∅, MeasurableSet.empty, by simp⟩
  have hinter : ∀ s ∈ C, ∀ t ∈ C, s ∩ t ∈ C := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    exact ⟨s ∩ s', hs.inter hs', t ∩ t', ht.inter ht', Set.prod_inter_prod.symm⟩
  have hdiff : ∀ s ∈ C, ∀ t ∈ C, ∃ I : Finset (Set (X × Y)),
      ↑I ⊆ C ∧ PairwiseDisjoint (I : Set (Set (X × Y))) id ∧ s \ t = ⋃₀ I := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    refine ⟨{(s \ s') ×ˢ t, (s ∩ s') ×ˢ (t \ t')}, ?_, ?_, ?_⟩
    · simp only [Finset.coe_insert, Set.insert_subset_iff, Finset.coe_singleton,
        Set.singleton_subset_iff]
      exact ⟨⟨s \ s', hs.diff hs', t, ht, rfl⟩,
        ⟨s ∩ s', hs.inter hs', t \ t', ht.diff ht', rfl⟩⟩
    · simp only [Finset.coe_insert, Set.pairwiseDisjoint_insert, Finset.coe_singleton,
        Set.pairwiseDisjoint_singleton, true_and]
      intro r hr
      simp only [Set.mem_singleton_iff] at hr
      subst r
      intro _
      apply Set.disjoint_left.mpr
      rintro ⟨x, y⟩ ⟨⟨hxs, hxns'⟩, hyt⟩ ⟨⟨hxs', hxs''⟩, hyt', hynt'⟩
      exact hxns' hxs''
    · ext ⟨x, y⟩
      simp
      tauto
  exact ⟨hempty, hinter, hdiff⟩

lemma indicator_supClosure_mem_closure_span (u : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (v : HilbertBasis κ ℂ (Lp ℂ 2 ν)) {s : Set (X × Y)}
    (hs : s ∈ supClosure (image2 (· ×ˢ ·)
      {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}))
    (hms : MeasurableSet s) (hμs : (μ.prod ν) s ≠ ∞) (c : ℂ) :
    indicatorConstLp 2 hms hμs c ∈
      (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure := by
  obtain ⟨P, hP⟩ := isSetSemiring_measurableRectangles.mem_supClosure_iff.mp hs
  have hm (r : Set (X × Y)) (hr : r ∈ P.parts) : MeasurableSet r := by
    obtain ⟨a, ha, b, hb, rfl⟩ := hP hr
    exact ha.prod hb
  have hf (r : Set (X × Y)) (hr : r ∈ P.parts) : (μ.prod ν) r ≠ ∞ :=
    ne_top_of_le_ne_top hμs (measure_mono (P.le hr))
  have hmem (r : Set (X × Y)) (hr : r ∈ P.parts) :
      indicatorConstLp 2 (hm r hr) (hf r hr) c ∈
        (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure := by
    obtain ⟨a, ha, b, hb, rfl⟩ := hP hr
    exact indicator_prod_mem_closure_span u v ha hb (hf _ hr) c
  have hsum := indicatorConstLp_biUnion P.parts hm hf P.disjoint c
  have hsup : P.parts.sup id = s := P.sup_parts
  rw [Finset.sup_set_eq_biUnion] at hsup
  simp only [id_eq] at hsup
  have hi : indicatorConstLp 2 hms hμs c =
      ∑ r : {r // r ∈ P.parts}, indicatorConstLp 2 (hm r r.2) (hf r r.2) c := by
    rw [← hsum]
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (μ := μ.prod ν) (p := 2) (hs := hms)
        (hμs := hμs) (c := c),
      indicatorConstLp_coeFn (μ := μ.prod ν) (p := 2)
        (hs := P.parts.measurableSet_biUnion hm)
        (hμs := (measure_biUnion_lt_top P.parts.finite_toSet
          fun r hr => (hf r hr).lt_top).ne) (c := c)] with z h₁ h₂
    rw [h₁, h₂, hsup]
  rw [hi]
  exact sum_mem fun r _ => hmem r r.2

lemma indicator_accumulate_mem_closure_span (u : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (v : HilbertBasis κ ℂ (Lp ℂ 2 ν)) {T : Set (X × Y)}
    (hT : T ∈ supClosure (image2 (· ×ˢ ·)
      {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}))
    (hmT : MeasurableSet T) (hμT : (μ.prod ν) T ≠ ∞)
    {s : Set (X × Y)} (hs : MeasurableSet s) (c : ℂ) :
    indicatorConstLp 2 (hs.inter hmT) (by finiteness) c ∈
      (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure := by
  let C := image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}
  let S := μ.toFiniteSpanningSetsIn.prod ν.toFiniteSpanningSetsIn
  let ρ := (μ.prod ν).restrict T
  let : Fact ((μ.prod ν) T < ∞) := ⟨hμT.lt_top⟩
  let : IsFiniteMeasure ρ := inferInstance
  have hC : IsSetSemiring C := isSetSemiring_measurableRectangles
  have hgen : (inferInstance : MeasurableSpace (X × Y)) = MeasurableSpace.generateFrom C :=
    generateFrom_prod.symm
  have hcover : ∃ D : Set (Set (X × Y)), D.Countable ∧ D ⊆ C ∧ ρ (⋃₀ D)ᶜ = 0 := by
    refine ⟨Set.range S.set, Set.countable_range _, ?_, ?_⟩
    · rintro r ⟨n, rfl⟩
      obtain ⟨a, ha, b, hb, hr⟩ := S.set_mem n
      rw [← hr]
      exact ⟨a, ha, b, hb, rfl⟩
    · rw [Set.sUnion_range, S.spanning]
      simp
  have happrox (n : ℕ) := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    (μ := ρ) hC hcover hgen hs (ε := ((↑(n + 1) : ℝ≥0∞))⁻¹)
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1)))
  choose t htC ht using happrox
  have hmt (n : ℕ) : MeasurableSet (t n) := by
    have h := measurableSet_generateFrom_of_mem_supClosure (htC n)
    rwa [← hgen] at h
  have hmem (n : ℕ) : indicatorConstLp 2 ((hmt n).inter hmT) (by finiteness) c ∈
      (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure := by
    apply indicator_supClosure_mem_closure_span u v _ ((hmt n).inter hmT) (by finiteness) c
    exact hC.isSetRing_supClosure.inter_mem (htC n) hT
  have heq (n : ℕ) : (μ.prod ν) ((t n ∩ T) ∆ (s ∩ T)) = ρ (t n ∆ s) := by
    change (μ.prod ν) ((t n ∩ T) ∆ (s ∩ T)) = ((μ.prod ν).restrict T) (t n ∆ s)
    rw [Measure.restrict_apply ((hmt n).symmDiff hs), inter_symmDiff_distrib_right]
  have hInv : Tendsto (fun n : ℕ => ((↑(n + 1) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hzero : Tendsto (fun n => (μ.prod ν) ((t n ∩ T) ∆ (s ∩ T))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInv
    · exact Eventually.of_forall fun n => by positivity
    · exact Eventually.of_forall fun n => (heq n).le.trans (ht n).le
  have hlim := tendsto_indicatorConstLp_set (μ := μ.prod ν) (p := 2) (c := c)
    (s := s ∩ T) (t := fun n => t n ∩ T) (hs := hs.inter hmT) (hμs := by finiteness)
    (ht := fun n => (hmt n).inter hmT) (hμt := fun n => by finiteness) (by norm_num) hzero
  exact (span ℂ (Set.range fun p : ι × κ =>
    prodLp (u p.1) (v p.2))).isClosed_topologicalClosure.mem_of_tendsto hlim
      (Eventually.of_forall hmem)

lemma prodLp_dense (u : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (v : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure = ⊤ := by
  let C := image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}
  let S := μ.toFiniteSpanningSetsIn.prod ν.toFiniteSpanningSetsIn
  let K := (span ℂ (Set.range fun p : ι × κ => prodLp (u p.1) (v p.2))).topologicalClosure
  rw [eq_top_iff]
  intro f _
  refine Lp.induction (p := 2) (by norm_num) (motive := fun f => f ∈ K) ?_ ?_ ?_ f
  · intro c s hs hμs
    let T : ℕ → Set (X × Y) := Set.accumulate S.set
    let A : ℕ → Set (X × Y) := fun n => s ∩ T n
    have hsub (n : ℕ) : A n ⊆ s := Set.inter_subset_left
    have hTUnion : ⋃ n, T n = Set.univ := by
      dsimp only [T]
      rw [iUnion_accumulate, S.spanning]
    have hAUnion : ⋃ n, A n = s := by
      dsimp [A]
      rw [← Set.inter_iUnion, hTUnion, Set.inter_univ]
    have hmT (n : ℕ) : MeasurableSet (T n) := by
      dsimp only [T]
      rw [Set.accumulate_def]
      apply MeasurableSet.biUnion (Set.to_countable _)
      intro i _
      obtain ⟨a, ha, b, hb, hr⟩ := S.set_mem i
      rw [← hr]
      exact ha.prod hb
    have hμT (n : ℕ) : (μ.prod ν) (T n) ≠ ∞ := by
      dsimp only [T]
      rw [Set.accumulate_def]
      exact (measure_biUnion_lt_top (Set.finite_le_nat n) (fun i _ => S.finite i)).ne
    have hmA (n : ℕ) : MeasurableSet (A n) := hs.inter (hmT n)
    have hμA (n : ℕ) : (μ.prod ν) (A n) ≠ ∞ :=
      ne_top_of_le_ne_top hμs.ne (measure_mono (hsub n))
    have hCT (n : ℕ) : T n ∈ supClosure C := by
      apply isSetSemiring_measurableRectangles.isSetRing_supClosure.accumulate_mem _ n
      intro i
      apply subset_supClosure
      obtain ⟨a, ha, b, hb, hr⟩ := S.set_mem i
      rw [← hr]
      exact ⟨a, ha, b, hb, rfl⟩
    have hmem (n : ℕ) : indicatorConstLp 2 (hmA n) (hμA n) c ∈ K := by
      simpa only [K, A] using
        indicator_accumulate_mem_closure_span u v (hCT n) (hmT n) (hμT n) hs c
    have hEmpty : ⋂ n, s \ A n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxs : x ∈ s := (Set.mem_iInter.mp hx 0).1
      have hxA : x ∈ ⋃ n, A n := hAUnion.symm ▸ hxs
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxA
      exact (Set.mem_iInter.mp hx n).2 hxn
    have hAnti : Antitone (fun n => s \ A n) := by
      intro a b hab x hx
      exact ⟨hx.1, fun hxA => hx.2 ⟨hxA.1, monotone_accumulate hab hxA.2⟩⟩
    have hlimD := tendsto_measure_iInter_atTop (μ := μ.prod ν) (s := fun n => s \ A n)
      (fun n => (hs.diff (hmA n)).nullMeasurableSet) hAnti
      ⟨0, ne_top_of_le_ne_top hμs.ne (measure_mono Set.sdiff_subset)⟩
    rw [hEmpty, measure_empty] at hlimD
    have hzero : Tendsto (fun n => (μ.prod ν) (A n ∆ s)) atTop (𝓝 0) := by
      have heq : (fun n => (μ.prod ν) (A n ∆ s)) = (μ.prod ν) ∘ (fun n => s \ A n) := by
        funext n
        rw [symmDiff_comm, symmDiff_of_ge (hsub n)]
        rfl
      rw [heq]
      exact hlimD
    have hlim := tendsto_indicatorConstLp_set (μ := μ.prod ν) (p := 2) (c := c)
      (s := s) (t := A) (hs := hs) (hμs := hμs.ne) (ht := hmA) (hμt := hμA) (by norm_num) hzero
    exact (span ℂ (Set.range fun p : ι × κ =>
      prodLp (u p.1) (v p.2))).isClosed_topologicalClosure.mem_of_tendsto hlim
        (Eventually.of_forall hmem)
  · intro f g hf hg hdisj ihf ihg
    exact K.add_mem ihf ihg
  · exact (span ℂ (Set.range fun p : ι × κ =>
      prodLp (u p.1) (v p.2))).isClosed_topologicalClosure

/-- Products of Hilbert bases form a Hilbert basis of the product `L²` space. -/
noncomputable def productHilbertBasis (u : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (v : HilbertBasis κ ℂ (Lp ℂ 2 ν)) : HilbertBasis (ι × κ) ℂ (Lp ℂ 2 (μ.prod ν)) :=
  HilbertBasis.mk (prodLp_orthonormal u v) (by rw [prodLp_dense])

@[simp] lemma productHilbertBasis_apply (u : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (v : HilbertBasis κ ℂ (Lp ℂ 2 ν)) (p : ι × κ) :
    productHilbertBasis u v p = prodLp (u p.1) (v p.2) :=
  congrFun (HilbertBasis.coe_mk (prodLp_orthonormal u v) _) p

/-- The inner product of two products is the product of the inner products. -/
theorem inner_prodLp (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    inner ℂ (prodLp f g) (prodLp f' g') = inner ℂ f f' * inner ℂ g g' := by
  rw [L2.inner_def]
  calc
    (∫ z, inner ℂ (prodLp f g z) (prodLp f' g' z) ∂μ.prod ν) =
        ∫ z, (inner ℂ (f z.1) (f' z.1)) * (inner ℂ (g z.2) (g' z.2)) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [prodLp_ae f g, prodLp_ae f' g'] with z h₁ h₂
      rw [h₁, h₂]
      simp only [RCLike.inner_apply, map_mul]
      ring
    _ = (∫ x, inner ℂ (f x) (f' x) ∂μ) * ∫ y, inner ℂ (g y) (g' y) ∂ν :=
      integral_prod_mul (μ := μ) (ν := ν)
        (fun x => inner ℂ (f x) (f' x)) (fun y => inner ℂ (g y) (g' y))
    _ = inner ℂ f f' * inner ℂ g g' := by rw [← L2.inner_def, ← L2.inner_def]

end ThermalCrystals.ProductHilbertBasis
