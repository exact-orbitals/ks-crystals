import ThermalCrystals.LocalWindowGoodRadii
import ThermalCrystals.GibbsCountMoment

/-! # Jointly measurable successful radii of capped physical configurations -/
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace ThermalCrystals.BlobBudget
open PhysicalBoundary

private theorem measurable_all {X I : Type*} [MeasurableSpace X] [Countable I]
    {P : I → X → Prop} (h : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i, P i x} := by
  simpa only [Set.setOf_forall] using MeasurableSet.iInter h

private theorem measurable_imp {X : Type*} [MeasurableSpace X] {P Q : X → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  convert hP.compl.union hQ using 1
  ext x
  simp [imp_iff_not_or]

/-- The accepted dyadic width constraints define a measurable old-list event. -/
theorem measurableSet_gated_widths {X : Type*} [MeasurableSpace X] {n : ℕ}
    (a : X → Fin n → ℝ) (ma : ∀ i, Measurable (fun x => a x i)) (r K B D c : ℝ) :
    MeasurableSet {x | GatedRadii (a x) r K B D c} := by
  classical
  by_cases h : 0<r ∧ 4≤K ∧ 0≤B ∧ 0≤D ∧ 0<c ∧ c≤1 ∧ (n:ℝ)≤B*K
  · let b := fun (j : ℕ) => (c/K)*2^j
    let band := fun j i => {x : X | b j ≤ a x i/r ∧ a x i/r < b (j+1)}
    have mb j i : MeasurableSet (band j i) := (measurableSet_le measurable_const ((ma i).div_const r)).inter
      (measurableSet_lt ((ma i).div_const r) measurable_const)
    let count := fun j (x : X) => ((univ.filter fun i => x ∈ band j i).card:ℝ)
    have mc j : Measurable (count j) := by
      have eqn : count j = fun x => ∑ i, (band j i).indicator (fun _ => (1:ℝ)) x := by
        funext x
        simp [count,Set.indicator,Finset.sum_boole]
      rw [eqn]
      exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (mb j i)
    have eqn : {x | GatedRadii (a x) r K B D c} =
        {x | ∀ i, c/K ≤ a x i/r} ∩ {x | ∀ j, b j ≤ 1 → count j x ≤ D*K*b j} := by
      ext x
      exact ⟨fun hx => ⟨hx.gap,hx.shell⟩,fun ⟨hg,hs⟩ =>
        ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,hg,hs⟩⟩
    rw [eqn]
    exact (measurable_all fun i => measurableSet_le measurable_const ((ma i).div_const r)).inter
      (measurable_all fun j => measurable_imp (MeasurableSet.const _) (measurableSet_le (mc j) measurable_const))
  · have empty : {x | GatedRadii (a x) r K B D c} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ⟨hx.radius_pos,hx.crowd_ge_four,hx.cap_nonneg,hx.shell_nonneg,hx.gap_factor_pos,
        hx.gap_factor_le_one,hx.count_le⟩
    rw [empty]; exact MeasurableSet.empty

/-- The fixed-radius section tests every labelled sublist of eligible old
particles which lies inside the radius. It therefore covers the actual
random count and every choice of enumeration of that chamber. -/
def windowRadiusEvent {X : Type*} {M : ℕ} (T : X → Finset (Fin M)) (d : X → Fin M → ℝ)
    (r K A D W : ℝ) : Set (X × ℝ) :=
  {z | z.2 ∈ Icc (D*r) ((D+1)*r) ∧ ∀ n (e : Fin n ↪ Fin M),
    (∀ i, e i ∈ T z.1 ∧ d z.1 (e i) ≤ z.2) →
    GatedRadii (fun i => min ((z.2-d z.1 (e i))/2) (W*r)) r K (3*A) (384*A) (1/(384*A))}

theorem measurableSet_windowRadiusEvent {X : Type*} [MeasurableSpace X] {M : ℕ}
    (T : X → Finset (Fin M)) (mT : ∀ i, MeasurableSet {x | i ∈ T x})
    (d : X → Fin M → ℝ) (md : ∀ i, Measurable (fun x => d x i)) (r K A D W : ℝ) :
    MeasurableSet (windowRadiusEvent T d r K A D W) := by
  rw [windowRadiusEvent,Set.setOf_and]
  refine MeasurableSet.inter (measurable_snd measurableSet_Icc) ?_
  apply measurable_all
  intro n
  apply measurable_all
  intro e
  apply measurable_imp (measurable_all fun i => (measurable_fst (mT (e i))).inter
    (measurableSet_le ((md (e i)).comp measurable_fst) measurable_snd))
  apply measurableSet_gated_widths
  intro i
  exact ((measurable_snd.sub ((md (e i)).comp measurable_fst)).div_const 2).min measurable_const

/-- Uniform lower length for every individual capped list, with no
measurable choice of a configuration-dependent Vitali cover. -/
theorem windowRadiusEvent_section {X : Type*} {M : ℕ} (T : X → Finset (Fin M))
    (d : X → Fin M → ℝ) (x : X) {r K A D W : ℝ} (hr : 0<r) (hK : 4≤K) (hA : 1≤A)
    (hW : 2≤W) (cap : ((T x).card:ℝ) ≤ 3*A*K) :
    ENNReal.ofReal (3/4*r) ≤ volume (Prod.mk x ⁻¹' windowRadiusEvent T d r K A D W) := by
  classical
  let s := T x
  let σ := (Fintype.equivFinOfCardEq (show Fintype.card (↥s) = s.card by simp)).symm
  obtain ⟨E,sub,_,vol,good⟩ := clipped_good_radii_of_distances (fun i => d x (σ i))
    hr hK hA cap D W hW
  apply vol.trans (measure_mono ?_)
  intro R hR
  refine ⟨sub hR,?_⟩
  intro n e h
  let pick : Fin n ↪ ↥s := ⟨fun i => ⟨e i,(h i).1⟩,fun i j eq => e.injective (congrArg Subtype.val eq)⟩
  let idx := pick.trans σ.symm.toEmbedding
  have atTag i : (σ (idx i)).val=e i := by
    change (σ (σ.symm (pick i))).val = e i
    rw [σ.apply_symm_apply]; rfl
  have a := good R hR idx (fun i => by rw [atTag]; exact (h i).2)
  simpa only [atTag] using a

/-- The product-measure estimate chooses one radius shared by the whole
finite ensemble. Half of the capped mass suffices, including the zero-mass
case. The estimate also applies to an unnormalized Gibbs event. -/
theorem windowRadiusEvent_common {X : Type*} [MeasurableSpace X] {M : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → Finset (Fin M))
    (mT : ∀ i, MeasurableSet {x | i ∈ T x})
    (d : X → Fin M → ℝ) (md : ∀ i, Measurable (fun x => d x i)) {r K A D W : ℝ}
    (hr : 0<r) (hK : 4≤K) (hA : 1≤A) (hW : 2≤W)
    (cap : ∀ᵐ x ∂μ, ((T x).card:ℝ) ≤ 3*A*K) :
    ∃ R ∈ Icc (D*r) ((D+1)*r),
      ENNReal.ofReal (1/2) * μ univ ≤ μ ((fun x => (x,R)) ⁻¹' windowRadiusEvent T d r K A D W) := by
  classical
  let I := Icc (D*r) ((D+1)*r)
  let E := windowRadiusEvent T d r K A D W
  have hE := measurableSet_windowRadiusEvent T mT d md r K A D W
  have hI : volume I = ENNReal.ofReal r := by rw [Real.volume_Icc]; congr 1; ring
  let ν := (volume : Measure ℝ).restrict I
  have iv : ν univ = ENNReal.ofReal r := by rw [Measure.restrict_apply_univ,hI]
  have low : ENNReal.ofReal (3/4*r) * μ univ ≤ (μ.prod ν) E := by
    rw [Measure.prod_apply hE,← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [cap] with x hx
    have subset : Prod.mk x ⁻¹' E ⊆ I := fun R hR => hR.1
    change _ ≤ volume.restrict I (Prod.mk x ⁻¹' E)
    rw [Measure.restrict_apply (measurable_prodMk_left hE),inter_eq_left.mpr subset]
    exact windowRadiusEvent_section T d x hr hK hA hW hx
  by_cases zero : μ univ = 0
  · exact ⟨D*r,⟨le_rfl,by linarith⟩,by simp [zero]⟩
  by_contra! bad
  have up : (μ.prod ν) E ≤ (ENNReal.ofReal (1/2)*μ univ)*ENNReal.ofReal r := by
    rw [Measure.prod_apply_symm hE,← iv,← lintegral_const]
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun R hR => (bad R hR).le)
  have fin : (ENNReal.ofReal (1/2) * μ univ * ENNReal.ofReal r) ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono fin (low.trans up)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0≤3/4*r),ENNReal.toReal_ofReal (by norm_num : 0≤(1/2:ℝ)),
    ENNReal.toReal_ofReal hr.le] at h
  nlinarith [mul_pos hr (ENNReal.toReal_pos zero (measure_ne_top μ univ))]

/-- Apply the common radius to the actual canonical Gibbs law restricted to
the high inner count and capped outer count, retaining every exterior label. -/
theorem gibbs_common_window_radius {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ}
    {hl : 1≤l} (B : GibbsCell M β l hl) {U V : Set Cell} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (d : Cell → ℝ) (md : Measurable d) {r K A D W : ℝ}
    (hr : 0<r) (hK : 4≤K) (hA : 1≤A) (hW : 2≤W) :
    let H := {x : SectorConfig (M.q*l^3) | K ≤ taggedCount U x ∧ taggedCount V x ≤ 3*A*K}
    let T := fun x : SectorConfig (M.q*l^3) => by classical exact Finset.univ.filter fun i => (x i).1 ∈ V
    let d' := fun (x : SectorConfig (M.q*l^3)) i => d (x i).1
    ∃ R ∈ Icc (D*r) ((D+1)*r), ENNReal.ofReal (1/2) * B.configurationLaw H ≤
      B.configurationLaw (((fun x => (x,R)) ⁻¹' windowRadiusEvent T d' r K A D W) ∩ H) := by
  classical
  intro H T d'
  have hH : MeasurableSet H := (measurableSet_le measurable_const (measurable_taggedCount hU)).inter
    (measurableSet_le (measurable_taggedCount hV) measurable_const)
  have cap : ∀ᵐ x ∂B.configurationLaw.restrict H, ((T x).card:ℝ) ≤ 3*A*K :=
    (ae_restrict_mem hH).mono fun _ hx => hx.2
  have mT (i) : MeasurableSet {x | i ∈ T x} := by
    have pos : Measurable (fun x : SectorConfig (M.q*l^3) => (x i).1) := measurable_fst.comp (measurable_pi_apply i)
    simp only [T,mem_filter,Finset.mem_univ,true_and]
    exact pos hV
  have mD i : Measurable (fun x => d' x i) := md.comp (measurable_fst.comp (measurable_pi_apply i))
  obtain ⟨R,hR,good⟩ := windowRadiusEvent_common (D:=D) (B.configurationLaw.restrict H) T mT d' mD hr hK hA hW cap
  have sec : MeasurableSet ((fun x => (x,R)) ⁻¹' windowRadiusEvent T d' r K A D W) :=
    (measurable_id.prodMk (measurable_const (a:=R))) (measurableSet_windowRadiusEvent T mT d' mD r K A D W)
  rw [Measure.restrict_apply_univ,Measure.restrict_apply sec] at good
  exact ⟨R,hR,good⟩


end ThermalCrystals.BlobBudget
