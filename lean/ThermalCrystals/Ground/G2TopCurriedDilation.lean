import ThermalCrystals.Ground.G2TopReceiverSlice
import ThermalCrystals.Ground.G1ReceiverPolarSlice
import ThermalCrystals.Ground.TwoHoleConormalSlice

/-! # Weak dilation and angular projection on the restricted receiver ball -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground
open ColumnEngine

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

/-- The ConormalSlice indicator test on a finite measure space. The outer measure
can be the physical shell or the unit sphere. The receiver space stays
restricted, including inside the Bochner integral. -/
private theorem g2_top_slice_test {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Phys} [IsFiniteMeasure ν] {f : X × Phys → K}
    (hf : MemLp f 2 (μ.prod ν)) {a : X → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) :
    let U (x : X) := g2TopSlice ν (fun y => f (x,y))
    ⇑(∫ x, a x • U x ∂μ) =ᵐ[ν] fun y => ∫ x, a x • f (x,y) ∂μ := by
  intro U
  obtain ⟨hU,_,hread⟩ := g2_top_slice_mass hf
  obtain ⟨D,hD⟩ := ha.bounded_above_of_compact_support hc
  have hI : Integrable (fun x => a x • U x) μ :=
    (hU.integrable (by norm_num)).bdd_smul (φ := a) D ha.aestronglyMeasurable (.of_forall hD)
  have hF : Integrable (fun z : X × Phys => a z.1 • f z) (μ.prod ν) :=
    (hf.integrable (by norm_num)).bdd_smul (φ := fun z => a z.1) D
      (ha.stronglyMeasurable.comp_measurable measurable_fst).aestronglyMeasurable
      (.of_forall fun z => hD z.1)
  let v : Lp K 2 ν := ∫ x, a x • U x ∂μ
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun _ _ h => integrableOn_Lp_of_measure_ne_top v fact_one_le_two_ennreal.elim h.ne
  · exact fun _ _ _ => hF.integral_prod_right.integrableOn
  intro E hE hfin
  have hFE := hF.mono_measure (Measure.prod_mono le_rfl
    (show ν.restrict E ≤ ν from Measure.restrict_le_self))
  have swap : (∫ y in E, ∫ x, a x • f (x,y) ∂μ ∂ν) =
      ∫ x, ∫ y in E, a x • f (x,y) ∂ν ∂μ :=
    (integral_integral_swap (f := fun x y => a x • f (x,y)) hFE).symm
  refine ext_inner_left ℂ fun b => ?_
  have hv : ⟪b, ∫ y in E, v y ∂ν⟫_ℂ = ⟪indicatorConstLp 2 hE hfin.ne b, v⟫_ℂ :=
    (L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hE hfin.ne b v).symm
  change ⟪b, ∫ y in E, v y ∂ν⟫_ℂ = _
  rw [hv, swap, ← integral_inner hFE.integral_prod_left]
  unfold v
  rw [← integral_inner hI]
  refine integral_congr_ae ?_
  filter_upwards [hread] with x hx
  refine (ConormalSlice.inner_real_smul' (indicatorConstLp 2 hE hfin.ne b) (U x) (a x)).trans ?_
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hE hfin.ne b (U x),
    integral_smul, ConormalSlice.inner_real_smul']
  exact congrArg (fun z => (a x : ℂ) * ⟪b,z⟫_ℂ) (integral_congr_ae (ae_restrict_of_ae hx))

/-- Read an angular coefficient in the receiver Hilbert space on every
legal T2 shell, using the original joint representative. -/
theorem g2_top_slice_angular {s t : ℝ} (ht : 0 < t) {f : Phys × Phys → K}
    (hf : MemLp f 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)))
    (e : SphIdx) :
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    let U (x : Phys) := g2TopSlice ν (fun y => f (x,y))
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo (t/2) (2*t)),
      ⇑(angCoeff e U r) =ᵐ[ν] fun y => angCoeff e (fun x => f (x,y)) r := by
  intro ν U
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  filter_upwards [g1_ae_polar_prod_memLp_shell measurableSet_ball ht hf] with r hr
  let a : sphere (0 : Phys) 1 → ℝ := Yk e ∘ Subtype.val
  have hc : Continuous a := (continuous_Yk e).comp continuous_subtype_val
  exact g2_top_slice_test hr hc (HasCompactSupport.of_compactSpace _)

/-- Remove the shell before or after passing to the receiver space. -/
private theorem g2_shell_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t : ℝ} {a : Phys → ℝ} (hs : tsupport a ⊆ g1RungTwoAnnulus t) (u : Phys → H) :
    (∫ x in g1RungTwoAnnulus t, a x • u x) = ∫ x, a x • u x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : a x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hs hm))
  rw [hz, zero_smul]

/-- A compactly supported scalar test allows the shell restriction to be
removed on both sides of the receiver readout. -/
private theorem g2_top_slice_test_shell {s t : ℝ} {f : Phys × Phys → K}
    (hf : MemLp f 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)))
    {a : Phys → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ g1RungTwoAnnulus t) :
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    let U (x : Phys) := g2TopSlice ν (fun y => f (x,y))
    ⇑(∫ x, a x • U x) =ᵐ[ν] fun y => ∫ x, a x • f (x,y) := by
  intro ν U
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure Phys).restrict (g1RungTwoAnnulus t)) := by
    apply isFiniteMeasure_restrict.2
    have hsub : g1RungTwoAnnulus t ⊆ ball (0 : Phys) (2*t) :=
      fun _ hx => mem_ball_zero_iff.mpr hx.2
    exact ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  rw [Measure.volume_eq_prod Phys Phys, ← Measure.prod_restrict] at hf
  have h := g2_top_slice_test hf ha hc
  change ⇑(∫ x in g1RungTwoAnnulus t, a x • U x) =ᵐ[ν]
    fun y => ∫ x in g1RungTwoAnnulus t, a x • f (x,y) at h
  exact h.mono fun y hy =>
    (congrArg (fun v : Lp K 2 ν => v y) (g2_shell_integral hs U).symm).trans
      (hy.trans (g2_shell_integral hs (fun x => f (x,y))))

/-- A weak physical pair on almost all receiver fibres gives the weak
pair of the same two L²-valued functions on that shell. -/
theorem g2_top_slice_dilation {s t : ℝ} {f g : Phys × Phys → K}
    (hf : MemLp f 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)))
    (hg : MemLp g 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)))
    (hw : ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
      ConormalGenerator.dilation.WeakDerivativeOn (g1RungTwoAnnulus t)
        (fun x => f (x,y)) (fun x => g (x,y))) :
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    ConormalGenerator.dilation.WeakDerivativeOn (g1RungTwoAnnulus t)
      (fun x => g2TopSlice ν (fun y => f (x,y))) (fun x => g2TopSlice ν (fun y => g (x,y))) := by
  intro ν φ hφ hc hs
  let a := ConormalSlice.testFn ConormalGenerator.dilation φ
  have ha : tsupport a ⊆ g1RungTwoAnnulus t := by
    refine Subset.trans (closure_minimal ?_ (isClosed_tsupport φ)) hs
    intro x hx
    by_contra h
    exact hx (by simp [a, ConormalSlice.testFn, ConormalGenerator.testDerivative_dilation,
      fderiv_of_notMem_tsupport ℝ h, image_eq_zero_of_notMem_tsupport h])
  have hf' := g2_top_slice_test_shell hf (ConormalSlice.testFn_continuous .dilation hφ)
    (ConormalSlice.testFn_compactSupport .dilation hc) ha
  have hg' := g2_top_slice_test_shell hg hφ.continuous hc hs
  let v := ∫ x, φ x • g2TopSlice ν (fun y => g (x,y))
  apply Lp.ext
  filter_upwards [hf', hg', hw, Lp.coeFn_neg v] with y hy hy' h neg
  exact hy.trans ((h φ hφ hc hs).trans ((congrArg Neg.neg hy'.symm).trans neg.symm))

end ThermalCrystals.Ground
