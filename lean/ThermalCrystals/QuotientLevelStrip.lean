import ThermalCrystals.QuotientBallPoincare

open MeasureTheory Filter Set Topology Metric InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal
noncomputable section
namespace ThermalCrystals.Interior
open RealAnalysis.C2WeakGradient RealAnalysis.H1 CoulombSystems

private theorem rectangle_lower {c : Phys} {r : ℝ} {A H : Set Phys}
    (hA : NullMeasurableSet A volume) (hH : NullMeasurableSet H volume)
    (hAB : A ⊆ ball c r) (hHB : H ⊆ ball c r)
    {z : Phys → ℝ} (hz : MemLp z 2 volume) {a : ℝ}
    (ha : ∀ x ∈ A, ∀ y ∈ H, a ≤ |z x-z y|) :
    let ν := volume.restrict (ball c r)
    a*volume.real A*volume.real H ≤ ∫ q, |z q.1-z q.2| ∂(ν.prod ν) := by
  intro ν
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr
    ((measure_mono hAB).trans_lt measure_ball_lt_top).ne
  let : IsFiniteMeasure (volume.restrict H) := isFiniteMeasure_restrict.mpr
    ((measure_mono hHB).trans_lt measure_ball_lt_top).ne
  let ρ := (volume.restrict A).prod (volume.restrict H)
  have hle : ρ ≤ ν.prod ν := Measure.prod_mono (Measure.restrict_mono hAB le_rfl)
    (Measure.restrict_mono hHB le_rfl)
  have hi : Integrable z ν := (hz.restrict _).integrable (by norm_num)
  have hi' : Integrable (fun q : Phys × Phys => |z q.1-z q.2|) (ν.prod ν) :=
    ((hi.comp_fst ν).sub (hi.comp_snd ν)).abs
  have hm1 : ∀ᵐ q ∂ρ, q.1 ∈ A := Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem₀ hA)
  have hm2 : ∀ᵐ q ∂ρ, q.2 ∈ H := Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem₀ hH)
  have hlo : (∫ _ : Phys × Phys, a ∂ρ) ≤ ∫ q, |z q.1-z q.2| ∂ρ := by
    apply integral_mono_ae (integrable_const _) (hi'.mono_measure hle)
    filter_upwards [hm1,hm2] with q hq hq' using ha _ hq _ hq'
  have hh := hlo.trans (integral_mono_measure hle (.of_forall fun q => abs_nonneg _) hi')
  rw [integral_const,smul_eq_mul] at hh
  have hρ : ρ univ = volume A*volume H := by
    change (volume.restrict A).prod (volume.restrict H) univ = _
    rw [← univ_prod_univ,Measure.prod_prod]; simp
  simpa [hρ,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,mul_comm,mul_left_comm,mul_assoc] using hh

private theorem strip_sqrt (S : Set Phys) {B : Set Phys} (hsB : S ⊆ B)
    (hB : volume B ≠ ⊤) {G : Phys → Phys} (hG : MemLp G 2 (volume.restrict B)) :
    (∫ x in S, ‖G x‖) ≤ Real.sqrt (∫ x in B, ‖G x‖^2) * Real.sqrt (volume.real S) := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
    ((measure_mono hsB).trans_lt hB.lt_top).ne
  have hGS := hG.mono_measure (Measure.restrict_mono hsB le_rfl)
  have h' := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume.restrict S)
    Real.HolderConjugate.two_two (f:=fun x => ‖G x‖) (g:=fun _ => (1:ℝ))
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => zero_le_one)
    (by simpa using hGS.norm) (memLp_const _)
  have hS : (∫ x in S, ‖G x‖) ≤ Real.sqrt (∫ x in S, ‖G x‖^2) * Real.sqrt (volume.real S) := by
    simpa [Real.sqrt_eq_rpow] using h'
  refine hS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  exact integral_mono_measure (Measure.restrict_mono hsB le_rfl)
    (.of_forall fun _ => sq_nonneg _) (hG.integrable_norm_pow (p:=2) (by norm_num))

/-- The physical two-level De Giorgi inequality on an inner ball for the raw
local weak representative. The half-open strips of successive levels are disjoint. -/
theorem ball_level_strip {c : Phys} {r R k l : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hkl : k < l)
    {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (h : ∀ i, HasWeakPartialOn U (D i) (ball c R) i) :
    let B := ball c r
    let A := B ∩ {x | U x ≤ k}
    let H := B ∩ {x | l < U x}
    let S := B ∩ {x | k < U x ∧ U x ≤ l}
    let E := ∫ x in B ∩ {x | k < U x}, ‖derivativeField D x‖^2
    (l-k)*volume.real A*volume.real H ≤
      16*r*volume.real B*Real.sqrt E*Real.sqrt (volume.real S) := by
  classical
  intro B A H S E
  let B' := ball c R
  have hsub : B ⊆ B' := ball_subset_ball hrR.le
  have hU := (h 0).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hs {s : Set Phys} (hs : NullMeasurableSet s (volume.restrict B)) :
      NullMeasurableSet (B ∩ s) volume := by
    rw [inter_comm]; exact (nullMeasurableSet_restrict measurableSet_ball.nullMeasurableSet).mp hs
  have hA : NullMeasurableSet A volume := hs (hU.aemeasurable.nullMeasurable measurableSet_Iic)
  have hH : NullMeasurableSet H volume := hs (hU.aemeasurable.nullMeasurable measurableSet_Ioi)
  have hS : NullMeasurableSet S volume := hs ((hU.aemeasurable.nullMeasurable
    (measurableSet_Ioi (a:=k))).inter (hU.aemeasurable.nullMeasurable (measurableSet_Iic (a:=l))))
  obtain ⟨q,hq,_,hqone⟩ := exists_testFns_eq_one (isCompact_closedBall c r) isOpen_ball
    (closedBall_subset_ball hrR)
  let w (t : ℝ) := B'.indicator (fun x => U x-t)
  let G := derivativeField (fun i => B'.indicator (D i))
  let z (t : ℝ) := fun x => q x^2*max (w t x) 0
  let Z (t : ℝ) := fun x => if 0 < w t x then
    q x^2 • G x + (2*q x*max (w t x) 0) • gradient q x else 0
  have hz (t : ℝ) : IsH1Gradient (z t) (Z t) := level_cutoff_h1 (k:=t) h hq
  have hz' := NaturalFormDomain.isH1Gradient_sub (hz k) (hz l)
  have hzc (t : ℝ) : HasCompactSupport (z t) := by
    simpa only [z,pow_two,Pi.mul_def] using (hq.2.1.mul_right (f':=q)).mul_right (f':=fun x => max (w t x) 0)
  have heq (x : Phys) (hx : x ∈ B) : q x = 1 :=
    subset_of_mem_nhdsSet hqone (ball_subset_closedBall hx)
  have hzeq (x : Phys) (hx : x ∈ B) (t : ℝ) : z t x = max (U x-t) 0 := by
    simp [z,w,heq x hx,hsub hx]
  have hrectangle := rectangle_lower hA hH inter_subset_left inter_subset_left hz'.1 (a:=l-k) (by
    intro x hx y hy
    change l-k ≤ |(z k x-z l x)-(z k y-z l y)|
    rw [hzeq x hx.1,hzeq x hx.1,hzeq y hy.1,hzeq y hy.1]
    rw [max_eq_right (sub_nonpos.mpr hx.2),max_eq_right (sub_nonpos.mpr (hx.2.trans hkl.le)),
      max_eq_left (sub_nonneg.mpr (hkl.trans hy.2).le),max_eq_left (sub_nonneg.mpr hy.2.le)]
    simp only [sub_self,zero_sub,abs_neg]
    rw [show (U y-k)-(U y-l) = l-k by ring,abs_of_nonneg (sub_nonneg.mpr hkl.le)])
  have hp := ball_pairwise_L1 (c:=c) hr hz' ((hzc k).sub (hzc l))
  have hGeq (x : Phys) (hx : x ∈ B) : G x = derivativeField D x := by
    simp [G,derivativeField,hsub hx]
  have hZeq (x : Phys) (hx : x ∈ B) (t : ℝ) :
      Z t x = if t < U x then derivativeField D x else 0 := by
    simp [Z,w,hsub hx,heq x hx,hGeq x hx,
      Truncation.gradient_eq_zero_of_cutoff_one hqone x (ball_subset_closedBall hx),sub_pos]
  have hint : (∫ x in B, ‖(Z k-Z l) x‖) = ∫ x in S, ‖derivativeField D x‖ := by
    have he : (fun x => ‖(Z k-Z l) x‖) =ᵐ[volume.restrict B]
        S.indicator (fun x => ‖derivativeField D x‖) := by
      filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet B from measurableSet_ball)] with x hx
      simp only [Pi.sub_apply,hZeq x hx]
      by_cases h1 : k < U x
      · by_cases h2 : l < U x <;> simp [S,hx,h1,h2,le_of_not_gt,not_le.mpr]
      · simp [S,hx,h1,show ¬ l < U x from fun h2 => h1 (hkl.trans h2)]
    rw [integral_congr_ae he,integral_indicator₀ (hS.mono Measure.restrict_le_self),
      Measure.restrict_restrict₀ (hS.mono Measure.restrict_le_self),inter_eq_self_of_subset_left
      (show S ⊆ B from inter_subset_left)]
  have hGm : MemLp G 2 volume := field_mem fun i =>
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (h i).2.1
  let Eset := B ∩ {x | k < U x}
  have hDe : MemLp (derivativeField D) 2 (volume.restrict Eset) := by
    apply (hGm.restrict Eset).ae_eq
    have hm : ∀ᵐ x ∂volume.restrict Eset, x ∈ B := (ae_mono (Measure.restrict_mono (show Eset ⊆ B from inter_subset_left) le_rfl)) (ae_restrict_mem measurableSet_ball)
    filter_upwards [hm] with x hx using hGeq x hx
  have hC := strip_sqrt S (B:=Eset) (fun x hx => ⟨hx.1,hx.2.1⟩)
    ((measure_mono (show Eset ⊆ ball c r from inter_subset_left)).trans_lt measure_ball_lt_top).ne hDe
  change _ ≤ 16*r*volume.real B*(∫ x in B, ‖(Z k-Z l) x‖) at hp
  rw [hint] at hp
  exact (hrectangle.trans hp).trans (by
    rw [mul_assoc (16*r*volume.real B)]
    exact mul_le_mul_of_nonneg_left hC (by positivity))

end ThermalCrystals.Interior
