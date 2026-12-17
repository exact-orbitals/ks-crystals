import ThermalCrystals.QuotientGridComponents
import ThermalCrystals.InteriorOrbitalBound
import Common.Analysis.Truncation
import Common.Analysis.BoundedCompact
import Common.Analysis.ProbeHarmonic

open MeasureTheory Filter Set Topology Metric InnerProductSpace ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal Convolution
noncomputable section
namespace ThermalCrystals.Interior
open RealAnalysis.C2WeakGradient RealAnalysis.H1 CoulombSystems

/-- The compact H¹ test extension of a physical divergence equation. The two
L² data may be zero extensions from the ball. No boundedness of the test is used. -/
theorem weak_test_extension {B : Set Phys} (hB : IsOpen B) {P : Phys → Phys} {F : Phys → ℝ}
    (hP : MemLp P 2 volume) (hF : MemLp F 2 volume)
    (hw : ∀ η ∈ testFns B, (∫ x, ⟪gradient η x,P x⟫_ℝ) = ∫ x, F x*η x)
    {z : Phys → ℝ} {Z : Phys → Phys} (hz : IsH1Gradient z Z)
    (hc : HasCompactSupport z) (hs : tsupport z ⊆ B) :
    (∫ x, ⟪Z x,P x⟫_ℝ) = ∫ x, F x*z x := by
  obtain ⟨δ,hδ,hδU⟩ := BoundedCompact.convolution_mem_testFns (hz.1.locallyIntegrable (by norm_num)) hc hB hs
  let b : ℕ → ContDiffBump (0 : Phys) := fun n =>
    ⟨δ/((n:ℝ)+1)/2, δ/((n:ℝ)+1), by positivity, by
      have : 0 < δ/((n:ℝ)+1) := by positivity
      linarith⟩
  have hb (n : ℕ) : (b n).rOut ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul δ using 1 <;> simp [b,div_eq_mul_inv]
  have hi : ∀ᶠ n in atTop, (b n).rOut ≤ 2*(b n).rIn := .of_forall fun n => by dsimp [b]; linarith
  let η (n : ℕ) := z ⋆[lsmul ℝ ℝ,vol3] (b n).normed vol3
  have ht (n : ℕ) : η n ∈ testFns B := hδU _ (hb n)
  have ht' (n : ℕ) : η n ∈ testFns univ := ⟨(ht n).1,(ht n).2.1,subset_univ _⟩
  have hf (n : ℕ) : η n = (b n).normed vol3 ⋆[lsmul ℝ ℝ,vol3] z := by
    apply convolution_symm; ext; simp
  have hg (n : ℕ) : gradient (η n) = (b n).normed vol3 ⋆[lsmul ℝ ℝ,vol3] Z :=
    BoundedCompact.gradient_convolution (hz.1.locallyIntegrable (by norm_num)) (hz.2.1.locallyIntegrable
      (by norm_num)) hz.2.2 (b n).contDiff_normed (b n).hasCompactSupport_normed
  have hleft := OneElectronH0.tendsto_integral_inner_of_eLpNorm
    (fun n => ProbeFree.test_gradient_memLp (ht' n)) hz.2.1 hP (by
      simpa only [hg] using BoundedCompact.convolution_tendsto_l2 hz.2.1 hr hi)
  have hright := OneElectronH0.tendsto_integral_inner_of_eLpNorm
    (fun n => ProbeFree.test_memLp (ht' n)) hz.1 hF (by
      simpa only [hf] using BoundedCompact.convolution_tendsto_l2 hz.1 hr hi)
  simp only [RCLike.inner_apply',RCLike.conj_to_real, mul_comm _ (F _)] at hright
  exact tendsto_nhds_unique hleft (hright.congr fun n => (hw _ (ht n)).symm)

/-- Positive-part chain rule for an exact Euclidean H¹ representative, using
locality of its weak gradient on the zero set. -/
theorem positivePart_h1 {f : Phys → ℝ} {G : Phys → Phys} (h : IsH1Gradient f G) :
    IsH1Gradient (fun x => max (f x) 0) (fun x => if 0 < f x then G x else 0) := by
  classical
  have hab := Truncation.isH1Gradient_abs h
  have hh := h.2.2.add_l2 hab.2.2 h.1 hab.1 h.2.1 hab.2.1
  have hd (x : Phys) : (1/2:ℝ)*(f x+|f x|) = max (f x) 0 := by
    by_cases hx : 0 ≤ f x
    · rw [abs_of_nonneg hx,max_eq_left hx]; ring
    · rw [abs_of_neg (lt_of_not_ge hx),max_eq_right (le_of_not_ge hx)]; ring
  have he : (fun x => (1/2:ℝ) • (G x+(SignType.sign (f x):ℝ) • G x)) =ᵐ[volume]
      fun x => if 0 < f x then G x else 0 := by
    filter_upwards [Truncation.weakGradient_eq_zero_on_zeroSet h] with x hx
    rcases lt_trichotomy (f x) 0 with hn | hn | hn
    · simp [sign_neg hn,hn.not_gt]
    · simp [hn,hx hn]
    · simp only [sign_pos hn,SignType.coe_one,one_smul,ite_eq_left hn]
      module
  refine ⟨?_,?_,(hh.smul (1/2)).congr_ae (.of_forall hd) he⟩
  · exact ((h.1.add hab.1).const_mul (1/2)).ae_eq (.of_forall hd)
  · exact ((h.2.1.add hab.2.1).const_smul (1/2:ℝ)).ae_eq he

def derivativeField (D : Fin 3 → Phys → ℝ) (x : Phys) : Phys :=
  ∑ i : Fin 3, D i x • EuclideanSpace.single i 1

theorem field_coord (D : Fin 3 → Phys → ℝ) (x : Phys) (i : Fin 3) :
    derivativeField D x i = D i x := by
  simp [derivativeField,Pi.single_apply,mul_ite]

theorem field_mem {D : Fin 3 → Phys → ℝ} (hd : ∀ i, MemLp (D i) 2 volume) :
    MemLp (derivativeField D) 2 volume := by
  apply memLp_finsetSum Finset.univ
  intro i _
  exact (hd i).continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single i (1:ℝ) : Phys))

private theorem weak_of_basis {u : Phys → ℝ} {G : Phys → Phys}
    (hu : MemLp u 2 volume) (hG : MemLp G 2 volume)
    (he : ∀ η ∈ testFns univ, ∀ i : Fin 3,
      (∫ x, u x * fderiv ℝ η x (EuclideanSpace.single i 1)) = -∫ x, G x i * η x) :
    HasWeakGradient u G := by
  intro η hη hc v
  have hl (i : Fin 3) := integrable_test_direction (hu.locallyIntegrable (by norm_num)) hη hc (EuclideanSpace.single i 1)
  have hr (i : Fin 3) : Integrable (fun x => G x i * η x) volume := by
    simpa [EuclideanSpace.inner_single_right] using integrable_gradient_test
      (hG.locallyIntegrable (by norm_num)) hη.continuous hc (EuclideanSpace.single i 1)
  have hrw (x : Phys) : ⟪G x,v⟫_ℝ * η x = ∑ i, v i * (G x i * η x) := by
    rw [show ⟪G x,v⟫_ℝ = ∑ i, v i * G x i from by
      simpa only [EuclideanSpace.inner_single_right,one_mul,RCLike.inner_apply',RCLike.conj_to_real,
        mul_one, innerSL_apply_apply] using ProbeHarmonic.clm_apply_eq_sum v (innerSL ℝ (G x)),Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hlw (x : Phys) : u x*fderiv ℝ η x v = ∑ i, v i*(u x*fderiv ℝ η x (EuclideanSpace.single i 1)) := by
    rw [ProbeHarmonic.clm_apply_eq_sum v,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hlw,hrw]
  rw [integral_finsetSum _ fun i _ => (hl i).const_mul _,integral_finsetSum _ fun i _ => (hr i).const_mul _]
  simp_rw [integral_const_mul,he η ⟨hη,hc,subset_univ _⟩,mul_neg,Finset.sum_neg_distrib]

/-- Zero extension preserves the distributional derivatives against tests
supported strictly inside the open set. -/
private theorem zero_extend_partial {B : Set Phys} {U : Phys → ℝ}
    {D : Phys → ℝ} {i : Fin 3} (h : HasWeakPartialOn U D B i) (η : Phys → ℝ) (hη : η ∈ testFns B) :
    (∫ x, B.indicator U x * fderiv ℝ η x (EuclideanSpace.single i 1)) =
      -(∫ x, B.indicator D x * η x) := by
  have he := h.2.2 η hη.1 hη.2.1 hη.2.2
  simp only [EuclideanSpace.basisFun_apply,smul_eq_mul] at he
  convert he using 1
  · apply integral_congr_ae; filter_upwards with x
    by_cases hx : x ∈ B
    · simp [hx,mul_comm]
    · have hz := fderiv_of_notMem_tsupport ℝ (fun hx' => hx (hη.2.2 hx'))
      simp [hx,hz]
  · congr 1; apply integral_congr_ae; filter_upwards with x
    by_cases hx : x ∈ B <;> simp [hx,mul_comm,show x ∉ B → η x=0 from fun h => image_eq_zero_of_notMem_tsupport (fun he => h (hη.2.2 he))]

/-- Localizing the true weak coordinates gives a globally admissible H¹ test. -/
theorem cutoff_local_h1 {B : Set Phys} (hB : IsOpen B) {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (h : ∀ i, HasWeakPartialOn U (D i) B i) {q : Phys → ℝ} (hq : q ∈ testFns B) :
    let u := B.indicator U
    let G := derivativeField (fun i => B.indicator (D i))
    IsH1Gradient (fun x => q x*u x) (fun x => q x • G x + u x • gradient q x) := by
  intro u G
  have hu : MemLp u 2 volume := (memLp_indicator_iff_restrict hB.measurableSet.nullMeasurableSet).mpr (h 0).1
  have hDi (i : Fin 3) : MemLp (B.indicator (D i)) 2 volume :=
    (memLp_indicator_iff_restrict hB.measurableSet.nullMeasurableSet).mpr (h i).2.1
  have hG : MemLp G 2 volume := field_mem hDi
  have hq' : q ∈ testFns univ := testFns_mono (subset_univ _) hq
  have hqb := hq.1.continuous.memLp_top_of_hasCompactSupport hq.2.1 volume
  have hgb := (ProbeFree.test_gradient_continuous hq').memLp_top_of_hasCompactSupport (ProbeFree.test_gradient_hasCompactSupport hq') volume
  have h₁ : MemLp (fun x => q x*u x) 2 volume := hqb.fun_mul hu
  have h₂ : MemLp (fun x => q x • G x + u x • gradient q x) 2 volume :=
    (hqb.smul hG).add (hu.smul hgb)
  refine ⟨h₁,h₂,weak_of_basis h₁ h₂ ?_⟩
  intro η hη i
  let e := (EuclideanSpace.single i (1:ℝ) : Phys)
  have hqη : q*η ∈ testFns B := ⟨hq.1.mul hη.1,hq.2.1.mul_right,tsupport_mul_subset_left.trans hq.2.2⟩
  have he := zero_extend_partial (h i) (q*η) hqη
  have hder (x : Phys) : fderiv ℝ (q*η) x e = q x * fderiv ℝ η x e + (gradient q x i)*η x := by
    have hh := ((hq.1.differentiable (by simp)) x).hasFDerivAt.mul (((hη.1.differentiable (by simp)) x).hasFDerivAt)
    rw [hh.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    have hg : fderiv ℝ q x e = gradient q x i := by
      calc
        _ = ⟪gradient q x,e⟫_ℝ := (inner_gradient_left ..).symm
        _ = _ := by simpa only [one_mul,conj_trivial] using EuclideanSpace.inner_single_right i (1:ℝ) (gradient q x)
    rw [hg]; ring
  have hcross : Integrable (fun x => (u x*(gradient q x i))*η x) volume := by
    have hg : MemLp (fun x => gradient q x i) ∞ volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : Phys →L[ℝ] ℝ).comp_memLp' hgb
    exact (hu.fun_mul (r := 2) hg).integrable_mul (ProbeFree.test_memLp hη)
  have hmain := integrable_test_direction (h₁.locallyIntegrable (by norm_num)) hη.1 hη.2.1 e
  have hright : Integrable (fun x => (q x*(B.indicator (D i) x))*η x) volume :=
    (hqb.fun_mul (r:=2) (hDi i)).integrable_mul (ProbeFree.test_memLp hη)
  have hl (x : Phys) : u x*fderiv ℝ (q*η) x e =
      (q x*u x)*fderiv ℝ η x e + (u x*gradient q x i)*η x := by rw [hder]; ring
  have hr (x : Phys) : (q x • G x + u x • gradient q x) i * η x =
      (q x*(B.indicator (D i) x))*η x + (u x*gradient q x i)*η x := by
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,G,field_coord]; ring
  change (∫ x, u x*fderiv ℝ (q*η) x e) = -(∫ x, B.indicator (D i) x*(q x*η x)) at he
  simp_rw [hl, show ∀ x, B.indicator (D i) x*(q x*η x) = (q x*B.indicator (D i) x)*η x by intro x; ring] at he
  rw [integral_add hmain hcross] at he
  simp_rw [hr]
  rw [integral_add hright hcross]
  linarith only [he]

private theorem partial_shift {c : Phys} {r : ℝ} {U D : Phys → ℝ} {i : Fin 3}
    (h : HasWeakPartialOn U D (ball c r) i) (k : ℝ) :
    HasWeakPartialOn (fun x => U x-k) D (ball c r) i := by
  let : IsFiniteMeasure ((volume : Measure Phys).restrict (ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine ⟨h.1.sub (memLp_const _),h.2.1,?_⟩
  intro η hη hc hs
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have hdir : Continuous (fun x => fderiv ℝ η x e) := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hη.continuous_fderiv (by simp))
  have hA := integrable_local_test isOpen_ball h.1 hdir (hc.fderiv_apply ℝ e) ((tsupport_fderiv_apply_subset ℝ e).trans hs)
  have hB : Integrable (fun x => fderiv ℝ η x e*k) volume := (hdir.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e)).mul_const k
  have hC := classical_hasWeakGradient (f := fun _ : Phys => k) contDiff_const η hη hc e
  have hC' : (∫ x, fderiv ℝ η x e*k) = 0 := by simpa [mul_comm] using hC
  change (∫ x, fderiv ℝ η x e * (U x-k)) = _
  simp only [mul_sub]
  have hA' : Integrable (fun x => fderiv ℝ η x e*U x) volume := hA
  rw [integral_sub hA' hB]
  rw [hC',sub_zero]
  exact h.2.2 η hη hc hs

private theorem gradient_sq {q : Phys → ℝ} (hq : ContDiff ℝ ∞ q) (x : Phys) :
    gradient (fun y => q y^2) x = (2*q x) • gradient q x := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,ProbeHarmonic.fderiv_sq_apply (hq.differentiable (by simp)),real_inner_smul_left]

/-- The strict superlevel cutoff is a genuine H¹ function with explicit weak gradient. -/
theorem level_cutoff_h1 {c : Phys} {r k : ℝ} {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (h : ∀ i, HasWeakPartialOn U (D i) (ball c r) i)
    {q : Phys → ℝ} (hq : q ∈ testFns (ball c r)) :
    let w := (ball c r).indicator (fun x => U x-k)
    let G := derivativeField (fun i => (ball c r).indicator (D i))
    let z := fun x => max (w x) 0
    IsH1Gradient (fun x => q x^2*z x) (fun x => if 0 < w x then
      q x^2 • G x + (2*q x*z x) • gradient q x else 0) := by
  intro w G z
  have hq₂ : (fun x => q x^2) ∈ testFns (ball c r) := by
    refine ⟨hq.1.pow _,?_,?_⟩
    · simpa only [pow_two,Pi.mul_def] using (hq.2.1.mul_right (f' := q))
    · simpa only [pow_two] using (tsupport_mul_subset_left (f := q) (g := q)).trans hq.2.2
  have H := positivePart_h1 (cutoff_local_h1 isOpen_ball (fun i => partial_shift (h i) k) hq₂)
  convert H using 1
  · funext x
    change q x^2*max (w x) 0 = max (q x^2*w x) 0
    rw [mul_max_of_nonneg _ _ (sq_nonneg _),mul_zero]
  · funext x
    change (if 0 < w x then q x^2 • G x + (2*q x*max (w x) 0) • gradient q x else 0) =
      if 0 < q x^2*w x then q x^2 • G x + w x • gradient (fun y => q y^2) x else 0
    by_cases hq0 : q x = 0
    · simp [hq0]
    · rw [gradient_sq hq.1]
      have hp : 0 < q x^2 := sq_pos_of_ne_zero hq0
      simp only [mul_pos_iff_of_pos_left hp]
      split_ifs with hpos
      · rw [max_eq_left hpos.le,smul_smul]; congr 2; ring
      · rfl

/-- A scalar version of the compact-test weak form, with Cartesian first derivatives
and the true physical right hand side. -/
def WeakBallEquation (c : Phys) (r : ℝ) (a F : Phys → ℝ) (D : Fin 3 → Phys → ℝ) : Prop :=
  ∀ φ ∈ testFns (ball c r), (∑ i, ∫ x, a x*(D i x*fderiv ℝ φ x (EuclideanSpace.single i 1))) =
    ∫ x, F x*φ x

theorem weighted_test_equation {c : Phys} {r : ℝ} {a F : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (h : WeakBallEquation c r a F D) (ha : MemLp a ∞ (volume.restrict (ball c r)))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict (ball c r))) :
    let B := ball c r
    let A := B.indicator a
    let G := derivativeField (fun i => B.indicator (D i))
    ∀ η ∈ testFns B, (∫ x, ⟪gradient η x, A x • G x⟫_ℝ) = ∫ x, B.indicator F x*η x := by
  intro B A G η hη
  have ha' : MemLp A ∞ volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr ha
  have hDi (i) : MemLp (B.indicator (D i)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (hD i)
  let e (i : Fin 3) := (EuclideanSpace.single i 1 : Phys)
  have hDf (i : Fin 3) : Continuous (fun x => fderiv ℝ η x (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hη.1.continuous_fderiv (by simp))
  have hi (i : Fin 3) : Integrable (fun x => a x*(D i x*fderiv ℝ η x (e i))) volume := by
    have h' := integrable_local_test isOpen_ball (ha.fun_mul (hD i)) (hDf i) (hη.2.1.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hη.2.2)
    simpa only [smul_eq_mul,mul_comm,mul_assoc,mul_left_comm] using h'
  have hp (x : Phys) : ⟪gradient η x,A x • G x⟫_ℝ = ∑ i, a x*(D i x*fderiv ℝ η x (e i)) := by
    by_cases hx : x ∈ B
    · simp only [A,G,derivativeField,indicator_of_mem hx,inner_smul_right,inner_sum,Finset.mul_sum]
      simp only [e,inner_gradient_left]
    · have hz : fderiv ℝ η x = 0 := fderiv_of_notMem_tsupport ℝ (fun hx' => hx (hη.2.2 hx'))
      simp [A,hx,hz]
  simp_rw [hp]
  rw [integral_finsetSum _ fun i _ => hi i,h η hη]
  apply integral_congr_ae; filter_upwards with x
  by_cases hx : x ∈ B
  · simp [hx]
  · simp [hx, image_eq_zero_of_notMem_tsupport (f := η) (fun hh => hx (hη.2.2 hh))]

private theorem young_cutoff (q z A ell Λ : ℝ) (G H : Phys) (hA : ell ≤ A) (hn : 0 ≤ A) (hu : A ≤ Λ) :
    ell*(q^2*‖G‖^2) ≤ 2*⟪q^2 • G + (2*q*z) • H,A • G⟫_ℝ + 4*Λ*(z^2*‖H‖^2) := by
  have hp := sq_nonneg ‖q • G + (2*z) • H‖
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_smul_right] at hp
  rw [real_inner_comm H G] at hp
  simp only [inner_add_left,real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq]
  nlinarith only [mul_nonneg hn hp,mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg q) (sq_nonneg ‖G‖)),
    mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg z) (sq_nonneg ‖H‖))]

/-- Local energy inequality at every real level. The scalar field and its
derivatives need only solve the compact smooth-test equation on the ball. -/
theorem cutoff_caccioppoli {c : Phys} {r k ell Λ : ℝ} {U a F : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (h : ∀ i, HasWeakPartialOn U (D i) (ball c r) i) (hw : WeakBallEquation c r a F D)
    (ha : MemLp a ∞ (volume.restrict (ball c r))) (hF : MemLp F 2 (volume.restrict (ball c r)))
    (hell0 : 0 ≤ ell) (hell : ∀ᵐ x ∂volume.restrict (ball c r), ell ≤ a x ∧ a x ≤ Λ)
    {q : Phys → ℝ} (hq : q ∈ testFns (ball c r)) :
    let B := ball c r
    let w := B.indicator (fun x => U x-k)
    let z := fun x => max (w x) 0
    let G := derivativeField (fun i => B.indicator (D i))
    ell*(∫ x, if 0 < w x then q x^2 * ‖G x‖^2 else 0) ≤
      4*Λ*(∫ x, z x^2 * ‖gradient q x‖^2) + 2*∫ x, |B.indicator F x| *(q x^2*z x) := by
  classical
  intro B w z G
  let A := B.indicator a
  let J := B.indicator F
  have ha' : MemLp A ∞ volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr ha
  have hJ : MemLp J 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hF
  have hG : MemLp G 2 volume := field_mem (fun i =>
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (h i).2.1)
  have hP : MemLp (fun x => A x • G x) 2 volume := ha'.smul hG
  have hq' := testFns_mono (subset_univ _) hq
  have hqb := hq.1.continuous.memLp_top_of_hasCompactSupport hq.2.1 volume
  have hgb := (ProbeFree.test_gradient_continuous hq').memLp_top_of_hasCompactSupport (ProbeFree.test_gradient_hasCompactSupport hq') volume
  have hw2 : MemLp w 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
    (partial_shift (h 0) k).1
  have hz : MemLp z 2 volume := hw2.pos_part
  let η := fun x => q x^2 * z x
  let H := fun x => if 0 < w x then q x^2 • G x + (2*q x*z x) • gradient q x else 0
  have hη : IsH1Gradient η H := level_cutoff_h1 h hq
  have hs : Function.support η ⊆ Function.support q := by
    intro x hx hq0
    exact hx (by change q x^2*z x=0; rw [hq0]; ring)
  have he := weak_test_extension isOpen_ball hP hJ (weighted_test_equation hw ha (fun i => (h i).2.1))
    hη (hq.2.1.mono hs) ((closure_mono hs).trans hq.2.2)
  let S (x : Phys) := if 0 < w x then q x^2*‖G x‖^2 else 0
  have hS : Integrable S volume := by
    have hd : MemLp (fun x => q x*‖G x‖) 2 volume := hqb.fun_mul hG.norm
    have hsi := hd.integrable_sq.indicator₀ (nullMeasurableSet_lt (aemeasurable_const (b:=(0:ℝ))) hw2.aestronglyMeasurable.aemeasurable)
    convert hsi using 1
    funext x; by_cases hx : 0 < w x <;> simp [S,Set.indicator,hx,mul_pow]
  let T (x : Phys) := z x^2*‖gradient q x‖^2
  have hT : Integrable T volume := by
    have hi : MemLp (fun x => z x*‖gradient q x‖) 2 volume := hz.fun_mul hgb.norm
    simpa only [T,mul_pow] using hi.integrable_sq
  have hI : Integrable (fun x => ⟪H x,A x • G x⟫_ℝ) volume := (hη.2.1.norm.integrable_mul hP.norm).mono'
    (hη.2.1.aestronglyMeasurable.inner hP.aestronglyMeasurable) (.of_forall fun _ => norm_inner_le_norm _ _)
  have hy : ∀ᵐ x ∂volume, ell*S x ≤ 2*⟪H x,A x • G x⟫_ℝ + (4*Λ)*T x := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hell] with x hx
    by_cases hb : x ∈ B
    · obtain ⟨hl,hu⟩ := hx hb
      have hA : A x = a x := indicator_of_mem hb _
      by_cases hp : 0 < w x
      · simpa only [S,T,H,hA,ite_eq_left hp] using young_cutoff (q x) (z x) (a x) ell Λ (G x) (gradient q x)
          hl (hell0.trans hl) hu
      · simp [S,H,T,z,hp,max_eq_right (le_of_not_gt hp)]
    · have hh : w x=0 := indicator_of_notMem hb _
      simp [S,H,T,z,hh]
  have hInt := integral_mono_ae (hS.const_mul ell) ((hI.const_mul 2).add (hT.const_mul (4*Λ))) hy
  change (∫ x, ell*S x) ≤ ∫ x, 2*⟪H x,A x • G x⟫_ℝ + (4*Λ)*T x at hInt
  rw [integral_add (hI.const_mul 2) (hT.const_mul (4*Λ)), integral_const_mul,integral_const_mul,integral_const_mul,he] at hInt
  have hf : (∫ x, J x*η x) ≤ ∫ x, |J x| *η x := by
    apply integral_mono_ae (hJ.integrable_mul hη.1) (hJ.norm.integrable_mul hη.1)
    exact .of_forall fun x => mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (sq_nonneg _) (le_max_right _ _))
  change ell*(∫ x, S x) ≤ 4*Λ*(∫ x, T x) + 2*(∫ x, |J x| * η x)
  linarith only [hInt,hf]

/-- The local De Giorgi energy inequality with a scalar bound on the physical source. -/
def BallLevelEnergy (c : Phys) (r : ℝ) (U : Phys → ℝ) (D : Fin 3 → Phys → ℝ) (ell Λ K : ℝ) : Prop :=
  ∀ k : ℝ, ∀ q ∈ testFns (ball c r),
    let B := ball c r
    let w := B.indicator (fun x => U x-k)
    let z := fun x => max (w x) 0
    let G := derivativeField (fun i => B.indicator (D i))
    ell*(∫ x, if 0<w x then q x^2*‖G x‖^2 else 0) ≤
      4*Λ*(∫ x, z x^2*‖gradient q x‖^2) + 2*K*∫ x, q x^2*z x

theorem ball_level_energy_of_bounded_source {c : Phys} {r ell Λ K : ℝ} {U a F : Phys → ℝ}
    {D : Fin 3 → Phys → ℝ} (h : ∀ i, HasWeakPartialOn U (D i) (ball c r) i) (hw : WeakBallEquation c r a F D)
    (ha : MemLp a ∞ (volume.restrict (ball c r))) (hF : MemLp F 2 (volume.restrict (ball c r)))
    (he : 0 ≤ ell) (hEll : ∀ᵐ x ∂volume.restrict (ball c r), ell ≤ a x ∧ a x ≤ Λ)
    (hcap : ∀ᵐ x ∂volume.restrict (ball c r), |F x| ≤ K) : BallLevelEnergy c r U D ell Λ K := by
  classical
  intro k q hq B w z G
  have H := cutoff_caccioppoli (k:=k) h hw ha hF he hEll hq
  let J := B.indicator F
  have hJ : MemLp J 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hF
  have hw2 : MemLp w 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (partial_shift (h 0) k).1
  have hz : MemLp z 2 volume := hw2.pos_part
  have hq₂ : MemLp (fun x => q x^2) 2 volume :=
    (hq.1.continuous.pow 2).memLp_of_hasCompactSupport (by simpa only [pow_two,Pi.mul_def] using (hq.2.1.mul_right (f' := q)))
  have hη : MemLp (fun x => q x^2*z x) 2 volume := (level_cutoff_h1 (k:=k) h hq).1
  have hI : (∫ x, |J x| * (q x^2*z x)) ≤ K * ∫ x, q x^2*z x := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hJ.norm.integrable_mul hη) ((hq₂.integrable_mul hz).const_mul K)
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hcap] with x hx
    by_cases hB : x ∈ B
    · have hJx : |J x| ≤ K := by rw [show J x = F x from indicator_of_mem hB _]; exact hx hB
      exact mul_le_mul_of_nonneg_right hJx (mul_nonneg (sq_nonneg _) (le_max_right _ _))
    · have hh : w x=0 := indicator_of_notMem hB _
      simp [z,hh]
  refine H.trans (add_le_add_right ?_ _)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ)≤2)

open ThermalCrystals.Quotient GridMinimizer

/-- One chosen canonical Γ modulus gives a quantitative physical-ball energy
estimate for every fibre, orbital, real component, cutoff and level. -/
theorem selected_ball_level_energy (L : Lattice) {β m M K p : ℝ} {P : (Cell → ℝ) → Prop}
    (hbox : SelectedGroundBox L β m M K p P) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∀ ρ lap : Cell → ℝ, IsLaplacian L ρ lap →
    (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
    ∀ {N}, 0 < N → ∀ v, P v → ∀ R : GridFDRep L β 0 v ρ N, ∃ i₀ g,
      IsCanonicalGridGround R i₀ g ∧ (∀ᵐ t ∂μcell, d ≤ g t^2 ∧ g t^2 ≤ b) ∧
      ∀ j n (c : Phys),
        let κ := gridPoint N j
        let gap := (R.E κ).ε n-(R.E 0).ε i₀
        let r := 2*QuotientRegularity.energyRadius L gap
        let χ := fun t => (R.E κ).φ n t/(g t:ℂ)
        let phase := gaugePhase (L.momentum κ 0)
        let U := fun x => phase x*L.lift χ x
        ∃ hχ : ThermalCrystals.MemH1 χ, ∀ T : ℂ →L[ℝ] ℝ,
          let S := fun x => T (U x)
          let D := fun i x => T (phase x*L.lift (Quotient.covGrad L κ hχ i) x)
          (∀ i, HasWeakPartialOn S (D i) (ball c r) i) ∧
            BallLevelEnergy c r S D d b (2*gap*b*‖T‖*(orbitalBoundConst L d b*(1+gap)^5)) := by
  obtain ⟨d,hd,b,hb,H⟩ := selected_uniform_orbital_bound L hbox
  refine ⟨d,hd,b,hb,?_⟩
  intro ρ lap hΔ hρ hK N hN v hv R
  obtain ⟨i₀,g,hg,hgb,hχB⟩ := H ρ lap hΔ hρ hK hN v hv R
  refine ⟨i₀,g,hg,hgb,?_⟩
  intro j n c κ gap r χ phase U
  have hcap : ∀ᵐ x ∂μcell, ρ x ≤ M := .of_forall fun x => (hρ x).2
  have hf : ∀ᵐ t ∂μcell, Real.sqrt d ≤ g t := hgb.mono fun t ht => Real.sqrt_le_iff.mpr ⟨hg.2.1 t,ht.1⟩
  have hu : ∀ᵐ t ∂μcell, g t ≤ Real.sqrt b := hgb.mono fun t ht => Real.le_sqrt_of_sq_le ht.2
  let a := L.lift (fun t => g t^2)
  have hel : ∀ᵐ x ∂(volume : Measure Phys), d ≤ a x ∧ a x ≤ b := by
    simpa only [Real.sq_sqrt hd.le,Real.sq_sqrt hb.le] using lifted_ground_ellipticity L
      (Real.sqrt_nonneg d) (hf.and hu)
  obtain ⟨hχ,ha,hT⟩ := grid_quotient_real_components R hN hcap hg.2.2.2.1
    (canonicalGround_memLp_top R hN hcap hg).ofReal (Real.sqrt_pos.mpr hd) hf j n c
  refine ⟨hχ,?_⟩
  intro T S D
  obtain ⟨hD,hw⟩ := hT T
  refine ⟨hD,?_⟩
  let F := fun x => (2*gap)*(a x*S x)
  have hweak : WeakBallEquation c r a F D := by
    intro η hη
    have hw' := (hw η hη.1 hη.2.1 hη.2.2).2.2
    refine hw'.trans ?_
    rw [← integral_const_mul]
    apply integral_congr_ae; filter_upwards with x
    change (2*gap)*(a x*(S x*η x)) = (2*gap)*(a x*S x)*η x
    ring
  have hF : MemLp F 2 (volume.restrict (ball c r)) := (ha.fun_mul (r:=2) (hD 0).1).const_mul _
  apply ball_level_energy_of_bounded_source hD hweak ha hF hd.le (ae_restrict_of_ae hel)
  let C := orbitalBoundConst L d b*(1+gap)^5
  have hgap : 0 ≤ gap := sub_nonneg.mpr (hg.2.2.2.2.2 j n)
  have hχcap : ∀ᵐ t ∂μcell, ‖χ t‖ ≤ C := hχB j n
  have hl := ae_lift_eq_of_ae L (hχcap.mono fun t ht => (min_eq_left ht).symm)
  apply ae_restrict_of_ae
  filter_upwards [hel,hl] with x ha' hbound
  change ‖L.lift χ x‖ = min ‖L.lift χ x‖ C at hbound
  have hU : ‖U x‖ ≤ C := by simpa only [U,phase,norm_mul,norm_gaugePhase,one_mul] using hbound.le.trans (min_le_right _ _)
  have hS : |S x| ≤ ‖T‖*C := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg T))
  simp only [F,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hgap),abs_of_nonneg (hd.le.trans ha'.1)]
  calc
    _ ≤ (2*gap)*(b*(‖T‖*C)) := mul_le_mul_of_nonneg_left (mul_le_mul ha'.2 hS (abs_nonneg _) hb.le) (by positivity)
    _ = _ := by ring

end ThermalCrystals.Interior
