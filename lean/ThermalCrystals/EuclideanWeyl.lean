import ThermalCrystals.NewtonPoint

/-!
# Weyl regularity in physical three-space

On `ball c R`, split the physical Newton kernel into a compact singular part supported in
`closedBall 0 R` and a smooth compact correction. Their sum agrees with the Newton kernel on
`closedBall 0 (3*R)`. Convolving the singular part with a test on the inner ball produces a
weak test on the doubled closed ball. The point-source identity and Fubini identify the original
function almost everywhere with a smooth convolution divided by `4*Real.pi`. Integration by
parts proves harmonicity, and uniqueness on open overlaps glues the local representatives.
Scaling a single unit correction gives the interior bound with a universal constant times
`R⁻³` and the physical L¹ mass on the doubled closed ball.
-/

noncomputable section
open MeasureTheory Filter Metric Set Topology
open scoped ContDiff Laplacian Convolution InnerProductSpace
namespace ThermalCrystals

private abbrev mulL := ContinuousLinearMap.mul ℝ ℝ

private abbrev D (v : Phys) (f : Phys → ℝ) (x : Phys) := fderiv ℝ f x v

private theorem smooth_D {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (v : Phys) :
    ContDiff ℝ ∞ (D v f) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem lap_trace {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (x : Phys) :
    (Δ f) x = ∑ i, D (stdOrthonormalBasis ℝ Phys i) (D (stdOrthonormalBasis ℝ Phys i) f) x := by
  let b := stdOrthonormalBasis ℝ Phys
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  apply Finset.sum_congr rfl
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, D]
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const _)]
  simp [b]

theorem weyl_laplacian_smooth {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  rw [show Δ f = _ from funext (lap_trace hf)]
  apply ContDiff.sum
  intro i _
  exact smooth_D (smooth_D hf _) _

private theorem lap_support {f : Phys → ℝ} :
    tsupport (Δ f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hy
  have hz : f =ᶠ[𝓝 x] 0 := Filter.Eventually.mono ((isClosed_tsupport f).isOpen_compl.mem_nhds hy)
    fun y h => image_eq_zero_of_notMem_tsupport h
  apply hx
  simpa only [Pi.zero_def, InnerProductSpace.laplacian_const] using
    (InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds

private theorem lap_compact {f : Phys → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (Δ f) := hc.of_isClosed_subset (isClosed_tsupport _) lap_support

private theorem D_conv {g φ : Phys → ℝ} (hg : LocallyIntegrable g volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Phys) :
    D v (g ⋆[mulL, volume] φ) = g ⋆[mulL, volume] D v φ := by
  funext x
  unfold D
  rw [(hc.hasFDerivAt_convolution_right mulL hg (hφ.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply mulL hg (hc.fderiv ℝ) (hφ.continuous_fderiv (by simp)) x v

/-- A physical Laplacian commutes with convolution against a smooth compact test. -/
theorem weyl_laplacian_convolution {g φ : Phys → ℝ} (hg : LocallyIntegrable g volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Δ (g ⋆[mulL, volume] φ) = g ⋆[mulL, volume] (Δ φ) := by
  funext x
  let b := stdOrthonormalBasis ℝ Phys
  rw [lap_trace (hc.contDiff_convolution_right mulL hg hφ)]
  have twice (v : Phys) : D v (D v (g ⋆[mulL, volume] φ)) =
      g ⋆[mulL, volume] D v (D v φ) := by
    rw [D_conv hg hφ hc v, D_conv hg (smooth_D hφ v) (hc.fderiv_apply ℝ v) v]
  change (∑ i, D (b i) (D (b i) (g ⋆[mulL, volume] φ)) x) = _
  trans ∑ i, (g ⋆[mulL, volume] D (b i) (D (b i) φ)) x
  · exact Finset.sum_congr rfl fun i _ => congrFun (twice (b i)) x
  simp only [convolution_def, mulL, ContinuousLinearMap.mul_apply']
  simp_rw [lap_trace hφ, Finset.mul_sum]
  symm
  apply integral_finsetSum
  intro i _
  exact ((hc.fderiv_apply ℝ (b i)).fderiv_apply ℝ (b i)).convolutionExists_right mulL hg
    (smooth_D (smooth_D hφ _) _).continuous x

private theorem conv_comm (g φ : Phys → ℝ) : g ⋆[mulL, volume] φ = φ ⋆[mulL, volume] g :=
  convolution_symm mulL (by ext; exact mul_comm _ _)

private def K (x : Phys) : ℝ := ‖x‖⁻¹

private theorem K_loc : LocallyIntegrable K volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
  exact ae_of_all _ (fun x => by simp [K, Real.rpow_neg_one])

private theorem newton_test {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (x : Phys) :
    (K ⋆[mulL, volume] (fun z => -(Δ φ) z)) x = (4*Real.pi)*φ x := by
  let ψ := fun z : Phys => φ (z+x)
  have h := newton_point_law ψ (hs.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight x))
  have lap (z : Phys) : Δ ψ z = Δ φ (z+x) := by
    simp only [ψ, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_add_right]
  simp only [lap, ψ, zero_add] at h
  simp only [convolution_def, mulL, ContinuousLinearMap.mul_apply', K]
  let F := fun z : Phys => ‖z‖⁻¹ * (-(Δ φ) (x-z))
  have eqn := integral_neg_eq_self F (volume : Measure Phys)
  have e : (∫ z, F (-z)) = (4*Real.pi)*φ x := by
    simpa only [F, norm_neg, sub_neg_eq_add, add_comm x] using h
  exact eqn.symm.trans e

/-- A compactly supported part of the Newton kernel and a smooth compact replacement for
its complement agree in sum with the physical kernel on the specified closed ball. -/
private theorem split_kernel {R : ℝ} (hr : 0 < R) :
    ∃ j W : Phys → ℝ, LocallyIntegrable j volume ∧ tsupport j ⊆ closedBall 0 R ∧
      ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ ∀ z ∈ closedBall (0 : Phys) (3*R), j z + W z = K z := by
  let χ : ContDiffBump (0 : Phys) := ⟨R/2,R,half_pos hr,half_lt_self hr⟩
  let β : ContDiffBump (0 : Phys) := ⟨3*R,4*R,by positivity,by linarith⟩
  let j := fun z : Phys => χ z * K z
  let W := fun z : Phys => β z * ((1-χ z)*K z)
  refine ⟨j,W,?_,?_,?_,β.hasCompactSupport.mul_right,?_⟩
  · exact (K_loc.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ) χ.continuous
      χ.hasCompactSupport).locallyIntegrable
  · exact (tsupport_mul_subset_left (f := (χ : Phys → ℝ)) (g := K)).trans (le_of_eq χ.tsupport_eq)
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (mem_ball_self χ.rIn_pos)] with z hz
      simp [W, show χ z = 1 from hz]
    · exact β.contDiff.contDiffAt.mul ((contDiffAt_const.sub χ.contDiff.contDiffAt).mul
        ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)))
  · intro z hz
    have hβ : β z = 1 := β.one_of_mem_closedBall hz
    simp only [j,W,hβ,one_mul]
    ring

private theorem conv_neg (f g : Phys → ℝ) : f ⋆[mulL, volume] (fun z => -g z) =
    fun z => -(f ⋆[mulL, volume] g) z := by
  funext z
  change (∫ y, f y * -g (z-y)) = -(∫ y, f y*g (z-y))
  simp only [mul_neg, integral_neg]

private theorem move_lap {φ W : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hw : ContDiff ℝ ∞ W) (hwc : HasCompactSupport W) :
    W ⋆[mulL, volume] (fun z => -(Δ φ) z) = (fun z => -(Δ W) z) ⋆[mulL, volume] φ := by
  let A : Phys → ℝ := Δ W
  calc
    _ = (fun z : Phys => -(φ ⋆[mulL, volume] A) z) := by
      dsimp only [A]
      rw [conv_neg, ← weyl_laplacian_convolution hw.continuous.locallyIntegrable hs hc,
        conv_comm W φ, weyl_laplacian_convolution hs.continuous.locallyIntegrable hw hwc]
    _ = φ ⋆[mulL, volume] (fun z : Phys => -A z) := (conv_neg φ A).symm
    _ = _ := conv_comm _ _

private theorem test_from_split {R : ℝ} (c : Phys) {j W : Phys → ℝ}
    (hj : LocallyIntegrable j volume) (hjs : tsupport j ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ W) (hws : HasCompactSupport W)
    (split : ∀ z ∈ closedBall (0 : Phys) (3*R), j z + W z = K z)
    {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφb : tsupport φ ⊆ ball c R) :
    ∃ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ closedBall c (2*R) ∧
      ∀ x ∈ closedBall c (2*R), -(Δ ψ) x + ((fun z => -(Δ W) z) ⋆[mulL, volume] φ) x =
        (4*Real.pi)*φ x := by
  let ψ := j ⋆[mulL, volume] φ
  have hsup : tsupport ψ ⊆ closedBall c (2*R) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := support_convolution_subset mulL hx
    have h₁ := mem_closedBall_zero_iff.mp (hjs (subset_tsupport _ hz))
    have h₂ := mem_ball_iff_norm.mp (hφb (subset_tsupport _ hy))
    rw [mem_closedBall_iff_norm]
    calc
      _ = ‖z+(y-c)‖ := by rw [← add_sub_assoc]
      _ ≤ ‖z‖ + ‖y-c‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  refine ⟨ψ,hφc.contDiff_convolution_right mulL hj hφ,
    (isCompact_closedBall c (2*R)).of_isClosed_subset (isClosed_tsupport _) hsup,hsup,?_⟩
  intro x hx
  let A := fun z : Phys => -(Δ φ) z
  have hA : Continuous A := (weyl_laplacian_smooth hφ).continuous.neg
  have hAc : HasCompactSupport A := (lap_compact hφc).neg
  have hi (g : Phys → ℝ) (hg : LocallyIntegrable g volume) :
      Integrable (fun y => g y * A (x-y)) := hAc.convolutionExists_right mulL hg hA x
  change -(Δ (j ⋆[mulL, volume] φ)) x + _ = _
  rw [weyl_laplacian_convolution hj hφ hφc, ← move_lap hφ hφc hw hws,
    ← congrFun (conv_neg j (Δ φ)) x, ← newton_test hφ hφc x]
  change (∫ y, j y * A (x-y)) + (∫ y, W y * A (x-y)) = ∫ y, K y * A (x-y)
  rw [← integral_add (hi j hj) (hi W hw.continuous.locallyIntegrable)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : A (x-y) = 0
  · simp [hy]
  · have hz := hφb (lap_support (subset_tsupport (Δ φ) (by simpa [A] using hy)))
    have hd : ‖y‖ ≤ 3*R := calc
      _ = ‖(x-c)-((x-y)-c)‖ := by congr 1; abel
      _ ≤ ‖x-c‖+‖(x-y)-c‖ := norm_sub_le _ _
      _ ≤ _ := by have := mem_closedBall_iff_norm.mp hx; have := mem_ball_iff_norm.mp hz; linarith
    rw [← add_mul, split y (mem_closedBall_zero_iff.mpr hd)]

/-- Adjoint of scalar convolution in physical volume, for an L¹ source and compact smooth tests. -/
private theorem conv_pair {F φ G : Phys → ℝ} (hf : Integrable F) (hφ : Integrable φ)
    (hg : Continuous G) (hgc : HasCompactSupport G) :
    (∫ x, F x * (G ⋆[mulL, volume] φ) x) =
      ∫ y, φ y * (F ⋆[mulL, volume] (fun z => G (-z))) y := by
  let P := fun x y : Phys => F x * φ y * G (x-y)
  have hb := hg.bounded_above_of_compact_support hgc
  obtain ⟨C,hC⟩ := hb
  have hi : Integrable (Function.uncurry P) (volume.prod volume) :=
    (hf.mul_prod hφ).mul_bdd ((hg.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
      (ae_of_all _ fun p => hC (p.1-p.2))
  calc
    _ = ∫ x, ∫ y, P x y := by
      apply integral_congr_ae
      filter_upwards with x
      rw [convolution_eq_swap, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change F x * (G (x-y) * φ y) = F x * φ y * G (x-y)
      ring
    _ = ∫ y, ∫ x, P x y := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [convolution_def, mulL, ContinuousLinearMap.mul_apply', ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [P, neg_sub]
      ring

private theorem compact_product {f φ : Phys → ℝ}
    (hf : Continuous f) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) := (hf.mul hφ).integrable_of_hasCompactSupport hc.mul_left

private theorem dir_ibp {f φ : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Phys) :
    (∫ x, f x * D v φ x) = -(∫ x, D v f x * φ x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (compact_product (smooth_D hf v).continuous hφ.continuous hc)
    (compact_product hf.continuous (smooth_D hφ v).continuous (hc.fderiv_apply ℝ v))
    (compact_product hf.continuous hφ.continuous hc)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

theorem lap_ibp {f φ : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : (∫ x, f x * (Δ φ) x) = ∫ x, (Δ f) x * φ x := by
  let b := stdOrthonormalBasis ℝ Phys
  simp_rw [lap_trace hφ, lap_trace hf, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [dir_ibp hf (smooth_D hφ _) (hc.fderiv_apply ℝ _) (b i),
      dir_ibp (smooth_D hf _) hφ hc (b i), neg_neg]
  · exact fun i _ => compact_product (smooth_D (smooth_D hf _) _).continuous hφ.continuous hc
  · exact fun i _ => compact_product hf.continuous (smooth_D (smooth_D hφ _) _).continuous
      ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _)


private theorem L1_mul_test {F k : Phys → ℝ} (hf : Integrable F) (hk : Continuous k)
    (hc : HasCompactSupport k) : Integrable (fun x => F x*k x) := by
  obtain ⟨C,hC⟩ := hk.bounded_above_of_compact_support hc
  exact hf.mul_bdd hk.aestronglyMeasurable (ae_of_all _ hC)

private theorem vanishes_outside {F : Phys → ℝ} {B : Set Phys} (hs : tsupport F ⊆ B)
    {x : Phys} (hx : x ∉ B) : F x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hs h)

private theorem harmonic_from_tests {h : Phys → ℝ} (hs : ContDiff ℝ ∞ h) {V : Set Phys}
    (ho : IsOpen V) (ht : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x, h x * (-(Δ φ) x)) = 0) : ∀ x ∈ V, (Δ h) x = 0 := by
  have hc := (weyl_laplacian_smooth hs).continuous
  have hz := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hc.locallyIntegrable.locallyIntegrableOn V) (fun φ hφ hφc hφv => by
      have e := ht φ hφ hφc hφv
      simp only [mul_neg, integral_neg, neg_eq_zero] at e
      simpa only [smul_eq_mul, mul_comm] using (lap_ibp hs hφ hφc).symm.trans e)
  apply Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' ho.measurableSet).mpr hz) ho hc.continuousOn
    (continuous_const (y := (0:ℝ))).continuousOn

private theorem subball_kernel {U : Set Phys} {f : Phys → ℝ} (hf : LocallyIntegrableOn f U volume)
    (weak : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x => f x * (-(Δ φ) x)) volume ∧ (∫ x, f x * (-(Δ φ) x)) = 0)
    {c : Phys} {R : ℝ} (hr : 0 < R) (inside : closedBall c (2*R) ⊆ U)
    {j W : Phys → ℝ} (hj : LocallyIntegrable j volume) (hjs : tsupport j ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ W) (hwc : HasCompactSupport W)
    (split : ∀ z ∈ closedBall (0 : Phys) (3*R), j z + W z = K z) :
    ∃ h : Phys → ℝ, ContDiff ℝ ∞ h ∧ h =ᵐ[volume.restrict (ball c R)] f ∧
      (∀ x ∈ ball c R, (Δ h) x = 0) ∧
      ∀ x, h x = (∫ y in closedBall c (2*R), f y * (-(Δ W) (y-x))) / (4*Real.pi) := by
  classical
  let B := closedBall c (2*R)
  let V := ball c R
  have sub : V ⊆ B := fun x hx => mem_closedBall.mpr ((mem_ball.mp hx).le.trans (by linarith))
  let F := B.indicator f
  have Fi : Integrable F := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hf.integrableOn_compact_subset inside (isCompact_closedBall _ _))
  let G := fun x : Phys => -(Δ W) x
  have Gs : ContDiff ℝ ∞ G := (weyl_laplacian_smooth hw).neg
  have Gc : HasCompactSupport G := (lap_compact hwc).neg
  let g := F ⋆[mulL, volume] (fun z : Phys => G (-z))
  have gs : ContDiff ℝ ∞ g :=
    (Gc.comp_homeomorph (Homeomorph.neg Phys)).contDiff_convolution_right mulL Fi.locallyIntegrable
      (Gs.comp contDiff_neg)
  let C := 4*Real.pi
  have hC : C ≠ 0 := by dsimp [C]; positivity
  let h := fun x : Phys => g x / C
  have hs : ContDiff ℝ ∞ h := gs.div_const C
  have agree : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x, φ x * h x) = ∫ x, φ x * F x := by
    intro φ hφ hφc hφv
    obtain ⟨ψ,hψ,hψc,hψb,eqn⟩ := test_from_split c hj hjs hw hwc split hφ hφc hφv
    let T := fun x : Phys => -(Δ ψ) x
    have test_eq (x : Phys) : F x*T x = f x*T x := by
      by_cases hx : x ∈ B
      · rw [show F x = f x from indicator_of_mem hx _]
      · simp [T, vanishes_outside (lap_support.trans hψb) hx]
    have zero := (weak ψ hψ hψc (hψb.trans inside)).2
    have intT : Integrable (fun x => F x*T x) := L1_mul_test Fi (weyl_laplacian_smooth hψ).continuous.neg
      (lap_compact hψc).neg
    have intA : Integrable (fun x => F x*(G ⋆[mulL, volume] φ) x) := L1_mul_test Fi (hφc.contDiff_convolution_right mulL Gs.continuous.locallyIntegrable hφ).continuous
      (Gc.convolution mulL hφc)
    have e : (∫ x, F x * T x) + (∫ x, F x * (G ⋆[mulL, volume] φ) x) = C * (∫ x, φ x * F x) := by
      rw [← integral_add intT intA, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ B
      · have he := eqn x hx
        change T x + (G ⋆[mulL, volume] φ) x = C * φ x at he
        rw [← mul_add, he]
        ring
      · simp [F,indicator_of_notMem hx]
    simp_rw [test_eq] at e
    rw [zero, zero_add, conv_pair Fi (hφ.continuous.integrable_of_hasCompactSupport hφc)
      Gs.continuous Gc] at e
    calc
      _ = (∫ x, φ x * g x) / C := by simp only [h, ← integral_div, mul_div_assoc]
      _ = _ := (div_eq_iff hC).mpr (e.trans (mul_comm _ _))
  have aeHF : h =ᵐ[volume.restrict V] F := by
    apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
    have ha := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hs.continuous.locallyIntegrable.sub Fi.locallyIntegrable).locallyIntegrableOn V)
      (fun φ hφ hφc hφv => by
        simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
        have i₁ := compact_product hs.continuous hφ.continuous hφc
        have i₂ := L1_mul_test Fi hφ.continuous hφc
        rw [integral_sub (by simpa only [mul_comm] using i₁) (by simpa only [mul_comm] using i₂),
          agree φ hφ hφc hφv, sub_self])
    exact ha.mono fun x hx hmem => sub_eq_zero.mp (hx hmem)
  have aeH : h =ᵐ[volume.restrict V] f := aeHF.trans ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
    (ae_of_all _ fun x hx => indicator_of_mem (sub hx) f))
  refine ⟨h,hs,aeH,harmonic_from_tests hs isOpen_ball ?_,?_⟩
  · intro φ hφ hφc hφv
    rw [← (weak φ hφ hφc (hφv.trans (sub.trans inside))).2]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp aeH] with x hx
    by_cases hmem : x ∈ V
    · rw [hx hmem]
    · simp [vanishes_outside (lap_support.trans hφv) hmem]
  · intro x
    apply congrArg (fun t => t / (4*Real.pi))
    change (∫ y, B.indicator f y * G (-(x-y))) = _
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [B]
    by_cases hy : y ∈ closedBall c (2*R)
    · simp only [indicator_of_mem hy, G, neg_sub]
    · simp only [indicator_of_notMem hy, zero_mul]

/-- A weakly harmonic physical L¹-local function has a globally smooth representative on
every inner ball whose doubled closed ball lies in the weak domain. -/
theorem weyl_on_subball {U : Set Phys} {f : Phys → ℝ} (hf : LocallyIntegrableOn f U volume)
    (weak : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x => f x * (-(Δ φ) x)) volume ∧ (∫ x, f x * (-(Δ φ) x)) = 0)
    {c : Phys} {R : ℝ} (hr : 0 < R) (inside : closedBall c (2*R) ⊆ U) :
    ∃ h : Phys → ℝ, ContDiff ℝ ∞ h ∧ h =ᵐ[volume.restrict (ball c R)] f ∧
      ∀ x ∈ ball c R, (Δ h) x = 0 := by
  obtain ⟨j,W,hj,hjs,hw,hwc,split⟩ := split_kernel hr
  obtain ⟨h,hs,ha,hh,_⟩ := subball_kernel hf weak hr inside hj hjs hw hwc split
  exact ⟨h,hs,ha,hh⟩

/-- Euclidean Weyl regularity on arbitrary open sets of physical three-space, in exactly
the weak-test and restricted-volume normalization used by the periodic Green representative. -/
theorem euclidean_harmonic_weyl (U : Set Phys) (ho : IsOpen U) (f : Phys → ℝ)
    (hf : LocallyIntegrableOn f U volume)
    (weak : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x => f x * (-(Δ φ) x)) volume ∧ (∫ x, f x * (-(Δ φ) x)) = 0) :
    ∃ h : Phys → ℝ, ContDiffOn ℝ ∞ h U ∧ (∀ x ∈ U, (Δ h) x = 0) ∧ h =ᵐ[volume.restrict U] f := by
  classical
  have rad (a : U) : ∃ r : ℝ, 0 < r ∧ closedBall (a:Phys) (2*r) ⊆ U := by
    obtain ⟨d,hd,hin⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds a.2)
    exact ⟨d/3,by positivity,(closedBall_subset_ball (by linarith)).trans hin⟩
  choose r hr hin using rad
  let V (a : U) := ball (a:Phys) (r a)
  have Vsub (a : U) : V a ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by have := hr a; linarith))).trans (hin a)
  have center (a : U) : (a:Phys) ∈ V a := mem_ball_self (hr a)
  choose k ks ka kh using fun a : U => weyl_on_subball hf weak (hr a) (hin a)
  let h := fun x : Phys => if hx : x ∈ U then k ⟨x,hx⟩ x else 0
  have overlap (a b : U) : EqOn (k a) (k b) (V a ∩ V b) := by
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure Phys)) _ (isOpen_ball.inter isOpen_ball) (ks a).continuous.continuousOn
      (ks b).continuous.continuousOn
    have ha : k a =ᵐ[volume.restrict (V a ∩ V b)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (ka a)
    have hb : k b =ᵐ[volume.restrict (V a ∩ V b)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (ka b)
    exact ha.trans hb.symm
  have onpatch (a : U) : EqOn h (k a) (V a) := by
    intro x hx
    have hu := Vsub a hx
    simpa only [h, dite_eq_left hu] using overlap ⟨x,hu⟩ a ⟨center ⟨x,hu⟩,hx⟩
  have germ (x : U) : h =ᶠ[𝓝 (x:Phys)] k x :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds (center x)) fun y hy => onpatch x hy
  refine ⟨h,?_,?_,?_⟩
  · intro x hx
    exact ((ks ⟨x,hx⟩).contDiffAt.congr_of_eventuallyEq (germ ⟨x,hx⟩)).contDiffWithinAt
  · intro x hx
    exact (InnerProductSpace.laplacian_congr_nhds (germ ⟨x,hx⟩)).eq_of_nhds.trans
      (kh ⟨x,hx⟩ x (center ⟨x,hx⟩))
  · have cover : U ⊆ ⋃ a, V a := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,center ⟨x,hx⟩⟩
    obtain ⟨S,hS,covers⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
      V (fun _ => isOpen_ball) cover
    apply ae_restrict_of_ae_restrict_of_subset covers
    apply (ae_restrict_biUnion_iff V hS _).mpr
    intro a _
    have eqn : h =ᵐ[volume.restrict (V a)] k a := (ae_restrict_iff' isOpen_ball.measurableSet).mpr
      (ae_of_all _ fun x hx => onpatch a hx)
    exact eqn.trans (ka a)

end ThermalCrystals
