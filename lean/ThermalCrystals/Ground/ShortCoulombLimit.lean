import ThermalCrystals.Ground.TheoremJCuspData
import ThermalCrystals.Ground.TheoremJCuspAssembly
import ThermalCrystals.Ground.TheoremJCuspRegularityTools
import ThermalCrystals.Ground.TheoremJCuspWeakLimit
import ThermalCrystals.Ground.TheoremJCuspHolderLimit

/-! The limit half of the cusp regularity argument only uses a finite family of
tested traces, their uniform jets and weak equations. Pointwise convergence
is needed just for the chosen contraction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap

/-- A test supported in a ball, against a bounded function: integrable. -/
theorem integrable_compact_axis_smul {R M : ℝ} {φ : Phys → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 R) {f : Phys → ℂ}
    (hfm : AEStronglyMeasurable f (volume.restrict (ball (0 : Phys) R)))
    (hfb : ∀ x ∈ ball (0 : Phys) R, ‖f x‖ ≤ M) : Integrable (fun x => φ x • f x) := by
  have hzero : ∀ x ∉ ball (0 : Phys) R, φ x • f x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), zero_smul]
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : Phys) R)]
  refine IntegrableOn.union ?_ (integrableOn_zero.congr_fun (fun x hx => (hzero x hx).symm)
    measurableSet_ball.compl)
  obtain ⟨Cφ, hCφ⟩ := hc.exists_bound_of_continuous hφ
  refine (integrableOn_const (C := |Cφ| * |M|) measure_ball_lt_top.ne).mono' ?_ ?_
  · exact (hφ.aestronglyMeasurable.restrict).smul hfm
  · rw [ae_restrict_iff' measurableSet_ball]
    refine Eventually.of_forall fun x hx => ?_
    rw [norm_smul]
    exact mul_le_mul ((hCφ x).trans (le_abs_self _)) ((hfb x hx).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)


/-- Uniform gauged third derivatives and a half-Hölder source for each
harmonic of one test. No convergence of the individual harmonics is required. -/
def ReceiverJets {ι : Type} (ζ L B3 Mq : ℝ) (v : ι → Phys → ℂ) : Prop :=
  let G : Phys → ℂ := fun y => ((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ)
  ∃ (TK : ι → List (Fin 3) → Phys → ℂ) (q : ι → Phys → ℂ),
    (∀ a, IsHilbertSobolevJet 3 (TK a)) ∧ (∀ a, hilbertJetNormSq (TK a) 3 ≤ B3) ∧
    (∀ a, ∀ y : Phys, ‖y‖ < L → v a y = G y * hilbertRep (TK a []) y) ∧
    (∀ a, HalfHolderOn L Mq (q a)) ∧
    (∀ a, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 L →
      (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) •
          (G x * hilbertRep (TK a []) x)) = ∫ x, φ x • q a x)

set_option maxHeartbeats 800000 in
/-- Pass the sum of the weak laws to the prescribed pointwise limit.
Radial testing fixes the dipole coefficient as well as the mean cusp. -/
theorem receiver_cusp {ι : Type} [Fintype ι] {ζ L B3 Mq : ℝ}
    (hζ : 0 ≤ ζ) (hL : 0 < L) (cf : ι → ℂ) (v : ℕ → ι → Phys → ℂ)
    (key : ∀ᶠ n in atTop, ReceiverJets ζ L B3 Mq (v n))
    {π : Phys → ℂ} (hπc : Continuous π)
    (hπ : ∀ y : Phys, ‖y‖ < L → Tendsto (fun n => ∑ a, cf a * v n a y) atTop (𝓝 (π y))) :
    ∃ β, CuspData ζ π β := by
  let G : Phys → ℂ := fun y => ((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ)
  obtain ⟨Cb, hCb, hb⟩ := theoremJ_jet_c1Bound
  obtain ⟨N, hN⟩ := key.exists_forall_of_atTop
  simp only [ReceiverJets] at hN
  choose TK q hTK hTKb hTKeq hqH hqeq using fun m => hN (m + N) (by omega)
  let f : ℕ → Phys → ℂ := fun m x => ∑ a, cf a * hilbertRep (TK m a []) x
  let tt : ℕ → Phys → ℂ := fun m x => G x * f m x
  let qq : ℕ → Phys → ℂ := fun m x => ∑ a, cf a * q m a x
  have htt : ∀ m, ∀ y : Phys, ‖y‖ < L → tt m y = ∑ a, cf a * v (m+N) a y := by
    intro m y hy
    simp only [tt, f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hTKeq m a y hy]
    dsimp only [G]
    ring
  have hconv : ∀ y ∈ ball (0 : Phys) L, Tendsto (fun m => tt m y) atTop (𝓝 (π y)) := by
    intro y hy
    have hy' := mem_ball_zero_iff.1 hy
    exact ((hπ y hy').comp (tendsto_add_atTop_nat N)).congr fun m => (htt m y hy').symm
  -- uniform bounds
  have hGn : ∀ y ∈ ball (0 : Phys) L, ‖G y‖ ≤ Real.exp (|ζ| * L) := by
    intro y hy
    simp only [G, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have := mem_ball_zero_iff.1 hy
    have h1 : -ζ * ‖y‖ ≤ |ζ| * ‖y‖ :=
      mul_le_mul_of_nonneg_right (neg_le_abs ζ) (norm_nonneg _)
    nlinarith [abs_nonneg ζ, norm_nonneg y]
  let Mf : ℝ := ∑ a : ι, ‖cf a‖ * (Cb * Real.sqrt B3)
  have hfb : ∀ m y, ‖f m y‖ ≤ Mf := by
    intro m y
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (((hb ℂ _ (hTK m a)).2.2.1 y).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hTKb m a)) hCb)) (norm_nonneg _)
  have hfc : ∀ m, Continuous (f m) := fun m =>
    continuous_finsetSum _ fun a _ => continuous_const.mul (hb ℂ _ (hTK m a)).1
  have hGc : Continuous G := Complex.continuous_ofReal.comp (by fun_prop)
  let Mt : ℝ := Real.exp (|ζ| * L) * Mf
  have httb : ∀ m, ∀ y ∈ ball (0 : Phys) L, ‖tt m y‖ ≤ Mt := fun m y hy => by
    simp only [tt, norm_mul]
    exact mul_le_mul (hGn y hy) (hfb m y) (norm_nonneg _) (Real.exp_pos _).le
  have httm : ∀ m, AEStronglyMeasurable (tt m) (volume.restrict (ball (0 : Phys) L)) := fun m =>
    (hGc.mul (hfc m)).aestronglyMeasurable
  -- the sources
  let Mqq : ℝ := ∑ a : ι, ‖cf a‖ * Mq
  have hqq : ∀ m, HalfHolderOn L Mqq (qq m) := fun m =>
    HalfHolderOn.sum Finset.univ fun a _ => (hqH m a).const_mul (cf a)
  -- the weak equation at each volume
  have heq : ∀ m, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 L →
      (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • tt m x) =
        ∫ x, φ x • qq m x := by
    intro m φ hφ hc hs
    have hI1 : ∀ a, Integrable (fun x => (-(1 / 2 : ℝ) * Laplacian.laplacian φ x -
        (ζ / ‖x‖) * φ x) • (G x * hilbertRep (TK m a []) x)) := fun a =>
      theoremJ_integrable_coulombTest (M := Real.exp (|ζ| * L) * (Cb * Real.sqrt B3)) hφ hc hs
        ((hGc.mul (hb ℂ _ (hTK m a)).1).aestronglyMeasurable) fun y hy => by
          rw [norm_mul]
          exact mul_le_mul (hGn y hy) (((hb ℂ _ (hTK m a)).2.2.1 y).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hTKb m a)) hCb)) (norm_nonneg _)
            (Real.exp_pos _).le
    have hI2 : ∀ a, Integrable (fun x => φ x • q m a x) := fun a =>
      integrable_compact_axis_smul hφ.continuous hc hs
        ((hqH m a).continuousOn.aestronglyMeasurable measurableSet_ball) (hqH m a).1
    have e1 : (fun x => (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • tt m x) =
        fun x => ∑ a, cf a * ((-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) •
          (G x * hilbertRep (TK m a []) x)) := by
      funext x
      simp only [tt, f, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.real_smul, Complex.real_smul]
      ring
    have e2 : (fun x => φ x • qq m x) = fun x => ∑ a, cf a * (φ x • q m a x) := by
      funext x
      simp only [qq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.real_smul, Complex.real_smul]
      ring
    rw [e1, e2, integral_finsetSum _ fun a _ => (hI1 a).const_mul (cf a),
      integral_finsetSum _ fun a _ => (hI2 a).const_mul (cf a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_const_mul, hqeq m a φ hφ hc hs]
  -- the limit equation
  obtain ⟨q', hq'H, hq'eq⟩ := theoremJ_cusp_weak_limit
    theoremJ_cusp_holderLimit_holds theoremJ_cusp_weakLimit_holds (ζ := ζ) (M := max Mt Mqq) tt qq π
    httm (fun m y hy => (httb m y hy).trans (le_max_left _ _)) hconv
    (fun m => (hqq m).mono (le_max_right _ _)) heq
  -- the `C^{1,1/2}` level
  obtain ⟨D, Mh, hD, hDH⟩ := theoremJ_cusp_c1_of_jets (R := L) cf TK hTK hTKb
    (fun x => Real.exp (ζ * ‖x‖) • π x) (fun x hx => by
      have h1 := (hconv x hx).const_mul ((Real.exp (ζ * ‖x‖) : ℝ) : ℂ)
      rw [← Complex.real_smul] at h1
      refine h1.congr fun m => ?_
      simp only [tt, G]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      simp only [neg_mul, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul, f])
  have h0 : (0 : Phys) ∈ ball (0 : Phys) L := mem_ball_self hL
  have tests := theoremJ_cusp_radialTests_holds hL π q'
    (contDiffOn_one_of_hasFDerivAt_holder hD hDH) hq'H.continuousOn hq'eq
  exact theoremJ_cusp_cuspData_holds hL hζ ((norm_nonneg _).trans (hq'H.1 0 h0))
    π q' D hπc hD hDH tests hq'H.continuousOn (fun x hx => by simpa using hq'H.2 x hx 0 h0)

end ThermalCrystals.Ground.CFinalGDRetained
