import ThermalCrystals.Ground.TwoHoleRadialHarnack

/-! # Interior derivatives from a compact reproducing kernel on the joint tag chart -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Convolution Topology
local notation "μ₂" => (Measure.prod (volume : Measure ThermalCrystals.Phys) volume)
namespace ThermalCrystals.Ground

private theorem convolution_derivative_bound (n : ℕ) {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]
    (L : ℝ →L[ℝ] B →L[ℝ] C) {g : Phys × Phys → B} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ K ≥ (0:ℝ), ∀ f : Phys × Phys → ℝ, Integrable f μ₂ → ∀ z,
      ‖iteratedFDeriv ℝ n (f ⋆[L,μ₂] g) z‖ ≤ K * ∫ t, ‖f t‖ ∂μ₂ := by
  induction n generalizing B C with
  | zero =>
    obtain ⟨D,hd⟩ := hg.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
    have hD : 0 ≤ D := (norm_nonneg (g 0)).trans (hd (mem_range_self 0))
    refine ⟨‖L‖*D,mul_nonneg L.opNorm_nonneg hD,?_⟩
    intro f hf z
    rw [norm_iteratedFDeriv_zero,convolution_def,← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono ((hc.convolutionExists_right L hf.locallyIntegrable hg.continuous z).norm)
      (hf.norm.const_mul _)
    intro t
    calc ‖L (f t) (g (z-t))‖ ≤ ‖L (f t)‖*‖g (z-t)‖ := (L _).le_opNorm _
         _ ≤ (‖L‖*‖f t‖)*D := mul_le_mul (L.le_opNorm _) (hd (mem_range_self _)) (norm_nonneg _) (by positivity)
         _ = (‖L‖*D)*‖f t‖ := by ring
  | succ n ih =>
    obtain ⟨K,hK,bnd⟩ := ih (L.precompR (Phys × Phys)) (hg.fderiv_right (m := ∞) (by simp)) (hc.fderiv (𝕜 := ℝ))
    refine ⟨K,hK,?_⟩
    intro f hf z
    have eq : fderiv ℝ (f ⋆[L,μ₂] g) = f ⋆[L.precompR (Phys × Phys),μ₂] fderiv ℝ g :=
      funext fun t => (hc.hasFDerivAt_convolution_right L hf.locallyIntegrable (hg.of_le (by simp)) t).fderiv
    rw [← norm_iteratedFDeriv_fderiv,eq]
    exact bnd f hf z

open private PositiveRadialReproduction.translated from ThermalCrystals.Ground.TwoHoleRadialHarnack

private theorem radial_centered_integral {a : ℝ} {F : Phys → ℝ} (h : PositiveRadialReproduction a F)
    {z : Phys} {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (hz : ‖z‖+r<a) :
    (∫ t, ρ (z-t)*F t) = F z := by
  have eq (t : Phys) : ρ (z-t) = ρ (t-z) := hρ.radial _ _ (norm_sub_rev ..)
  simp only [eq]
  exact (PositiveRadialReproduction.translated h z hρ hz).2

/-- Separate nonnegative radial reproduction gives all joint derivatives, including mixed
directions. The constant is independent of the function. The Borel condition is only
on the compactly restricted ambient chart. -/
theorem exists_radial_reproduction_derivative_bound {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ F : Phys × Phys → ℝ,
    Measurable ((ball (0:Phys × Phys) (a/8)).indicator F) →
    (∀ y : Phys, ‖y‖<a → PositiveRadialReproduction a (fun x => F (x,y))) →
    (∀ x : Phys, ‖x‖<a → PositiveRadialReproduction a (fun y => F (x,y))) →
    ∀ z : Phys × Phys, ‖z‖<a/32 →
      ContDiffAt ℝ ∞ F z ∧ ‖iteratedFDeriv ℝ n F z‖ ≤ K * F (0,0) := by
  let b := a/32
  let W := ball (0:Phys × Phys) (a/8)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨η,hρ⟩ := PhysicalBoundary.small_green_smear hb
  let ρ := η.profile
  let k (p : Phys × Phys) := ρ p.1*ρ p.2
  have kC : ContDiff ℝ ∞ k := (hρ.smooth.comp contDiff_fst).mul (hρ.smooth.comp contDiff_snd)
  have kc : HasCompactSupport k := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 b)
    intro t ht
    have n₁ : ρ t.1 ≠ 0 := fun h => ht (by simp [k,h])
    have n₂ : ρ t.2 ≠ 0 := fun h => ht (by simp [k,h])
    exact mem_closedBall_zero_iff.mpr (max_le (mem_ball_zero_iff.mp (hρ.support_ball n₁)).le
      (mem_ball_zero_iff.mp (hρ.support_ball n₂)).le)
  let L := ContinuousLinearMap.mul ℝ ℝ
  obtain ⟨K,hK,db⟩ := convolution_derivative_bound n L kC kc
  obtain ⟨H,hH,cmp⟩ := exists_radial_reproduction_harnack ha
  have hH' : 0 ≤ H := by linarith
  refine ⟨K*((μ₂).real W*(H*H)),by positivity,?_⟩
  intro F hFm h₁ h₂
  let f := W.indicator F
  let B := H*H*F (0,0)
  let maj := W.indicator (fun _ => B)
  have h0 : ‖(0:Phys)‖<a := by simpa using ha
  have h0' : ‖(0:Phys)‖≤a/8 := by simp; positivity
  have cmp0 (z : Phys × Phys) (mem : z ∈ W) : ‖F z‖ ≤ B := by
    have hnorm := mem_ball_zero_iff.mp mem
    have hx := (norm_fst_le z).trans_lt hnorm
    have hy := (norm_snd_le z).trans_lt hnorm
    have hy' : ‖z.2‖<a := by linarith
    have hx' : ‖z.1‖<a := by linarith
    rw [Real.norm_of_nonneg ((h₁ _ hy').nonneg _ hx')]
    calc F z ≤ H*F (0,z.2) := cmp _ (h₁ _ hy') _ _ hx.le h0'
         _ ≤ H*(H*F (0,0)) := mul_le_mul_of_nonneg_left (cmp _ (h₂ _ h0) _ _ hy.le h0') hH'
         _ = B := by dsimp only [B];ring
  have pts (z : Phys × Phys) : ‖f z‖ ≤ maj z := by
    by_cases mem : z ∈ W
    · simpa only [f,maj,indicator_of_mem mem] using cmp0 z mem
    · simp [f,maj,mem]
  have im : Integrable maj μ₂ := (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_ne_top)
  have ifn : Integrable f μ₂ := im.mono' hFm.aestronglyMeasurable (ae_of_all _ pts)
  have imass : (∫ t, ‖f t‖ ∂μ₂) ≤ (μ₂).real W*B := by
    have h := integral_mono ifn.norm im pts
    rwa [show (∫ z, maj z ∂μ₂) = (μ₂).real W*B from integral_indicator_const B measurableSet_ball] at h
  let U := f ⋆[L,μ₂] k
  have joint (z : Phys × Phys) (hz : ‖z‖<b) : U z = F z := by
    have hx := (norm_fst_le z).trans_lt hz
    have hy := (norm_snd_le z).trans_lt hz
    have near (w u : Phys) (hw : ‖w‖<b) (hn : ρ (w-u)≠0) : ‖u‖<2*b := by
      have hs := mem_ball_zero_iff.mp (hρ.support_ball hn)
      have hsub := norm_sub_le w (w-u)
      rw [sub_sub_cancel] at hsub
      linarith
    have ij := kc.convolutionExists_right L ifn.locallyIntegrable kC.continuous z
    change (∫ t, L (f t) (k (z-t)) ∂μ₂) = _
    rw [integral_prod _ ij]
    have row (u : Phys) : (∫ t : Phys, L (f (u,t)) (k (z-(u,t)))) = ρ (z.1-u)*F (u,z.2) := by
      by_cases he : ρ (z.1-u)=0
      · simp [k,L,he]
      · have hu := near _ _ hx he
        have eq (t : Phys) : L (f (u,t)) (k (z-(u,t))) = ρ (z.1-u)*(ρ (z.2-t)*F (u,t)) := by
          by_cases hs : ρ (z.2-t)=0
          · simp [L,k,hs]
          · have ht := near _ _ hy hs
            have inside : (u,t) ∈ W := mem_ball_zero_iff.mpr (max_lt (by dsimp [b] at hu; linarith) (by dsimp [b] at ht;linarith))
            change f (u,t)*(ρ (z.1-u)*ρ (z.2-t)) = _
            rw [show f (u,t)=F (u,t) from indicator_of_mem inside _]
            ring
        simp only [eq, integral_const_mul]
        rw [radial_centered_integral (h₂ u (by dsimp [b] at hu; linarith)) hρ (by dsimp [b] at *;linarith : ‖z.2‖+b<a)]
    simp only [row]
    exact radial_centered_integral (h₁ z.2 (by dsimp [b] at hy;linarith)) hρ (by dsimp [b] at hx ⊢;linarith)
  intro z hz
  have eq : U =ᶠ[𝓝 z] F := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact joint w (mem_ball_zero_iff.mp hw)
  have sm : ContDiff ℝ ∞ U := kc.contDiff_convolution_right L ifn.locallyIntegrable kC
  refine ⟨sm.contDiffAt.congr_of_eventuallyEq eq.symm,?_⟩
  rw [← (eq.iteratedFDeriv ℝ n).eq_of_nhds]
  calc ‖iteratedFDeriv ℝ n U z‖ ≤ K*(∫ t, ‖f t‖ ∂μ₂) := db f ifn z
       _ ≤ K*((μ₂).real W*B) := mul_le_mul_of_nonneg_left imass hK
       _ = _ := by dsimp only [B];ring

end ThermalCrystals.Ground
