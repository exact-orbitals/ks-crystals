import ThermalCrystals.Ground.TwoHolePotentialIncrement

/-! # Smooth electronic multiplication on the common compact exterior -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Convolution Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private greenProjection_openQuotient greenProjection_add from ThermalCrystals.GreenLocalRepresentative
open private green_mean_minus from ThermalCrystals.Ground.TwoHoleRadialMean
open private exterior_shift from ThermalCrystals.Ground.TwoHoleEwaldShift

/-- Remaining configurations in the common two-hole exterior. The compact topology is for
the spectator positions and spins, without the independent ensemble summation index. -/
def twoHoleExteriorSet (n : ℕ) (c R : Cell) (δ : ℝ) : Set (SectorConfig n) :=
  {q | ∀ i, 2*δ ≤ dist c (q i).1 ∧ 2*δ ≤ dist R (q i).1}

theorem isClosed_twoHoleExteriorSet (n : ℕ) (c R : Cell) (δ : ℝ) : IsClosed (twoHoleExteriorSet n c R δ) := by
  change IsClosed {q : SectorConfig n | ∀ i, 2*δ ≤ dist c (q i).1 ∧ 2*δ ≤ dist R (q i).1}
  simp only [ofPred_forall,ofPred_and]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_const.dist (continuous_apply i).fst)).inter
    (isClosed_le continuous_const (continuous_const.dist (continuous_apply i).fst))

instance (n : ℕ) (c R : Cell) (δ : ℝ) : CompactSpace (twoHoleExteriorSet n c R δ) :=
  isCompact_iff_compactSpace.mp (isClosed_twoHoleExteriorSet n c R δ).isCompact

private theorem moving_green {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {Λ : Lattice} (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G) (θ : K → Cell) (hθ : Continuous θ) {a : ℝ} (ha : 0<a)
    (clear : ∀ x : Phys, ‖x‖<a → ∀ q, TorusDistGe (Λ.supercell l hl) a (θ q-greenProjection (Λ.supercell l hl) x)) :
    ∃ F : Phys → C(K,ℝ), ContDiff ℝ ∞ F ∧
      ∀ x : Phys, ‖x‖<a/4 → ∀ q, F x q = g.value (θ q-greenProjection (Λ.supercell l hl) x) := by
  let S := Λ.supercell l hl
  let U := ball (0:Phys) a
  let P (x : Phys) (q : K) := g.value (θ q-greenProjection S x)
  have hc : ContinuousOn (Function.uncurry P) (U ×ˢ univ) :=
    g.continuous.comp (((hθ.comp continuous_snd).sub ((greenProjection_openQuotient S).continuous.comp continuous_fst)).continuousOn)
      (fun p hp => (clear p.1 (mem_ball_zero_iff.mp hp.1) p.2).ne_zero ha)
  let H (x : Phys) := ContinuousMap.mkD (P x) 0
  have hH : ContinuousOn H U := ContinuousMap.continuousOn_mkD_of_uncurry P 0 hc
  have heval (x : Phys) (hx : ‖x‖<a) (q : K) : H x q = P x q := by
    have cont := hc.comp_continuous (Continuous.prodMk_right x) (fun y => ⟨mem_ball_zero_iff.mpr hx,mem_univ y⟩)
    change Continuous (P x) at cont
    rw [show H x = ContinuousMap.mkD (P x) 0 from rfl, ContinuousMap.mkD_of_continuous cont]
    rfl
  let W := closedBall (0:Phys) (a/2)
  let f := W.indicator H
  have iF : Integrable f volume := (integrable_indicator_iff measurableSet_closedBall).2
    ((hH.mono (closedBall_subset_ball (by linarith))).integrableOn_compact (isCompact_closedBall ..))
  obtain ⟨η,hρ⟩ := small_green_smear (show 0 < a/4 by positivity)
  let ρ := η.profile
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := C(K,ℝ))).flip
  let B := f ⋆[L,volume] ρ
  let m := pointShortMass ρ/S.vol
  refine ⟨fun x => B x - ContinuousMap.const K m,
    (hρ.hasCompactSupport'.contDiff_convolution_right L iF.locallyIntegrable hρ.smooth).sub contDiff_const,?_⟩
  intro x hx q
  have eq (t : Phys) : L (f t) (ρ (x-t)) q = ρ (t-x)*P t q := by
    have even : ρ (x-t) = ρ (t-x) := hρ.radial _ _ (norm_sub_rev ..)
    change ρ (x-t)*f t q = _
    rw [even]
    by_cases h : ρ (t-x)=0
    · rw [h,zero_mul,zero_mul]
    · have htx := mem_ball_zero_iff.mp (hρ.support_ball h)
      have hd := norm_add_le (t-x) x
      rw [sub_add_cancel] at hd
      have ht : ‖t‖ < a/2 := by linarith
      rw [show f t = H t from indicator_of_mem (mem_closedBall_zero_iff.mpr ht.le) _, heval t (by linarith)]
  have hb : B x q = ∫ t, ρ (t-x)*P t q := by
    change (∫ t, L (f t) (ρ (x-t))) q = _
    rw [ContinuousMap.integral_apply (hρ.hasCompactSupport'.convolutionExists_right L iF.locallyIntegrable hρ.smooth.continuous x)]
    exact integral_congr_ae (ae_of_all _ eq)
  have em := (green_mean_minus g hG hρ (θ q-greenProjection S x)).2
  rw [integral_twoHoleRadialLaw hρ] at em
  have jt (u : Phys) : P (x+u) q = g.value ((θ q-greenProjection S x)-greenProjection S u) := by
    dsimp only [P];rw [greenProjection_add];congr 1;abel
  have tr := integral_add_left_eq_self (μ := (volume : Measure Phys)) (fun t => ρ (t-x)*P t q) x
  simp only [add_sub_cancel_left,jt] at tr
  have ex := exterior_shift l hl hG g hρ (fun u hu => (show a/4 ≤ a by linarith).trans (clear x (by linarith) q u hu))
  change B x q - m = _
  rw [hb,← tr,em]
  linarith only [ex]

end ThermalCrystals.Ground
