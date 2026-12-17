import ThermalCrystals.Ground.ShortPhysicalB
import ThermalCrystals.Ground.ShortPhysicalLift
import ThermalCrystals.Ground.TheoremJBSourceFieldSphere
import ThermalCrystals.Ground.TwoHoleReceiverStatement

/-! Combine the degree-zero lift with the entire complementary angular tail
at the same physical mask on each sufficiently large cell. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Angular integral of the norm of the difference at two receiver points.
The same masked column is evaluated on both sides at each direction. -/
def sphereDiff (s : ℝ) (j : ℕ) (z : PartialWaveSpace T.q × (Phys × Phys)) : ℝ≥0∞ :=
  let E := T.seq.ensemble j
  let mask := E.twoHolePhysicalSmoothMask c R (2*s)
  let F := E.twoHoleChartColumn (T.two j) c R
  ∫⁻ ω : sphere (0 : Phys) 1,
    ‖mask (F (‖z.1‖ • (ω : Phys),z.2.1)) - mask (F (‖z.1‖ • (ω : Phys),z.2.2))‖ₑ ∂sphMeasure

/-- The high-degree sphere tail and degree-zero jet give both mass and pairwise receiver
control with a common cap on the same chart and the same late cells. -/
theorem sphere_supply (hTL : twoHole_receiver_statement)
    (holder : mixed_pointValue_holder_statement.{0}) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {t : ℝ}, GreenSmear t η.profile → t ≤ a →
    ∀ {L : ℝ}, 0 < L → L ≤ a → ∀ {φ : ℕ → ℕ}, StrictMono φ → T.liftEnergy s L φ →
    ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop,
      (∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
        T.sphereMass s (φ n) z ≤ ENNReal.ofReal D) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : PartialWaveSpace T.q × (Phys × Phys)) L),
        T.sphereDiff s (φ n) z ≤ ENNReal.ofReal (D * Real.sqrt ‖z.2.1 - z.2.2‖) := by
  obtain ⟨δ₀,hδ₀,scale⟩ :=
    hTL M c T.p T.r T.r T.pair 0 (1/4) (by norm_num) (by norm_num)
  refine ⟨4*δ₀,by positivity,?_⟩
  intro s hs small
  obtain ⟨u,hu,_,v,hv,_,_,_,N,C,hC,cells⟩ := scale (s/4) (by positivity) (by linarith)
  obtain ⟨A,hA,field⟩ := field_sphere_bounds holder v hv
  refine ⟨min 1 (min (u/2) (v/2)),by positivity,?_⟩
  intro η t hη ht L _ hL φ mono lift
  obtain ⟨B,jets⟩ := lift 0 (Nat.zero_le _) 0
  obtain ⟨one,fit⟩ := le_min_iff.mp hL
  obtain ⟨left,right⟩ := le_min_iff.mp fit
  let D : ℝ → ℝ := fun r => (C * r ^ (((0 : ℕ) : ℝ) + 1 - 1/4)) ^ 2
  have hD : Measurable D := by
    unfold D
    fun_prop
  have cap (r : ℝ) (hr : 0 ≤ r) (cut : r ≤ 1) : Real.sqrt (D r) ≤ C := by
    unfold D
    rw [Real.sqrt_sq (mul_nonneg hC (Real.rpow_nonneg hr _))]
    exact mul_le_of_le_one_right hC (Real.rpow_le_one hr cut (by norm_num))
  have factor : 1 ≤ 3 + 2 * M.charge T.p.1 := by linarith [M.charge_pos T.p.1]
  have pos := zero_le_one.trans factor
  refine ⟨A * (|B| * (3 + 2 * M.charge T.p.1) + C),
    mul_nonneg hA (add_nonneg (mul_nonneg (abs_nonneg _) pos) hC),?_⟩
  filter_upwards [jets,mono.tendsto_atTop.eventually
    (T.seq.size_tendsto.eventually_ge_atTop N)] with n hj late
  let E := T.seq.ensemble (φ n)
  let F := E.twoHoleChartColumn (T.two (φ n)) c R
  let mask := E.twoHolePhysicalSmoothMask c R (2*s)
  obtain ⟨_,_,_,Jt,htail,energy⟩ :=
    cells _ late (T.seq.size_pos (φ n)) E (T.two (φ n))
  have eq : E.twoHolePhysicalSmoothMask c R (8 * (s/4)) = mask := by
    unfold mask
    rw [show 8 * (s/4) = 2*s by ring]
  have tail : ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 u),
      (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 v),
        Jt x [] y = mask (F (x,y) - partialWave 0 (fun x' => F (x',y)) x)) ∧
      IsHilbertSobolevJetOn (ball (0 : Phys) v) 2 (Jt x) := by
    filter_upwards [htail] with x hx
    refine ⟨?_,hx.2⟩
    filter_upwards [hx.1] with y hy
    simpa only [eq,GroundCell.twoHoleAngularTail,zero_add,Finset.sum_range_one,F] using hy
  obtain ⟨J,jet,size,_,base⟩ := hj.2
  have lower : IsMixedSobolevJet 2 2 J := by
    exact ⟨fun w p hw hp => jet.memLp w p (hw.trans (by decide)) hp,
      fun w p hw hp => jet.weakX w p (hw.trans_le (by decide)) hp,
      fun w p hw hp => jet.weakY w p (hw.trans (by decide)) hp⟩
  have norm : mixedJetNormSq J 2 2 ≤ B^2 := by
    refine le_trans ?_ size
    unfold mixedJetNormSq
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by decide))
      fun i _ _ => Finset.sum_nonneg fun k _ => mixedJetIntegral_nonneg J i k [] []
  have root : Real.sqrt (mixedJetNormSq J 2 2) ≤ |B| :=
    by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt norm
  have hk : 0 ≤ twoHoleKappa Z 0 :=
    div_nonneg (centreCharge_nonneg M c) (by positivity)
  obtain ⟨mass,diff⟩ := field (T.TestColumn (φ n)) F
    (E.twoHoleChartColumn_stronglyMeasurable (T.two (φ n)) c R)
    mask (twoHoleKappa Z 0) (M.charge T.p.1) L L u hk (M.charge_pos T.p.1).le
    J lower base Jt D hD tail energy (2*T.q+2)
  constructor
  · rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [mass] with z hz mem
    have hx := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp mem)
    have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem)
    refine (hz hx (hx.le.trans left) hy (hy.trans_le right)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add
      (root.trans (le_mul_of_one_le_right (abs_nonneg _) factor))
      (cap ‖z.1‖ (norm_nonneg _) (hx.le.trans one))) hA
  · rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [diff] with z hz mem
    have hx := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp mem)
    have hyz := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem)
    have hy := (norm_fst_le z.2).trans_lt hyz
    have hy' := (norm_snd_le z.2).trans_lt hyz
    refine (hz hx (hx.le.trans left) hy hy' (hy.trans_le right) (hy'.trans_le right)
      (hy.le.trans one) (hy'.le.trans one)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right root pos)
        (cap ‖z.1‖ (norm_nonneg _) (hx.le.trans one))) hA) (Real.sqrt_nonneg _)

end ThermalCrystals.Ground.CFinalGDRetained
