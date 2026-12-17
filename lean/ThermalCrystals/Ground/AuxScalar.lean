import ThermalCrystals.Ground.AuxGain
import ThermalCrystals.Ground.ShortScalarRow

/-! Bounds on the auxiliary forcing from the tested frozen form. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap
open private flipY flipY_preserves from ThermalCrystals.Ground.AuxGain

/-- A single scalar row gives both the uniform mass bound and the odd gain.
We only compare representatives at the two reflected points, never on the axis. -/
theorem raw_of_tested {d : ℕ} {L : ℝ} {u : ℕ → Chart d → ℂ} (hL : 0 < L)
    (rad : ∀ n, TagRadialOn (u n) (ball 0 L)) (test : TestedForm L u) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ RawBounds L (u ∘ κ) := by
  obtain ⟨κ,hκ,r,rep⟩ := test.row hL rad
  refine ⟨κ,hκ,?_,?_⟩
  · let μ := (volume : Measure (Chart d)).restrict (ball 0 L)
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    let M := eLpNorm (fun _ : Chart d => r.B) 2 μ
    have fin : M ≠ ⊤ := (memLp_const (μ := μ) (p := 2) r.B).eLpNorm_ne_top
    refine ⟨M.toReal,Eventually.of_forall fun n => ?_⟩
    have ct := (r.equi.continuousOn n).mono ball_subset_closedBall
    have cm : AEStronglyMeasurable (u (κ n)) μ :=
      (ct.aestronglyMeasurable measurableSet_ball).congr (rep n)
    have le : eLpNorm (u (κ n)) 2 μ ≤ M := by
      refine eLpNorm_mono_ae_real cm ?_
      filter_upwards [rep n,ae_restrict_mem measurableSet_ball] with z hz mem
      rw [← hz]
      exact r.bound n z (ball_subset_closedBall mem)
    have hf : MemLp (u (κ n)) 2 μ := le.trans_lt fin.lt_top
    refine ⟨hf,?_⟩
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono fin le
  · let ok := fun z : Chart d => ∀ n, r.u n z = u (κ n) z
    have allrep : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z := ae_all_iff.mpr rep
    have full : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z ∧ ok (flipY z) := by
      have h := (ae_restrict_iff' measurableSet_ball).mp allrep
      refine (ae_restrict_iff' measurableSet_ball).mpr ?_
      filter_upwards [h,(flipY_preserves (d := d)).quasiMeasurePreserving.ae h] with z hz hr hz'
      exact ⟨hz hz',hr (by simpa only [flipY,mem_ball_zero_iff,Prod.norm_def,norm_neg] using hz')⟩
    have ht : Tendsto (flipY (d := d)) (𝓝 0) (𝓝 0) := by
      have c : Continuous (flipY (d := d)) := continuous_fst.prodMk continuous_snd.neg
      simpa only [show flipY (0 : Chart d) = 0 from by ext <;> simp [flipY]] using c.tendsto 0
    refine ⟨1,zero_le_one,fun z => ok z ∧ ok (flipY z),full,fun ε hε => ?_⟩
    have ev := r.centred _ (half_pos hε)
    filter_upwards [r.centred 1 one_pos,ev,ht.eventually ev] with z hz hl hr
    intro good δ hδ
    filter_upwards [hz δ hδ,hl _ (half_pos hδ),hr _ (half_pos hδ)] with n hn hp hm
    change ‖u (κ n) z‖ ≤ _ ∧ ‖u (κ n) z - u (κ n) (flipY z)‖ ≤ _
    rw [← good.1 n,← good.2 n]
    constructor
    · refine hn.1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_one) le_rfl)
      rw [Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (theoremJ_fst_le_radius z) (by norm_num)
    · have hmix : ‖‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ)‖ ≤ ‖radius z ^ (2 : ℝ)‖ := by
        rw [Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
        have h := theoremJ_mixed_le_radius z (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num : (0:ℝ) ≤ 1/2)
        rwa [show (3/2:ℝ)+1/2 = 2 by norm_num] at h
      have tr := dist_triangle (r.u n z) (r.u n (z.1,0)) (r.u n (flipY z))
      rw [dist_comm (r.u n (z.1,0)) (r.u n (flipY z))] at tr
      simp only [dist_eq_norm] at tr
      have hr' := hm.2
      refine tr.trans ?_
      simp only [flipY,norm_neg] at hr' ⊢
      linarith only [hp.2,hr',mul_le_mul_of_nonneg_left hmix (half_pos hε).le]

end ThermalCrystals.Ground.JOrigin
