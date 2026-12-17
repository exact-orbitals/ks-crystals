import ThermalCrystals.Ground.TheoremJTestedEqLiftPolar
import ThermalCrystals.Ground.G1RungTwoUpperLog
import ThermalCrystals.Ground.G1RungTwoCutLog
import ThermalCrystals.Ground.G1RungTwoSignedAssembly
import ThermalCrystals.Ground.G2TopLogProjection
import ThermalCrystals.Ground.TwoHoleShellRatesRadialCutoff

/-! # Mixed kinetic rows for a single retained angular band -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open ColumnEngine

/-- Project the dilation chain directly. The second input to signed
assembly is zero. Negating the result removes the source sign built
into the logarithmic lift. The same cutoff works for all harmonics. -/
theorem g1_band_kinetic_rows (d : ℕ) (κ : ℝ) {r s b ε A : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hbr : b < r/4) (hbs : b < s)
    (he : 0 < ε) (hs : ε < 1/2) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K] (a : Fin (2*d+1))
      (H : ℕ → List (Fin 3) → Phys × Phys → K),
    (∀ t : ℝ, 0 < t → t ≤ r/2 →
      let O := g1RungTwoAnnulus t
      let Y := ball (0 : Phys) s
      let μ := (volume : Measure (Phys × Phys)).restrict (O ×ˢ Y)
      (∀ᵐ x ∂(volume : Measure Phys).restrict O,
        IsHilbertSobolevJetOn Y 2 (fun v y => H 0 v (x,y))) ∧
      ∀ v : List (Fin 3), v.length ≤ 2 →
        (∀ i ≤ d+1, MemLp (H i v) 2 μ ∧
          t ^ (-(3 : ℝ)) * (∫ z, ‖H i v z‖^2 ∂μ) ≤ (A*t^((d:ℝ)-ε/2))^2) ∧
        ∀ i < d+1, ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
          ConormalGenerator.dilation.WeakDerivativeOn O
            (fun x => H i v (x,y)) (fun x => H (i+1) v (x,y))) →
    ∃ J : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → K,
      IsMixedSobolevJet (d+1) 2 J ∧ mixedJetNormSq J (d+1) 2 ≤ D^2 ∧
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)).restrict (ball 0 b),
        J [] [] z = Real.exp (κ * ‖z.1‖) • AxisBootstrap.degreeLift d a (H 0 []) z) := by
  classical
  obtain ⟨u,hu,hur⟩ := exists_between hbr
  obtain ⟨v,hv,hvs⟩ := exists_between hbs
  let θ := ShellRates.radialCutoff (n := 3) hb hv
  let Y := ball (0 : Phys) s
  have hY : MeasurableSet Y := measurableSet_ball
  choose P hP project using fun j : ℕ => g2_top_joint_log_cost d j κ 1 hr
  let Q := ∑ j ∈ Finset.range (d+2), P j
  obtain ⟨D,hD,assemble⟩ := g1_rungTwo_signed_assembly d (show 0 < r/4 by positivity)
    (half_lt_self he) he.le hs (ShellRates.radialCutoff_contDiff (n := 2*d+3) hb hu)
    (ShellRates.radialCutoff_hasCompactSupport hb hu)
    ((ShellRates.radialCutoff_tsupport hb hu).trans (closedBall_subset_ball hur))
    (fun t => ShellRates.radialBump hb hu (t^2)) (fun _ => rfl)
    (ShellRates.radialCutoff_contDiff (n := 3) hb hv) (ShellRates.radialCutoff_hasCompactSupport hb hv)
    hY ((ShellRates.radialCutoff_tsupport hb hv).trans (closedBall_subset_ball hvs)) (Q*A) 0
  refine ⟨D,hD,?_⟩
  intro K _ _ _ _ a H rows
  letI : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  let V := fun i w x y => g1LogLiftTower d a κ (fun _ => 1) 1 (fun q z => H q w (z,y)) i x
  have cost : G1LocalShellCost d (r/4) (ε/2) (Q*A) Y V := by
    intro t ht htR j hj w hw
    have htr : t ≤ r/2 := by linarith only [htR]
    obtain ⟨hm,hbound⟩ := project j K a Y hY (fun i => H i w) t A (-(ε/2)) ht htr hA
      (fun i hi => by
        simpa only [sub_eq_add_neg, g1RungTwoAnnulus, Y] using ((rows t ht htr).2 w hw).1 i (hi.trans hj))
    have hle : P j ≤ Q := Finset.single_le_sum (f := P) (fun i _ => hP i)
      (Finset.mem_range.mpr (by omega))
    exact ⟨hm,hbound.trans (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (hP j) hA) (Real.rpow_nonneg ht.le _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hA)
        (Real.rpow_nonneg ht.le _)) 2)⟩
  obtain ⟨bottom,logs⟩ := g1_rungTwo_upper_log (s := s) d hr a κ H (by
    intro t ht htr O Y' μ
    refine ⟨(rows t ht htr).1,?_⟩
    intro w hw i hi
    obtain ⟨mass,weak⟩ := (rows t ht htr).2 w hw
    exact ⟨(mass i hi.le).1,(mass (i+1) hi).1,weak i hi⟩)
  let O : ℕ → List (Fin 3) → ℝ → Phys → K := fun _ _ _ _ => 0
  have zeroCost : G1LocalShellCost d (r/4) (ε/2) 0 Y O := by
    intro t ht htr j hj w hw S F
    exact ⟨MemLp.zero',by simp [F,O]⟩
  have zeroJet : IsHilbertSobolevJetOn Y 2 (fun _ : List (Fin 3) => fun _ => (0 : K)) := by
    refine ⟨fun _ _ => MemLp.zero',?_⟩
    intro w hw φ hd hc hφ x
    simp
  have radial := g1_rungTwo_cut_log (k := d) (L := Real.log (2*(r/4))) θ hY V O logs (by
    intro w hw
    refine Filter.Eventually.of_forall fun _ => ⟨fun _ _ => locallyIntegrableOn_zero,?_⟩
    intro i hi φ hd hc hφ
    simp [O])
  obtain ⟨J,jet,cap,_,read⟩ := assemble K V O cost zeroCost
    (bottom.mono fun _ h => ⟨h,zeroJet⟩) radial
  let N := -(ContinuousLinearMap.id ℝ K)
  refine ⟨fun i w z => N (J i w z),jet.map_clm N,?_,?_⟩
  · have hn : ‖N‖ ≤ 1 := by
      unfold N
      rw [norm_neg]
      exact ContinuousLinearMap.norm_id_le
    exact (mixedJetNormSq_map_clm_le jet N).trans
      ((mul_le_of_le_one_left (mixedJetNormSq_nonneg _ _ _)
        (pow_le_one₀ (norm_nonneg _) hn)).trans cap)
  have pos : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), 0 < ‖z.1‖ := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae
      (p := fun z : PartialWaveSpace d × Phys => 0 < ‖z.1‖)
      (measurableSet_lt measurable_const (measurable_norm.comp measurable_fst))).2 ?_
    filter_upwards [(volume : Measure (PartialWaveSpace d)).ae_ne (0 : PartialWaveSpace d)] with X hX
    exact Filter.Eventually.of_forall fun _ => norm_pos_iff.mpr hX
  filter_upwards [ae_restrict_of_ae read,ae_restrict_of_ae pos,
    ae_restrict_mem measurableSet_ball] with z h hp hz
  have hx := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have eq := h (mem_ball_zero_iff.mpr (hx.trans hbr)) (mem_ball_zero_iff.mpr (hy.trans hbs))
    (ShellRates.radialCutoff_eq_one hb hu hx.le) (ShellRates.radialCutoff_eq_one hb hv hy.le)
  change -(J [] [] z) = _
  rw [eq,show O 0 [] (Real.log ‖z.1‖) z.2 = 0 from rfl,add_zero]
  refine (congrArg (fun v : K => -v) (g1LogLiftTower_zero d a κ (fun _ => 1)
    (fun _ => 1) (fun i => H i []) z hp)).trans ?_
  simp only [g1CutoffLift,one_mul,mul_one,neg_smul,neg_neg,AxisBootstrap.degreeLift]

end ThermalCrystals.Ground
