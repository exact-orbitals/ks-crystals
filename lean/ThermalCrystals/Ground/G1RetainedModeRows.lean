import ThermalCrystals.Ground.MixedRetainedMode
import ThermalCrystals.Ground.G1BandKineticRows
import ThermalCrystals.Ground.G1FirstLiftModeReadout
import ThermalCrystals.Ground.G1RungTwoWeightedRows
import ThermalCrystals.Ground.TheoremJSecondTraceMask

/-! # Field and square-field mode jets at the retained G1 observation -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine AxisBootstrap

/-- The pre-cell cap covers all degrees, components and W1 weights.
Use any common padded ball strictly inside the indicated radii. -/
theorem g1_retained_mode_rows_at (m : ℕ) (Z : ℝ) {rB sB b C ε : ℝ}
    (hb : 0 < b) (hr : b < min rB 1 / 4) (hs : b < sB)
    (hC : 0 ≤ C) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) {hn : 2 ≤ M.q*l^3} {c R : Phys} {ζ σ o ρ Csh : ℝ}
      {η : NeutralSmear}, GreenSmear ρ η.profile →
    TwoHoleTailCell M c R Z ζ m (m+1) 1 (ε/2) σ rB sB o η ρ Csh C l hl E hn →
    ∀ (k : ℕ), k ≤ 3 → ∀ {δ : ℝ}, 8*σ/(2:ℝ)^(k+1) = δ →
    ∀ d ≤ m, ∀ (a : Fin (2*d+1)) (w : TwoHoleWeightW1),
      let F := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .field
      let W := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) w
      let J := E.twoHolePhysicalSmoothMask c R δ
      ∃ U, G1RetainedModeJet (d := d) b D
        (fun z => J (W (F (E.twoHoleLiftedMode hn c R Z ζ d a z)))) U := by
  classical
  let r := min rB 1
  have pr : 0 < r := by change b < r/4 at hr; linarith
  have rb : r ≤ rB := min_le_left _ _
  have r1 : r ≤ 1 := min_le_right _ _
  have bb : b < rB := by change b < r/4 at hr; linarith
  let I := Fin (m+1)
  choose B hB run using fun i : I => g1_band_kinetic_rows i.val (twoHoleKappa Z i.val)
    pr hb hr hs he he' (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC)
  let D := ∑ i, B i
  refine ⟨D,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro Λ M l hl E hn c R ζ σ o ρ Csh η hη cell k hk δ width d hd a w F W J
  let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
  let i : I := ⟨d,Nat.lt_succ_of_le hd⟩
  obtain ⟨u,base,jet,mass,chain⟩ := @g1_physical_T2_band_holds Λ M c R Z ζ m (m+1) 1
    (ε/2) σ rB sB o η ρ Csh C l hl E hn cell hC le_rfl d hd k hk w
  let H := fun j : ℕ => u (List.replicate j .dilation)
  obtain ⟨U,hU,cost,read⟩ := run i K a H (by
    intro t ht htr O Y μ
    have htrB : t ≤ rB/2 := htr.trans (div_le_div_of_nonneg_right rb (by norm_num))
    have ht1 : t ≤ 1 := by linarith only [htr,r1]
    have sub : O ⊆ ball (0 : Phys) rB := fun x hx =>
      mem_ball_zero_iff.mpr (hx.2.trans_le (by linarith only [htrB]))
    refine ⟨ae_mono (Measure.restrict_mono_set volume sub) (jet [] (by simp)),?_⟩
    intro v hv
    constructor
    · intro j hj
      change j ≤ d+1 at hj
      exact mass (List.replicate j .dilation) v (by rw [List.length_replicate]; omega)
        hv t ht htrB ht1
    · intro j hj
      change j < d+1 at hj
      simp only [H, List.replicate_succ]
      exact chain (List.replicate j .dilation) v .dilation (by rw [List.length_replicate]; omega)
        hv t ht htrB)
  have hcap : B i ≤ D := Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ i)
  refine ⟨U,hU,cost.trans (pow_le_pow_left₀ (hB i) hcap 2),?_⟩
  let T := J.comp (W.comp F)
  have mask : E.twoHoleDepthSmoothMask c R σ (k+1) = J := by
    exact congrArg (E.twoHolePhysicalSmoothMask c R) width
  have raw : H 0 [] =ᵐ[volume.restrict (ball (0 : Phys × Phys) b)]
      fun z => T (E.g1GaugedBand hn c R ζ d z) := by
    filter_upwards [ae_restrict_of_ae base,ae_restrict_mem measurableSet_ball] with z h hz
    have hx := mem_ball_zero_iff.mpr (((norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)).trans bb)
    have hy := mem_ball_zero_iff.mpr (((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)).trans hs)
    let v := E.g1GaugedBand hn c R ζ d z
    have pay := (E.g1_rungTwo_weight_transfer η hη c R Z ζ (o+ρ) δ w _ (BddSymbol.const 1) v).1
    simp only [spectatorMul'_const,Complex.ofReal_one,one_smul,ContinuousLinearMap.id_apply] at pay
    have comm := (E.g1_rungTwo_weight_transfer η hη c R Z ζ (o+ρ) δ w _ (BddSymbol.const 1) (F v)).2
    have e := h hx hy
    change u [] [] z = E.twoHoleDepthSmoothMask c R σ (k+1)
      (E.twoHoleWeightMul η c R Z ζ (o+ρ) (1+w.exponents.1) w.exponents.2 v) at e
    rw [mask] at e
    exact e.trans (pay.trans comm.symm)
  have pos : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), 0 < ‖z.1‖ := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae
      (p := fun z : PartialWaveSpace d × Phys => 0 < ‖z.1‖)
      (measurableSet_lt measurable_const (measurable_norm.comp measurable_fst))).2 ?_
    filter_upwards [(volume : Measure (PartialWaveSpace d)).ae_ne (0 : PartialWaveSpace d)] with X hX
    exact Filter.Eventually.of_forall fun _ => norm_pos_iff.mpr hX
  filter_upwards [read,degreeLift_congr_ae_ball (d := d) a raw,ae_restrict_of_ae pos] with z hz eq hp
  exact hz.trans ((congrArg (fun v : K => Real.exp (twoHoleKappa Z d * ‖z.1‖) • v) eq).trans
    (E.g1_gaugedBand_degreeLift_eq_mode hn c R Z ζ d a T z hp))

/-- The retained choice uses depth one of the tail at δ/4. -/
theorem g1_retained_mode_rows (m : ℕ) (Z : ℝ) {rB sB b C ε : ℝ}
    (hb : 0 < b) (hr : b < min rB 1 / 4) (hs : b < sB)
    (hC : 0 ≤ C) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) {hn : 2 ≤ M.q*l^3} {c R : Phys} {ζ δ o ρ Csh : ℝ}
      {η : NeutralSmear}, GreenSmear ρ η.profile →
    TwoHoleTailCell M c R Z ζ m (m+1) 1 (ε/2) (δ/4) rB sB o η ρ Csh C l hl E hn →
    ∀ d ≤ m, ∀ (a : Fin (2*d+1)) (w : TwoHoleWeightW1),
      let F := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .field
      let W := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) w
      let J := E.twoHolePhysicalSmoothMask c R δ
      ∃ U, G1RetainedModeJet (d := d) b D
        (fun z => J (W (F (E.twoHoleLiftedMode hn c R Z ζ d a z)))) U := by
  obtain ⟨D, hD, rows⟩ := g1_retained_mode_rows_at m Z hb hr hs hC he he'
  refine ⟨D, hD, ?_⟩
  intro Λ M l hl E hn c R ζ δ o ρ Csh η hη cell
  exact rows E hη cell 0 (by decide) (δ := δ) (by ring)

end ThermalCrystals.Ground
