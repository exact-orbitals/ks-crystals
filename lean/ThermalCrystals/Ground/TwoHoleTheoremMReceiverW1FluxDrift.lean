import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxPair
import ThermalCrystals.Ground.LiftProbeCut

/-! # Read the distributional radial term on the original product chart -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private flux_product_integral from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxPair

attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem flux_coeff (ζ : ℝ) (t : Fin 3) :
    MemLp (fun z : Space n × Phys => liftDriftComponent ζ t z.2) ∞ volume := by
  rw [Measure.volume_eq_prod]
  obtain ⟨C,_,bound⟩ := liftDriftComponent_derivative_bound ζ t []
  have bd : ∀ᵐ y : Phys ∂volume, ‖liftDriftComponent ζ t y‖ ≤ C :=
    (volume.ae_ne (0 : Phys)).mono fun y hy => by simpa [hardyCartesianDerivative] using bound y hy
  exact memLp_top_of_bound ((liftDriftComponent_memLp_top (n := 3) (by decide) ζ t).aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd) C (Measure.quasiMeasurePreserving_snd.ae bd)

private theorem flux_radial (ζ : ℝ) (t : Fin 3)
    {f : Space n × Phys → H} (mf : MemLp f 2 volume)
    {φ : Space n → ℝ} (hφ : Continuous φ) (cφ : HasCompactSupport φ)
    {D : Phys → ℝ} (hd : Continuous D) (cd : HasCompactSupport D) :
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    yProbe D (fun y => liftDriftComponent ζ t y • probe (H := Column 3 H) b (topZeroSlices f) y) =
      ∫ z : Space n × Phys, (φ z.1 * D z.2) • liftDriftComponent ζ t z.2 • f z := by
  intro b
  let G := fun z : Space n × Phys => liftDriftComponent ζ t z.2 • f z
  have mg : MemLp G 2 volume := (flux_coeff ζ t).smul mf
  let L := secondTagDriftMap (H := H) ζ t []
  have val (v : Column 3 H) :
      ⇑(L v) =ᵐ[volume] fun y => liftDriftComponent ζ t y • v y := by
    simpa only [List.length_nil, pow_zero, mul_one, hardyCartesianDerivative] using
      secondTagDriftMap_ae ζ t [] v
  have eq : L.compLpL 2 volume (topZeroSlices f) = topZeroSlices G := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (topZeroSlices f),topZeroSlices_ae mf,topZeroSlices_ae mg]
      with x e a g
    rw [e]
    apply Lp.ext
    refine EventuallyEq.trans ?_ g.symm
    filter_upwards [val (topZeroSlices f x),a] with y h r
    exact h.trans (congrArg (fun z => liftDriftComponent ζ t y • z) r)
  have pf : probe (H := Column 3 H) b (topZeroSlices G) = L (probe (H := Column 3 H) b (topZeroSlices f)) :=
    (congrArg (probe (H := Column 3 H) b) eq).symm.trans (probe_fiber L b (topZeroSlices f))
  refine Eq.trans ?_ ((congrArg (fun w : Column 3 H => yProbe D ⇑w) pf).symm.trans
    (flux_product_integral mg hφ cφ hd cd))
  apply integral_congr_ae
  filter_upwards [val (probe (H := Column 3 H) b (topZeroSlices f))] with y e
  exact congrArg (fun z => D y • z) e.symm

/-- A common X plateau removes the outer X cutoff in the scalar
distribution. Only the value match from m1_drift_rows enters, without
any price or higher X derivative of the kinetic graph. -/
theorem m1_flux_drift (ζ : ℝ) (j k : Fin 3) (χ : Cutoff n)
    {V : Fin 3 → Space n × Phys → H} (mv : ∀ t, MemLp (V t) 2 volume)
    (u : Fin 3 → Column n (energyGraph 3 (ContinuousLinearMap.id ℝ H)))
    (read : ∀ t, (energyValue (n := 3) (ContinuousLinearMap.id ℝ H)).compLpL 2 volume (u t) =
      cutColumn χ (topZeroSlices (V t)))
    {φ : Space n → ℝ} (hφ : Continuous φ) (cφ : HasCompactSupport φ)
    (one : ∀ x ∈ tsupport φ, χ x = 1)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (a : H) :
    let Id := ContinuousLinearMap.id ℝ H
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    let D := yTestDerivative k (yTestDerivative j ψ)
    let d := ∑ t, (m1DriftStep Id ζ t k).compLpL 2 volume (u t)
    inner ℝ (probe b d) (energyGradient Id j (yGraphTest Id ψ hs hc a)) =
      -∑ t, inner ℝ (∫ z : Space n × Phys, (φ z.1 * D z.2) • liftDriftComponent ζ t z.2 • V t z) a := by
  intro Id b D d
  have hd : ContDiff ℝ ∞ D := yTestDerivative_smooth k (yTestDerivative_smooth j hs)
  have cd : HasCompactSupport D := (hc.fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k)
  have val (t : Fin 3) : energyValue (n := 3) Id (probe b (u t)) =
      probe (H := Column 3 H) b (topZeroSlices (V t)) :=
    (probe_fiber (energyValue (n := 3) Id) b (u t)).symm.trans
      ((congrArg (probe (H := Column 3 H) b) (read t)).trans (probe_cutColumn_of_one χ b one _))
  have hsum : probe b d = ∑ t, probe b ((m1DriftStep Id ζ t k).compLpL 2 volume (u t)) :=
    map_sum (probe b) _ _
  refine (congrArg (fun w => inner ℝ w (energyGradient Id j (yGraphTest Id ψ hs hc a))) hsum).trans
    ((sum_inner _ _ _).trans ((Finset.sum_congr rfl fun t _ => ?_).trans (Finset.sum_neg_distrib _)))
  refine (congrArg (fun w => inner ℝ w (energyGradient Id j (yGraphTest Id ψ hs hc a)))
    (probe_fiber (m1DriftStep Id ζ t k) b (u t))).trans
    ((m1_drift_test Id ζ t j k (probe b (u t)) ψ hs hc a).symm.trans ?_)
  exact (congrArg (fun w : Column 3 H => -inner ℝ (yProbe D (fun y => liftDriftComponent ζ t y • w y)) a)
    (val t)).trans (congrArg (fun z => -inner ℝ z a) (flux_radial ζ t (mv t) hφ cφ hd.continuous cd))

end ThermalCrystals.Ground.LiftRegularity
