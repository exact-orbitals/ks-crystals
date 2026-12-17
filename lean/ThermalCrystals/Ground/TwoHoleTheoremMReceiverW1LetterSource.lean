import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterRhs
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxDrift
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroXRead

/-! # The first receiver derivative on the actual compact product test -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private source_test_pair from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeSource
open private split_x from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
open private drift_weak from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Drift
open private flux_coeff from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxDrift

variable {n p : ℕ}
section Real
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
attribute [local instance] GraphTransport.graphInner

/-- Move the signed test onto a single weak receiver derivative.
Only the scalar pairing needs to match on the chart. The weak
gradient may be taken after the X probe, including for the drift. -/
theorem m1_letter_scalar_first («ω» : Cutoff 3) (k : Fin 3)
    {φ : Space n → ℝ} (hφ : Continuous φ) (cφ : HasCompactSupport φ)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {f : Space n × Phys → ℂ} (mf : MemLp f 2 volume)
    (U : Column n (Column 3 H)) (a : H) (z : Column 3 H)
    (rep : ⇑z =ᵐ[volume] fun y => ψ y • a)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (U x y) a = (f (x,y)).re)
    {u : Phys → H} {du : Fin 3 → Column 3 H}
    (weak : HasHilbertWeakGradientN u (fun i => du i)) :
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    ⇑(probe b U) =ᵐ[volume] u →
      (TopZero.pair φ (-yTestDerivative k (⇑«ω» * ψ)) f).re =
        inner ℝ (cutColumn «ω» (du k)) z := by
  intro b eq
  let D := yTestDerivative k (⇑«ω» * ψ)
  have cm : HasCompactSupport (⇑«ω» * ψ) := hc.mul_left
  have hd : Continuous D := (yTestDerivative_smooth k («ω».contDiff.mul hs)).continuous
  have cd : HasCompactSupport D := cm.fderiv_apply ℝ (yAxis k)
  have sub : tsupport D ⊆ tsupport (⇑«ω») :=
    (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans tsupport_mul_subset_left
  have raw : inner ℝ (yProbe D ⇑(probe (H := Column 3 H) b U)) a = (TopZero.pair φ D f).re := by
    rw [← TopZero.pair_swap φ D f]
    refine topZero_contract_pair hd cd hφ cφ U a (fun z => f z.swap)
      (TopZero.pair_integrable hd cd hφ cφ (swap_lp mf)) ?_
    filter_upwards [read] with x hx
    filter_upwards [hx] with y hy
    exact fun iy ix => hy ix (sub iy)
  have move : yProbe D ⇑(probe (H := Column 3 H) b U) = -yProbe (⇑«ω» * ψ) (du k) := by
    refine Eq.trans ?_ (yProbe_first weak _ («ω».contDiff.mul hs) cm k)
    apply integral_congr_ae
    filter_upwards [eq] with y hy
    exact congrArg (fun v => D y • v) hy
  have neg : TopZero.pair φ (-D) f = -TopZero.pair φ D f := by
    simp only [TopZero.pair,Pi.neg_apply,mul_neg,neg_smul,integral_neg]
  have stp := source_test_pair «ω» (du k) z hs hc a rep
  exact (congrArg Complex.re neg).trans ((Complex.neg_re _).trans ((congrArg Neg.neg raw.symm).trans
    ((congrArg (fun x => -inner ℝ x a) move).trans ((congrArg Neg.neg (inner_neg_left _ _)).trans
    ((neg_neg _).trans stp.symm)))))

/-- In the y drift term of TopZero.energy the observation is already
inside the field graph. The receiver pole is handled by drift_weak.
The term is positive on the kinetic side of the product identity. -/
theorem m1_letter_drift («ω» : Cutoff 3) (k t : Fin 3) (ζ : ℝ)
    {φ : Space n → ℝ} (hφ : Continuous φ) (cφ : HasCompactSupport φ)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {dy : Space n × Phys → ℂ} (my : MemLp dy 2 volume)
    (W : Column n (energyGraph 3 (ContinuousLinearMap.id ℝ H)))
    (a : H) (z : Column 3 H) (rep : ⇑z =ᵐ[volume] fun y => ψ y • a) :
    let I := ContinuousLinearMap.id ℝ H
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    let β := -yTestDerivative k (⇑«ω» * ψ)
    (∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (energyValue I (W x) y) a = (dy (x,y)).re) →
    (TopZero.pair β φ (fun r => liftDriftComponent ζ t r.1 • dy r.swap)).re =
      inner ℝ (probe b ((tagCutMap «ω»).compLpL 2 volume
        ((m1DriftStep I ζ t k).compLpL 2 volume W))) z := by
  intro I b β read
  let L := secondTagDriftMap (H := H) ζ t []
  let V := L.comp (energyValue (n := 3) I)
  let f := fun r : Space n × Phys => liftDriftComponent ζ t r.2 • dy r
  have mf : MemLp f 2 volume := (flux_coeff ζ t).smul my
  have val (v : energyGraph 3 I) :
      ⇑(V v) =ᵐ[volume] fun y => liftDriftComponent ζ t y • energyValue I v y := by
    have h := secondTagDriftMap_ae ζ t [] (energyValue (n := 3) I v)
    simp only [List.length_nil,pow_zero,mul_one,hardyCartesianDerivative] at h
    exact h
  have pm : probe (H := Column 3 H) b (V.compLpL 2 volume W) = V (probe (H := energyGraph 3 I) b W) :=
    ColumnTransport.probe_map V b W
  have eq : ⇑(probe (H := Column 3 H) b (V.compLpL 2 volume W)) =ᵐ[volume]
      fun y => liftDriftComponent ζ t y • energyValue I (probe (H := energyGraph 3 I) b W) y :=
    (EventuallyEq.of_eq (congrArg (fun w : Column 3 H => (⇑w : Phys → H)) pm)).trans
      (val (probe (H := energyGraph 3 I) b W))
  have hit : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») →
        inner ℝ (V.compLpL 2 volume W x y) a = (f (x,y)).re := by
    filter_upwards [read,V.coeFn_compLpL W] with x hx ex
    filter_upwards [hx,val (W x)] with y hy ey
    intro ix iy
    rw [ex,ey,real_inner_smul_left,hy ix iy]
    change _ = Complex.reCLM (liftDriftComponent ζ t y • dy (x,y))
    rw [map_smul,smul_eq_mul]
    <;> rfl
  have rhs : probe (H := Column 3 H) b ((tagCutMap «ω»).compLpL 2 volume
      ((m1DriftStep I ζ t k).compLpL 2 volume W)) = cutColumn «ω» (m1DriftStep I ζ t k (probe b W)) :=
    (ColumnTransport.probe_map (tagCutMap (H := H) «ω») b _).trans
      ((DFunLike.congr_arg (tagCutMap (H := H) «ω») (ColumnTransport.probe_map (m1DriftStep I ζ t k) b W)).trans
      (tagCutMap_apply «ω» _))
  have main := m1_letter_scalar_first «ω» k hφ cφ hs hc mf (V.compLpL 2 volume W) a z rep hit
    (du := fun j => m1DriftStep I ζ t j (probe b W)) (drift_weak I ζ t (probe b W)) eq
  exact (congrArg Complex.re (TopZero.pair_swap φ β f)).trans
    (main.trans (congrArg (fun x => inner ℝ x z) rhs.symm))

end Real

attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 900000 in
/-- Use m1_letter_gate_pair with the empty-word m1_mode_g1_words
match. Only the field jet is differentiated. Neither observation
of the sharp G1 source needs an extension match off the chart. -/
theorem m1_letter_source («ω» : Cutoff 3) (k : Fin 3)
    {φ : Space n → ℝ} (hφ : Continuous φ) (cφ : HasCompactSupport φ)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {O : Set (Space n × Phys)} (ho : MeasurableSet O)
    (sub : tsupport φ ×ˢ tsupport (⇑«ω») ⊆ O)
    {U : Space n × Phys → H} (mu : MemLp U 2 volume)
    {Y : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 Y)
    (P : H →L[ℂ] H) (matchSrc : (fun r => P (U r)) =ᵐ[volume.restrict O] Y [] [])
    (a v : H) (move : ∀ u, inner ℂ v u = inner ℂ a (P u))
    (z : Column 3 H) (rep : ⇑z =ᵐ[volume] fun y => ψ y • a) :
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    (TopZero.pair φ (-yTestDerivative k (⇑«ω» * ψ)) (fun r => inner ℂ v (U r))).re =
      inner ℝ (probe b ((tagCutMap «ω»).compLpL 2 volume (topZeroSlices (Y [] [k])))) z := by
  intro b
  let Z := fun w => probe (H := Column 3 H) b (topZeroSlices (Y [] w))
  have weak : HasHilbertWeakGradientN ⇑(Z []) (fun i => ⇑(Z [i])) := by
    have eq (w : List (Fin 3)) (hw : w.length ≤ 2) :
        Z w = (probe (H := H) b).compLpL 2 volume (topZeroOuter (Y [] w)) :=
      split_x (jet.memLp [] w (by simp) hw) hφ cφ
    have wf := weakGradient_fiber (probe (H := H) b) (topZeroOuter (Y [] []))
      (fun j => topZeroOuter (Y [] [j]))
      (topZero_outer_weakY (jet.memLp [] [] (by simp) (by simp))
        (fun j => jet.memLp [] [j] (by simp) (by simp))
        (jet.weakY [] [] (by simp) (by simp)))
    have e0 : (⇑(Z []) : Phys → H) = ⇑((probe (H := H) b).compLpL 2 volume (topZeroOuter (Y [] []))) :=
      congrArg (fun w : Column 3 H => (⇑w : Phys → H)) (eq [] (by simp))
    have e1 : (fun i => (⇑(Z [i]) : Phys → H)) =
        fun j => ⇑((probe (H := H) b).compLpL 2 volume (topZeroOuter (Y [] [j]))) :=
      funext fun j => congrArg (fun w : Column 3 H => (⇑w : Phys → H)) (eq [j] (by simp))
    rw [e0, e1]
    exact wf
  have localEq := (ae_restrict_iff' ho).mp matchSrc
  rw [Measure.volume_eq_prod] at localEq
  have rhs : probe (H := Column 3 H) b ((tagCutMap «ω»).compLpL 2 volume (topZeroSlices (Y [] [k]))) =
      cutColumn «ω» (Z [k]) :=
    (ColumnTransport.probe_map (tagCutMap (H := H) «ω») b _).trans (tagCutMap_apply «ω» _)
  refine Eq.trans ?_ (congrArg (fun x => inner ℝ x z) rhs.symm)
  refine m1_letter_scalar_first «ω» k hφ cφ hs hc (f := fun r => inner ℂ v (U r))
    ((innerSL ℂ v).comp_memLp' mu) (topZeroSlices (Y [] [])) a z rep ?_
    (du := fun i => Z [i]) weak (.of_forall fun _ => rfl)
  filter_upwards [Measure.ae_ae_of_ae_prod localEq,
    topZeroSlices_ae (jet.memLp [] [] (by simp) (by simp))] with x hx ex
  filter_upwards [hx,ex] with y hy ey
  intro ix iy
  have e : P (U (x,y)) = Y [] [] (x,y) := hy (sub ⟨ix,iy⟩)
  change inner ℝ (topZeroSlices (Y [] []) x y) a = (inner ℂ v (U (x,y))).re
  rw [ey,move,e,real_inner_comm]
  exact real_inner_eq_re_inner ℂ a _

end ThermalCrystals.Ground.LiftRegularity
