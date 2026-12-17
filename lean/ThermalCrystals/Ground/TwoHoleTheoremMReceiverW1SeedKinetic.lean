import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Flux
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Chart

/-! # Transfer the receiver kinetic energy with only the localized graph -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
open private derivative_pair from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Drift
open private cut_test from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Flux
open private chart_apply from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Chart
open private scalar_mem from ThermalCrystals.Ground.PhysicalSecondTagSourceHardy
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem seed_test_gradient (I : Q →L[ℝ] H) (i : Fin 3)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    energyGradient I i (yGraphTest I ψ hs hc θ) =
      energyValue I (yGraphTest I (yTestDerivative i ψ)
        (yTestDerivative_smooth i hs) (hc.fderiv_apply ℝ (yAxis i)) θ) := by
  have e : energyGradient I i (yGraphTest I ψ hs hc θ) =
      jetColumn (fun y => yTestDerivative i ψ y • I θ) :=
    gradient_rowsOf (jetColumn (fun y => ψ y • θ))
      (fun j => jetColumn (fun y => yTestDerivative j ψ y • I θ)) i
  rw [e]
  apply Lp.ext
  exact (jetColumn_ae (scalar_mem (yTestDerivative_smooth i hs).continuous
    (hc.fderiv_apply ℝ (yAxis i)) (I θ))).trans (yGraphTest_value I _ _ _ θ).symm

/-- The two first-derivative terms have the same coefficient. -/
private theorem seed_axis_balance {x y a b c : ℝ}
    (green : x = -c) (tested : (a + b) + (b + c) = y) :
    (1/2 : ℝ) * x = -(1/2 : ℝ) * y + (b + (1/2 : ℝ) * a) := by
  rw [green, ← tested]
  ring

/-- Testing the second derivative of the cutoff product gives two equal mixed terms. -/
private theorem seed_tested_product (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (p t q : energyGraph 3 I) (v : Column 3 H) (η : Cutoff 3) (i : Fin 3)
    (ht : energyGradient I i p = energyValue I t)
    (hq : energyGradient I i (cutEnergy I η p) = energyValue I q)
    {y : ℝ} (tested : inner ℝ v (energyGradient I i q) = y) :
    (inner ℝ v (cutColumn (cutDeriv i (cutDeriv i η)) (energyValue I p)) +
      inner ℝ v (cutColumn (cutDeriv i η) (energyValue I t))) +
    (inner ℝ v (cutColumn (cutDeriv i η) (energyValue I t)) +
      inner ℝ v (cutColumn η (energyGradient I i t))) = y := by
  have split : q = cutEnergy I (cutDeriv i η) p + cutEnergy I η t := by
    apply energyValue_injective I inj
    rw [← hq, cutEnergy_gradient, ht, map_add, cutEnergy_value, cutEnergy_value]
  have grad := (congrArg (energyGradient I i) split).trans
    ((map_add (energyGradient I i) _ _).trans (congrArg₂ (· + ·)
      (cutEnergy_gradient I (cutDeriv i η) p i) (cutEnergy_gradient I η t i)))
  simpa only [grad, ht, inner_add_right] using tested

/-- Move the cutoff onto the second derivative after testing the
localized weak gradient. No derivatives of the uncut column are needed. -/
private theorem seed_green (I : Q →L[ℝ] H) (w t : energyGraph 3 I)
    (v : Column 3 H) (η : Cutoff 3) (i : Fin 3) (read : energyValue I w = cutColumn η v) :
    inner ℝ (energyGradient I i w) (energyValue I t) =
      -inner ℝ v (cutColumn η (energyGradient I i t)) := by
  have green := weakColumn_green (energyValue I w) (energyValue I t)
    (fun b => energyGradient I b w) (fun b => energyGradient I b t)
    (energyValue_gradient I w) (energyValue_gradient I t) i
  have move := (congrArg (fun a : Column 3 H => inner ℝ a (energyGradient I i t)) read).trans
    (cutColumn_symmetric η v (energyGradient I i t))
  exact green.trans (congrArg Neg.neg move)

/-- Differentiate the cutoff product twice in direction i. The weak
Green identity moves the derivative of w onto the test derivative t. -/
private theorem seed_graph_axis (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (w p t q : energyGraph 3 I) (v : Column 3 H) (η : Cutoff 3) (i : Fin 3)
    (read : energyValue I w = cutColumn η v)
    (ht : energyGradient I i p = energyValue I t)
    (hq : energyGradient I i (cutEnergy I η p) = energyValue I q)
    {y : ℝ} (tested : inner ℝ v (energyGradient I i q) = y) :
    (1/2 : ℝ) * inner ℝ (energyGradient I i w) (energyGradient I i p) =
      -(1/2 : ℝ) * y +
        inner ℝ v (cutColumn (cutDeriv i η) (energyGradient I i p) +
          (1/2 : ℝ) • cutColumn (cutDeriv i (cutDeriv i η)) (energyValue I p)) := by
  have green := seed_green I w t v η i read
  have tested := seed_tested_product I inj p t q v η i ht hq tested
  rw [ht, inner_add_right, real_inner_smul_right]
  exact seed_axis_balance green tested

private theorem seed_kinetic_axis (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (w : energyGraph 3 I) (v : Column 3 H) (η : Cutoff 3)
    (read : energyValue I w = cutColumn η v) (i : Fin 3)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    let p := yGraphTest I ψ hs hc θ
    (1/2 : ℝ) * inner ℝ (energyGradient I i w) (energyGradient I i p) =
      -(1/2 : ℝ) * inner ℝ (yProbe (yTestDerivative i (yTestDerivative i (⇑η * ψ))) v) (I θ) +
        inner ℝ v (cutColumn (cutDeriv i η) (energyGradient I i p) +
          (1/2 : ℝ) • cutColumn (cutDeriv i (cutDeriv i η)) (energyValue I p)) := by
  intro p
  let t := yGraphTest I (yTestDerivative i ψ) (yTestDerivative_smooth i hs)
    (hc.fderiv_apply ℝ (yAxis i)) θ
  have smooth := yTestDerivative_smooth i (η.contDiff.mul hs)
  have compact := (show HasCompactSupport (⇑η * ψ) from hc.mul_left).fderiv_apply ℝ (yAxis i)
  let q := yGraphTest I (yTestDerivative i (⇑η * ψ)) smooth compact θ
  have hq : energyGradient I i (cutEnergy I η p) = energyValue I q := by
    unfold p
    rw [cut_test I inj η ψ hs hc θ]
    exact seed_test_gradient I i (η.contDiff.mul hs) hc.mul_left θ
  exact seed_graph_axis I inj w p t q v η i read (seed_test_gradient I i hs hc θ) hq
    (derivative_pair I i v (yTestDerivative i (⇑η * ψ)) smooth compact θ)

omit [CompleteSpace Q] in
private theorem seed_probe_edge {O : Set Phys} (u v : Column 3 Q) (g : Fin 3 → Column 3 Q)
    (weak : HasHilbertWeakGradientN u (fun i => g i)) (k : Fin 3)
    (matchv : ∀ᵐ y ∂volume, y ∈ O → g k y = v y)
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (sub : tsupport φ ⊆ O) :
    yProbe (yTestDerivative k φ) u = -yProbe φ v := by
  rw [yProbe_first weak φ hs hc k]
  apply congrArg Neg.neg
  unfold yProbe
  apply integral_congr_ae
  filter_upwards [matchv] with y h
  by_cases m : y ∈ tsupport φ
  · rw [h (sub m)]
  · rw [image_eq_zero_of_notMem_tsupport m,zero_smul,zero_smul]

private theorem seed_probe_twice (I : Q →L[ℝ] H) (j k i : Fin 3)
    (u : List (Fin 3) → Column 3 Q) (g : List (Fin 3) → Fin 3 → Column 3 Q)
    {O : Set Phys} (step : ∀ w : List (Fin 3), w = [] ∨ w = [k] →
      HasHilbertWeakGradientN (u w) (fun e => g w e) ∧
      ∀ e, ∀ᵐ y ∂volume, y ∈ O → g w e y = u (e::w) y)
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (sub : tsupport φ ⊆ O) :
    yProbe (yTestDerivative i (yTestDerivative i φ)) (I.compLpL 2 volume (u [j,k])) =
      I (yProbe (yTestDerivative i (yTestDerivative i (yTestDerivative k (yTestDerivative j φ)))) (u [])) := by
  let p := yTestDerivative i (yTestDerivative i φ)
  have sp := yTestDerivative_smooth i (yTestDerivative_smooth i hs)
  have cp : HasCompactSupport p := (hc.fderiv_apply ℝ (yAxis i)).fderiv_apply ℝ (yAxis i)
  have tp : tsupport p ⊆ O := (tsupport_fderiv_apply_subset ℝ (yAxis i)).trans
    ((tsupport_fderiv_apply_subset ℝ (yAxis i)).trans sub)
  have b : MemLp p 2 volume := sp.continuous.memLp_of_hasCompactSupport cp
  have hit : yProbe p (I.compLpL 2 volume (u [j,k])) = I (yProbe p (u [j,k])) := by
    have e := probe_fiber I b (u [j,k])
    rw [probe_apply,probe_apply] at e
    exact e
  have one := step [] (Or.inl rfl)
  have two := step [k] (Or.inr rfl)
  rw [hit,yTestDerivative_reorder i k j hs,
    yTestDerivative_reorder i k j (yTestDerivative_smooth i hs),
    seed_probe_edge (u []) (u [k]) (g []) one.1 k (one.2 k)
      (yTestDerivative_smooth j sp) (cp.fderiv_apply ℝ (yAxis j))
      ((tsupport_fderiv_apply_subset ℝ (yAxis j)).trans tp),
    seed_probe_edge (u [k]) (u [j,k]) (g [k]) two.1 j (two.2 j) sp cp tp,neg_neg]

omit [CompleteSpace H] in
/-- Sum the axis identities after transferring each scalar probe to the
root. The correction columns pair with the same uncut value. -/
private theorem seed_kinetic_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (t : H) (energy : Fin 3 → ℝ) (pair root : Fin 3 → H)
    (correction : Fin 3 → E) {chart : E} (total : chart = ∑ i, correction i)
    (axis : ∀ i, (1/2 : ℝ) * energy i =
      -(1/2 : ℝ) * inner ℝ (pair i) t + inner ℝ v (correction i))
    (transfer : ∀ i, pair i = root i) :
    (1/2 : ℝ) * ∑ i, energy i =
      -(1/2 : ℝ) * ∑ i, inner ℝ (root i) t + inner ℝ v chart := by
  rw [total, inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (axis i).trans
    (congrArg (fun x : H => -(1/2 : ℝ) * inner ℝ x t + inner ℝ v (correction i)) (transfer i))

/-- A graph only for η times the paired value suffices. Both extra
receiver derivatives stay on smooth tests. The uncut value in the
chart error is required in L² only. -/
theorem m1_seed_y_kinetic (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (j k : Fin 3) (η : Cutoff 3) {O : Set Phys} (sub : tsupport (⇑η) ⊆ O)
    (u : List (Fin 3) → Column 3 Q) (g : List (Fin 3) → Fin 3 → Column 3 Q)
    (step : ∀ w : List (Fin 3), w = [] ∨ w = [k] →
      HasHilbertWeakGradientN (u w) (fun i => g w i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ O → g w i y = u (i::w) y)
    (w : energyGraph 3 I) (read : energyTransverse I w = cutColumn η (u [j,k]))
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    let p := yGraphTest I ψ hs hc θ
    let τ := yTestDerivative k (yTestDerivative j (⇑η * ψ))
    (1/2 : ℝ) * ∑ i, inner ℝ (energyGradient I i w) (energyGradient I i p) =
      -(1/2 : ℝ) * ∑ i, inner ℝ (I (yProbe (yTestDerivative i (yTestDerivative i τ)) (u []))) (I θ) +
      inner ℝ (I.compLpL 2 volume (u [j,k])) (m1ChartTest I η p) := by
  intro p τ
  let v := I.compLpL 2 volume (u [j,k])
  have val : energyValue I w = cutColumn η v :=
    (congrArg (I.compLpL 2 (volume : Measure Phys)) read).trans (cutColumn_compLp I η (u [j,k]))
  let pair : Fin 3 → H := fun i => yProbe (yTestDerivative i (yTestDerivative i (⇑η * ψ))) v
  let root : Fin 3 → H := fun i => I (yProbe (yTestDerivative i (yTestDerivative i τ)) (u []))
  have transfer (i : Fin 3) : pair i = root i :=
    seed_probe_twice I j k i u g step (φ := ⇑η * ψ) (η.contDiff.mul hs) hc.mul_left
      (tsupport_mul_subset_left.trans sub)
  exact seed_kinetic_sum v (I θ)
    (fun i => inner ℝ (energyGradient I i w) (energyGradient I i p)) pair root
    (fun i => cutColumn (cutDeriv i η) (energyGradient I i p) +
      (1/2 : ℝ) • cutColumn (cutDeriv i (cutDeriv i η)) (energyValue I p))
    (chart_apply I η p) (fun i => seed_kinetic_axis I inj w v η val i hs hc θ) transfer

end ThermalCrystals.Ground.LiftRegularity
