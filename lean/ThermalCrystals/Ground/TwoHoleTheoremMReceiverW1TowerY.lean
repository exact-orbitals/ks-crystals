import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerX
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterVarying

/-! # Receiver energy and the chart term of the sharp pair -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open TopZero
open private pair_part from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroAdjoint
open private mixedWeakY_swap from ThermalCrystals.Ground.TwoHoleLogShellTrace
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private source_probe_second from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeSource
open private letter_grad from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterVarying
open private seed_kinetic_axis from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedKinetic
open private chart_apply from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Chart

variable {n p : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space n × Phys
local notation "part" => twoHoleTheoremM_part

set_option maxHeartbeats 900000 in
private theorem paired_axis (j k i : Fin 3)
    {U : Z → ℂ} {dy : Fin 3 → Z → ℂ} (mu : MemLp U 2 volume) (wy : HasMixedWeakGradientY U dy)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ) (b : MemLp φ 2 volume)
    {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ)
    {Y : List (Fin n) → List (Fin 3) → Z → H} (measured : IsMixedSobolevJet p 2 Y) (a : H)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport ψ → inner ℝ (Y [] [] (x,y)) a = (U (x,y)).re) :
    let τ := yTestDerivative k (yTestDerivative j ψ)
    (pair (part i τ) φ (fun r => dy i r.swap)).re =
      -inner ℝ (yProbe (yTestDerivative i (yTestDerivative i ψ))
        (probe (H := Column 3 H) b (topZeroSlices (Y [] [j,k])))) a := by
  intro τ
  let D := yTestDerivative i (yTestDerivative i τ)
  have st := yTestDerivative_smooth k (yTestDerivative_smooth j sy)
  have ct : HasCompactSupport τ := (cy.fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k)
  have sd : ContDiff ℝ ∞ D := yTestDerivative_smooth i (yTestDerivative_smooth i st)
  have cd : HasCompactSupport D := (ct.fderiv_apply ℝ (yAxis i)).fderiv_apply ℝ (yAxis i)
  have sub : tsupport D ⊆ tsupport ψ := (tsupport_fderiv_apply_subset ℝ (yAxis i)).trans
    ((tsupport_fderiv_apply_subset ℝ (yAxis i)).trans
      ((tsupport_fderiv_apply_subset ℝ (yAxis k)).trans (tsupport_fderiv_apply_subset ℝ (yAxis j))))
  have move : pair D φ (fun r => U r.swap) = -pair (part i τ) φ (fun r => dy i r.swap) :=
    pair_part (yTestDerivative_smooth i st) (ct.fderiv_apply ℝ (yAxis i)) sx cx (mixedWeakY_swap wy) i
  have step : yProbe D (probe (H := Column 3 H) b (topZeroSlices (Y [] []))) =
      yProbe (yTestDerivative i (yTestDerivative i ψ)) (probe (H := Column 3 H) b (topZeroSlices (Y [] [j,k]))) := by
    unfold D τ
    rw [yTestDerivative_reorder i k j sy,yTestDerivative_reorder i k j (yTestDerivative_smooth i sy)]
    exact (source_probe_second measured sx cx b (yTestDerivative_smooth i (yTestDerivative_smooth i sy))
      ((cy.fderiv_apply ℝ (yAxis i)).fderiv_apply ℝ (yAxis i)) j k).symm
  have bulk : inner ℝ (yProbe D (probe (H := Column 3 H) b (topZeroSlices (Y [] [])))) a =
      (pair D φ (fun r => U r.swap)).re := by
    refine topZero_contract_pair sd.continuous cd sx.continuous cx (topZeroSlices (Y [] [])) a
      (fun r => U r.swap) (pair_integrable sd.continuous cd sx.continuous cx (swap_lp mu)) ?_
    filter_upwards [read,topZeroSlices_ae (measured.memLp [] [] (by simp) (by simp))] with x hx ex
    filter_upwards [hx,ex] with y hy ey
    intro iy ix
    rw [ey]
    exact hy ix (sub iy)
  rw [← step,bulk,move,Complex.neg_re,neg_neg]

set_option maxHeartbeats 1450000 in
/-- Read the y part on the actual varying graph. Only the kinetic
pairing splits its two gates. The zeroth form keeps the full squared
test, and the chart correction acts on the test with a positive sign. -/
theorem m1_tower_pair_y (j k : Fin 3) (ξ : Cutoff n) («ω» : Cutoff 3)
    (I : Q →L[ℝ] H) (inj : Function.Injective I) (R : E ≃L[ℝ] energyGraph 3 I)
    (B₀ : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (form : ∀ u v : E, inner ℝ u v = secondTagVaryingPair I B₀ (R u) (R v))
    (A : E →L[ℝ] E) (B : Q →L[ℝ] Q) (P : H →L[ℝ] H) (act : I.comp B = P.comp I)
    {U : Z → ℂ} {dy : Fin 3 → Z → ℂ} (mu : MemLp U 2 volume) (wy : HasMixedWeakGradientY U dy)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (flat : ∀ x ∈ tsupport φ, ξ x = 1)
    {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ) (θ : Q)
    {Y : List (Fin n) → List (Fin 3) → Z → H} (measured : IsMixedSobolevJet p 2 Y)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (Y [] [] (x,y)) (P (I θ)) = (U (x,y)).re) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let K := P.compLpL 2 (volume : Measure Phys)
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    let z := R.symm (yGraphTest I ψ sy cy θ)
    let h := cutColumn ξ (topZeroSlices (Y [] [j,k]))
    let τ := yTestDerivative k (yTestDerivative j (⇑«ω» * ψ))
    J.comp A = K.comp J → K.toLinearMap.IsSymmetric →
    ∀ w : energyGraph n J, K.compLpL 2 volume (energyValue J w) = m1_box ξ «ω» (Y [] [j,k]) →
      let u := probe b (energyTransverse J w)
      inner ℝ u (A (A z)) =
        inner ℝ (secondTagFormAction B₀ (energyTransverse I (R u))) (energyTransverse I (R (A (A z)))) +
        ((1/2:ℝ) * ∑ i, (pair (part i τ) φ (fun r => dy i r.swap)).re) +
        inner ℝ (probe b h) (m1ChartTest I «ω» (R (A z))) := by
  intro J K b z h τ cmp sym w val u
  let v := probe (H := Column 3 H) b (topZeroSlices (Y [] [j,k]))
  have cut (f : Column n (Column 3 H)) : probe b (cutColumn ξ f) = probe b f := by
    rw [probe_apply,probe_apply]
    apply integral_congr_ae
    filter_upwards [cutColumn_ae ξ f] with x e
    by_cases hx : x ∈ tsupport φ
    · rw [e,flat x hx,one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]
  have test : R (A z) = yGraphTest I ψ sy cy (B θ) := by
    apply energyValue_injective I inj
    apply Lp.ext
    have eq : I (B θ) = P (I θ) := DFunLike.congr_fun act θ
    have rep := yGraphTest_value I ψ sy cy (B θ)
    rw [eq] at rep
    exact (m1_flux_test I R A P «ω» sy cy θ cmp).1.trans rep.symm
  have match₀ : energyValue I (R (A u)) = cutColumn «ω» v := by
    have e : J u = probe b (energyValue J w) := (probe_fiber J b (energyTransverse J w)).symm
    change J (A u) = _
    rw [show J (A u) = K (J u) from DFunLike.congr_fun cmp u,e,← probe_fiber K,
      val,m1_box,cut,probe_fiber,tagCutMap_apply]
  have move (r : E) (i : Fin 3) : K (energyGradient I i (R r)) = energyGradient I i (R (A r)) :=
    letter_grad I P I (R r) (R (A r)) (DFunLike.congr_fun cmp r).symm i
  have kin (i : Fin 3) :
      (1/2:ℝ) * inner ℝ (energyGradient I i (R u)) (energyGradient I i (R (A (A z)))) =
      (1/2:ℝ) * (pair (part i τ) φ (fun r => dy i r.swap)).re +
        inner ℝ v (cutColumn (cutDeriv i «ω») (energyGradient I i (R (A z))) +
          (1/2:ℝ) • cutColumn (cutDeriv i (cutDeriv i «ω»)) (energyValue I (R (A z)))) := by
    have eq : I (B θ) = P (I θ) := DFunLike.congr_fun act θ
    have axis := paired_axis (ψ := ⇑«ω» * ψ) j k i mu wy sx cx b («ω».contDiff.mul sy) cy.mul_left measured
      (P (I θ)) (read.mono fun _ hx => hx.mono fun _ hy ix iy => hy ix (tsupport_mul_subset_left iy))
    have transfer (r s : Column 3 H) : inner ℝ r (K s) = inner ℝ (K r) s := (sym r s).symm
    rw [← move (A z) i,transfer,move u i,test,axis,mul_neg,← neg_mul,← eq]
    exact seed_kinetic_axis I inj (R (A u)) v «ω» match₀ i sy cy (B θ)
  have hv : probe b h = v := cut _
  have chart : inner ℝ (probe b h) (m1ChartTest I «ω» (R (A z))) =
      ∑ i, inner ℝ v (cutColumn (cutDeriv i «ω») (energyGradient I i (R (A z))) +
        (1/2:ℝ) • cutColumn (cutDeriv i (cutDeriv i «ω»)) (energyValue I (R (A z)))) :=
    (congrArg₂ (fun r s : Column 3 H => inner ℝ r s) hv (chart_apply I «ω» (R (A z)))).trans
      (inner_sum Finset.univ _ v)
  have sum : (1/2:ℝ) * ∑ i, inner ℝ (energyGradient I i (R u)) (energyGradient I i (R (A (A z)))) =
      (1/2:ℝ) * ∑ i, (pair (part i τ) φ (fun r => dy i r.swap)).re +
        inner ℝ (probe b h) (m1ChartTest I «ω» (R (A z))) :=
    (Finset.mul_sum _ _ _).trans ((Finset.sum_congr rfl fun i _ => kin i).trans
      (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm chart.symm)))
  exact (form u (A (A z))).trans ((congrArg (fun r : ℝ => inner ℝ (secondTagFormAction B₀
    (energyTransverse I (R u))) (energyTransverse I (R (A (A z)))) + r) sum).trans (add_assoc _ _ _).symm)

end ThermalCrystals.Ground.LiftRegularity
