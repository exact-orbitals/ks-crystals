import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterKinetic
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroPunctures

/-! # Pass the bounded X drift through the first receiver test -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open TopZero
open private pair_left from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroPunctures
open private radial_slot_mem from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroForcing
open private liftCoefficient_extension from ThermalCrystals.Ground.LiftRegularityPuncture
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
open private letter_neg from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterKinetic
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys

private theorem letter_lp_test (z : H) (F : Column n H) :
    ∃ L : Column n ℝ →L[ℝ] ℝ, ∀ (s : Space n → ℝ) (ms : MemLp s 2 volume),
      L (jetColumn s) = inner ℝ (probe ms F) z := by
  let T := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).lpPairing (volume : Measure (Space n)) 2 2
  refine ⟨(innerSLFlip ℝ z).comp (T.flip F), ?_⟩
  intro s ms
  rw [show jetColumn s = ms.toLp s by simp [jetColumn,ms]]
  rfl

set_option maxHeartbeats 850000 in
private theorem letter_weight (hn : 2 < n) (κ : ℝ) (i : Fin n)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    {D : Phys → ℝ} (sd : Continuous D) (cd : HasCompactSupport D)
    {f : Z → ℂ} (mf : MemLp f 2 volume) (d : Column n H) (z : H)
    (test : ∀ (g : Space n → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ tsupport φ →
        (pair g (-D) f).re = inner ℝ (∫ x, g x • d x) z) :
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    (pair φ (-D) (fun r => liftDriftComponent κ i r.1 • f r)).re =
      inner ℝ (probe b (x_component hn κ i d)) z := by
  intro b
  let F := fun r : Z => liftDriftComponent κ i r.1 • f r
  let q := x_component hn κ i d
  have eq : ⇑q =ᵐ[volume] fun x => liftDriftComponent κ i x • d x := by
    let h := liftDriftComponent_memLp_top hn κ i
    have act := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).coeFn_holder (r := 2) (h.toLp _) d
    filter_upwards [act,h.coeFn_toLp] with x hx hc
    exact hx.trans (congrArg (fun c : ℝ => c • d x) hc)
  obtain ⟨s,sub,_,lim,_⟩ := punctured_test_approximation hn φ sx cx
  obtain ⟨L,hL⟩ := letter_lp_test z q
  have left : Tendsto (fun j => -Complex.reCLM (pair (s j) D F))
      atTop (𝓝 (-Complex.reCLM (pair φ D F))) :=
    ((Complex.reCLM.continuous.tendsto _).comp
      (pair_left sx.continuous cx sd cd (s := fun j => ⇑(s j)) (fun j => (s j).continuous)
        (fun j => (s j).hasCompactSupport) lim (radial_slot_mem measurable_fst mf κ i))).neg
  have right : Tendsto (fun j => L (jetColumn (⇑(s j)))) atTop (𝓝 (L (jetColumn φ))) :=
    (L.continuous.tendsto _).comp lim
  rw [letter_neg,Complex.neg_re,← hL φ b]
  refine tendsto_nhds_unique_of_eventuallyEq left right (Eventually.of_forall ?_)
  intro j
  let p := s j
  obtain ⟨c,sc,_,agree⟩ := liftCoefficient_extension
    (fun x hx => liftDriftComponent_smooth κ i hx) p.hasCompactSupport (sub j).2
  have slot (x : Space n) : p x * c x = p x * liftDriftComponent κ i x := by
    by_cases h : x ∈ tsupport (⇑p)
    · rw [(agree x h).eq_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]
  have same : pair (⇑p * c) D f = pair (⇑p) D F := by
    unfold pair
    apply integral_congr_ae
    filter_upwards with r
    change (p r.1 * c r.1 * D r.2) • f r =
      (p r.1 * D r.2) • liftDriftComponent κ i r.1 • f r
    rw [slot,smul_smul,mul_right_comm]
  have ms : MemLp (⇑p) 2 volume := p.continuous.memLp_of_hasCompactSupport p.hasCompactSupport
  have hit : (∫ x, (⇑p * c) x • d x) = probe ms q := by
    rw [probe_apply]
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [Pi.mul_apply,hx,slot,smul_smul]
  have law := test (⇑p * c) (p.contDiff.mul sc) p.hasCompactSupport.mul_right
    (tsupport_mul_subset_left.trans (sub j).1)
  rw [letter_neg,Complex.neg_re,same,hit,← hL (⇑p) ms] at law
  exact law

set_option maxHeartbeats 1000000 in
/-- Act on the measured weak derivative DX of the padded [k] row.
Pass to the axis only in L² after the receiver derivative is moved.
There is no differentiated X coefficient in the bound. -/
theorem m1_letter_x_drift (hn : 2 < n) (κ : ℝ) (i : Fin n)
    {U : Z → ℂ} {dx : Fin n → Z → ℂ} {dy : Fin 3 → Z → ℂ}
    (wx : HasMixedWeakGradientX U dx) (wy : HasMixedWeakGradientY U dy)
    (mx : MemLp (dx i) 2 volume) (k : Fin 3) (mk : MemLp (dy k) 2 volume)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    («ω» : Cutoff 3) {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ)
    (V : Column n (Column 3 H)) (DX : Fin n → Column n (Column 3 H))
    (weak : HasHilbertWeakGradientN V (fun i => DX i))
    (a : H) (z : Column 3 H) (rep : ⇑z =ᵐ[volume] fun y => ψ y • a)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (V x y) a = (dy k (x,y)).re) :
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    (pair φ (-yTestDerivative k (⇑«ω» * ψ)) (fun r => liftDriftComponent κ i r.1 • dx i r)).re =
      inner ℝ (probe b ((tagCutMap «ω»).compLpL 2 volume (x_component hn κ i (DX i)))) z := by
  intro b
  let J := ContinuousLinearMap.id ℝ (Column 3 H)
  have val : J.compLpL 2 volume V = V := Lp.ext (J.coeFn_compLpL V)
  let w := energyOf J V DX (by rw [val]; exact weak)
  have grad : energyGradient J i w = DX i := gradient_rowsOf V DX i
  have hit : energyValue J w = V := val
  have sym : (tagCutMap (H := H) «ω»).toLinearMap.IsSymmetric :=
    fun u v => cutColumn_symmetric «ω» u v
  rw [probe_fiber,tagCutMap_apply,cutColumn_symmetric]
  refine letter_weight hn κ i sx cx (yTestDerivative_smooth k («ω».contDiff.mul sy)).continuous
    ((show HasCompactSupport (⇑«ω» * ψ) from cy.mul_left).fderiv_apply ℝ (yAxis k)) mx
    (DX i) (cutColumn «ω» z) ?_
  intro g sg cg sub
  have law := m1_letter_x wx wy k mk i sg cg «ω» sy cy V a z rep
    (read.mono fun _ hx => hx.mono fun _ h ix iy => h (sub ix) iy)
    J (tagCutMap «ω») sym w (by rw [hit])
  rw [grad] at law
  exact law

end ThermalCrystals.Ground.LiftRegularity
