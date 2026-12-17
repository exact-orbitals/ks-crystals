import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterXDrift
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerMatrix

/-! # The X part of the signed twice-tested receiver equation -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open TopZero
open private pair_part from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroAdjoint
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
open private integration_by_parts_x from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroFormTest
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private letter_weight from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterXDrift
open private source_test_pair source_probe_second from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeSource

variable {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "part" => twoHoleTheoremM_part

set_option maxHeartbeats 650000 in
private theorem paired_force (hn : 2 < n) (κ : ℝ)
    {T : List (Fin n) → Space n → H} (jet : IsHilbertSobolevJet 1 T) :
    physicalDriftSource κ (fun _ _ => 0) T [] =
      (-1:ℝ) • (∑ i, x_component hn κ i (jetColumn (T [i]))) + (κ^2/2) • jetColumn (T []) := by
  have zero : jetColumn (fun _ : Space n => (0 : H)) = 0 := by
    apply Lp.ext
    exact (jetColumn_ae (MemLp.zero (ε := H) (μ := volume) (p := 2))).trans (Lp.coeFn_zero H 2 volume).symm
  have hit (i : Fin n) :
      jetColumn (chartCutoffJet (liftDriftComponent κ i) (fun w => T (w++[i])) []) =
        x_component hn κ i (jetColumn (T [i])) := by
    let h := liftDriftComponent_memLp_top hn κ i
    let v := jetColumn (T [i])
    have m := jet.memLp [i] (by simp)
    have act := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).coeFn_holder (r := 2) (h.toLp _) v
    have slot : chartCutoffJet (liftDriftComponent κ i) (fun w => T (w++[i])) [] =
        fun x => liftDriftComponent κ i x • T [i] x := by
      funext x
      rw [chartCutoffJet_nil]
      rfl
    rw [slot]
    apply Lp.ext
    refine (jetColumn_ae (h.smul m)).trans ?_
    filter_upwards [act,h.coeFn_toLp,jetColumn_ae m] with x a b c
    exact ((a.trans (congrArg (fun r : ℝ => r • v x) b)).trans
      (congrArg (fun q : H => liftDriftComponent κ i x • q) c)).symm
  simp only [physicalDriftSource,zero,zero_add,hit]

set_option maxHeartbeats 1050000 in
private theorem paired_kinetic (hn : 2 < n) (κ c : ℝ)
    {U : Z → ℂ} {dx : Fin n → Z → ℂ}
    (wx : HasMixedWeakGradientX U dx) (mx : ∀ i, MemLp (dx i) 2 volume)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    {τ : Phys → ℝ} (st : ContDiff ℝ ∞ τ) (ct : HasCompactSupport τ)
    {T : List (Fin n) → Space n → H} (jet : IsHilbertSobolevJet 1 T) (z : H)
    (mass : ∀ g : Space n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ tsupport φ →
      (pair g τ U).re = inner ℝ (∫ x, g x • jetColumn (T []) x) z) :
    (kinetic κ φ τ U dx).re =
      c * (pair φ τ U).re - inner ℝ (m1ModeKinetic κ c T φ) z := by
  let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
  have grad (i : Fin n) (g : Space n → ℝ) (sg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g)
      (sub : tsupport g ⊆ tsupport φ) :
      (pair g τ (dx i)).re = inner ℝ (∫ x, g x • jetColumn (T [i]) x) z := by
    have law := mass (part i g) (twoHoleTheoremM_part_smooth i sg) (cg.fderiv_apply ℝ _)
      ((twoHoleTheoremM_part_support i g).trans sub)
    have move : pair (part i g) τ U = -pair g τ (dx i) := pair_part sg cg st ct wx i
    have hit : (∫ x, g x • jetColumn (T [i]) x) =
        -(∫ x, part i g x • jetColumn (T []) x) :=
      integration_by_parts_x (jetColumn (T [])) (fun j => jetColumn (T [j]))
        (jetColumn_gradient jet [] (by simp)) g sg cg i
    rw [move,Complex.neg_re] at law
    rw [hit,inner_neg_left,← law,neg_neg]
  have drift (i : Fin n) :
      (pair φ τ (fun r => liftDriftComponent κ i r.1 • dx i r)).re =
        inner ℝ (probe b (x_component hn κ i (jetColumn (T [i])))) z := by
    have e := letter_weight hn κ i sx cx (D := -τ) st.continuous.neg ct.neg (mx i)
      (jetColumn (T [i])) z (by rw [neg_neg]; exact grad i)
    rw [neg_neg] at e
    exact e
  have edge (i : Fin n) :
      (pair (part i φ) τ (dx i)).re = inner ℝ
        (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • T [i] x) z := by
    rw [grad i (part i φ) (twoHoleTheoremM_part_smooth i sx) (cx.fderiv_apply ℝ _)
      (twoHoleTheoremM_part_support i φ)]
    apply congrArg (fun v => inner ℝ v z)
    apply integral_congr_ae
    filter_upwards [jetColumn_ae (jet.memLp [i] (by simp))] with x h
    simp only [twoHoleTheoremM_part,h]
  have val : (pair φ τ U).re = inner ℝ (probe b (jetColumn (T []))) z := by
    rw [probe_apply]
    exact mass φ sx cx (Subset.refl _)
  have raw : (∫ x, φ x • T [] x) = probe b (jetColumn (T [])) := by
    rw [probe_apply]
    apply integral_congr_ae
    filter_upwards [jetColumn_ae (jet.memLp [] (by simp))] with x h
    rw [h]
  rw [m1ModeKinetic,raw,← probe_apply b (physicalDriftSource κ (fun _ _ => 0) T []),
    paired_force hn κ jet]
  simp only [kinetic,Complex.sub_re,Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.re_sum,
    edge,drift,val,map_add,map_smul,map_sum,inner_add_left,inner_sub_left,real_inner_smul_left,
    sum_inner]
  ring

set_option maxHeartbeats 1250000 in
/-- Read the bottom scalar on the compact supports against a single
gated test. The same measured value determines the Laplacian and the
bounded radial drift, including on an X chart containing the origin.
Use c = C + ζ²/2 when moving the shift to the ordinary source. -/
theorem m1_tower_pair_x (hn : 2 < n) (κ c : ℝ) (j k : Fin 3) (ξ : Cutoff n) («ω» : Cutoff 3)
    {U : Z → ℂ} {dx : Fin n → Z → ℂ}
    (mu : MemLp U 2 volume) (wx : HasMixedWeakGradientX U dx) (mx : ∀ i, MemLp (dx i) 2 volume)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (flat : ∀ x ∈ tsupport φ, ξ x = 1)
    {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ)
    {Y : List (Fin n) → List (Fin 3) → Z → H} (measured : IsMixedSobolevJet p 2 Y)
    {T : List (Fin n) → Space n → Column 3 H} (jet : IsHilbertSobolevJet 1 T)
    (match₀ : jetColumn (T []) = m1_box ξ «ω» (Y [] [j,k]))
    (a : H) (z : Column 3 H) (rep : ⇑z =ᵐ[volume] fun y => ψ y • a)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
       x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (Y [] [] (x,y)) a = (U (x,y)).re) :
    let τ := yTestDerivative k (yTestDerivative j (⇑«ω» * ψ))
    (kinetic κ φ τ U dx).re =
      c * (pair φ τ U).re - inner ℝ (m1ModeKinetic κ c T φ) z := by
  intro τ
  have st : ContDiff ℝ ∞ τ := yTestDerivative_smooth k (yTestDerivative_smooth j («ω».contDiff.mul sy))
  have cm : HasCompactSupport (⇑«ω» * ψ) := cy.mul_left
  have ct : HasCompactSupport τ := (cm.fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k)
  have sj : tsupport (yTestDerivative j (⇑«ω» * ψ)) ⊆ tsupport (⇑«ω») :=
    (tsupport_fderiv_apply_subset ℝ (yAxis j)).trans tsupport_mul_subset_left
  have sub : tsupport τ ⊆ tsupport (⇑«ω») := (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans sj
  refine paired_kinetic hn κ c wx mx sx cx st ct jet z ?_
  intro g sg cg sup
  have b : MemLp g 2 volume := sg.continuous.memLp_of_hasCompactSupport cg
  have cut (v : Column n (Column 3 H)) : probe b (cutColumn ξ v) = probe b v := by
    rw [probe_apply,probe_apply]
    apply integral_congr_ae
    filter_upwards [cutColumn_ae ξ v] with x e
    by_cases hx : x ∈ tsupport g
    · rw [e,flat x (sup hx),one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]
  rw [← probe_apply b,match₀,m1_box,cut,probe_fiber,tagCutMap_apply,
    source_test_pair «ω» _ _ sy cy a rep,source_probe_second (ψ := ⇑«ω» * ψ) measured sg cg b («ω».contDiff.mul sy) cm j k]
  rw [← pair_swap g τ U]
  symm
  refine topZero_contract_pair st.continuous ct sg.continuous cg (topZeroSlices (Y [] [])) a
    (fun r => U r.swap) (pair_integrable st.continuous ct sg.continuous cg (swap_lp mu)) ?_
  filter_upwards [read,topZeroSlices_ae (measured.memLp [] [] (by simp) (by simp))] with x hx ex
  filter_upwards [hx,ex] with y hy ey
  intro iy ix
  rw [ey]
  exact hy (sup ix) (sub iy)

end ThermalCrystals.Ground.LiftRegularity
