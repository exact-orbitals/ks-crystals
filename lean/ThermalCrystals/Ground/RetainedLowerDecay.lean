module

public import ThermalCrystals.Ground.RetainedPointwiseAxis

/-! # The decay of the lower modes and of their odd parts

A solution of the equation with two Coulomb poles that vanishes at `X = 0` and has a small right
side is small: the lower modes are `o(T³)` and their odd parts are `o(T⁴)`. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology
namespace ThermalCrystals.Ground.RetainedSequence
open Interacting Transport AxisBootstrap

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}

/-- The function `f`, or its odd part in the second tag if `odd` is true, times the exponential
factors `e^(-κ_d ‖X‖ - ζ ‖y‖)`. -/
def lowerPart (U : RetainedSequence M c) (d : ℕ) (odd : Bool) (f : Chart d → ℂ)
    (z : Chart d) : ℂ :=
  Real.exp (-(twoHoleKappa (centreCharge M c) d * ‖z.1‖ +
    centreCharge M U.nucleus * ‖z.2‖)) •
    (if odd then (f z - f (z.1,-z.2))/2 else f z)

namespace RetainedChart

variable {U : RetainedSequence M c} (P : U.RetainedChart)

/-- The limits of the pairings of the lower modes, in the column space and in the form space, are
`o(T)`, and their odd parts are `o(T²)`. -/
theorem lowerPart_small (d : ℕ) (hd : d ≤ U.q) (a : Fin (2*d+1)) (τ : TestIndex)
    {f : Chart d → ℂ} (hf : f = P.value d a τ ∨ f = P.energy d a τ)
    (odd : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (0 : Chart d), ‖U.lowerPart d odd f z‖ ≤
      ε * radius z^((if odd then 4 else 3 : ℝ)-2) := by
  have rates := P.lower_source_rates d hd a τ hf
  have gauge (z : Chart d) (w : ℂ) :
      ‖Real.exp (-(twoHoleKappa (centreCharge M c) d * ‖z.1‖ +
        centreCharge M U.nucleus * ‖z.2‖)) • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    have := centreCharge_nonneg M c
    have := centreCharge_nonneg M U.nucleus
    unfold twoHoleKappa
    positivity
  cases odd
  · filter_upwards [rates.1.def hε, ball_mem_nhds (0 : Chart d) zero_lt_one] with z hz hsmall
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ (3/2 : ℝ))] at hz
    have pow := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg z)
      (mem_ball_zero_iff.mp hsmall).le (by norm_num : (0:ℝ) ≤ 3-2)
      (by norm_num : (3:ℝ)-2 ≤ 3/2)
    exact (gauge z _).trans (hz.trans (mul_le_mul_of_nonneg_left
      (pow.trans (Real.rpow_le_rpow (norm_nonneg _) (norm_le_radius z) (by norm_num))) hε.le))
  · filter_upwards [rates.2.def hε] with z hz
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ (2:ℝ))] at hz
    have half (w : ℂ) : ‖w/2‖ ≤ ‖w‖ := by
      rw [norm_div]
      exact div_le_self (norm_nonneg _) (by norm_num)
    have pow : ‖z‖^(2:ℝ) ≤ radius z^((4:ℝ)-2) := by
      rw [show (4:ℝ)-2 = 2 by norm_num]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_radius z) (by norm_num)
    exact (gauge z _).trans ((half _).trans (hz.trans (mul_le_mul_of_nonneg_left pow hε.le)))

/-- If the source of the equation of a lower mode, apart from the form term, is `o(T)`, then the
mode is `o(T³)`; if the source of the odd part is `o(T²)`, then the odd part is `o(T⁴)`. -/
theorem lower_decay (d : ℕ) (hd : d ≤ U.q) (a : Fin (2*d+1)) (τ : TestIndex)
    (odd : Bool) {T : ℝ} (hT : 0 < T) (g : Chart d → ℂ) :
    let b : ℝ := if odd then 4 else 3
    let v := U.lowerPart d odd (P.value d a τ)
    let e := U.lowerPart d odd (P.energy d a τ)
    let F := combinedSource (centreCharge M c) (centreCharge M U.nucleus) v (g-e) 0
    WeakPoissonOn (ball 0 T) v F → IntegrableOn F (ball 0 T) →
    (∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball 0 r),
      ‖g z‖ ≤ ε * radius z^(b-2)) →
    v =o[𝓝 0] fun z => radius z^b := by
  intro b v e F eqn hi hg
  have hb : 2 ≤ b := by cases odd <;> norm_num [b]
  have hc : Continuous v := by
    have hv := P.value_continuous d (by omega) a τ
    show Continuous fun z => U.lowerPart d odd (P.value d a τ) z
    cases odd <;> simp only [lowerPart, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have hr : TagRadialOn v (closedBall 0 T) := by
    intro x x' y _ he
    have h := P.value_radial d (by omega) a τ
    simp only [v, lowerPart, he, h x x' y (mem_univ _) he, h x x' (-y) (mem_univ _) he]
  have axis (y : Phys) : Tendsto (fun t : ℝ => (t^b)⁻¹ • v (0,t • y))
      (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    have lim : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 (0 : Phys)) := by
      have cont : Continuous (fun t : ℝ => t • y) := by fun_prop
      simpa using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [lim.eventually (ball_mem_nhds _ P.r_pos)] with t ht
    have hn : -(t • y) ∈ ball (0 : Phys) P.r := by
      rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
    simp [v, lowerPart, P.value_axis d hd a τ _ ht, P.value_axis d hd a τ _ hn]
  have small : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball 0 r),
      ‖(g-e) z‖ ≤ ε * radius z^(b-2) := by
    intro ε hε
    obtain ⟨r,hr,cap⟩ := hg (ε/2) (half_pos hε)
    obtain ⟨s,hs,form⟩ := Metric.eventually_nhds_iff_ball.mp
      (P.lowerPart_small d hd a τ (Or.inr rfl) odd (ε/2) (half_pos hε))
    refine ⟨min r s,lt_min hr hs,?_⟩
    have sub : ball (0 : Chart d) (min r s) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub cap,
      ae_restrict_mem measurableSet_ball] with z hz h
    have he : ‖e z‖ ≤ ε/2 * radius z^(b-2) := form z (ball_subset_ball (min_le_right _ _) h)
    exact ((norm_sub_le _ _).trans (add_le_add hz he)).trans_eq (by ring)
  have hz : ∃ r > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) r),
      ‖(0 : ℂ)‖ ≤ 0*radius z^b*poles z := ⟨T,hT,by simp⟩
  exact (axis_rescaling_criterion (pax := fun _ => 0) (g := g-e) (W := 0)
    (Z := centreCharge M c) (ζ := centreCharge M U.nucleus)
    hT hb hc.continuousOn hr eqn hi small le_rfl hz axis).2 (fun _ => rfl)

end RetainedChart
end ThermalCrystals.Ground.RetainedSequence
