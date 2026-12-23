module

public import ThermalCrystals.Ground.SupercellGreenHessian
public import ThermalCrystals.Ground.LowerAxis
public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.SecondTraceJets

/-! # The second trace of the two-tag column

The second trace of the column at the degree `d` is `e^(-ζ‖y‖)` times the value on the axis of the
lifted mode, read behind a mask. Every coarser weighted mask of it is `e^(-ζ‖y‖)` times the value on
the axis of the jet of the mode behind that mask (`mask_secondTrace`). -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
  {hn : 2 ≤ M.q * l ^ 3} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {c R : Phys} {w C' : ℝ} {Q : Γ.TagForm hn g c R w C'}
  {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile} {r_obs δ : ℝ}

/-- **The weighted masks of the second trace.** -/
theorem mask_secondTrace (hδ : 0 < δ) {p q : ℝ} {i m : ℕ} (him : i + 1 ≤ m) {d : ℕ}
    {a : Fin (2 * d + 1)} {r C C₁ : ℝ} (hr : 0 < r) {mode source form mode' source' form'}
    (J : Γ.LiftedModeJets hn g c R Q
      (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 0 m)) d a r C mode source form)
    (J' : Γ.LiftedModeJets hn g c R Q
      (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ p q i)) d a r C₁ mode' source'
        form') {y : Phys} (hy : ‖y‖ < r) :
    symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ p q i)
        (Γ.twoHoleSecondTrace hn c R (centreCharge M c) (centreCharge M R) ((8 * δ) / (2 : ℝ) ^ m)
          d a y) =
      Real.exp (-centreCharge M R * ‖y‖) • mixedPointValue mode' 0 y := by
  obtain ⟨_, _, regular⟩ := mixed_pointValue.{0} (2 * d + 3) 3 (d + 4) 2 (by omega) (by norm_num)
  obtain ⟨cont, ae, -⟩ := regular _ mode J.mode_jet
  rw [Γ.twoHoleSecondTrace_eq_of_continuous hn c R _ _ _ d a cont hr (by
    filter_upwards [J.mode_eq, ae] with z h h' h₁ h₂
    exact (tagWeightedMask_zero Γ η hη c R r_obs δ m _).symm.trans ((h h₁ h₂).symm.trans h'.symm)) hy,
    map_smul]
  refine congrArg _ ((mixedPointValue_clm (by omega) (by norm_num) J.mode_jet _ 0 y).symm.trans ?_)
  refine mixedPointValue_eq_on (a := d + 4) (b := 2) (a' := d + 4) (b' := 2) (by omega)
    (by norm_num) (by omega) (by norm_num) (J.mode_jet.map_clm _) J'.mode_jet (L := r) le_rfl le_rfl
    ?_ (0, y) (mem_ball_zero_iff.mpr (max_lt (by rwa [norm_zero]) hy))
  filter_upwards [J.mode_eq, J'.mode_eq] with z h h' h₁ h₂
  rw [h h₁ h₂, h' h₁ h₂, tagWeightedMask_zero_eq, Γ.tagWeightedMask_absorb η hη c R r_obs δ hδ p q him]

end GroundCell

/-! ## The norming vector -/

section Gradient

variable {K K' : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup K']
  [NormedSpace ℂ K'] (k : ℕ) (b : Fin (2 * k + 1)) (h : Fin 3 → ℝ)

/-- The combination of the values `v_a` that gives the coefficient `b` of `∑_j h_j ∂_j` of the
harmonic polynomial `∑_a Y_{k+1,a} v_a`. -/
def gradientSum (v : Fin (2 * (k + 1) + 1) → K) : K :=
  ∑ j, (h j : ℂ) • ∑ a, (harmonicGradCoeff k a b j : ℂ) • v a

/-- A bounded linear map commutes with `gradientSum`. -/
theorem map_gradientSum (T : K →L[ℂ] K') (v : Fin (2 * (k + 1) + 1) → K) :
    T (gradientSum k b h v) = gradientSum k b h fun a => T (v a) := by
  simp only [gradientSum, map_sum, map_smul]

/-- A bound of `gradientSum` in terms of a bound of the coefficients. -/
theorem exists_gradientSum_bound (H : ℝ) (hH : 0 ≤ H) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] (h : Fin 3 → ℝ), (∀ j, |h j| ≤ H) →
      ∀ (v : Fin (2 * (k + 1) + 1) → K) {B : ℝ}, 0 ≤ B → (∀ a, ‖v a‖ ≤ B) →
        ‖gradientSum k b h v‖ ≤ C * B := by
  refine ⟨∑ j, H * ∑ a, |harmonicGradCoeff k a b j|, by positivity, ?_⟩
  intro K _ _ h hh v B hB hv
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc, Finset.sum_mul]
  refine mul_le_mul (hh j) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_))
    (norm_nonneg _) hH
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hv a) (abs_nonneg _)

end Gradient

/-- The Hessian of the pair potential at the two centres is bounded in all large cells. -/
theorem exists_pairHessian_bound (Λ : Lattice) {c R : Phys} (ne : c ≠ R) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) {M : NeutralMotif Λ} (Γ : GroundCell M l hl)
      (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (i j : Fin 3),
        |Γ.twoHolePairHessian g c R i j| ≤ H := by
  obtain ⟨A, limit, eq⟩ := pairHessian_limit Λ c R ne
  set A₀ := cartesianHessian (fun z => ‖z‖⁻¹) (c - R)
  have near : ∀ᶠ l in Filter.atTop, ∀ i j, |A l i j| ≤ |A₀ i j| + 1 := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have h : Filter.Tendsto (fun l => |A l i j|) Filter.atTop (nhds |A₀ i j|) :=
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp limit i) j)).abs
    exact (h.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (near.and eq)
  refine ⟨∑ i, ∑ j, (|A₀ i j| + 1), by positivity, L, fun l hl' hl M Γ g i j => ?_⟩
  rw [← (hL l hl').2 hl Γ g i j]
  refine ((hL l hl').1 i j).trans ?_
  refine (Finset.single_le_sum (f := fun j => |A₀ i j| + 1) (fun j _ => by positivity)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, (|A₀ i j| + 1)) (fun i _ => by positivity)
    (Finset.mem_univ i)

end ThermalCrystals.Ground
