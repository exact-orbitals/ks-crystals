import ThermalCrystals.SharedWeightedTaggedHessian
import ThermalCrystals.SharedTaggedHessianShellResidual
import ThermalCrystals.SharedTaggedHessianCoulombTerm
import ThermalCrystals.SharedTaggedHessianAnchorTerms
import ThermalCrystals.WarmLatticeClosure

/-! # The Ward Hessian input from the weighted tagged Hessian (B)

The Hessian input of the warm Gibbs–Ward passage is `TaggedShellTransfer`.
It follows from the weighted tagged Hessian `GibbsWeightedTaggedHessian`
(B) at any exponent `m`: the count weight is at least one, and the core
window `collarWindow S (a/4)` translated to the centre lies below the tag
cutoff of radius `a`. No count-weighted field energy enters.

* `taggedShellTransfer_of_weightedHessian`
* `gibbsWardPassage_of_moment_weightedHessian_majorant`
-/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate TaggedHessian

/-- The translated core window of radius `a/4` lies below the tag cutoff of
radius `a` about the same centre. -/
theorem collarWindow_le_profile (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (θ : Cell) :
    collarWindow S (a/4) (greenProjection S y - θ) ≤ (physicalCountProfile S y ha).val θ := by
  have hc : 0 < 2*(a/4) := by positivity
  obtain ⟨_, L, _, left, _⟩ := BlobBudget.windowGate_lift S 0 (by linarith : 0 ≤ 2*(2*(a/4)))
    (by linarith)
  have supp := ballCount_support (0:Phys) hc
  have nonneg : 0 ≤ (physicalCountProfile S y ha).val θ :=
    (countProfile_le_window S y ha fit θ).1.1
  unfold collarWindow
  rw [chart_periodized S L left supp]
  by_cases mem : greenProjection S y - θ ∈ greenProjection S '' closedBall 0 (2*(2*(a/4)))
  · rw [indicator_of_mem mem]
    obtain ⟨p, hp, hpe⟩ := mem
    have hθ : θ = greenProjection S (y - p) := by
      rw [greenProjection_sub, hpe]; abel
    have inW : θ ∈ countWindow S y (a/2) := by
      rw [hθ]
      refine mem_image_of_mem _ ?_
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      rw [mem_closedBall, dist_zero_right] at hp
      linarith
    rw [countProfile_plateau S y ha fit θ inW]
    exact (ballCount_range _ _ _).2
  · rw [indicator_of_notMem mem]; exact nonneg

/-- One column: the window Hessian of a cutoff below `θ` is at most the
weighted tagged `H²` density with cutoff `θ`, for any window and exponent. -/
theorem window_column_le_weightedTagH2 (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (core θ : C(Cell, ℝ)) (z : Cell) (hcore : ∀ x, core x ∈ Icc (0:ℝ) 1)
    (hθ : ∀ x, θ x ∈ Icc (0:ℝ) 1) (dom : ∀ x, core (z - x) ≤ θ x)
    {U : Set Cell} (hU : MeasurableSet U) (m : ℕ) :
    ∑ i, ∑ a, ∫ q, core (z - (q i).1) * ‖WardPilot.second S u i a q‖^2 ∂fermionConfigMeasure S N ≤
      weightedTagH2 S θ U m u := by
  classical
  unfold weightedTagH2
  refine Finset.sum_le_sum fun i _ => ?_
  let μ := fermionConfigMeasure S N
  have sq (v : SpaceSpinL2 S N) : Integrable (fun q => ‖v q‖^2) μ := (Lp.memLp v).norm.integrable_sq
  have pi : Measurable (fun q : SectorConfig N => (q i).1) := measurable_fst.comp (measurable_pi_apply i)
  have mc : Measurable (fun q : SectorConfig N => core (z - (q i).1)) :=
    core.continuous.measurable.comp (measurable_const.sub pi)
  have hcI (a : Fin 3) : Integrable (fun q => core (z - (q i).1) * ‖WardPilot.second S u i a q‖^2) μ :=
    (sq _).bdd_mul mc.aestronglyMeasurable (c := 1) (.of_forall fun q => by
      rw [Real.norm_of_nonneg (hcore _).1]; exact (hcore _).2)
  have cnt (q : SectorConfig N) := taggedCount_le U q
  have mw : Measurable (fun q : SectorConfig N => θ (q i).1 * (1 + taggedCount U q)^m) :=
    (θ.continuous.measurable.comp pi).mul (((measurable_taggedCount hU).const_add 1).pow_const m)
  have inner : Integrable (fun q => ‖u q‖^2 + ∑ j, ‖WardPilot.first S u i j q‖^2 +
      ∑ j, ‖WardPilot.second S u i j q‖^2) μ :=
    ((sq u).add (integrable_finsetSum _ fun j _ => sq _)).add (integrable_finsetSum _ fun j _ => sq _)
  have hR : Integrable (fun q => θ (q i).1 * (1 + taggedCount U q)^m *
      (‖u q‖^2 + ∑ j, ‖WardPilot.first S u i j q‖^2 + ∑ j, ‖WardPilot.second S u i j q‖^2)) μ :=
    inner.bdd_mul mw.aestronglyMeasurable (c := (1 + N)^m) (.of_forall fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (hθ _).1 (pow_nonneg (by linarith [(cnt q).1]) _))]
      calc θ (q i).1 * (1 + taggedCount U q)^m ≤ 1 * (1 + N)^m :=
            mul_le_mul (hθ _).2 (pow_le_pow_left₀ (by linarith [(cnt q).1]) (by linarith [(cnt q).2]) _)
              (pow_nonneg (by linarith [(cnt q).1]) _) zero_le_one
        _ = _ := one_mul _)
  rw [← integral_finsetSum _ fun a _ => hcI a]
  refine integral_mono (integrable_finsetSum _ fun a _ => hcI a) hR fun q => ?_
  dsimp only
  rw [← Finset.mul_sum]
  have h1 : 1 ≤ (1 + taggedCount U q)^m := one_le_pow₀ (by linarith [(cnt q).1])
  have s0 : 0 ≤ ∑ j, ‖WardPilot.second S u i j q‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have f0 : 0 ≤ ∑ j, ‖WardPilot.first S u i j q‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have c1 : core (z - (q i).1) ≤ θ (q i).1 * (1 + taggedCount U q)^m :=
    (dom _).trans (le_mul_of_one_le_right (hθ _).1 h1)
  calc core (z - (q i).1) * ∑ j, ‖WardPilot.second S u i j q‖^2
      ≤ θ (q i).1 * (1 + taggedCount U q)^m * ∑ j, ‖WardPilot.second S u i j q‖^2 :=
        mul_le_mul_of_nonneg_right c1 s0
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖u q‖])
        (mul_nonneg (hθ _).1 (by linarith))

/-- **`TaggedShellTransfer` from the weighted tagged Hessian (B)** at any
exponent `m`. The core is `collarWindow S (a/4)`, the constant is the (B)
bound with tag cutoff and count window of radius `a`, and the cost
coefficient is zero. -/
theorem taggedShellTransfer_of_weightedHessian {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {m : ℕ}
    (hess : GibbsWeightedTaggedHessian Λ M β m) : TaggedShellTransfer Λ M β := by
  refine ⟨0, 1, one_pos, fun a ha _ => ?_⟩
  obtain ⟨H, ev⟩ := hess a a ha ha
  have hc : 0 < 2*(a/4) := by positivity
  refine ⟨∫ x, ballCount (0:Phys) (2*(a/4)) x, H, 0, ballCount_pos_mass hc, le_rfl, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show 0 < 2*a by positivity)] with l hev hfit hl B
  let S := Λ.supercell l hl
  have fit := hfit hl
  have fit0 : 2*(2*(a/4)) < greenInjectivityRadius S := by linarith
  obtain ⟨mcol, rcol, icol, _⟩ := collarWindow_props S (show 0 < a/4 by positivity) fit0
  refine ⟨collarWindow S (a/4), mcol, rcol, by rw [icol], fun J y => ?_⟩
  rw [zero_mul, add_zero]
  refine le_trans ?_ (hev hl B y J)
  unfold windowHessian
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (canonicalGibbs_pos _ _).le
  let core : C(Cell, ℝ) := ⟨collarWindow S (a/4), continuous_of_isSmoothCell
    (periodizedSmear_smooth S (ballCount_smooth (0:Phys) (2*(a/4)))
      ((isCompact_closedBall (0:Phys) (2*(2*(a/4)))).of_isClosed_subset (isClosed_tsupport _)
        (ballCount_support (0:Phys) hc)))⟩
  exact window_column_le_weightedTagH2 S (B.ψ t) core (physicalCountProfile S y ha).val
    (greenProjection S y) rcol (fun x => (countProfile_le_window S y ha fit x).1)
    (collarWindow_le_profile S y ha fit) (measurableSet_radialCoreBall S y (2*a)) m

/-- **The warm Gibbs–Ward passage from the count moment, the weighted tagged
Hessian (B) and the short-force majorant.** No count-weighted field energy. -/
theorem gibbsWardPassage_of_moment_weightedHessian_majorant {Λ : Lattice} {M : NeutralMotif Λ}
    {β : ℝ} {m : ℕ} (hβ : 0 < β) (moment : GibbsCountExpMoment Λ M β)
    (hess : GibbsWeightedTaggedHessian Λ M β m)
    (major : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
      UniformShortForceMajorant Λ M β η) :
    GibbsWardPassage Λ M β :=
  gibbsWardPassage_of_moment_transfer_majorant hβ moment (taggedShellTransfer_of_weightedHessian hess) major

end ThermalCrystals.PhysicalBoundary
