module

public import ThermalCrystals.WeightedTaggedHessian
public import ThermalCrystals.CountShellFacts
public import ThermalCrystals.TaggedHessianCoulombTerm
public import ThermalCrystals.TaggedHessianAnchorTerms
public import ThermalCrystals.GibbsFarFieldCollar
public import ThermalCrystals.SpectatorOneBodyHardy
public import ThermalCrystals.CountCalibratedNuclearField
public import ThermalCrystals.CountCalibratedEntropy

/-!
# A bound of the second derivatives near a point from the weighted bound

The weight, a power of one plus the electron count, is at least one, and the cutoff of radius
`a/4` is at most the cutoff of radius `a` with the same centre. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Interacting
open RadialCountCutoff TaggedHessian

/-- The cutoff of radius `a/4` is at most the cutoff of radius `a` with the same centre. -/
theorem collarWindow_le_profile (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (θ : Cell) :
    collarWindow S (a/4) (greenProjection S y - θ) ≤ (countProfile_cartesian S y ha).val θ := by
  have hc : 0 < 2*(a/4) := by positivity
  obtain ⟨_, L, _, left, _⟩ := Crowding.windowCutoff_lift S 0 (by linarith : 0 ≤ 2*(2*(a/4)))
    (by linarith)
  have supp := ballCount_support (0:Phys) hc
  have nonneg : 0 ≤ (countProfile_cartesian S y ha).val θ :=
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

/-- For one state, the squared second derivatives with a cutoff at most `θ` are bounded by those
with the cutoff `θ` and the count weight. -/
theorem window_column_le_weightedTagH2 (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (core θ : C(Cell, ℝ)) (z : Cell) (hcore : ∀ x, core x ∈ Icc (0:ℝ) 1)
    (hθ : ∀ x, θ x ∈ Icc (0:ℝ) 1) (dom : ∀ x, core (z - x) ≤ θ x)
    {U : Set Cell} (hU : MeasurableSet U) (m : ℕ) :
    ∑ i, ∑ a, ∫ q, core (z - (q i).1) * ‖WeightedDerivatives.second S u i a q‖^2 ∂fermionConfigMeasure S N ≤
      weightedTagH2 S θ U m u := by
  classical
  unfold weightedTagH2
  refine Finset.sum_le_sum fun i _ => ?_
  let μ := fermionConfigMeasure S N
  have sq (v : SpaceSpinL2 S N) : Integrable (fun q => ‖v q‖^2) μ := (Lp.memLp v).norm.integrable_sq
  have pi : Measurable (fun q : SectorConfig N => (q i).1) := measurable_fst.comp (measurable_pi_apply i)
  have mc : Measurable (fun q : SectorConfig N => core (z - (q i).1)) :=
    core.continuous.measurable.comp (measurable_const.sub pi)
  have hcI (a : Fin 3) : Integrable (fun q => core (z - (q i).1) * ‖WeightedDerivatives.second S u i a q‖^2) μ :=
    (sq _).bdd_mul mc.aestronglyMeasurable (c := 1) (.of_forall fun q => by
      rw [Real.norm_of_nonneg (hcore _).1]; exact (hcore _).2)
  have cnt (q : SectorConfig N) := electronCount_le U q
  have mw : Measurable (fun q : SectorConfig N => θ (q i).1 * (1 + electronCount U q)^m) :=
    (θ.continuous.measurable.comp pi).mul (((measurable_electronCount hU).const_add 1).pow_const m)
  have inner : Integrable (fun q => ‖u q‖^2 + ∑ j, ‖WeightedDerivatives.first S u i j q‖^2 +
      ∑ j, ‖WeightedDerivatives.second S u i j q‖^2) μ :=
    ((sq u).add (integrable_finsetSum _ fun j _ => sq _)).add (integrable_finsetSum _ fun j _ => sq _)
  have hR : Integrable (fun q => θ (q i).1 * (1 + electronCount U q)^m *
      (‖u q‖^2 + ∑ j, ‖WeightedDerivatives.first S u i j q‖^2 + ∑ j, ‖WeightedDerivatives.second S u i j q‖^2)) μ :=
    inner.bdd_mul mw.aestronglyMeasurable (c := (1 + N)^m) (.of_forall fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (hθ _).1 (pow_nonneg (by linarith [(cnt q).1]) _))]
      calc θ (q i).1 * (1 + electronCount U q)^m ≤ 1 * (1 + N)^m :=
            mul_le_mul (hθ _).2 (pow_le_pow_left₀ (by linarith [(cnt q).1]) (by linarith [(cnt q).2]) _)
              (pow_nonneg (by linarith [(cnt q).1]) _) zero_le_one
        _ = _ := one_mul _)
  rw [← integral_finsetSum _ fun a _ => hcI a]
  refine integral_mono (integrable_finsetSum _ fun a _ => hcI a) hR fun q => ?_
  dsimp only
  rw [← Finset.mul_sum]
  have h1 : 1 ≤ (1 + electronCount U q)^m := one_le_pow₀ (by linarith [(cnt q).1])
  have s0 : 0 ≤ ∑ j, ‖WeightedDerivatives.second S u i j q‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have f0 : 0 ≤ ∑ j, ‖WeightedDerivatives.first S u i j q‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have c1 : core (z - (q i).1) ≤ θ (q i).1 * (1 + electronCount U q)^m :=
    (dom _).trans (le_mul_of_one_le_right (hθ _).1 h1)
  calc core (z - (q i).1) * ∑ j, ‖WeightedDerivatives.second S u i j q‖^2
      ≤ θ (q i).1 * (1 + electronCount U q)^m * ∑ j, ‖WeightedDerivatives.second S u i j q‖^2 :=
        mul_le_mul_of_nonneg_right c1 s0
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖u q‖])
        (mul_nonneg (hθ _).1 (by linarith))

/-- **The tagged Hessian per primitive cell** is bounded uniformly in the supercell if the tagged
Hessian with the count weight is bounded near every point, for some exponent `m` of the weight. -/
theorem uniformTaggedHessian_of_weightedHessian {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {𝒮 : StateFamily M β} {m : ℕ} (hess : WeightedTaggedHessian 𝒮 m) : UniformTaggedHessian 𝒮 := by
  obtain ⟨H, ev⟩ := hess 4 4 (by norm_num) (by norm_num)
  let mass := ∫ x, ballCount (0:Phys) 2 x
  refine ⟨Λ.vol/mass*H, ?_⟩
  filter_upwards [ev, eventually_fit Λ (ρ := 8)] with l hev hfit hl B hB
  let S := Λ.supercell l hl
  have fit : 8 < greenInjectivityRadius S := hfit hl
  obtain ⟨mcol, rcol, icol⟩ := collarWindow_props S (a := 1) one_pos (by linarith)
  refine B.tagHessian_le_of_window (collarWindow S 1) mcol rcol
    (ballCount_pos_mass (by norm_num)) (by simpa using icol) fun J z => ?_
  obtain ⟨y, rfl⟩ := greenProjection_surjective S z
  refine le_trans ?_ (hev hl B hB y J)
  unfold windowHessian
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (B.weight_nonneg _)
  let core : C(Cell, ℝ) := ⟨collarWindow S 1, continuous_of_isSmoothCell
    (periodizedSmear_smooth S (ballCount_smooth (0:Phys) (2*1))
      ((isCompact_closedBall (0:Phys) (2*(2*1))).of_isClosed_subset (isClosed_tsupport _)
        (ballCount_support (0:Phys) (by norm_num))))⟩
  exact window_column_le_weightedTagH2 S (B.ψ t) core (countProfile_cartesian S y (by norm_num)).val
    (greenProjection S y) rcol (fun x => (countProfile_le_window S y (by norm_num) (by linarith) x).1)
    (fun x => by simpa [core] using collarWindow_le_profile S y (a := 4) (by norm_num) (by linarith) x)
    (measurableSet_radialCoreBall S y (2*4)) m

end ThermalCrystals.Interacting
