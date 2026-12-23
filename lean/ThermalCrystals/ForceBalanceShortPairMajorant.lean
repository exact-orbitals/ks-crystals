module

public import ThermalCrystals.ForceBalancePairColumnCost
public import ThermalCrystals.ForceBalanceLpTsum
public import ThermalCrystals.ShortForceBound
public import ThermalCrystals.TaggedHessianShortAnchorCost
public import ThermalCrystals.ClampedChargePeriodicity
public import ThermalCrystals.SpectatorChart
public import ThermalCrystals.CellCoordinates

/-! # The short-range force from the Hessian localized to pairs

Let `(t, c)` be an ordered pair of electrons and `ζ` a smooth cutoff of the relative position that
is one for `|x_t - x_c| ≤ 2a`. Hardy's inequality in the position of electron `c` bounds the
inverse square of the distance by the gradient `v_e = ∂_{c,e} (ζ ψ)`. By Sobolev's inequality the
density of `|v_e|²` in electron `t`, summed over the lattice translates, is in `L³`, with a bound
by the `H¹` norm of `v_e` in electron `t`. The mixed derivatives in this norm are bounded by the
pure second derivatives in the two electrons. Hence the short-range force has a density in `L³`,
bounded by the `H²` density of the state on the configurations in which another electron is
near the tagged one.

The assumption is `PairLocalHessian`: the average of this localized `H²` density is at
most a constant times the number of unit cells. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal NNReal ContDiff
namespace ThermalCrystals.Interacting
open ForceBalance
variable {N : ℕ}

/-- The exchange of the two electrons in a sum over ordered pairs. -/
private theorem sum_erase_swap {n : ℕ} (f : Fin n → Fin n → ℝ≥0∞) :
    ∑ t, ∑ c ∈ Finset.univ.erase t, f t c = ∑ t, ∑ c ∈ Finset.univ.erase t, f c t := by
  have h (g : Fin n → Fin n → ℝ≥0∞) :
      ∑ t, ∑ c ∈ Finset.univ.erase t, g t c = ∑ t, ∑ c, if t = c then 0 else g t c := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), ite_eq_left rfl, zero_add]
    exact Finset.sum_congr rfl fun c hc => (ite_eq_right (Finset.ne_of_mem_erase hc).symm).symm
  rw [h, h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
  rcases eq_or_ne c t with rfl | hct
  · simp
  · rw [ite_eq_right hct, ite_eq_right hct.symm]

/-! ### The cutoff of the relative position -/

private theorem smear_local (S : Lattice) (b : Fin 3 → ℝ) {g : Phys → ℝ} {ρ C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) (hρ : tsupport g ⊆ closedBall 0 ρ)
    (inside : closedBall (0:Phys) ρ ⊆ hardyChartRegion S b) (θ : Cell) :
    |periodizedSmear S g θ| ≤ C ∧ (ρ < ‖chartLift S b θ‖ → periodizedSmear S g θ = 0) := by
  rw [periodized_chart_value S b (hρ.trans inside) θ]
  refine ⟨hC _, fun h => image_eq_zero_of_notMem_tsupport fun hm => ?_⟩
  have := hρ hm
  rw [mem_closedBall_zero_iff] at this
  linarith

/-- A smooth cutoff supported in the ball of radius `ρ` gives a function of the relative position
with bounds that are uniform in the supercell. -/
theorem bump_profile_bound {ζ : Phys → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    {ρ : ℝ} (hρ : tsupport ζ ⊆ closedBall 0 ρ) :
    ∃ M : ℝ, ∀ (S : Lattice) (b : Fin 3 → ℝ), closedBall (0:Phys) ρ ⊆ hardyChartRegion S b →
      PairProfileBound S b (compactProfilePeriodization S hζ hc) ρ M := by
  let D := fun (g : Phys → ℝ) (j : Fin 3) x => fderiv ℝ g x (EuclideanSpace.single j (1:ℝ))
  have sm {g : Phys → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin 3) : ContDiff ℝ ∞ (D g j) :=
    (hg.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have cs {g : Phys → ℝ} (cg : HasCompactSupport g) (j : Fin 3) : HasCompactSupport (D g j) :=
    cg.fderiv_apply ℝ _
  have ts (g : Phys → ℝ) (j : Fin 3) : tsupport (D g j) ⊆ tsupport g :=
    (tsupport_comp_subset (g := fun L : Phys →L[ℝ] ℝ => L (EuclideanSpace.single j (1:ℝ))) rfl
      (fderiv ℝ g)).trans (tsupport_fderiv_subset ℝ)
  obtain ⟨C0, h0⟩ := hζ.continuous.bounded_above_of_compact_support hc
  choose C1 h1 using fun j => (sm hζ j).continuous.bounded_above_of_compact_support (cs hc j)
  choose C2 h2 using fun j => (sm (sm hζ j) j).continuous.bounded_above_of_compact_support (cs (cs hc j) j)
  have n0 : 0 ≤ C0 := (norm_nonneg _).trans (h0 0)
  have n1 (j) : 0 ≤ C1 j := (norm_nonneg _).trans (h1 j 0)
  have n2 (j) : 0 ≤ C2 j := (norm_nonneg _).trans (h2 j 0)
  refine ⟨C0 + ∑ j, (C1 j + C2 j), fun S b inside => ?_⟩
  have le1 (j) : C1 j ≤ C0 + ∑ j, (C1 j + C2 j) := by
    have := Finset.single_le_sum (f := fun j => C1 j + C2 j) (fun j _ => add_nonneg (n1 j) (n2 j))
      (Finset.mem_univ j)
    linarith [n2 j]
  have le2 (j) : C2 j ≤ C0 + ∑ j, (C1 j + C2 j) := by
    have := Finset.single_le_sum (f := fun j => C1 j + C2 j) (fun j _ => add_nonneg (n1 j) (n2 j))
      (Finset.mem_univ j)
    linarith [n1 j]
  have le0 : C0 ≤ C0 + ∑ j, (C1 j + C2 j) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => add_nonneg (n1 j) (n2 j))
  have L0 := smear_local S b h0 hρ inside
  have L1 (j) := smear_local S b (h1 j) ((ts ζ j).trans hρ) inside
  have L2 (j) := smear_local S b (h2 j) ((ts _ j).trans ((ts ζ j).trans hρ)) inside
  refine ⟨fun θ => (L0 θ).1.trans le0, fun j θ => (L1 j θ).1.trans (le1 j),
    fun j θ => (L2 j θ).1.trans (le2 j), fun θ h => ⟨(L0 θ).2 h, fun j => (L1 j θ).2 h,
      fun j => (L2 j θ).2 h⟩⟩

/-! ### Hardy's inequality for one ordered pair -/

/-- For `δ = 2a` the bound of the kernel is at most twice the inverse square of the distance. -/
theorem shortSplit_le_pairPole (S : Lattice) {a : ℝ}
    (inside : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart) (t c : Fin N)
    (q : SectorConfig N) :
    shortSplit a (2*a) (shortPairDist S t c q) ≤
      2 * pairPole (2*a) ‖chartLift S centredChart ((q c).1 - (q t).1)‖ := by
  unfold shortSplit pairPole shortPairDist
  set r := ‖chartLift S centredChart ((q t).1 - (q c).1)‖ with hr
  by_cases h : r ≤ 2*a
  · have e : ‖chartLift S centredChart ((q c).1 - (q t).1)‖ = r := by
      rw [← neg_sub]; exact chart_neg_norm S inside _ h
    rw [e, ite_eq_left h, ite_eq_left h]
    set X := (ENNReal.ofReal r)⁻¹ ^ 2
    have h1 : ENNReal.ofReal (((2*a)^2)⁻¹) ≤ X := by
      have r0 : 0 ≤ r := norm_nonneg _
      rcases r0.eq_or_lt with h0 | h0
      · simp only [X, ← h0]; simp
      · simp only [X]
        rw [← ENNReal.ofReal_inv_of_pos h0, ← ENNReal.ofReal_pow (by positivity), inv_pow]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (by gcongr))
    have h2 : (if r < 2*a then X else 0) ≤ X := by split_ifs <;> simp
    exact (add_le_add h1 h2).trans (two_mul X).ge
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.le)]
    simp

/-- **Hardy's inequality for one ordered pair and one wave function.** The bound of the kernel for
the pair `(t, c)`, with a weight in the position of electron `t`, is at most the gradient in
electron `c` of the wave function with the cutoff. -/
theorem pole_state_bound (S : Lattice) {a : ℝ}
    (inside : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart) {t c : Fin N}
    (ht : t ≠ c) {ζ : Phys → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hD : tsupport ζ ⊆ hardyChartRegion S centredChart) (hone : ∀ y : Phys, ‖y‖ ≤ 2*a → ζ y = 1)
    (ψ : SpaceSpinL2 S N) (hψ : sectorMemH2 S ψ) (G : Cell → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ q, G (q t).1 * shortSplit a (2*a) (shortPairDist S t c q) * ENNReal.ofReal (‖ψ q‖^2)
        ∂fermionConfigMeasure S N) ≤
      8 * ∑ e, ∫⁻ q, G (q t).1 * ENNReal.ofReal (‖WeightedDerivatives.first S
        (SmoothMultiplier.mult S (pairProfile c t (compactProfilePeriodization S hζ hc).val) ψ) c e q‖^2)
        ∂fermionConfigMeasure S N := by
  set w := SmoothMultiplier.mult S (pairProfile c t (compactProfilePeriodization S hζ hc).val) ψ
  have ms (f : SpaceSpinL2 S N) : Measurable fun q => ENNReal.ofReal (‖f q‖^2) :=
    ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal
  have mG : Measurable fun q : SectorConfig N => G (q t).1 := hG.comp (by fun_prop)
  have hh := partner_hardy S centredChart ht hζ hc hD hone ψ hψ G hG
  simp only at hh
  calc _ ≤ ∫⁻ q, 2 * (G (q t).1 * pairPole (2*a)
          ‖chartLift S centredChart ((q c).1 - (q t).1)‖ * ENNReal.ofReal (‖ψ q‖^2))
          ∂fermionConfigMeasure S N := lintegral_mono fun q => by
        have := shortSplit_le_pairPole S inside t c q
        calc _ ≤ G (q t).1 * (2 * pairPole (2*a)
              ‖chartLift S centredChart ((q c).1 - (q t).1)‖) * ENNReal.ofReal (‖ψ q‖^2) := by
              gcongr
          _ = _ := by ring
    _ = 2 * ∫⁻ q, G (q t).1 * pairPole (2*a)
          ‖chartLift S centredChart ((q c).1 - (q t).1)‖ * ENNReal.ofReal (‖ψ q‖^2)
          ∂fermionConfigMeasure S N := lintegral_const_mul' _ _ (by simp)
    _ ≤ 2 * (4 * ∫⁻ q, G (q t).1 * ENNReal.ofReal (∑ j, ‖WeightedDerivatives.first S w c j q‖^2)
          ∂fermionConfigMeasure S N) := by gcongr
    _ = _ := by
        have hs : (∫⁻ q, G (q t).1 * ENNReal.ofReal (∑ j, ‖WeightedDerivatives.first S w c j q‖^2)
            ∂fermionConfigMeasure S N) = ∑ e, ∫⁻ q, G (q t).1 *
              ENNReal.ofReal (‖WeightedDerivatives.first S w c e q‖^2) ∂fermionConfigMeasure S N := by
          rw [← lintegral_finsetSum _ (f := fun e q => G (q t).1 *
            ENNReal.ofReal (‖WeightedDerivatives.first S w c e q‖^2)) fun e _ => mG.mul (ms _)]
          refine lintegral_congr fun q => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
        rw [hs, ← mul_assoc]
        norm_num

/-! ### The density of the gradient in the tagged electron -/

/-- The integral of `|u|²` over the configurations with electron `i` in a set is the integral of
its density over this set. -/
theorem tag_window_lintegral (L : Lattice) {l : ℕ} (hl : 1 ≤ l) (i : Fin N)
    (u : SpaceSpinL2 (L.supercell l hl) N) {U : Set Cell} (hU : MeasurableSet U) :
    (∫⁻ q, U.indicator (1 : Cell → ℝ≥0∞) (l • (q i).1) * ENNReal.ofReal (‖u q‖^2)
        ∂fermionConfigMeasure (L.supercell l hl) N) =
      ∫⁻ y in U, ENNReal.ofReal (tagSquareDensity L hl i u y) ∂μcell := by
  obtain ⟨hν, -, -⟩ := tagSquareLaw_data L hl i u
  have m : Measurable fun q : SectorConfig N => l • (q i).1 := by fun_prop
  have h1 : tagSquareLaw L hl i u U = ∫⁻ q, U.indicator (1 : Cell → ℝ≥0∞) (l • (q i).1) *
      ENNReal.ofReal (‖u q‖^2) ∂fermionConfigMeasure (L.supercell l hl) N := by
    rw [tagSquareLaw, Measure.map_apply m hU, withDensity_apply _ (m hU), ← lintegral_indicator (m hU)]
    refine lintegral_congr fun q => ?_
    by_cases hq : l • (q i).1 ∈ U <;> simp [indicator, hq]
  rw [← h1, hν, withDensity_apply _ hU]

/-- The `L³` norm of the density in electron `i` of an `H¹` function is at most a constant times
its `H¹` norm in this electron. -/
theorem tag_density_L3 (L : Lattice) :
    ∃ C > (0:ℝ), ∀ {N l : ℕ} (hl : 1 ≤ l) (i : Fin N) (u : SpaceSpinL2 (L.supercell l hl) N),
      sectorMemH1 (L.supercell l hl) u →
      (∫⁻ y, ENNReal.ofReal (tagSquareDensity L hl i u y) ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖u‖^2 +
          (1/2) * ∑ a, ‖WeightedDerivatives.first (L.supercell l hl) u i a‖^2) := by
  obtain ⟨C, C0, h⟩ := tag_square_cubic L
  refine ⟨C, C0, fun {N l} hl i u hu => ?_⟩
  obtain ⟨mem, le⟩ := h hl i u hu
  simp only at mem le
  rw [(tag_energy_hasSum _ u hu i).tsum_eq] at le
  have D0 (y : Cell) : 0 ≤ tagSquareDensity L hl i u y := ENNReal.toReal_nonneg
  have e : eLpNorm (tagSquareDensity L hl i u) 3 μcell =
      (∫⁻ y, ENNReal.ofReal (tagSquareDensity L hl i u y) ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 3) (by norm_num) (by norm_num) mem.aestronglyMeasurable]
    simp only [Real.eNorm_of_nonneg (D0 _)]
    norm_num
  rw [← e, ← ENNReal.ofReal_toReal mem.eLpNorm_ne_top, ← ENNReal.ofReal_mul C0.le]
  exact ENNReal.ofReal_le_ofReal le

/-! ### The Hessian localized to pairs -/

theorem tagH2Density_measurable (S : Lattice) (u : SpaceSpinL2 S N) (t : Fin N) :
    Measurable (tagH2Density S u t) := by
  have m (f : SpaceSpinL2 S N) : Measurable fun q => ‖f q‖^2 :=
    (Lp.stronglyMeasurable f).measurable.norm.pow_const 2
  unfold tagH2Density
  exact ((m u).add (Finset.measurable_sum _ fun j _ => m _)).add (Finset.measurable_sum _ fun j _ => m _)

theorem pairNear_measurable (S : Lattice) (b : Fin 3 → ℝ) (ρ : ℝ) (t c : Fin N) :
    Measurable (pairNear S b ρ t c) := by
  unfold pairNear
  exact Measurable.ite (measurableSet_le
    (((measurePreserving_hardyChartPosition S b).measurable.comp (by fun_prop)).norm) measurable_const)
    measurable_const measurable_const

theorem pairNear_swap (S : Lattice) {ρ : ℝ}
    (inside : closedBall (0:Phys) ρ ⊆ hardyChartRegion S centredChart) (t c : Fin N)
    (q : SectorConfig N) : pairNear S centredChart ρ c t q = pairNear S centredChart ρ t c q := by
  unfold pairNear
  have e1 (h : ‖chartLift S centredChart ((q c).1 - (q t).1)‖ ≤ ρ) :
      ‖chartLift S centredChart ((q t).1 - (q c).1)‖ =
        ‖chartLift S centredChart ((q c).1 - (q t).1)‖ := by
    rw [← neg_sub]; exact chart_neg_norm S inside _ h
  have e2 (h : ‖chartLift S centredChart ((q t).1 - (q c).1)‖ ≤ ρ) :
      ‖chartLift S centredChart ((q c).1 - (q t).1)‖ =
        ‖chartLift S centredChart ((q t).1 - (q c).1)‖ := by
    rw [← neg_sub]; exact chart_neg_norm S inside _ h
  by_cases h : ‖chartLift S centredChart ((q c).1 - (q t).1)‖ ≤ ρ
  · rw [e1 h]
  · have h' : ¬ ‖chartLift S centredChart ((q t).1 - (q c).1)‖ ≤ ρ := fun h' =>
      h ((e2 h').symm ▸ h')
    rw [ite_eq_right h, ite_eq_right h']

/-- The `H²` density in electron `t` on the configurations in which electron `c` is within the
distance `ρ` of it, summed over all ordered pairs. -/
def pairLocalH2 (S : Lattice) (ρ : ℝ) (u : SpaceSpinL2 S N) : ℝ≥0∞ :=
  ∑ t, ∑ c ∈ Finset.univ.erase t, ∫⁻ q, ENNReal.ofReal (pairNear S centredChart ρ t c q *
    tagH2Density S u t q) ∂fermionConfigMeasure S N

/-- **The bound of the Hessian localized to pairs.** For every radius `ρ > 0`,

`∑_n p_n ∑_t ∑_{c ≠ t} ∫ 1{|x_t - x_c| ≤ ρ} (|ψ_n|² + |∇_t ψ_n|² + ∑_j |∂²_{t,j} ψ_n|²) ≤ K l³`.

It follows from the uniform bound of the weighted tagged Hessian with any exponent `m ≥ 1` of the
count. -/
def PairLocalHessian {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β) : Prop :=
  ∀ ρ > (0:ℝ), ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl,
    ∑' n, ENNReal.ofReal (B.weight n) * pairLocalH2 (Λ.supercell l hl) ρ (B.ψ n) ≤
      ENNReal.ofReal (K * (l:ℝ)^3)

/-- The sum over ordered pairs of the localized `H²` densities in both electrons is twice the sum
of those in the first electron. -/
theorem pair_sum_swap (S : Lattice) {ρ : ℝ}
    (inside : closedBall (0:Phys) ρ ⊆ hardyChartRegion S centredChart) (ψ : SpaceSpinL2 S N) :
    ∑ t, ∑ c ∈ Finset.univ.erase t, ∫⁻ q, ENNReal.ofReal (pairNear S centredChart ρ t c q *
        (tagH2Density S ψ t q + tagH2Density S ψ c q)) ∂fermionConfigMeasure S N =
      2 * pairLocalH2 S ρ ψ := by
  have pn (t c : Fin N) (q : SectorConfig N) : 0 ≤ pairNear S centredChart ρ t c q := by
    unfold pairNear; split_ifs <;> norm_num
  have split (t c : Fin N) : (∫⁻ q, ENNReal.ofReal (pairNear S centredChart ρ t c q *
        (tagH2Density S ψ t q + tagH2Density S ψ c q)) ∂fermionConfigMeasure S N) =
      (∫⁻ q, ENNReal.ofReal (pairNear S centredChart ρ t c q * tagH2Density S ψ t q)
        ∂fermionConfigMeasure S N) +
      ∫⁻ q, ENNReal.ofReal (pairNear S centredChart ρ t c q * tagH2Density S ψ c q)
        ∂fermionConfigMeasure S N := by
    have mf : Measurable fun q => ENNReal.ofReal (pairNear S centredChart ρ t c q *
        tagH2Density S ψ t q) :=
      ((pairNear_measurable S _ ρ t c).mul (tagH2Density_measurable S ψ t)).ennreal_ofReal
    rw [← lintegral_add_left mf]
    refine lintegral_congr fun q => ?_
    rw [mul_add, ENNReal.ofReal_add (mul_nonneg (pn t c q) (tagH2Density_nonneg S ψ t q))
      (mul_nonneg (pn t c q) (tagH2Density_nonneg S ψ c q))]
  have key : ∑ t, ∑ c ∈ Finset.univ.erase t, ∫⁻ q, ENNReal.ofReal (pairNear S centredChart ρ t c q *
      tagH2Density S ψ c q) ∂fermionConfigMeasure S N = pairLocalH2 S ρ ψ := by
    rw [sum_erase_swap (fun t c => ∫⁻ q, ENNReal.ofReal (pairNear S centredChart ρ t c q *
      tagH2Density S ψ c q) ∂fermionConfigMeasure S N)]
    unfold pairLocalH2
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => lintegral_congr fun q => ?_
    show ENNReal.ofReal (pairNear S centredChart ρ c t q * tagH2Density S ψ t q) = _
    rw [pairNear_swap S inside t c q]
  rw [Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => split t c]
  simp only [Finset.sum_add_distrib]
  rw [key, two_mul]
  rfl

/-- The law of the configurations in a mixture of the states `ψ n` with the weights `w n`. -/
def mixtureLaw (S : Lattice) (w : ℕ → ℝ≥0∞) (ψ : ℕ → SpaceSpinL2 S N) : Measure (SectorConfig N) :=
  Measure.sum fun n => w n •
    (fermionConfigMeasure S N).withDensity fun x => ENNReal.ofReal (‖ψ n x‖^2)

/-- An integral over the law of a mixture is the weighted sum of the integrals over the states. -/
theorem mixtureLaw_lintegral (S : Lattice) (w : ℕ → ℝ≥0∞) (ψ : ℕ → SpaceSpinL2 S N)
    {F : SectorConfig N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂mixtureLaw S w ψ =
      ∑' n, w n * ∫⁻ q, F q * ENNReal.ofReal (‖ψ n q‖^2) ∂fermionConfigMeasure S N := by
  rw [mixtureLaw, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _
    ((Lp.stronglyMeasurable (ψ n)).measurable.norm.pow_const 2).ennreal_ofReal hF, smul_eq_mul]
  congr 1
  exact lintegral_congr fun q => mul_comm _ _

theorem tagSquareDensity_measurable (L : Lattice) {l : ℕ} (hl : 1 ≤ l) (i : Fin N)
    (u : SpaceSpinL2 (L.supercell l hl) N) : Measurable (tagSquareDensity L hl i u) := by
  unfold tagSquareDensity
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-! ### One wave function -/

/-- For one pair and one wave function, the integral of the bound of the kernel over the
configurations with electron `t` in the set `U` is at most eight times the integral over `U` of
the densities of the gradient in electron `c` of the wave function with the cutoff. -/
theorem state_window_bound (Λ : Lattice) {l : ℕ} (hl : 1 ≤ l) {a : ℝ}
    (inside : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion (Λ.supercell l hl) centredChart)
    {t c : Fin N} (ht : t ≠ c) {ζ : Phys → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hD : tsupport ζ ⊆ hardyChartRegion (Λ.supercell l hl) centredChart)
    (hone : ∀ y : Phys, ‖y‖ ≤ 2*a → ζ y = 1)
    (ψ : SpaceSpinL2 (Λ.supercell l hl) N) (hψ : sectorMemH2 (Λ.supercell l hl) ψ)
    {U : Set Cell} (hU : MeasurableSet U) :
    (∫⁻ q, U.indicator (1 : Cell → ℝ≥0∞) (l • (q t).1) *
        shortSplit a (2*a) (shortPairDist (Λ.supercell l hl) t c q) * ENNReal.ofReal (‖ψ q‖^2)
        ∂fermionConfigMeasure (Λ.supercell l hl) N) ≤
      8 * ∑ e, ∫⁻ y in U, ENNReal.ofReal (tagSquareDensity Λ hl t
        (WeightedDerivatives.first (Λ.supercell l hl) (SmoothMultiplier.mult (Λ.supercell l hl)
          (pairProfile c t (compactProfilePeriodization (Λ.supercell l hl) hζ hc).val) ψ) c e) y) ∂μcell := by
  have mG : Measurable fun θ : Cell => U.indicator (1 : Cell → ℝ≥0∞) (l • θ) :=
    (measurable_const.indicator hU).comp (by fun_prop)
  refine (pole_state_bound _ inside ht hζ hc hD hone ψ hψ _ mG).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun e _ => tag_window_lintegral Λ hl t _ hU

/-- The densities of these gradients, summed over the ordered pairs, have an `L³` norm of at most
a constant times the localized `H²` density of the wave function. -/
theorem state_L3_bound (Λ : Lattice) {l : ℕ} (hl : 1 ≤ l) {a : ℝ}
    (inside : closedBall (0:Phys) (3*a) ⊆ hardyChartRegion (Λ.supercell l hl) centredChart)
    {P : WeightedDerivatives.Profile (Λ.supercell l hl)} {Mb : ℝ}
    (hP : PairProfileBound (Λ.supercell l hl) centredChart P (3*a) Mb) {CT : ℝ} (CT0 : 0 ≤ CT)
    (hCT : ∀ (i : Fin N) (u : SpaceSpinL2 (Λ.supercell l hl) N), sectorMemH1 (Λ.supercell l hl) u →
      (∫⁻ y, ENNReal.ofReal (tagSquareDensity Λ hl i u y) ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) ≤
        ENNReal.ofReal CT * ENNReal.ofReal (‖u‖^2 +
          (1/2) * ∑ a, ‖WeightedDerivatives.first (Λ.supercell l hl) u i a‖^2))
    (ψ : SpaceSpinL2 (Λ.supercell l hl) N) (hψ : sectorMemH2 (Λ.supercell l hl) ψ) :
    (∫⁻ y, (∑ t, ∑ c ∈ Finset.univ.erase t, ∑ e, ENNReal.ofReal (tagSquareDensity Λ hl t
        (WeightedDerivatives.first (Λ.supercell l hl) (SmoothMultiplier.mult (Λ.supercell l hl)
          (pairProfile c t P.val) ψ) c e) y)) ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) ≤
      ENNReal.ofReal (CT * (48 * Mb^2) * 2) * pairLocalH2 (Λ.supercell l hl) (3*a) ψ := by
  let S := Λ.supercell l hl
  let w : Fin N → Fin N → SpaceSpinL2 S N := fun t c => SmoothMultiplier.mult S (pairProfile c t P.val) ψ
  let D : Fin N → Fin N → Fin 3 → Cell → ℝ≥0∞ := fun t c e y =>
    ENNReal.ofReal (tagSquareDensity Λ hl t (WeightedDerivatives.first S (w t c) c e) y)
  have mD (t c : Fin N) (e : Fin 3) : AEMeasurable (D t c e) μcell :=
    (tagSquareDensity_measurable Λ hl t (WeightedDerivatives.first S (w t c) c e)).ennreal_ofReal.aemeasurable
  have p1 : (1:ℝ) ≤ 3 := by norm_num
  calc _ ≤ ∑ t, (∫⁻ y, (∑ c ∈ Finset.univ.erase t, ∑ e, D t c e y) ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) :=
        lintegral_finset_Lp_le p1 Finset.univ (fun t y => ∑ c ∈ Finset.univ.erase t, ∑ e, D t c e y)
          fun t _ => Finset.aemeasurable_fun_sum _ fun c _ => Finset.aemeasurable_fun_sum _ fun e _ => mD t c e
    _ ≤ ∑ t, ∑ c ∈ Finset.univ.erase t, ∑ e, (∫⁻ y, D t c e y ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) :=
        Finset.sum_le_sum fun t _ => (lintegral_finset_Lp_le p1 _ (fun c y => ∑ e, D t c e y)
          fun c _ => Finset.aemeasurable_fun_sum _ fun e _ => mD t c e).trans
          (Finset.sum_le_sum fun c _ => lintegral_finset_Lp_le p1 _ (fun e => D t c e) fun e _ => mD t c e)
    _ ≤ ∑ t, ∑ c ∈ Finset.univ.erase t, ∑ e, ENNReal.ofReal CT *
          ENNReal.ofReal (‖WeightedDerivatives.first S (w t c) c e‖^2 +
            (1/2) * ∑ a, ‖WeightedDerivatives.first S (WeightedDerivatives.first S (w t c) c e) t a‖^2) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun e _ =>
          hCT t _ (first_memH1 S (w t c)
            (pair_column_cost S centredChart (Finset.ne_of_mem_erase hc).symm hP ψ hψ).1 c e)
    _ = ∑ t, ∑ c ∈ Finset.univ.erase t, ENNReal.ofReal CT *
          ENNReal.ofReal (∑ e, (‖WeightedDerivatives.first S (w t c) c e‖^2 +
            (1/2) * ∑ a, ‖WeightedDerivatives.first S (WeightedDerivatives.first S (w t c) c e) t a‖^2)) := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => by positivity), Finset.mul_sum]
    _ ≤ ∑ t, ∑ c ∈ Finset.univ.erase t, ENNReal.ofReal CT * (ENNReal.ofReal (48 * Mb^2) *
          ∫⁻ q, ENNReal.ofReal (pairNear S centredChart (3*a) t c q *
            (tagH2Density S ψ t q + tagH2Density S ψ c q)) ∂fermionConfigMeasure S N) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun c hc => mul_le_mul_right
          (pair_column_cost S centredChart (Finset.ne_of_mem_erase hc).symm hP ψ hψ).2 _
    _ = ENNReal.ofReal CT * ENNReal.ofReal (48 * Mb^2) * (2 * pairLocalH2 S (3*a) ψ) := by
        rw [← pair_sum_swap S inside ψ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
        have e : ENNReal.ofReal (CT * (48 * Mb^2) * 2) =
            ENNReal.ofReal CT * ENNReal.ofReal (48 * Mb^2) * 2 := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul CT0, ENNReal.ofReal_ofNat]
        change _ = _ * pairLocalH2 S (3*a) ψ
        rw [e]
        ring

/-! ### The bound of the force -/

/-- The bound of the Hessian localized to pairs gives the bound of the absolute short-range force,
for every mixture of states `ψ n` with weights `w n`. The function is
`A = (8 / (l³ |Λ|)) ∑_n w_n ∑_t ∑_{c ≠ t} ∑_e D_{n,t,c,e}`, where `D_{n,t,c,e}` is the density in
electron `t` of the gradient `∂_{c,e}(ζ(x_c - x_t) ψ_n)`. Its `L³` norm is at most
`8 · 96 C_T M_ζ² K / |Λ|`, which bounds its `L^{3/2}` norm on the unit cell. -/
theorem exists_shortForce_majorant (Λ : Lattice) {η : NeutralSmear} {a : ℝ}
    (hη : GreenSmear a η.profile) (K : ℝ) :
    ∃ C : ℝ, ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) {N : ℕ} (w : ℕ → ℝ≥0∞)
      (ψ : ℕ → SpaceSpinL2 (Λ.supercell l hl) N), (∀ n, sectorMemH2 (Λ.supercell l hl) (ψ n)) →
      ∑' n, w n * pairLocalH2 (Λ.supercell l hl) (3*a) (ψ n) ≤ ENNReal.ofReal (K * (l:ℝ)^3) →
      ∃ A : Cell → ℝ, Measurable A ∧ (∀ y, 0 ≤ A y) ∧
        Integrable (fun y => A y ^ (3/2:ℝ)) μcell ∧ (∫ y, A y ^ (3/2:ℝ) ∂μcell) ≤ C ∧
        ∀ U, MeasurableSet U → ENNReal.ofReal ((l:ℝ)^3)⁻¹ *
          ∑ i : Fin N, ∫⁻ q in (fun q : SectorConfig N => l • (q i).1) ⁻¹' U,
            ‖shortPairForce (Λ.supercell l hl) η.profile i q‖ₑ ∂mixtureLaw (Λ.supercell l hl) w ψ ≤
          ∫⁻ y in U, ENNReal.ofReal (A y) ∂cellMeasure Λ := by
  have ha : 0 < a := hη.radius_pos
  let φ : ContDiffBump (0:Phys) := ⟨2*a, 3*a, by positivity, by linarith⟩
  have hζ : ContDiff ℝ ∞ (φ : Phys → ℝ) := φ.contDiff
  have hc : HasCompactSupport (φ : Phys → ℝ) := φ.hasCompactSupport
  have hts : tsupport (φ : Phys → ℝ) ⊆ closedBall 0 (3*a) := φ.tsupport_eq.le
  have hone : ∀ y : Phys, ‖y‖ ≤ 2*a → φ y = 1 := fun y hy =>
    φ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hy)
  obtain ⟨Mb, hMb⟩ := bump_profile_bound hζ hc hts
  obtain ⟨CT, CT0, hCT⟩ := tag_density_L3 Λ
  obtain ⟨l₀, h₀⟩ := eventual_collision_chart Λ (R := 3*a) (by positivity)
  have vol := vol_pos Λ
  set Z : ℝ := CT * (48 * Mb^2) * 2 with hZ
  have Z0 : 0 ≤ Z := by positivity
  set Q : ℝ := 8 * Z * max K 0 / Λ.vol with hQ
  have Q0 : 0 ≤ Q := by positivity
  refine ⟨Q ^ (3/2:ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop l₀] with l hll hl N w ψ hψ hKl
  let S := Λ.supercell l hl
  have inside3 : closedBall (0:Phys) (3*a) ⊆ hardyChartRegion S centredChart := h₀ l hll hl
  have inside2 : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart :=
    (closedBall_subset_closedBall (by linarith)).trans inside3
  have hD : tsupport (φ : Phys → ℝ) ⊆ hardyChartRegion S centredChart := hts.trans inside3
  set P := compactProfilePeriodization S hζ hc
  have hP : PairProfileBound S centredChart P (3*a) Mb := hMb S centredChart inside3
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hl3 : (0:ℝ) < (l:ℝ)^3 := by positivity
  let D : ℕ → Fin N → Fin N → Fin 3 → Cell → ℝ≥0∞ := fun n t c e y =>
    ENNReal.ofReal (tagSquareDensity Λ hl t
      (WeightedDerivatives.first S (SmoothMultiplier.mult S (pairProfile c t P.val) (ψ n)) c e) y)
  have mD (n : ℕ) (t c : Fin N) (e : Fin 3) : Measurable (D n t c e) :=
    (tagSquareDensity_measurable Λ hl t _).ennreal_ofReal
  let F : ℕ → Cell → ℝ≥0∞ := fun n y => ∑ t, ∑ c ∈ Finset.univ.erase t, ∑ e, D n t c e y
  have mF (n : ℕ) : Measurable (F n) := Finset.measurable_sum _ fun t _ =>
    Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun e _ => mD n t c e
  let κ : ℝ≥0∞ := ENNReal.ofReal (8 / ((l:ℝ)^3 * Λ.vol))
  let Ae : Cell → ℝ≥0∞ := fun y => κ * ∑' n, w n * F n y
  have mT : Measurable fun y => ∑' n, w n * F n y :=
    Measurable.tsum fun n => measurable_const.mul (mF n)
  have mAe : Measurable Ae := measurable_const.mul mT
  -- the `L³` bound
  have L3 : (∫⁻ y, Ae y ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) ≤ ENNReal.ofReal Q := by
    have st (n : ℕ) := state_L3_bound Λ hl inside3 hP CT0.le (fun i u hu => hCT hl i u hu)
      (ψ n) (hψ n)
    calc (∫⁻ y, Ae y ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) =
          κ * (∫⁻ y, (∑' n, w n * F n y) ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) :=
          lintegral_const_mul_Lp (by norm_num) κ mT.aemeasurable
      _ ≤ κ * ∑' n, (∫⁻ y, (w n * F n y) ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) := by
          gcongr
          exact lintegral_tsum_Lp_le (by norm_num) (fun n y => w n * F n y)
            (fun n => (measurable_const.mul (mF n)).aemeasurable)
      _ = κ * ∑' n, w n * (∫⁻ y, F n y ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) := by
          congr 1
          exact tsum_congr fun n => lintegral_const_mul_Lp (by norm_num) _ (mF n).aemeasurable
      _ ≤ κ * ∑' n, w n * (ENNReal.ofReal Z * pairLocalH2 S (3*a) (ψ n)) := by
          gcongr with n
          exact st n
      _ = κ * ENNReal.ofReal Z * ∑' n, w n * pairLocalH2 S (3*a) (ψ n) := by
          rw [mul_assoc κ, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal Z)]
          congr 1
          exact tsum_congr fun n => by ring
      _ ≤ κ * ENNReal.ofReal Z * ENNReal.ofReal (max K 0 * (l:ℝ)^3) := by
          gcongr
          exact hKl.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
      _ = ENNReal.ofReal Q := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hQ]
          field_simp
  -- `Ae` is finite almost everywhere
  have Ifin : (∫⁻ y, Ae y ^ (3:ℝ) ∂μcell) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at L3
    exact ENNReal.ofReal_ne_top (top_le_iff.mp L3)
  have aefin : ∀ᵐ y ∂μcell, Ae y < ⊤ := (ae_lt_top (mAe.pow_const _) Ifin).mono fun y hy => by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hy
    exact lt_irrefl _ hy
  have aefin' : ∀ᵐ y ∂cellMeasure Λ, Ae y < ⊤ := by
    rw [cellMeasure]; exact Measure.ae_smul_measure aefin _
  -- the bound of the force
  set A : Cell → ℝ := fun y => (Ae y).toReal with hA
  have mA : Measurable A := mAe.ennreal_toReal
  have pt (y : Cell) : ENNReal.ofReal (A y ^ (3/2:ℝ)) ≤ Ae y ^ (3/2:ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by norm_num)
  have half : (∫⁻ y, Ae y ^ (3/2:ℝ) ∂μcell) ≤ ENNReal.ofReal (Q ^ (3/2:ℝ)) := by
    calc _ ≤ (∫⁻ y, Ae y ^ (3:ℝ) ∂μcell) ^ (1/2:ℝ) := lintegral_rpow_three_halves_le mAe.aemeasurable
      _ = ((∫⁻ y, Ae y ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ)) ^ (3/2:ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ (ENNReal.ofReal Q) ^ (3/2:ℝ) := ENNReal.rpow_le_rpow L3 (by norm_num)
      _ = _ := ENNReal.ofReal_rpow_of_nonneg Q0 (by norm_num)
  have Alint : (∫⁻ y, ENNReal.ofReal (A y ^ (3/2:ℝ)) ∂μcell) ≤ ENNReal.ofReal (Q ^ (3/2:ℝ)) :=
    (lintegral_mono pt).trans half
  have Apow0 (y : Cell) : 0 ≤ A y ^ (3/2:ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have intA : Integrable (fun y => A y ^ (3/2:ℝ)) μcell := by
    refine ⟨(mA.pow_const _).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [Real.eNorm_of_nonneg (Apow0 _)]
    exact Alint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨A, mA, fun y => ENNReal.toReal_nonneg, intA, ?_, fun U hU => ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ Apow0) (mA.pow_const _).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) Alint
  -- the integral over a set
  let G : Cell → ℝ≥0∞ := fun θ => U.indicator (1 : Cell → ℝ≥0∞) (l • θ)
  have mG : Measurable G := (measurable_const.indicator hU).comp (by fun_prop)
  have msplit (t c : Fin N) : Measurable fun q : SectorConfig N =>
      G (q t).1 * shortSplit a (2*a) (shortPairDist S t c q) :=
    (mG.comp (by fun_prop)).mul ((shortSplit_measurable a (2*a)).comp (shortPairDist_measurable S t c))
  have step (t : Fin N) : (∫⁻ q in (fun q : SectorConfig N => l • (q t).1) ⁻¹' U,
      ‖shortPairForce S η.profile t q‖ₑ ∂mixtureLaw S w ψ) ≤
      ∑ c ∈ Finset.univ.erase t, 8 * ∑' n, w n * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell := by
    have mτ : Measurable fun q : SectorConfig N => l • (q t).1 := by fun_prop
    rw [← lintegral_indicator (mτ hU)]
    calc _ ≤ ∫⁻ q, ∑ c ∈ Finset.univ.erase t, G (q t).1 * shortSplit a (2*a) (shortPairDist S t c q)
          ∂mixtureLaw S w ψ := lintegral_mono fun q => by
            by_cases hq : l • (q t).1 ∈ U
            · rw [indicator_of_mem (show q ∈ (fun q : SectorConfig N => l • (q t).1) ⁻¹' U from hq)]
              simp only [G, indicator_of_mem hq, Pi.one_apply, one_mul]
              exact shortPairForce_enorm_le S hη inside2 (by positivity : (0:ℝ) < 2*a) t q
            · rw [indicator_of_notMem (show q ∉ (fun q : SectorConfig N => l • (q t).1) ⁻¹' U from hq)]
              exact zero_le
      _ = ∑ c ∈ Finset.univ.erase t, ∫⁻ q, G (q t).1 * shortSplit a (2*a) (shortPairDist S t c q)
          ∂mixtureLaw S w ψ := lintegral_finsetSum _ fun c _ => msplit t c
      _ ≤ _ := Finset.sum_le_sum fun c hcm => by
          have ht : t ≠ c := (Finset.ne_of_mem_erase hcm).symm
          rw [mixtureLaw_lintegral S w ψ (msplit t c)]
          calc _ ≤ ∑' n, w n * (8 * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell) :=
                tsum_le_tsum fun n => mul_le_mul_right
                  (state_window_bound Λ hl inside2 ht hζ hc hD hone (ψ n) (hψ n) hU) _
            _ = _ := by
                rw [← ENNReal.tsum_mul_left]
                exact tsum_congr fun n => by ring
  have swap : (∑' n, w n * ∑ t, ∑ c ∈ Finset.univ.erase t, ∑ e, ∫⁻ y in U, D n t c e y ∂μcell) =
      ∑ t, ∑ c ∈ Finset.univ.erase t, ∑' n, w n * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell := by
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  have rhs : (∫⁻ y in U, Ae y ∂cellMeasure Λ) = ENNReal.ofReal Λ.vol * (κ *
      ∑ t, ∑ c ∈ Finset.univ.erase t, ∑' n, w n * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell) := by
    rw [cellMeasure, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← swap]
    congr 1
    rw [lintegral_const_mul _ mT, lintegral_tsum (f := fun n y => w n * F n y)
      fun n => (measurable_const.mul (mF n)).aemeasurable]
    congr 1
    refine tsum_congr fun n => ?_
    rw [lintegral_const_mul _ (mF n), lintegral_finsetSum _ fun t _ => Finset.measurable_sum _
      fun c _ => Finset.measurable_sum _ fun e _ => mD n t c e]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [lintegral_finsetSum _ fun c _ => Finset.measurable_sum _ fun e _ => mD n t c e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lintegral_finsetSum _ fun e _ => mD n t c e]
  have const : ENNReal.ofReal Λ.vol * κ = ENNReal.ofReal ((l:ℝ)^3)⁻¹ * 8 := by
    rw [← ENNReal.ofReal_mul vol.le, show (8:ℝ≥0∞) = ENNReal.ofReal 8 by simp,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  calc _ ≤ ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin N, ∑ c ∈ Finset.univ.erase t,
        8 * ∑' n, w n * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell :=
        mul_le_mul_right (Finset.sum_le_sum fun t _ => step t) _
    _ = ∫⁻ y in U, Ae y ∂cellMeasure Λ := by
        rw [rhs, ← mul_assoc, const, mul_assoc]
        congr 1
        simp_rw [← Finset.mul_sum]
    _ ≤ ∫⁻ y in U, ENNReal.ofReal (A y) ∂cellMeasure Λ :=
        lintegral_mono_ae (ae_restrict_of_ae (aefin'.mono fun y hy => (ENNReal.ofReal_toReal hy.ne).ge))

/-- The bound of the Hessian localized to pairs gives the bound of the absolute short-range force.
-/
theorem uniformShortForceMajorant_of_pairLocalHessian {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {𝒮 : StateFamily M β} {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile)
    (H : PairLocalHessian 𝒮) : UniformShortForceMajorant 𝒮 η := by
  obtain ⟨K, hK⟩ := H (3*a) (mul_pos (by norm_num) hη.radius_pos)
  obtain ⟨C, hC⟩ := exists_shortForce_majorant Λ hη K
  refine ⟨C, ?_⟩
  filter_upwards [hK, hC] with l hKl hCl hl B hB
  exact hCl hl _ B.ψ B.graph (hKl hl B hB)

end ThermalCrystals.Interacting
