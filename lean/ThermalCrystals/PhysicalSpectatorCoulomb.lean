import ThermalCrystals.GibbsPairsHardy
import ThermalCrystals.GibbsCellMass

/-! # The local electron Coulomb difference in a physical replacement

The removed and inserted electron see the same frozen spectators. Squaring
the difference of their Coulomb sums costs one spectator count; the fermionic
tag sum costs one more. The damping absorbs both factors into the two-tag
Hardy weights, before averaging in the actual Gibbs state.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff

namespace ThermalCrystals.PhysicalSpectator

/-- The squared local replacement difference in each distinguished tag. The
weight uses the full fourth-power sum over the other tags. -/
def nearCoulombCost {ι : Type*} [Fintype ι] (ε : ℝ) (h : Phys → ℝ) (K U : Set Phys)
    (x : Phys) (X : ι → Phys) : ℝ≥0∞ := by
  classical
  exact ∑ i ∈ hardyWindowTags K X, ENNReal.ofReal
    ((1 + ((hardySpectators U X i).card : ℝ)) *
      Real.exp (-2*ε*∑ j ∈ Finset.univ.erase i, h (X j)^4) *
      (∑ j ∈ hardySpectators U X i, (‖X j - x‖⁻¹ - ‖X j - X i‖⁻¹))^2)

theorem nearCoulombCost_le {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε)
    (h : Phys → ℝ) (K U : Set Phys) (plateau : ∀ y ∈ U, h y = 1)
    (x : Phys) (X : ι → Phys) :
    nearCoulombCost ε h K U x X ≤
      2 * (hardyPairObservable ε K U X (fun _ => x) + hardyPairObservable ε K U X X) := by
  classical
  unfold nearCoulombCost hardyPairObservable
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let t := hardySpectators U X i
  let n := (t.card : ℝ)
  let a (j : ι) := ‖X j - x‖⁻¹
  let b (j : ι) := ‖X j - X i‖⁻¹
  let d := ∑ j ∈ Finset.univ.erase i, h (X j)^4
  have nn : 0 ≤ n := by dsimp [n]; positivity
  have one (j) (hj : j ∈ t) : h (X j)^4 = 1 := by rw [plateau _ ((mem_hardySpectators ..).1 hj).2]; norm_num
  have mass : n ≤ d := by
    calc
      n = ∑ j ∈ t, h (X j)^4 := by simp [n, Finset.sum_congr rfl one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_erase.mpr ⟨((mem_hardySpectators ..).1 hj).1, Finset.mem_univ _⟩)
        (fun _ _ _ => by positivity)
  have ex : Real.exp (-2*ε*d) ≤ Real.exp (-(2*ε*n)) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left mass hε.le])
  let A := ∑ j ∈ t, a j^2
  let B := ∑ j ∈ t, b j^2
  have A0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have B0 : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have delta : (∑ j ∈ t, (a j-b j))^2 ≤ n*(2*(A+B)) := by
    apply (sq_sum_le_card_mul_sum_sq (s := t) (f := fun j => a j-b j)).trans
    apply mul_le_mul_of_nonneg_left _ nn
    dsimp only [A,B]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (a j+b j)])
  let w := (1+n)^2 * Real.exp (-(2*ε*n))
  have scalar : (1+n)*Real.exp (-2*ε*d)*(∑ j ∈ t, (a j-b j))^2 ≤ 2*(w*A + w*B) := by
    calc
      _ ≤ (1+n)*Real.exp (-(2*ε*n)) * (n*(2*(A+B))) := mul_le_mul
        (mul_le_mul_of_nonneg_left ex (by positivity)) delta (sq_nonneg _) (by positivity)
      _ ≤ (1+n)*Real.exp (-(2*ε*n)) * ((1+n)*(2*(A+B))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = _ := by dsimp [w]; ring
  have lifted := ENNReal.ofReal_le_ofReal scalar
  have weight : 0 ≤ w := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_add
    (mul_nonneg weight A0) (mul_nonneg weight B0), ENNReal.ofReal_mul weight, ENNReal.ofReal_mul weight] at lifted
  simp only [A,B,ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg (a j)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg (b j)), ENNReal.ofReal_ofNat] at lifted
  change _ ≤ 2 * (ENNReal.ofReal w * (∑ j ∈ t, ENNReal.ofReal ((‖X j - x‖ ^ 2)⁻¹)) +
    ENNReal.ofReal w * (∑ j ∈ t, ENNReal.ofReal ((‖X j - X i‖^2)⁻¹)))
  simpa only [a,b,inv_pow] using lifted


private theorem sum_measurable_window {α ι R : Type*} [MeasurableSpace α] [Fintype ι]
    [MeasurableSpace R] [AddCommMonoid R] [MeasurableAdd₂ R]
    (t : α → Finset ι) (ht : ∀ i, MeasurableSet {q | i ∈ t q})
    (g : ι → α → R) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun q => ∑ i ∈ t q, g i q) := by
  classical
  have eqn (q : α) : (∑ i ∈ t q, g i q) = ∑ i, {q | i ∈ t q}.indicator (g i) q := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
    simp
  simp_rw [eqn]
  exact Finset.measurable_fun_sum _ fun i _ => (hg i).indicator (ht i)

private theorem spectator_membership_measurable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {U : Set Phys} (hU : MeasurableSet U) {pos : α → ι → Phys}
    (hp : ∀ i, Measurable fun q => pos q i) (i j : ι) :
    MeasurableSet {q | j ∈ hardySpectators U (pos q) i} := by
  by_cases h : j = i
  · simp [mem_hardySpectators, h]
  · have setEq : {q | j ∈ hardySpectators U (pos q) i} = (fun q => pos q j) ⁻¹' U := by
      ext q
      exact (mem_hardySpectators ..).trans (and_iff_right h)
    rw [setEq]
    exact hU.preimage (hp j)

private theorem spectator_card_measurable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {U : Set Phys} (hU : MeasurableSet U) {pos : α → ι → Phys}
    (hp : ∀ i, Measurable fun q => pos q i) (i : ι) :
    Measurable fun q => (hardySpectators U (pos q) i).card := by
  simpa using sum_measurable_window (fun q => hardySpectators U (pos q) i)
    (spectator_membership_measurable hU hp i) (fun _ _ => (1 : ℕ)) (fun _ => measurable_const)

theorem hardy_pair_measurable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {ε : ℝ}
    {K U : Set Phys} (hK : MeasurableSet K) (hU : MeasurableSet U) {pos center : α → ι → Phys}
    (hp : ∀ i, Measurable fun q => pos q i) (hc : ∀ i, Measurable fun q => center q i) :
    Measurable fun q => hardyPairObservable ε K U (pos q) (center q) := by
  apply sum_measurable_window (fun q => hardyWindowTags K (pos q)) (fun i => by
    simp only [mem_hardyWindowTags]
    exact hK.preimage (hp i))
  intro i
  apply ((Measurable.of_discrete (f := hardySpectatorWeight ε)).comp (spectator_card_measurable hU hp i)).mul
  apply sum_measurable_window (fun q => hardySpectators U (pos q) i) (spectator_membership_measurable hU hp i)
  intro j
  change Measurable (fun q => ENNReal.ofReal (‖pos q j-center q i‖^2)⁻¹)
  exact (((hp j).sub (hc i)).norm.pow_const 2).inv.ennreal_ofReal

theorem nearCoulombCost_measurable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {ε : ℝ} {h : Phys → ℝ} (hm : Measurable h) {K U : Set Phys}
    (hK : MeasurableSet K) (hU : MeasurableSet U) (x : Phys) {pos : α → ι → Phys}
    (hp : ∀ i, Measurable fun q => pos q i) :
    Measurable fun q => nearCoulombCost ε h K U x (pos q) := by
  classical
  apply sum_measurable_window (fun q => hardyWindowTags K (pos q)) (fun i => by
    simp only [mem_hardyWindowTags]
    exact hK.preimage (hp i))
  intro i
  apply Measurable.ennreal_ofReal
  apply Measurable.mul
  · apply Measurable.mul
    · exact measurable_const.add ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp (spectator_card_measurable hU hp i))
    · apply Real.measurable_exp.comp
      exact measurable_const.mul (Finset.measurable_fun_sum _ (fun j _ => (hm.comp (hp j)).pow_const 4))
  · have dh := sum_measurable_window (fun q => hardySpectators U (pos q) i) (spectator_membership_measurable hU hp i)
        (fun j q => ‖pos q j-x‖⁻¹ - ‖pos q j-pos q i‖⁻¹)
        (fun j => ((hp j).sub measurable_const).norm.inv.sub ((hp j).sub (hp i)).norm.inv)
    exact dh.pow_const (2 : ℕ)

end ThermalCrystals.PhysicalSpectator

namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- An observable of the local replacement, in the actual configuration law.
This estimate preserves the canonical weights, spin trace, and supercell
measure. Its one analytic budget is the localized kinetic form of the physical
kets used in the two-tag Hardy theorem. -/
theorem GibbsCell.nearCoulombCost_bound (B : GibbsCell M β l hl) (b : Fin 3 → ℝ)
    {K U : Set Phys} (hK : MeasurableSet K) (hU : MeasurableSet U) (hKU : K ⊆ U)
    (hUD : U ⊆ hardyChartRegion (Λ.supercell l hl) b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχD : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (hone : ∀ y ∈ U, χ y = 1) (h : Phys → ℝ) (plateau : ∀ y ∈ U, h y = 1)
    {ε : ℝ} (hε : 0 < ε) {x : Phys} (hx : x ∈ K) :
    let S := Λ.supercell l hl
    let pos (q : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) := hardyChartPosition S b (q i).1
    let Q := ∑' j, ENNReal.ofReal (canonicalGibbs B.levels j) *
      hardySectorBudget S b χ U (B.ψ j) (fun i k => hardySectorGradient S (B.ψ j) i k)
    Q < ⊤ → ∀ F : SectorConfig (M.q*l^3) → ℝ≥0∞, Measurable F →
      (∀ q, F q ≤ nearCoulombCost ε h K U x (pos q)) →
      (∫⁻ q, F q ∂B.configurationLaw) ≤ 4 * (8 * ENNReal.ofReal (1 + 48 / (2*ε)^3)) * Q := by
  intro S pos Q finite F hF comp
  let p (j : ℕ) := ENNReal.ofReal (canonicalGibbs B.levels j)
  let D (j : ℕ) (q : SectorConfig (M.q*l^3)) := ENNReal.ofReal (‖B.ψ j q‖^2)
  let R (q : SectorConfig (M.q*l^3)) := hardyPairObservable ε K U (pos q) (fun _ => x)
  let V (q : SectorConfig (M.q*l^3)) := hardyPairObservable ε K U (pos q) (pos q)
  have hardy := spectator_two_hardy_bounds S b hK hU hKU hUD hχ hχc hχD hone p B.ψ
    (fun j => (B.graph j).memH1) finite hε x hx
  have hp (i : Fin (M.q*l^3)) : Measurable (fun q => pos q i) :=
    ((measurePreserving_hardyChartPosition S b).measurable.comp measurable_fst).comp (measurable_pi_apply i)
  have hmR : Measurable R := hardy_pair_measurable hK hU hp (fun _ => measurable_const)
  rw [B.lintegral_observable F hF]
  have major (j : ℕ) : (∫⁻ q, D j q * F q ∂fermionConfigMeasure S _) ≤
      2 * ((∫⁻ q, R q * D j q ∂fermionConfigMeasure S _) +
        ∫⁻ q, V q * D j q ∂fermionConfigMeasure S _) := by
    calc
      _ ≤ ∫⁻ q, 2 * (R q * D j q + V q * D j q) ∂fermionConfigMeasure S _ := by
        apply lintegral_mono
        intro q
        calc
          _ ≤ D j q * (2*(R q + V q)) :=
            mul_le_mul_right (comp q |>.trans (nearCoulombCost_le hε h K U plateau x (pos q))) _
          _ = _ := by ring
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        have hR : Measurable (fun q => R q * D j q) := hmR.mul
          (((Lp.stronglyMeasurable (B.ψ j)).measurable.norm.pow_const 2).ennreal_ofReal)
        exact le_of_eq (congrArg (fun t => 2*t) (lintegral_add_left (μ := fermionConfigMeasure S _) hR (fun q => V q * D j q)))
  let scale := 8 * ENNReal.ofReal (1 + 48 / (2*ε)^3)
  calc
    _ ≤ ∑' j, 2 * (p j * (∫⁻ q, R q * D j q ∂fermionConfigMeasure S _) +
        p j * ∫⁻ q, V q * D j q ∂fermionConfigMeasure S _) := by
      apply tsum_le_tsum
      intro j
      apply (mul_le_mul_right (major j) (p j)).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, tsum_add]
      calc
        _ ≤ 2*(scale*Q + scale*Q) := mul_le_mul_right (add_le_add hardy.1 hardy.2.1) 2
        _ = _ := by ring

/-- The actual damped squared replacement difference integrated over the
interacting Gibbs configuration law. -/
theorem GibbsCell.nearCoulombCost_expectation (B : GibbsCell M β l hl) (b : Fin 3 → ℝ)
    {K U : Set Phys} (hK : MeasurableSet K) (hU : MeasurableSet U) (hKU : K ⊆ U)
    (hUD : U ⊆ hardyChartRegion (Λ.supercell l hl) b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχD : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (hone : ∀ y ∈ U, χ y = 1) {h : Phys → ℝ} (hm : Measurable h) (plateau : ∀ y ∈ U, h y = 1)
    {ε : ℝ} (hε : 0 < ε) {x : Phys} (hx : x ∈ K) :
    let S := Λ.supercell l hl
    let pos (q : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) := hardyChartPosition S b (q i).1
    let Q := ∑' j, ENNReal.ofReal (canonicalGibbs B.levels j) *
      hardySectorBudget S b χ U (B.ψ j) (fun i k => hardySectorGradient S (B.ψ j) i k)
    Q < ⊤ → (∫⁻ q, nearCoulombCost ε h K U x (pos q) ∂B.configurationLaw) ≤
      4 * (8 * ENNReal.ofReal (1 + 48 / (2*ε)^3)) * Q := by
  intro S pos Q finite
  apply B.nearCoulombCost_bound b hK hU hKU hUD hχ hχc hχD hone h plateau hε hx finite
  · apply nearCoulombCost_measurable hm hK hU
    intro i
    exact ((measurePreserving_hardyChartPosition S b).measurable.comp measurable_fst).comp (measurable_pi_apply i)
  · exact fun _ => le_rfl

end ThermalCrystals.PhysicalBoundary
