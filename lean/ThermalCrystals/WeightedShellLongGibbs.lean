module

public import ThermalCrystals.WeightedShellLongField
public import ThermalCrystals.WeightedTaggedHessianBound
public import ThermalCrystals.TaggedHessianShortAnchorCost

/-!
# The smeared Coulomb energy summed over the shells

The side of the cubes depends on the shell, but the field energy is that of one fixed ball. At
most five shells overlap at every configuration, so the field energy is counted at most five
times. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Convolution
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian RadialCountCutoff

theorem norm_le_three_mul {v : Phys} {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ d, |v d| ≤ D) : ‖v‖ ≤ 3*D := by
  have hs (d : Fin 3) : (v d)^2 ≤ D^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv d) 2
  have e := EuclideanSpace.real_norm_sq_eq v
  simp only [Fin.sum_univ_three] at e
  nlinarith [hs 0, hs 1, hs 2, norm_nonneg v, sq_nonneg D]

/-- The number of electrons in the cubes is at most the smooth electron count. -/
theorem electronCount_le_physicalProfile (S : Lattice) (y : Phys) {R h₀ a : ℝ}
    (ha : 0 < a) (cover : 3*(R+3*h₀) ≤ a) (fit : 2*a < greenInjectivityRadius S)
    {N : ℕ} (x : SectorConfig N) :
    electronCount (patch S (toCell (toCoord S y)) R h₀) x ≤
      ∑ i, (countProfile_cartesian S y ha).val (x i).1 := by
  apply le_trans (electronCount_mono (V := countWindow S y (a/2)) ?_ x)
    (electronCount_le_profileSum S y ha (by linarith) fit x)
  intro t ht
  let v := inputPoint S (toCell (toCoord S y)) t
  have hv (d : Fin 3) : |v d| ≤ R+3*h₀ := (ht d).2
  refine ⟨y+v, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    linarith [norm_le_three_mul ((abs_nonneg _).trans (hv 0)) hv]
  · change toCell (toCoord S (y+v)) = t
    rw [show toCoord S (y+v) = toCoord S y + toCoord S v from Matrix.mulVec_add _ _ _]
    exact chart_inputPoint S _ t

/-- The mean squared change of the smeared Coulomb energy when an electron moves to a random point
`z` of its cube, summed over the cubes and electrons with the weight `K^{m+1}`. -/
def weightedLongAnchorCost {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig (M.q*l^3)) (p : Fin 3 → ℝ) (R h₀ K : ℝ) (m : ℕ)
    (P : FourierMode → Measure Phys) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let h := weightedShellSpacing h₀ K m
  ENNReal.ofReal (K^(m+1)) * ∑ c ∈ labels R h, ∑ i,
    ENNReal.ofReal ((theta S (toCell p) h c (x i).1)^2) *
      ∫⁻ z, ENNReal.ofReal ((∫ t,
        ((η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          S.lift (fun q => coulomb M l hl B.green (moveTag x i q))) (fromCoord S p+t)) *
          (η.profile (t-z) - η.profile (t-inputPoint S (toCell p) (x i).1)))^2) ∂P c

/-- The sum of these terms over the shells in the mixture is bounded by the mean field energy
in a fixed ball. -/
theorem weighted_long_shell_sum (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0:ℝ), ∀ {R h₀ : ℝ}, 0 ≤ R → 0 < h₀ → ∃ b : ℝ, 0 < b ∧
    ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : StateMixture M β l hl) (y : Phys)
      {a : ℝ} (ha : 0 < a) (m J : ℕ) (F : Finset ℕ),
      let S := Λ.supercell l hl
      let count := fun x : SectorConfig (M.q*l^3) => ∑ i, (countProfile_cartesian S y ha).val (x i).1
      let K := fun j : ℕ => 4*(2:ℝ)^j
      let h := fun j => weightedShellSpacing h₀ (K j) m
      3*(R+3*h₀) ≤ a → 2*a < greenInjectivityRadius S →
      ∀ P : SectorConfig (M.q*l^3) → ℕ → FourierMode → Measure Phys,
        (∀ x j c, IsProbabilityMeasure (P x j c)) →
        (∀ x j, j ∈ F → ∀ c ∈ labels R (h j), ∀ᵐ z ∂P x j c, z ∈ closedBall (center (h j) c) (4*h j)) →
        (∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellCutoff j (count x)^2) *
          weightedLongAnchorCost B.toGibbsCell η x (toCoord S y) R h₀ (K j) m (P x j)
          ∂B.truncatedConfigurationLaw J) ≤
        5 * (ENNReal.ofReal (125*C*h₀^4) + ENNReal.ofReal (125*128*h₀^2*smearMass η.profile) *
          ∫⁻ x, ENNReal.ofReal (fieldEnergy (closedBall 0 b)
            (fullSmearChart B.toGibbsCell η x (toCoord S y))) ∂B.configurationLaw) := by
  obtain ⟨C,hC,bound⟩ := weighted_tagged_long_anchor_square Λ η
  obtain ⟨D,hD,collar⟩ := fixed_field_collar η.compact
  refine ⟨C,hC,?_⟩
  intro R h₀ hR hh₀
  let b := 3*(R+5*h₀+D)
  refine ⟨b, by dsimp [b]; positivity, ?_⟩
  intro M l hl β B y a ha m J F S count K h cover fit P prob anchor
  let E := fun x => ENNReal.ofReal (125*(128*h₀^2*smearMass η.profile*
    fieldEnergy (closedBall 0 b) (fullSmearChart B.toGibbsCell η x (toCoord S y)) + C*h₀^4))
  have hs (j : ℕ) : 1 ≤ K j := by
    dsimp [K]; have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j); linarith
  have spacing (j : ℕ) : 0 < h j ∧ h j ≤ h₀ := by
    have hp := one_le_pow₀ (hs j) (n := m)
    have hroot : 1 ≤ Real.sqrt ((K j)^m) := by simpa using Real.sqrt_le_sqrt hp
    have hpos := zero_lt_one.trans_le hroot
    exact ⟨div_pos (div_pos hh₀ hpos) (zero_lt_one.trans_le (hs j)),
      (div_le_self (div_nonneg hh₀.le hpos.le) (hs j)).trans (div_le_self hh₀.le hroot)⟩
  have one (x) (j) (hj : j ∈ F) :
      ENNReal.ofReal (shellCutoff j (count x)^2) *
        weightedLongAnchorCost B.toGibbsCell η x (toCoord S y) R h₀ (K j) m (P x j) ≤
      ENNReal.ofReal (shellCutoff j (count x)^2) * E x := by
    by_cases act : padded j (count x)
    · apply mul_le_mul_right
      have cap := electronCount_le_physicalProfile S y ha cover fit x
      have upper := act.2
      apply bound M l hl β B x (toCoord S y) R h₀ (K j) m hh₀ (hs j) (isCompact_closedBall 0 b)
        (cap.trans (by change count x ≤ 4*2^j; linarith)) _ (P x j) (prob x j) (anchor x j hj)
      intro c hc v hv t ht
      rw [mem_closedBall, dist_zero_right]
      apply norm_le_three_mul (by positivity : 0 ≤ R+5*h₀+D)
      exact collar (spacing j).1 (spacing j).2 c hc v hv t ht
    · simp [shellCutoff_off act]
  let energy := fun x => fieldEnergy (closedBall 0 b) (fullSmearChart B.toGibbsCell η x (toCoord S y))
  have hmass : 0 ≤ smearMass η.profile := integral_nonneg fun _ => sq_nonneg _
  have split (x) : E x = ENNReal.ofReal (125*C*h₀^4) +
      ENNReal.ofReal (125*128*h₀^2*smearMass η.profile) * ENNReal.ofReal (energy x) := by
    have ne : 0 ≤ energy x := integral_nonneg fun _ => sq_nonneg _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    dsimp only [E, energy]
    apply congrArg ENNReal.ofReal
    ring
  have integral_split : ∫⁻ x, E x ∂B.configurationLaw =
      ENNReal.ofReal (125*C*h₀^4) + ENNReal.ofReal (125*128*h₀^2*smearMass η.profile) *
        ∫⁻ x, ENNReal.ofReal (energy x) ∂B.configurationLaw := by
    simp_rw [split]
    rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
  rw [← integral_split]
  refine (finset_sum_lintegral_le _ _).trans ?_
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono' (B.truncatedConfigurationLaw_le J)
  intro x
  calc
    _ ≤ ∑ j ∈ F, ENNReal.ofReal (shellCutoff j (count x)^2) * E x := Finset.sum_le_sum (one x)
    _ = (∑ j ∈ F, ENNReal.ofReal (shellCutoff j (count x)^2)) * E x := by rw [Finset.sum_mul]
    _ ≤ 5 * E x := by
      apply mul_le_mul_left
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      have nn : 0 ≤ count x := Finset.sum_nonneg fun i _ => profile_nonneg S y ha fit (x i).1
      exact (ENNReal.ofReal_le_ofReal (shell_overlap nn F)).trans_eq (by norm_num)

end ThermalCrystals.Interacting
