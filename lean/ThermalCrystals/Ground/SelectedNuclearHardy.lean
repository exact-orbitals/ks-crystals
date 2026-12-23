module

public import ThermalCrystals.Ground.TagNuclearAbsorption
public import ThermalCrystals.TaggedHessianShortTagCost
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.CellMeasure
public import ThermalCrystals.L2Norm

/-! # The nuclear attraction of a confined particle as a multiplication operator

A particle that stays in a fixed ball meets boundedly many nuclei. The Hardy inequality in one
chart bounds the square of the nuclear potential by the squared gradient of the particle and
the mass, with one constant for every supercell.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting Transport ForceBalance TaggedHessian

variable {Λ : Lattice}

/-- **Poles in one chart.** For a smooth cutoff supported in one chart, the square of a finite
sum of Coulomb poles is bounded by the gradient of the localized vector. -/
theorem poles_chart_sq_le {n : ℕ} (S : Lattice) (u : SpaceSpinL2 S (n + 1)) (hu : sectorMemH1 S u)
    (i : Fin (n + 1)) (b : Fin 3 → ℝ) {χ : Phys → ℝ} (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (inside : tsupport χ ⊆ hardyChartRegion S b)
    {ι : Type*} (J : Finset ι) (a : ι → Phys) (c : ι → ℝ) :
    let μ := fermionConfigMeasure S (n + 1)
    let pos := fun x : SectorConfig (n + 1) => chartLift S b (x i).1
    ∫⁻ x, ENNReal.ofReal ((∑ k ∈ J, c k / ‖pos x - a k‖) ^ 2 * χ (pos x) ^ 2) *
        ENNReal.ofReal (‖u x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (4 * J.card * ∑ k ∈ J, c k ^ 2) *
        ((∫⁻ x, ENNReal.ofReal (2 * ‖fderiv ℝ χ (pos x)‖ ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2) ∂μ) +
          ∫⁻ x, ENNReal.ofReal (2 * χ (pos x) ^ 2) *
            ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖ ^ 2) ∂μ) := by
  intro μ pos
  have zero (y : Phys) (hy : y ∉ hardyChartRegion S b) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy (inside h)
  have gzero (y : Phys) (hy : y ∉ hardyChartRegion S b) : fderiv ℝ χ y = 0 :=
    fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hy (inside h)
  have cχ : Continuous χ := smooth.continuous
  have cdχ : Continuous (fderiv ℝ χ) := smooth.continuous_fderiv (by simp)
  let V (y : Phys) := ∑ k ∈ J, c k / ‖y - a k‖
  have mU : Measurable fun x : SectorConfig (n + 1) => ENNReal.ofReal (‖u x‖ ^ 2) :=
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  have mD : Measurable fun x : SectorConfig (n + 1) =>
      ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖ ^ 2) :=
    (Finset.measurable_fun_sum _ fun j _ =>
      (Lp.stronglyMeasurable (hardySectorGradient S u i j)).measurable.norm.pow_const
        2).ennreal_ofReal
  have mV : Measurable V := Finset.measurable_fun_sum _ fun k _ => by fun_prop
  have h₀ : Measurable fun y : Phys => ENNReal.ofReal (V y ^ 2 * χ y ^ 2) :=
    ((mV.pow_const 2).mul (cχ.measurable.pow_const 2)).ennreal_ofReal
  have h₁ : Measurable fun y : Phys => ENNReal.ofReal (2 * ‖fderiv ℝ χ y‖ ^ 2) := by fun_prop
  have h₂ : Measurable fun y : Phys => ENNReal.ofReal (2 * χ y ^ 2) := by fun_prop
  have T₀ := chart_lintegral S i b h₀ (fun y hy => by simp [zero y hy]) mU
  have T₁ := chart_lintegral S i b h₁ (fun y hy => by simp [gzero y hy]) mU
  have T₂ := chart_lintegral S i b h₂ (fun y hy => by simp [zero y hy]) mD
  change ∫⁻ x, ENNReal.ofReal (V (pos x) ^ 2 * χ (pos x) ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2) ∂μ ≤ _
  change ∫⁻ x, ENNReal.ofReal (V (pos x) ^ 2 * χ (pos x) ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2) ∂μ = _
    at T₀
  have mC := (chartTag_preserving S b i).measurable
  have mA : Measurable fun z : TagFibre n => ∫⁻ y, ENNReal.ofReal (2 * ‖fderiv ℝ χ y‖ ^ 2) *
      ENNReal.ofReal (‖u (chartTag S i (z, y))‖ ^ 2) :=
    ((h₁.comp measurable_snd).mul (mU.comp mC)).lintegral_prod_right'
  rw [T₀, T₁, T₂, ← lintegral_add_left mA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [fibre_many_pole_hardy (ι := ι) S b i χ smooth compact inside u hu]
    with z hz
  obtain ⟨hint, hbd⟩ := hz J a c
  let w (y : Phys) := u (chartTag S i (z, y))
  let g (j : Fin 3) (y : Phys) := hardySectorGradient S u i j (chartTag S i (z, y))
  have m₂ : Measurable fun y => ENNReal.ofReal (2 * χ y ^ 2) *
      ENNReal.ofReal (∑ j, ‖g j y‖ ^ 2) :=
    h₂.mul (mD.comp (mC.comp (measurable_const.prodMk measurable_id)))
  have left : ∫⁻ y, ENNReal.ofReal (V y ^ 2 * χ y ^ 2) * ENNReal.ofReal (‖w y‖ ^ 2) =
      ENNReal.ofReal (∫ y, V y ^ 2 * (χ y ^ 2 * ‖w y‖ ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity)]
    exact lintegral_congr fun y => by rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine left.trans_le ((ENNReal.ofReal_le_ofReal hbd).trans ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)]
  refine mul_le_mul' le_rfl ((add_le_add
    (shell_ofReal_integral_le_lintegral (μ := volume) fun _ => sq_nonneg _)
    (shell_ofReal_integral_le_lintegral (μ := volume) fun _ => sq_nonneg _)).trans
      ((le_lintegral_add _ _).trans ?_))
  change _ ≤ (∫⁻ y, ENNReal.ofReal (2 * ‖fderiv ℝ χ y‖ ^ 2) * ENNReal.ofReal (‖w y‖ ^ 2)) +
    ∫⁻ y, ENNReal.ofReal (2 * χ y ^ 2) * ENNReal.ofReal (∑ j, ‖g j y‖ ^ 2)
  rw [← lintegral_add_right _ m₂]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (fibreGrad_sq_le χ y (w y) fun j => g j y)

/-- The nuclear potential differs from the poles of the nuclei near the point by a bounded
amount. -/
theorem abs_nuclearPotential_le_poles (M : NeutralMotif Λ) :
    ∃ a > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (y : Phys),
        (∀ p, crystalNucleus M p ≠ y) →
        ∀ J : Finset ((_ : M.Site) × (Fin 3 → ℤ)),
          (∀ p, ‖crystalNucleus M p - y‖ < a → p ∈ J) →
          |nuclearPotential M l hl Ĝ.value (reducePosition (Λ.supercell l hl) y)| ≤
            B + ∑ p ∈ J, M.charge p.1 / ‖y - crystalNucleus M p‖ := by
  obtain ⟨a, ha, sep⟩ := exists_nuclei_separated M
  have ha' : 0 < a / 4 := by positivity
  obtain ⟨B₁, hB₁, V₁⟩ := nuclearPotential_near_centre M ha
  obtain ⟨B₂, hB₂, V₂⟩ := nuclearPotential_near_centre M ha'
  refine ⟨a / 4, ha', B₁ + B₂, by positivity, fun l hl G hG Ĝ y hy J hJ => ?_⟩
  have nn (p) : 0 ≤ M.charge p.1 / ‖y - crystalNucleus M p‖ :=
    div_nonneg (M.charge_pos _).le (norm_nonneg _)
  by_cases near : ∃ p, ‖y - crystalNucleus M p‖ < a / 4
  · obtain ⟨p, hp⟩ := near
    have h := V₁ (sep p) l hl hG Ĝ y hy hp
    rw [centreCharge_crystalNucleus] at h
    have h₁ := Finset.single_le_sum (fun q _ => nn q) (hJ p (by rwa [norm_sub_rev]))
    have h₂ := nn p
    rw [abs_le] at h ⊢
    constructor <;> linarith
  · push Not at near
    have own : ChartSeparated M y (a / 4) := fun p => Or.inr (near p)
    have h := V₂ own l hl hG Ĝ y hy (by rw [sub_self, norm_zero]; positivity)
    rw [sub_self, norm_zero, div_zero, sub_zero] at h
    have := Finset.sum_nonneg fun q (_ : q ∈ J) => nn q
    linarith

/-- **The nuclear potential of a confined particle.** On vectors that vanish unless particle `i`
lies in a fixed ball, multiplication by the nuclear potential at that particle is bounded by
its gradient and the mass, uniformly in the supercell and in the position of the ball. -/
theorem nuclearPotential_mul_sq_le (M : NeutralMotif Λ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (y₀ : Phys) {N : ℕ} (i : Fin N)
        (u X : SpaceSpinL2 (Λ.supercell l hl) N), sectorMemH1 (Λ.supercell l hl) u →
        (∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) N,
          (x i).1 ∉ torusBall (Λ.supercell l hl) y₀ ρ → u x = 0) →
        X =ᵐ[fermionConfigMeasure (Λ.supercell l hl) N]
          (fun x => (nuclearPotential M l hl E.cell.green (x i).1 : ℂ) * u x) →
        ‖X‖ ^ 2 ≤
          C * (∑ d : Fin 3, ‖hardySectorGradient (Λ.supercell l hl) u i d‖ ^ 2 + ‖u‖ ^ 2) := by
  classical
  let _ := M.fintypeSite
  obtain ⟨a, ha, B, hB, poles⟩ := abs_nuclearPotential_le_poles M
  obtain ⟨m, hm⟩ := nucleiBall_card_le M (ρ + a)
  obtain ⟨D, hD, der⟩ := ballCount_fderiv_bound hρ
  obtain ⟨L₀, fit⟩ := Filter.eventually_atTop.1
    (eventually_windowFit Λ (a := 4 * ρ))
  let Q := ∑ s, M.charge s
  have charge (s : M.Site) : 0 ≤ M.charge s ∧ M.charge s ≤ Q :=
    ⟨(M.charge_pos s).le,
      Finset.single_le_sum (fun s _ => (M.charge_pos s).le) (Finset.mem_univ s)⟩
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun s _ => (charge s).1
  let K := 4 * (m : ℝ) * (m * Q ^ 2)
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * B ^ 2 + 2 * (K * (2 * D ^ 2 + 2)), by positivity, L₀,
    fun l hl large E y₀ N i u X hu ball hX => ?_⟩
  obtain _ | n := N
  · exact i.elim0
  let S := Λ.supercell l hl
  let μ := fermionConfigMeasure S (n + 1)
  let V := nuclearPotential M l hl E.cell.green
  have W := fit l large hl
  let b := windowChartBase S y₀
  let χ := ballCount y₀ ρ
  let pos (x : SectorConfig (n + 1)) := chartLift S b (x i).1
  let J := nucleiBall M y₀ (ρ + a)
  let P (y : Phys) := ∑ p ∈ J, M.charge p.1 / ‖y - crystalNucleus M p‖
  obtain ⟨g, hg⟩ := E.exists_greenLocalRepresentative
  -- The potential in the chart.
  have phys : ∀ᵐ y : Phys, y ∈ closedBall y₀ ρ → |V (reducePosition S y)| ≤ B + P y := by
    filter_upwards [E.ae_greenRep_nucleus,
      ae_all_iff.2 fun p => (quasiMeasurePreserving_greenProjection_sub S 0
        (reducePosition S (crystalNucleus M p))).ae (measure_eq_zero_iff_ae_notMem.1
          μcell_singleton_zero)] with y rep off hy
    have e : V (reducePosition S y) = nuclearPotential M l hl g.value (reducePosition S y) := by
      change nuclearPotential _ _ _ _ _ = _
      unfold nuclearPotential
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hg]
      exact congrArg _ (rep j s).symm
    rw [e]
    refine poles l hl E.cell.green_eq g y (fun p hp => off p ?_) J fun p hp =>
      mem_nucleiBall.2 ?_
    · rw [zero_add, mem_singleton_iff, sub_eq_zero, hp]
      rfl
    · rw [mem_closedBall, dist_eq_norm] at hy
      have := norm_sub_le_norm_sub_add_norm_sub (crystalNucleus M p) y y₀
      linarith
  have tag : ∀ᵐ x ∂μ, pos x ∈ closedBall y₀ ρ → |V (reducePosition S (pos x))| ≤ B + P (pos x) := by
    have cell : ∀ᵐ θ ∂cellMeasure S, chartLift S b θ ∈ closedBall y₀ ρ →
        |V (reducePosition S (chartLift S b θ))| ≤ B + P (chartLift S b θ) :=
      (measurePreserving_hardyChartPosition S b).quasiMeasurePreserving.ae (ae_restrict_of_ae phys)
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin (n + 1) => spaceSpinMeasure S)
      i).ae (Measure.quasiMeasurePreserving_fst.ae cell)
  have point : ∀ᵐ x ∂μ, ‖X x‖ ^ 2 ≤ 2 * B ^ 2 * ‖u x‖ ^ 2 +
      2 * (P (pos x) ^ 2 * χ (pos x) ^ 2 * ‖u x‖ ^ 2) := by
    filter_upwards [tag, ball, hX] with x h₁ h₂ h₃
    by_cases hx : (x i).1 ∈ torusBall S y₀ ρ
    · obtain ⟨y, hy, e⟩ := hx
      have hp : pos x = y := by
        change chartLift S b (x i).1 = y
        rw [← e]
        exact W.pos y₀ (closedBall_subset_closedBall (by linarith) hy)
      have h := h₁ (hp ▸ hy)
      rw [hp, show reducePosition S y = (x i).1 from e] at h
      rw [h₃, hp, show χ y = 1 from ballCount_plateau y₀ hρ hy, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith [mul_nonneg (sub_nonneg.2 h') (sq_nonneg ‖u x‖),
        mul_nonneg (sq_nonneg (B - P y)) (sq_nonneg ‖u x‖)]
    · rw [h₃, h₂ hx]
      simp
  let G := ∑ d : Fin 3, ‖hardySectorGradient S u i d‖ ^ 2
  have mass (w : SpaceSpinL2 S (n + 1)) :
      ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ∂μ = ENNReal.ofReal (‖w‖ ^ 2) := by
    rw [← integral_norm_sq_Lp, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_Lp w)
      (ae_of_all _ fun _ => sq_nonneg _)]
  have mu : Measurable fun x : SectorConfig (n + 1) => ENNReal.ofReal (‖u x‖ ^ 2) :=
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  have first : ∫⁻ x, ENNReal.ofReal (2 * ‖fderiv ℝ χ (pos x)‖ ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2)
      ∂μ ≤ ENNReal.ofReal (2 * D ^ 2 * ‖u‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ← mass, ← lintegral_const_mul _ mu]
    refine lintegral_mono fun x => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (der _ _) 2) two_pos.le
  have second : ∫⁻ x, ENNReal.ofReal (2 * χ (pos x) ^ 2) *
      ENNReal.ofReal (∑ d, ‖hardySectorGradient S u i d x‖ ^ 2) ∂μ ≤ ENNReal.ofReal (2 * G) := by
    have e : ENNReal.ofReal G = ∫⁻ x, ENNReal.ofReal (∑ d, ‖hardySectorGradient S u i d x‖ ^ 2)
        ∂μ := by
      simp only [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, G]
      rw [lintegral_finsetSum _ fun d _ =>
        ((Lp.stronglyMeasurable (hardySectorGradient S u i d)).measurable.norm.pow_const
          2).ennreal_ofReal]
      exact Finset.sum_congr rfl fun d _ => (mass _).symm
    rw [ENNReal.ofReal_mul two_pos.le, e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h := ballCount_range y₀ ρ (pos x)
    exact mul_le_of_le_one_right two_pos.le (pow_le_one₀ h.1 h.2)
  have number : 4 * (J.card : ℝ) * ∑ p ∈ J, M.charge p.1 ^ 2 ≤ K := by
    have h : (J.card : ℝ) ≤ m := by exact_mod_cast hm y₀
    refine mul_le_mul (by linarith) ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    refine (Finset.sum_le_card_nsmul J _ (Q ^ 2) fun p _ =>
      pow_le_pow_left₀ (charge p.1).1 (charge p.1).2 2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hardy := (poles_chart_sq_le S u hu i b (ballCount_smooth y₀ ρ)
    ((isCompact_closedBall y₀ (2 * ρ)).of_isClosed_subset (isClosed_tsupport _)
      (ballCount_support y₀ hρ)) (fun y hy => (windowChart_pos S y₀ y (W.coord _ (by
        have := ballCount_support y₀ hρ hy
        rw [mem_closedBall, dist_eq_norm] at this
        linarith))).2) J (crystalNucleus M) fun p => M.charge p.1).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal number) (add_le_add first second))
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK] at hardy
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [← mass X]
  have m₂ : Measurable fun x => ENNReal.ofReal (2 * B ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2) :=
    mu.const_mul _
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (2 * B ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2) + ENNReal.ofReal 2 *
        (ENNReal.ofReal (P (pos x) ^ 2 * χ (pos x) ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2))) ∂μ := by
        refine lintegral_mono_ae (point.mono fun x hx => (ENNReal.ofReal_le_ofReal hx).trans_eq ?_)
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (p := 2) (q := P (pos x) ^ 2 * χ (pos x) ^ 2 * ‖u x‖ ^ 2) two_pos.le,
          ENNReal.ofReal_mul (p := P (pos x) ^ 2 * χ (pos x) ^ 2) (by positivity)]
    _ ≤ ENNReal.ofReal (2 * B ^ 2 * ‖u‖ ^ 2) +
        ENNReal.ofReal 2 * ENNReal.ofReal (K * (2 * D ^ 2 * ‖u‖ ^ 2 + 2 * G)) := by
        rw [lintegral_add_left m₂, lintegral_const_mul _ mu, mass,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)]
        exact add_le_add le_rfl (mul_le_mul' le_rfl hardy)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        change _ ≤ _ * (G + ‖u‖ ^ 2)
        have h₁ : 0 ≤ K * ‖u‖ ^ 2 := by positivity
        have h₂ : 0 ≤ K * D ^ 2 * G := by positivity
        have h₃ : 0 ≤ B ^ 2 * G := by positivity
        nlinarith

end ThermalCrystals.Ground
