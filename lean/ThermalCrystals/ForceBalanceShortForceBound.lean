module

public import ThermalCrystals.ForceBalanceShortPairRows
public import ThermalCrystals.ForceBalanceForceTerms
public import ThermalCrystals.ForceBalanceLongPairForce
public import ThermalCrystals.EuclideanWeyl
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import ThermalCrystals.CellCoordinates

/-! # The uniform bound of the short-range force

If the centred chart of the supercell contains the support of the short-range kernel, the force of
the short-range pair energy on an electron is `shortPairForce`. Suppose that its absolute value has
a density in `L^{3/2}`, uniformly in the supercell. Then the force on the electrons with spin in
any set `S` has a density in `L^{3/2}` with a uniform bound. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal NNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
variable {L : Lattice} {M : NeutralMotif L} {l : ℕ} {hl : 1≤l} {β : ℝ}
local notation "N" => M.q*l^3
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- If the integrals of the absolute value of a force over all sets are at most those of a
function `A`, then the force has a density of absolute value at most `A`. -/
theorem StateMixture.force_of_window_majorant (B : StateMixture M β l hl)
    (mark : Fin N → SectorConfig N → Phys) (hm : ∀ i, Measurable (mark i))
    (mi : ∀ i, Integrable (mark i) B.configurationLaw) (A : Cell → ℝ) (hA : Integrable A (cellMeasure L))
    (major : ∀ U, MeasurableSet U → (∫ z in U ×ˢ univ, ‖z.2‖ ∂B.foldedForceLaw mark) ≤
      ∫ y in U, A y ∂cellMeasure L) :
    ∃ F : Cell → Phys, Integrable F (cellMeasure L) ∧
      (∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure L) =
        ∫ z in U ×ˢ univ, z.2 ∂B.foldedForceLaw mark) ∧
      ∀ᵐ x ∂cellMeasure L, ‖F x‖ ≤ A x := by
  let η := B.foldedForceLaw mark
  let ρ (x : Cell) := (B.primitiveDensity x).toNNReal
  have mρ : Measurable ρ := B.measurable_primitiveDensity.real_toNNReal
  have marg : η.fst = (cellMeasure L).withDensity fun x => (ρ x:ℝ≥0∞) :=
    (B.foldedForceLaw_fst hm).trans B.primitiveDensity_represents
  have im : Integrable (fun z : Cell × Phys => z.2) η :=
    (B.foldedForceLaw_observable hm measurable_snd.stronglyMeasurable mi).1
  let F := longForceDensity η ρ (fun y => y) im
  let G := longForceDensity η ρ (fun y => ‖y‖) im.norm
  have inF : Integrable F (cellMeasure L) := by
    have h := im.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have inG : Integrable G (cellMeasure L) := by
    have h := im.norm.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have cap : G ≤ᵐ[cellMeasure L] A := ae_le_of_forall_setIntegral_le inG hA (fun U m _ =>
    (longForceDensity_pairing (mark:=fun y : Phys => ‖y‖) mρ marg im.norm m).le.trans (major U m))
  refine ⟨F,inF,fun _ h => longForceDensity_pairing (mark:=fun y : Phys => y) mρ marg im h,?_⟩
  filter_upwards [cap] with x hx
  apply LE.le.trans _ hx
  change ‖(ρ x:ℝ) • (∫ y, y ∂η.condKernel x)‖ ≤ (ρ x:ℝ)*(∫ y, ‖y‖ ∂η.condKernel x)
  rw [norm_smul,Real.norm_of_nonneg (ρ x).coe_nonneg]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (ρ x).coe_nonneg

/-- The integral over a set of the absolute value of a force is the average per unit cell of
the sum over the electrons in this set. -/
theorem StateMixture.folded_window_lintegral (B : StateMixture M β l hl)
    (mark : Fin N → SectorConfig N → Phys) (hm : ∀ i, Measurable (mark i))
    (U : Set Cell) (hU : MeasurableSet U) :
    (∫⁻ z in U ×ˢ univ, ‖z.2‖ₑ ∂B.foldedForceLaw mark) = ENNReal.ofReal ((l:ℝ)^3)⁻¹ *
      ∑ i : Fin N, ∫⁻ q in (fun q : SectorConfig N => l • (q i).1) ⁻¹' U, ‖mark i q‖ₑ ∂B.configurationLaw := by
  have hs : MeasurableSet (U ×ˢ (univ : Set Phys)) := hU.prod MeasurableSet.univ
  have mo (i : Fin N) : Measurable (fun q : SectorConfig N => (l • (q i).1, mark i q)) :=
    (by fun_prop : Measurable (fun x : SectorConfig N => l • (x i).1)).prodMk (hm i)
  unfold StateMixture.foldedForceLaw
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_sum _ hs, lintegral_sum_measure,
    tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫⁻ z in U ×ˢ univ, ‖z.2‖ₑ ∂B.configurationLaw.map (fun q : SectorConfig N => (l • (q i).1, mark i q))) = _
  rw [setLIntegral_map hs measurable_snd.eNorm (mo i)]
  congr 2
  ext q
  simp

/-- If the absolute value of a force is bounded by a function `A` with integrable power `3/2`,
then the force has a density in `L^{3/2}` with the bound given by `A`. -/
theorem StateMixture.force_of_majorant (B : StateMixture M β l hl) {G : Fin N → SectorConfig N → Phys}
    (hg : ∀ i, Measurable (G i)) {A : Cell → ℝ} (mA : Measurable A) (A0 : ∀ y, 0 ≤ A y)
    (Ai : Integrable (fun y => A y^(3/2:ℝ)) μcell)
    (win : ∀ U, MeasurableSet U → ENNReal.ofReal ((l:ℝ)^3)⁻¹ *
        ∑ i : Fin N, ∫⁻ q in (fun q : SectorConfig N => l • (q i).1) ⁻¹' U, ‖G i q‖ₑ ∂B.configurationLaw ≤
      ∫⁻ y in U, ENNReal.ofReal (A y) ∂cellMeasure L) :
    (∀ i, Integrable (G i) B.configurationLaw) ∧ ∃ F : Cell → Phys, MemLp F p₀ (cellMeasure L) ∧
      (∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure L) =
        ∫ z in U ×ˢ univ, z.2 ∂B.foldedForceLaw G) ∧
      (∫ y, ‖F y‖^(3/2:ℝ) ∂cellMeasure L) ≤ L.vol*∫ y, A y^(3/2:ℝ) ∂μcell := by
  have t : (ENNReal.ofReal (3/2:ℝ)).toReal = 3/2 := ENNReal.toReal_ofReal (by norm_num)
  have Ai' : Integrable (fun y => A y^(3/2:ℝ)) (cellMeasure L) := Ai.smul_measure ENNReal.ofReal_ne_top
  have AL : Integrable A (cellMeasure L) :=
    ((integrable_norm_rpow_iff mA.aestronglyMeasurable (by simp) (by simp)).1
      (by simpa only [t, Real.norm_of_nonneg (A0 _)] using Ai') : MemLp A p₀ _).integrable (by norm_num)
  have fin : (∫⁻ y, ENNReal.ofReal (A y) ∂cellMeasure L) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable AL.aestronglyMeasurable (ae_of_all _ A0)).mpr AL
  have gi i : Integrable (G i) B.configurationLaw := by
    have w := win univ MeasurableSet.univ
    simp only [preimage_univ, Measure.restrict_univ] at w
    have c0 : ENNReal.ofReal ((l:ℝ)^3)⁻¹ ≠ 0 := by
      have : (0:ℝ) < l := by exact_mod_cast hl
      simp; positivity
    refine ⟨(hg i).aestronglyMeasurable, lt_of_le_of_lt (Finset.single_le_sum
      (f := fun i => ∫⁻ q, ‖G i q‖ₑ ∂B.configurationLaw) (fun _ _ => zero_le) (Finset.mem_univ i))
      (lt_top_iff_ne_top.mpr fun top => fin (top_le_iff.mp ?_))⟩
    rwa [top, ENNReal.mul_top c0] at w
  obtain ⟨F, Fi, windows, le⟩ := B.force_of_window_majorant G hg gi A AL fun U hU => by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
        measurable_snd.norm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ A0) mA.aestronglyMeasurable]
    simp only [ofReal_norm]
    rw [B.folded_window_lintegral G hg U hU]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top fin (setLIntegral_le_lintegral _ _)) (win U hU)
  have le' : ∀ᵐ y ∂cellMeasure L, ‖F y‖^(3/2:ℝ) ≤ A y^(3/2:ℝ) :=
    le.mono fun y hy => Real.rpow_le_rpow (norm_nonneg _) hy (by norm_num)
  have Fp : Integrable (fun y => ‖F y‖^(3/2:ℝ)) (cellMeasure L) :=
    Ai'.mono' (Fi.norm.aemeasurable.pow_const _).aestronglyMeasurable
      (le'.mono fun y hy => by rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨gi, F, (integrable_norm_rpow_iff Fi.aestronglyMeasurable (by simp) (by simp)).1 (by rwa [t]),
    windows, (integral_mono_ae Fp Ai' le').trans_eq ?_⟩
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos L).le, smul_eq_mul]

/-- **The bound of the absolute short-range force.** For every large supercell there is a
nonnegative function `A` on the unit cell, bounded in `L^{3/2}` uniformly in the supercell, with

`(1/l³) ∑ᵢ E[1_U(l x_i) |shortPairMark_i|] ≤ ∫_U A`

for every measurable set `U`. -/
def UniformShortForceMajorant {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β) (η : NeutralSmear) : Prop :=
  ∃ C : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl,
    ∃ A : Cell → ℝ, Measurable A ∧ (∀ y, 0 ≤ A y) ∧
      Integrable (fun y => A y ^ (3/2:ℝ)) μcell ∧ (∫ y, A y ^ (3/2:ℝ) ∂μcell) ≤ C ∧
      ∀ U, MeasurableSet U → ENNReal.ofReal ((l:ℝ)^3)⁻¹ *
        ∑ i : Fin (M.q*l^3), ∫⁻ q in (fun q : SectorConfig (M.q*l^3) => l • (q i).1) ⁻¹' U,
          ‖shortPairForce (Λ.supercell l hl) η.profile i q‖ₑ ∂B.configurationLaw ≤
        ∫⁻ y in U, ENNReal.ofReal (A y) ∂cellMeasure Λ

/-- If the centred chart contains the support of the short-range kernel, then the short-range
force is measurable. -/
theorem shortPairForce_measurable (S : Lattice) (b : Fin 3 → ℝ)
    {R : ℝ} {η : Phys → ℝ} (hη : GreenSmear R η)
    (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b) {n : ℕ} (t : Fin n) :
    Measurable (shortPairForce S η t) := by
  have mp := (measurePreserving_hardyChartPosition S b).measurable
  have comp (e : Fin 3) (p c : Fin n) : Measurable fun q : SectorConfig n =>
      periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1)) ((q p).1-(q c).1) := by
    have h : (fun q : SectorConfig n =>
        periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1)) ((q p).1-(q c).1)) =
        fun q => fderiv ℝ (shortKernel η) (chartLift S b ((q p).1-(q c).1)) (EuclideanSpace.single e 1) :=
      funext fun q => (short_chart_values S b hη inside _ _).2
    rw [h]
    exact (measurable_fderiv_apply_const ℝ (shortKernel η) _).comp (mp.comp (by fun_prop))
  unfold shortPairForce
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun e => ?_)
  exact Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun c _ =>
    measurable_const.mul (comp e p c)

/-- The bound of the absolute short-range force gives the uniform bound of the short-range part of
the electron–electron force. -/
theorem uniformShortPairForce_of_majorant {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {𝒮 : StateFamily M β} {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile)
    (major : UniformShortForceMajorant 𝒮 η) : UniformShortPairForce 𝒮 η := by
  obtain ⟨C, hC⟩ := major
  obtain ⟨l₀, h₀⟩ := eventual_collision_chart Λ (R := 2*a) (by linarith [hη.radius_pos])
  refine ⟨3 * C^(2/3:ℝ), (hC.and (eventually_ge_atTop l₀)).mono fun l h hl B hB S => ?_⟩
  obtain ⟨A, mA, A0, Ai, AC, win⟩ := h.1 hl B hB
  have inside := h₀ l h.2 hl
  let P : Fin (M.q*l^3) → SectorConfig (M.q*l^3) → Phys := shortPairForce (Λ.supercell l hl) η.profile
  let G i x := spinMark S i x • P i x
  have hg i : Measurable (G i) :=
    (measurable_spinMark S i).smul (shortPairForce_measurable _ _ hη inside i)
  have le i x : ‖G i x‖ₑ ≤ ‖P i x‖ₑ := eNorm_le_iff_norm_le.mpr (norm_spinMark_smul_le S i x _)
  obtain ⟨gi, F, hF, windows, bound⟩ := B.force_of_majorant hg mA A0 Ai fun U hU =>
    (mul_le_mul_right (Finset.sum_le_sum fun i _ => lintegral_mono (le i)) _).trans (win U hU)
  have v0 := vol_pos Λ
  obtain ⟨mem, sum, rows⟩ := B.force_rows hg gi hF windows
    (bound.trans (mul_le_mul_of_nonneg_left AC v0.le)) fun i j k t =>
      spin_force_identity S i j k (g := fun x => P i x j)
        (fun u hu => short_pair_energy_force _ _ hη inside i j k u hu) (B.graph t)
  exact ⟨_, mem, by rwa [mul_div_cancel_left₀ _ v0.ne'] at sum, fun m _ => rows m⟩

end ThermalCrystals.Interacting
