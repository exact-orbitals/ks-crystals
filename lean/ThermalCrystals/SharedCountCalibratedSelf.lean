import ThermalCrystals.SharedCountCalibratedReplacement
import ThermalCrystals.ThermalGreenLocalInput
import ThermalCrystals.EuclideanWeyl

/-!
# The self error of the calibrated trial

This file proves `CalibratedSelfEnergy`: the gated blob self energy of the
calibrated trial is integrable and at most `Cs(A, r) K^{3/2}` per accepted mass.

* `torus_smear_potential_bounds`: the torus potential of a smear at its own
  centre is the bare Coulomb self term plus a bounded Ewald remainder,
  `-C ≤ smearPotential S G η 0 ≤ ∫ η(y)/|y| dy + C`, with `C` fixed by the
  primitive lattice, uniformly in the supercell and in the smear radius up to
  a quarter of the supercell injectivity radius. The proof combines the
  local Green representative of the primitive cell (its regular part is
  bounded near the pole) with the exact homothety `G_L(x) = L⁻¹ G_1(x/L)`.
* `blobSelfCoulomb_scale`: the bare self term of the dilated blob is
  `blobSelfCoulomb u / a`.
* `calibrated_self_pointwise`: on the support of the gate, the accepted-list
  property gives `Σ 1/aᵢ ≤ n^{1/6} 2^{5/6} (2/ℓ) ~ K^{7/6}/r`
  (`inverse_width_costs`), which with the Ewald remainder `n C ≤ 2 A K C`
  is at most `Cs(A, r) K^{3/2}`.
* `calibrated_self_energy`: `CalibratedSelfEnergy` for every motif and
  temperature, with an explicit constant.
* `gibbs_count_exp_moment_of_calibrated_three`: the uniform local count moment
  from the three remaining estimates (readout, Hardy, entropy).
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Convolution ENNReal

namespace ThermalCrystals

private instance calSelfNegInvariant : μcell.IsNegInvariant :=
  ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

private theorem calSelf_bare_locallyIntegrable : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
  exact Eventually.of_forall (fun x => by simp [Real.rpow_neg_one])

/-- A nonzero physical point shorter than a nonzero lattice period does not
project to the torus pole. -/
theorem greenProjection_ne_zero_of_norm_lt (Λ : Lattice) {x : Phys} (hx0 : x ≠ 0)
    (hx : ‖x‖ < 2 * greenInjectivityRadius Λ) : greenProjection Λ x ≠ 0 := by
  intro hp
  have hz (i : Fin 3) : ((toCoord Λ x i : ℝ) : UnitAddCircle) = 0 := congrFun hp i
  choose n hn using fun i => (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hz i)
  have he : (fun i => (n i : ℝ)) = toCoord Λ x := by
    funext i
    simpa using hn i
  have hxv : greenLatticeVector Λ n = x := by
    rw [greenLatticeVector, he, fromCoord_toCoord]
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hx0
    rw [← hxv]
    simp only [greenLatticeVector, fromCoord, Pi.zero_apply, Int.cast_zero]
    exact congrArg (WithLp.toLp 2) (Matrix.mulVec_zero _)
  have hb := (greenInjectivityRadius_spec Λ).2.2 n hn0
  rw [hxv] at hb
  linarith

namespace PhysicalBoundary

/-- **The torus potential of a smear at its centre** is the physical pairing
of the smear with the reflected periodic lift of `G`. -/
theorem smearPotential_origin {S : Lattice} {G : Cell → ℝ} (hG : Integrable G μcell)
    {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    Integrable (fun y => η y * S.lift G (-y)) volume ∧
      smearPotential S G η 0 = ∫ y, η y * S.lift G (-y) := by
  let g := fun θ : Cell => G (-θ)
  have hg : Integrable g μcell := (Measure.measurePreserving_neg μcell).integrable_comp_of_integrable hG
  have hl := locallyIntegrable_lift_of_cell S (hg.smul_measure ENNReal.ofReal_ne_top)
  have hi := hl.integrable_smul_left_of_hasCompactSupport hη.smooth.continuous hη.hasCompactSupport'
  have hlift (y : Phys) : S.lift g y = S.lift G (-y) := by
    change G (-(S.lift id y)) = G (S.lift id (-y))
    rw [greenLift_neg]
  have hi' : Integrable (fun y => η y * S.lift G (-y)) volume := by
    refine hi.congr (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, hlift]
  refine ⟨hi', ?_⟩
  have he := greenPeriodize_pairing S (g := g) hη.hasCompactSupport' hi
  unfold smearPotential greenPhysicalConvolution
  calc
    _ = ∫ θ, greenPeriodize S η θ • g θ ∂(ENNReal.ofReal S.vol • μcell) := by
      simp only [g, zero_sub, smul_eq_mul, mul_comm]
    _ = _ := he.trans (integral_congr_ae (Eventually.of_forall fun y => by
      simp only [smul_eq_mul, hlift]))

set_option maxHeartbeats 1000000 in
/-- **Uniform Ewald remainder at the pole.** For every primitive lattice there
is one constant `C` such that, in every supercell, for every periodic Green
function and every smear of radius at most a quarter of the supercell
injectivity radius, the torus self potential of the smear at its centre lies
between `-C` and the bare Coulomb self term plus `C`. -/
theorem torus_smear_potential_bounds (Λ : Lattice) :
    ∃ C ≥ (0:ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ), IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (a : ℝ) (η : Phys → ℝ), GreenSmear a η → a ≤ greenInjectivityRadius (Λ.supercell l hl) / 2 →
        Integrable (fun y => η y * ‖y‖⁻¹) volume ∧
        -C ≤ smearPotential (Λ.supercell l hl) G η 0 ∧
        smearPotential (Λ.supercell l hl) G η 0 ≤ (∫ y, η y * ‖y‖⁻¹) + C := by
  have reg := euclidean_green_regularity euclidean_harmonic_weyl euclidean_newton_poisson
  obtain ⟨G₀, hG₀, -, -⟩ := periodicGreen_exists Λ
  obtain ⟨g⟩ := green_local_regular reg hG₀
  have inj := (greenInjectivityRadius_spec Λ).1
  obtain ⟨C₁, hC₁, -, near⟩ := g.base_bounds (δ := greenInjectivityRadius Λ / 2) (by positivity)
    (by linarith)
  obtain ⟨C₂, hC₂, scaled⟩ := g.lower_scaled hG₀ (δ := greenInjectivityRadius Λ / 8) (by positivity)
    (by linarith)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
  intro l hl G hG a η hη ha
  let S := Λ.supercell l hl
  obtain ⟨h⟩ := green_local_regular reg hG
  have sc := (scaled l hl hG h).1
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0:ℝ) < l := by linarith
  have injS : greenInjectivityRadius S = l * greenInjectivityRadius Λ := BlobBudget.window_supercell_injectivity Λ l hl
  -- the majorant
  have hmaj : Integrable (fun y => η y * ‖y‖⁻¹) volume := by
    have := calSelf_bare_locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hη.smooth.continuous hη.hasCompactSupport'
    simpa only [smul_eq_mul] using this
  refine ⟨hmaj, ?_⟩
  obtain ⟨hF, hpair⟩ := smearPotential_origin (S := S) hG.1 hη
  -- pointwise bounds off a null set
  have hAE : ∀ᵐ y : Phys, S.lift h.value (-y) = S.lift G (-y) :=
    (Measure.measurePreserving_neg (volume : Measure Phys)).quasiMeasurePreserving.ae_eq_comp
      (ae_lift_eq_of_ae S h.ae_eq)
  have hne : ∀ᵐ y : Phys, y ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun y hy => mem_singleton_iff.mpr (Classical.not_not.mp hy))
      (measure_singleton (0 : Phys))
  have pw : ∀ᵐ y : Phys, η y * (-max C₁ C₂) ≤ η y * S.lift G (-y) ∧
      η y * S.lift G (-y) ≤ η y * (‖y‖⁻¹ + max C₁ C₂) := by
    filter_upwards [hAE, hne] with y hy hy0
    by_cases hs : η y = 0
    · simp [hs]
    have hya : ‖y‖ < a := mem_ball_zero_iff.mp (hη.support_ball hs)
    have hηy := hη.nonneg y
    have hoff : -y ∈ greenOffPole S := by
      apply greenProjection_ne_zero_of_norm_lt S (neg_ne_zero.mpr hy0)
      rw [norm_neg]
      have := (greenInjectivityRadius_spec S).1
      linarith
    obtain ⟨hs1, hs2⟩ := sc (-y) hoff
    rw [← hy]
    constructor
    · apply mul_le_mul_of_nonneg_left _ hηy
      have : C₂ / l ≤ max C₁ C₂ := (div_le_self hC₂ hl1).trans (le_max_right _ _)
      linarith
    · apply mul_le_mul_of_nonneg_left _ hηy
      rw [hs1]
      set w : Phys := (l:ℝ)⁻¹ • -y
      have hw : ‖w‖ = (l:ℝ)⁻¹ * ‖y‖ := by
        simp [w, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl0).le]
      have hy0' : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hwpos : 0 < ‖w‖ := by rw [hw]; positivity
      have hwδ : ‖w‖ ≤ greenInjectivityRadius Λ / 2 := by
        rw [hw, inv_mul_le_iff₀ hl0]
        have : a ≤ l * greenInjectivityRadius Λ / 2 := by rw [← injS]; exact ha
        nlinarith
      have hb := (abs_le.mp (near w hwpos hwδ)).2
      have hsing : (l:ℝ)⁻¹ * ‖w‖⁻¹ = ‖y‖⁻¹ := by
        rw [hw]; field_simp
      have hC : (l:ℝ)⁻¹ * C₁ ≤ max C₁ C₂ :=
        (by rw [inv_mul_eq_div]; exact div_le_self hC₁ hl1 : (l:ℝ)⁻¹ * C₁ ≤ C₁).trans (le_max_left _ _)
      calc (l:ℝ)⁻¹ * Λ.lift g.value w ≤ (l:ℝ)⁻¹ * (‖w‖⁻¹ + C₁) := by
            apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hl0).le; linarith
        _ = ‖y‖⁻¹ + (l:ℝ)⁻¹ * C₁ := by rw [mul_add, hsing]
        _ ≤ _ := by linarith
  have mass := hη.mass_one
  constructor
  · rw [hpair]
    have hl' : Integrable (fun y => η y * (-max C₁ C₂)) volume := hη.integrable.mul_const _
    have := integral_mono_ae hl' hF (pw.mono fun y hy => hy.1)
    rwa [integral_mul_const, mass, one_mul] at this
  · rw [hpair]
    have hu : Integrable (fun y => η y * (‖y‖⁻¹ + max C₁ C₂)) volume := by
      have e : (fun y => η y * (‖y‖⁻¹ + max C₁ C₂)) =
          fun y => η y * ‖y‖⁻¹ + η y * max C₁ C₂ := funext fun y => mul_add _ _ _
      rw [e]; exact hmaj.add (hη.integrable.mul_const _)
    have := integral_mono_ae hF hu (pw.mono fun y hy => hy.2)
    have e : (∫ y, η y * (‖y‖⁻¹ + max C₁ C₂)) = (∫ y, η y * ‖y‖⁻¹) + max C₁ C₂ := by
      have e' : (fun y => η y * (‖y‖⁻¹ + max C₁ C₂)) =
          fun y => η y * ‖y‖⁻¹ + η y * max C₁ C₂ := funext fun y => mul_add _ _ _
      rw [e', integral_add hmaj (hη.integrable.mul_const _), integral_mul_const, mass, one_mul]
    linarith

/-! ### The dilated blob -/

/-- The bare Coulomb self term of the unit blob `u²`. -/
def blobSelfCoulomb (u : Phys → ℝ) : ℝ :=
  ∫ w, blobPairProfile (fun q => u q ^ 2) (fun q => u q ^ 2) w * ‖w‖⁻¹

/-- The self convolution of the dilated blob is the dilated self convolution. -/
theorem blobPairProfile_scale (u : Phys → ℝ) {a : ℝ} (ha : 0 < a) (y q : Phys) :
    blobPairProfile (blobProfile u a y) (blobProfile u a y) q =
      (a^3)⁻¹ * blobPairProfile (fun q => u q ^ 2) (fun q => u q ^ 2) (a⁻¹ • q) := by
  have e : blobProfile u a y = fun q => (a^3)⁻¹ * (u (a⁻¹ • q))^2 := funext (blobProfile_eq ha y)
  rw [e]
  simp only [blobPairProfile, convolution_def, ContinuousLinearMap.mul_apply']
  let F : Phys → ℝ := fun s => u s ^ 2 * u (a⁻¹ • q - s) ^ 2
  have h1 : (fun t : Phys => (a^3)⁻¹ * u (a⁻¹ • t) ^ 2 * ((a^3)⁻¹ * u (a⁻¹ • (q - t)) ^ 2)) =
      fun t => ((a^3)⁻¹ * (a^3)⁻¹) * F (a⁻¹ • t) := by
    funext t; simp only [F, smul_sub]; ring
  rw [h1, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F ha.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  change (a^3)⁻¹ * (a^3)⁻¹ * (a^3 * ∫ x, F x) = (a^3)⁻¹ * ∫ x, F x
  generalize (∫ x, F x) = I
  have : a^3 ≠ 0 := by positivity
  field_simp

/-- The bare self term of the dilated blob scales as the inverse radius. -/
theorem blobSelfCoulomb_scale (u : Phys → ℝ) {a : ℝ} (ha : 0 < a) (y : Phys) :
    (∫ w, blobPairProfile (blobProfile u a y) (blobProfile u a y) w * ‖w‖⁻¹) = blobSelfCoulomb u / a := by
  let H : Phys → ℝ := fun w => blobPairProfile (fun q => u q ^ 2) (fun q => u q ^ 2) w * ‖w‖⁻¹
  have h1 : (fun w : Phys => blobPairProfile (blobProfile u a y) (blobProfile u a y) w * ‖w‖⁻¹) =
      fun w => ((a^3)⁻¹ * a⁻¹) * H (a⁻¹ • w) := by
    funext w
    rw [blobPairProfile_scale u ha]
    simp only [H, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, mul_inv, inv_inv]
    by_cases hw : ‖w‖ = 0
    · simp [hw]
    · field_simp
  rw [h1, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume H ha.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  change (a^3)⁻¹ * a⁻¹ * (a^3 * ∫ x, H x) = (∫ x, H x) / a
  generalize (∫ x, H x) = I
  have : a^3 ≠ 0 := by positivity
  field_simp

/-- The blob profile of radius `a`, recentred at the origin (the unit blob
`u²` in the degenerate case `a ≤ 0`). -/
def calProfile (u : Phys → ℝ) (a : ℝ) : Phys → ℝ :=
  if 0 < a then blobProfile u a 0 else fun q => u q ^ 2

theorem calProfile_smear {u : Phys → ℝ} (hsm : GreenSmear 1 (fun x => u x ^ 2)) (a : ℝ) :
    GreenSmear (if 0 < a then a else 1) (calProfile u a) := by
  unfold calProfile
  split_ifs with h
  · exact blobProfile_smear hsm h 0
  · exact hsm

/-- The self convolution of `calProfile u a` as an explicit function of `(a, y)`. -/
theorem calProfile_pair (u : Phys → ℝ) (a : ℝ) (y : Phys) :
    blobPairProfile (calProfile u a) (calProfile u a) y =
      if 0 < a then (a^3)⁻¹ * blobPairProfile (fun q => u q ^ 2) (fun q => u q ^ 2) (a⁻¹ • y)
      else blobPairProfile (fun q => u q ^ 2) (fun q => u q ^ 2) y := by
  unfold calProfile
  split_ifs with h
  · exact blobPairProfile_scale u h 0 y
  · rfl

/-- The torus self potential of the blob of radius `a`. -/
def calSelfPotential (S : Lattice) (G : Cell → ℝ) (u : Phys → ℝ) (a : ℝ) : ℝ :=
  smearPotential S G (blobPairProfile (calProfile u a) (calProfile u a)) 0

/-- The torus self potential of the blob is measurable in its radius. -/
theorem measurable_calSelfPotential {S : Lattice} {G : Cell → ℝ} (hG : Integrable G μcell)
    {u : Phys → ℝ} (hsm : GreenSmear 1 (fun x => u x ^ 2)) :
    Measurable (calSelfPotential S G u) := by
  let Gm := hG.aestronglyMeasurable.mk G
  have mGm : Measurable Gm := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have eGm : G =ᵐ[μcell] Gm := hG.aestronglyMeasurable.ae_eq_mk
  have iGm : Integrable Gm μcell := hG.congr eGm
  let η₁ := blobPairProfile (fun q => u q ^ 2) (fun q => u q ^ 2)
  have hη₁ : Continuous η₁ := (greenSmear_convolution_data hsm hsm).smooth.continuous
  -- replace `G` by its measurable version
  have swap (a : ℝ) : calSelfPotential S G u a = calSelfPotential S Gm u a := by
    unfold calSelfPotential smearPotential greenPhysicalConvolution
    apply integral_congr_ae
    have h := (Measure.measurePreserving_neg μcell).quasiMeasurePreserving.ae_eq_comp eGm
    have h' : ∀ᵐ ζ ∂(ENNReal.ofReal S.vol • μcell), G (-ζ) = Gm (-ζ) :=
      Measure.ae_smul_measure h _
    filter_upwards [h'] with ζ hζ
    simp only [zero_sub, hζ]
  let k : ℝ × Phys → ℝ := fun p =>
    (if 0 < p.1 then (p.1^3)⁻¹ * η₁ (p.1⁻¹ • p.2) else η₁ p.2) * Gm (S.lift id (-p.2))
  have mk : Measurable k := by
    apply Measurable.mul
    · apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      · exact ((measurable_fst.pow_const 3).inv).mul
          (hη₁.measurable.comp (measurable_fst.inv.smul measurable_snd))
      · exact hη₁.measurable.comp measurable_snd
    · exact mGm.comp ((measurable_liftId S).comp measurable_snd.neg)
  have repr (a : ℝ) : calSelfPotential S Gm u a = ∫ y, k (a, y) := by
    have hs := greenSmear_convolution_data (calProfile_smear hsm a) (calProfile_smear hsm a)
    rw [calSelfPotential, (smearPotential_origin iGm hs).2]
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [k, calProfile_pair]
    rfl
  have : calSelfPotential S G u = fun a => ∫ y, k (a, y) := funext fun a => (swap a).trans (repr a)
  rw [this]
  exact (mk.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The trial profile of the calibrated window is the blob of its clipped radius. -/
theorem CalibratedWindow.profile_eq {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (x : SectorConfig w.D.N) (i : Fin w.D.N) :
    w.trial.profile x i = calProfile d.u (w.clip x i) := by
  simp only [CalibratedWindow.trial, calProfile]
  split_ifs with h
  · funext q
    rw [blobProfile_eq h, blobProfile_eq h]
  · rfl

/-- The arithmetic of the self-error budget: the inverse-width sum on an
accepted list and the Ewald remainder of at most `2 A K` blobs are at most
`Cs(A, r) K^{3/2}`. -/
theorem calSelf_budget {n : ℕ} {A K r P c C s : ℝ} (hA : 0 < A) (hK : 4 ≤ K) (hr : 0 < r)
    (hP : 0 ≤ P) (hc : 0 ≤ c) (hC : 0 ≤ C) (hn : (n:ℝ) < 2*(A*K))
    (hs : s ≤ (n:ℝ)^(1/6:ℝ)*(2:ℝ)^(5/6:ℝ)*(2/(r/(32*(1+A*K)*(1+P))))) :
    c/2*s + n*C/2 ≤
      (c/2*(2*A)^(1/6:ℝ)*(2:ℝ)^(5/6:ℝ)*(64*(1+A)*(1+P)/r) + A*C) * K^(3/2:ℝ) := by
  have K0 : 0 < K := by linarith
  have K1 : 1 ≤ K := by linarith
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hn6 : (n:ℝ)^(1/6:ℝ) ≤ (2*A)^(1/6:ℝ) * K^(1/6:ℝ) := by
    rw [← Real.mul_rpow (by positivity) K0.le]
    exact Real.rpow_le_rpow n0 (by linarith) (by norm_num)
  have hl : 2/(r/(32*(1+A*K)*(1+P))) ≤ 64*(1+A)*(1+P)/r * K := by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hr.le
    have : 1 + A*K ≤ (1+A)*K := by nlinarith
    have h1 : 0 ≤ 1 + P := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this h1]
  have e76 : K^(1/6:ℝ) * K ≤ K^(3/2:ℝ) := by
    rw [← Real.rpow_add_one K0.ne']
    exact Real.rpow_le_rpow_of_exponent_le K1 (by norm_num)
  have e1 : K ≤ K^(3/2:ℝ) := by
    calc K = K^(1:ℝ) := (Real.rpow_one K).symm
      _ ≤ K^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le K1 (by norm_num)
  have p6 : 0 ≤ (2*A)^(1/6:ℝ) := Real.rpow_nonneg (by positivity) _
  have k6 : 0 ≤ K^(1/6:ℝ) := Real.rpow_nonneg K0.le _
  have t5 : 0 ≤ (2:ℝ)^(5/6:ℝ) := Real.rpow_nonneg (by norm_num) _
  have L0 : 0 ≤ 64*(1+A)*(1+P)/r := by positivity
  have hs' : s ≤ ((2*A)^(1/6:ℝ) * K^(1/6:ℝ)) * (2:ℝ)^(5/6:ℝ) * (64*(1+A)*(1+P)/r * K) := by
    refine hs.trans ?_
    apply mul_le_mul (mul_le_mul_of_nonneg_right hn6 t5) hl (by positivity) (by positivity)
  have first : c/2*s ≤ c/2*(2*A)^(1/6:ℝ)*(2:ℝ)^(5/6:ℝ)*(64*(1+A)*(1+P)/r) * K^(3/2:ℝ) := by
    calc c/2*s ≤ c/2*(((2*A)^(1/6:ℝ) * K^(1/6:ℝ)) * (2:ℝ)^(5/6:ℝ) * (64*(1+A)*(1+P)/r * K)) :=
          mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = c/2*(2*A)^(1/6:ℝ)*(2:ℝ)^(5/6:ℝ)*(64*(1+A)*(1+P)/r) * (K^(1/6:ℝ) * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e76 (by positivity)
  have second : n*C/2 ≤ A*C*K^(3/2:ℝ) := by
    have : n*C/2 ≤ A*C*K := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ A*C)]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The self error on the gate support, one configuration at a time.** If
the gate does not vanish, the inside blob self energy lies between
`-A K C` and `Cs(A, r) K^{3/2}`. -/
theorem calibrated_self_pointwise {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ a, 0 < a → a + a ≤ greenInjectivityRadius w.D.S / 2 →
      -C ≤ calSelfPotential w.D.S w.D.B.green d.u a ∧
      calSelfPotential w.D.S w.D.B.green d.u a ≤ blobSelfCoulomb d.u / a + C)
    (hc : 0 ≤ blobSelfCoulomb d.u) (x : SectorConfig w.D.N) (hx : w.D.gate x ≠ 0) :
    let P := ∫ s, collarProfile s
    let B := blobSelfEnergy M w.D.l w.D.hl w.D.B.green (w.D.inside x) (w.trial.profile x)
    (-(w.D.A*w.D.K*C) ≤ B) ∧
      B ≤ (blobSelfCoulomb d.u/2*(2*w.D.A)^(1/6:ℝ)*(2:ℝ)^(5/6:ℝ)*(64*(1+w.D.A)*(1+P)/w.D.r) +
        w.D.A*C) * w.D.K^(3/2:ℝ) := by
  intro P B
  classical
  let D := w.D
  let I := D.inside x
  let n := I.card
  let ι : Fin n ↪ Fin D.N := (I.orderEmbOfFin rfl).toEmbedding
  have memI (k : Fin n) : ι k ∈ I := I.orderEmbOfFin_mem rfl k
  have inside (k : Fin n) : (x (ι k)).1 ∈ radialCoreBall D.S D.z D.t := by
    have h := memI k
    simp only [I, CountWindow.inside, radialCoreLabels, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  obtain ⟨cap, scale, -, gap, budget⟩ := w.lists x hx ι inside
  have hb : 0 < D.A*D.K := mul_pos D.hA (by linarith [D.hK])
  have widths := RadialCountGate.physical_collar_width D.hr hb
  have hℓ : 0 < D.ℓ := widths.1
  have hℓr : D.ℓ ≤ D.r := widths.2.1
  let a : Fin n → ℝ := fun k => BlobBudget.clippedRadius D.z D.t W D.r (w.L (x (ι k)).1)
  have costs := (RadialCountGate.inverse_width_costs a hℓ hℓr gap scale budget).2.2
  have apos (k : Fin n) : 0 < a k := (half_pos hℓ).trans_le (gap k)
  have asmall (k : Fin n) : a k + a k ≤ greenInjectivityRadius D.S / 2 := by
    have h1 : a k ≤ (D.t - ‖w.L (x (ι k)).1 - D.z‖)/2 := min_le_left _ _
    have h2 := D.ht.2
    have h3 := D.fit
    have h4 := norm_nonneg (w.L (x (ι k)).1 - D.z)
    have h5 := D.hr
    linarith
  -- the sum over the inside labels, through the enumeration
  have sumB : B = ∑ k : Fin n, calSelfPotential D.S D.B.green d.u (a k) / 2 := by
    simp only [B, blobSelfEnergy]
    change ∑ i ∈ I, _ = _
    rw [← Finset.map_orderEmbOfFin_univ I rfl, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k _
    rw [CalibratedWindow.profile_eq]
    rfl
  have blob (k : Fin n) := bound (a k) (apos k) (asmall k)
  have up : B ≤ blobSelfCoulomb d.u/2 * (∑ k : Fin n, (a k)⁻¹) + n*C/2 := by
    rw [sumB, Finset.mul_sum]
    have : (n:ℝ)*C/2 = ∑ _k : Fin n, C/2 := by simp [Finset.sum_const]; ring
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    have := (blob k).2
    rw [div_eq_mul_inv (blobSelfCoulomb d.u) (a k)] at this
    linarith
  have lowB : -(n*C/2) ≤ B := by
    rw [sumB]
    have : -((n:ℝ)*C/2) = ∑ _k : Fin n, -(C/2) := by simp [Finset.sum_const]; ring
    rw [this]
    apply Finset.sum_le_sum
    intro k _
    linarith [(blob k).1]
  constructor
  · have : (n:ℝ)*C/2 ≤ D.A*D.K*C := by nlinarith
    linarith
  · exact up.trans (calSelf_budget D.hA D.hK D.hr
      (integral_nonneg fun s => (collarProfile_range s).1.le) hc hC cap costs)

/-- The gated self energy of the calibrated trial through the blob radii. -/
theorem CalibratedWindow.self_eq {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (x : SectorConfig w.D.N) :
    w.trial.self x = (w.D.gate x)^2 * ∑ i : Fin w.D.N,
      (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
        (calSelfPotential w.D.S w.D.B.green d.u (w.clip x i) / 2) := by
  simp only [ReplacementTrial.self, blobSelfEnergy, CalibratedWindow.profile_eq]
  apply congrArg ((w.D.gate x)^2 * ·)
  simp only [CountWindow.inside, radialCoreLabels, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [Set.indicator_of_mem h, one_mul]; rfl
  · rw [Set.indicator_of_notMem h, zero_mul]

/-- The gated self energy of the calibrated trial is measurable. -/
theorem CalibratedWindow.measurable_self {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) : Measurable w.trial.self := by
  rw [show w.trial.self = _ from funext w.self_eq]
  apply (w.D.gate.continuous.measurable.pow_const 2).mul
  apply Finset.measurable_sum _ (fun i _ => ?_)
  have mi : Measurable fun x : SectorConfig w.D.N => (x i).1 := measurable_fst.comp (measurable_pi_apply i)
  apply Measurable.mul
  · exact (measurable_const.indicator (measurableSet_radialCoreBall w.D.S w.D.z w.D.t)).comp mi
  · exact ((measurable_calSelfPotential w.D.B.green_eq.1 d.hsm).comp
      ((BlobBudget.continuous_clippedRadius _ _ _ _).measurable.comp (w.mL.comp mi))).div_const 2

set_option maxHeartbeats 1000000 in
/-- **`CalibratedSelfEnergy`.** For every primitive lattice and every datum of
the calibrated construction, the gated blob self energy of the calibrated
trial is integrable and at most
`Cs(A, r) K^{3/2}` per accepted mass, at every calibrated window, with
`Cs(A, r) = (c_u/2) (2A)^{1/6} 2^{5/6} · 64(1+A)(1+P)/r + A C`. Here `c_u`
is the bare self term of the unit blob, `P = ∫ collarProfile` and `C` the
uniform Ewald remainder of `torus_smear_potential_bounds`. -/
theorem calibrated_self_energy (Λ : Lattice) {W : ℝ} (d : CalibratedData W) :
    ∃ Cs : ℝ → ℝ → ℝ, ∀ (M : NeutralMotif Λ) (β : ℝ), CalibratedSelfEnergy d M β Cs := by
  obtain ⟨C, hC, ewald⟩ := torus_smear_potential_bounds Λ
  have hc : 0 ≤ blobSelfCoulomb d.u := integral_nonneg fun w =>
    mul_nonneg ((greenSmear_convolution_data d.hsm d.hsm).nonneg w) (inv_nonneg.mpr (norm_nonneg w))
  let P := ∫ s, collarProfile s
  have hP : 0 ≤ P := integral_nonneg fun s => (collarProfile_range s).1.le
  let Cs : ℝ → ℝ → ℝ := fun A r =>
    blobSelfCoulomb d.u/2*(2*A)^(1/6:ℝ)*(2:ℝ)^(5/6:ℝ)*(64*(1+A)*(1+P)/r) + A*C
  refine ⟨Cs, ?_⟩
  intro M β w
  let D := w.D
  have bound : ∀ a, 0 < a → a + a ≤ greenInjectivityRadius w.D.S / 2 →
      -C ≤ calSelfPotential w.D.S w.D.B.green d.u a ∧
      calSelfPotential w.D.S w.D.B.green d.u a ≤ blobSelfCoulomb d.u / a + C := by
    intro a ha hsmall
    have hs := greenSmear_convolution_data (blobProfile_smear d.hsm ha 0) (blobProfile_smear d.hsm ha 0)
    obtain ⟨-, lo, hi⟩ := ewald D.l D.hl D.B.green D.B.green_eq (a+a) _ hs hsmall
    have e : calProfile d.u a = blobProfile d.u a 0 := by simp [calProfile, ha]
    refine ⟨?_, ?_⟩
    · rw [calSelfPotential, e]; exact lo
    · rw [calSelfPotential, e, ← blobSelfCoulomb_scale d.u ha 0]; exact hi
  have hA := D.hA
  have hK : 4 ≤ D.K := D.hK
  have hr := D.hr
  have K32 : 0 ≤ D.K^(3/2:ℝ) := Real.rpow_nonneg (by linarith) _
  have Cs0 : 0 ≤ Cs D.A D.r := by
    have : 0 ≤ (2*D.A)^(1/6:ℝ) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ (2:ℝ)^(5/6:ℝ) := Real.rpow_nonneg (by norm_num) _
    simp only [Cs]; positivity
  have meas : Measurable w.trial.self := w.measurable_self
  -- pointwise bounds
  have g1 (x : SectorConfig D.N) : (D.gate x)^2 ≤ 1 := by
    have := D.gate_le x
    nlinarith [abs_le.mp this, sq_abs (D.gate x)]
  have pw (x : SectorConfig D.N) : w.trial.self x ≤ (D.gate x)^2 * (Cs D.A D.r * D.K^(3/2:ℝ)) ∧
      |w.trial.self x| ≤ D.A*D.K*C + Cs D.A D.r * D.K^(3/2:ℝ) := by
    have AKC : 0 ≤ D.A*D.K*C := mul_nonneg (mul_nonneg hA.le (by linarith)) hC
    have tot : 0 ≤ D.A*D.K*C + Cs D.A D.r * D.K^(3/2:ℝ) := add_nonneg AKC (mul_nonneg Cs0 K32)
    by_cases hx : D.gate x = 0
    · have e : w.trial.self x = 0 := by simp [ReplacementTrial.self]; exact Or.inl hx
      refine ⟨by rw [e, hx]; simp, by rw [e, abs_zero]; exact tot⟩
    obtain ⟨lo, hi⟩ := calibrated_self_pointwise w hC bound hc x hx
    have q0 := sq_nonneg (D.gate x)
    have q1 := g1 x
    simp only [ReplacementTrial.self]
    set Bx := blobSelfEnergy M D.l D.hl D.B.green (D.inside x) (w.trial.profile x)
    change Bx ≤ Cs D.A D.r * D.K^(3/2:ℝ) at hi
    change -(D.A*D.K*C) ≤ Bx at lo
    refine ⟨mul_le_mul_of_nonneg_left hi q0, ?_⟩
    rw [abs_le]
    have u1 := mul_le_mul_of_nonneg_left hi q0
    have u2 := mul_le_mul_of_nonneg_left lo q0
    have u3 := mul_le_mul_of_nonneg_right q1 (mul_nonneg Cs0 K32)
    have u4 := mul_le_mul_of_nonneg_right q1 AKC
    constructor <;> nlinarith
  have ig : Integrable (fun x => (D.gate x)^2) D.ν :=
    Integrable.of_bound (D.gate.continuous.measurable.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact g1 x)
  have iS : Integrable w.trial.self D.ν :=
    Integrable.of_bound meas.aestronglyMeasurable _ (ae_of_all _ fun x => (pw x).2)
  refine ⟨iS, ?_⟩
  calc (∫ x, w.trial.self x ∂D.ν) ≤ ∫ x, (D.gate x)^2 * (Cs D.A D.r * D.K^(3/2:ℝ)) ∂D.ν :=
        integral_mono iS (ig.mul_const _) fun x => (pw x).1
    _ = Cs D.A D.r * D.K^(3/2:ℝ) * D.p := by
        rw [integral_mul_const, mul_comm]; rfl

set_option maxHeartbeats 2000000 in
/-- **Uniform exponential local count moment from three estimates of the
calibrated trial.** The self error is now proved (`calibrated_self_energy`);
the energy readout, Hardy and entropy estimates remain hypotheses. -/
theorem gibbs_count_exp_moment_of_calibrated_three (Λ : Lattice) :
    ∃ W ≥ (8:ℝ), ∃ d : CalibratedData W,
      ∀ (M : NeutralMotif Λ) (β : ℝ), 0 < β → ∀ (CE CH CS : ℝ → ℝ → ℝ),
      CalibratedEnergyReadout d M β CE → CalibratedHardyLoss d M β CH →
      CalibratedEntropyLoss d M β CS →
      ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ),
        ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys),
          let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
          (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
          (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
            D / (1 - Real.exp (-c / 2)) := by
  obtain ⟨W, hW, d, main⟩ := gibbs_count_exp_moment_of_calibrated_estimates Λ
  obtain ⟨Cs, hs⟩ := calibrated_self_energy Λ d
  exact ⟨W, hW, d, fun M β hβ CE CH CS readout hardy entropy =>
    main M β hβ CE CH Cs CS readout hardy (hs M β) entropy⟩

end PhysicalBoundary
end ThermalCrystals
