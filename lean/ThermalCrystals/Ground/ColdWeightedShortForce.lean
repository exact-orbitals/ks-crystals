import ThermalCrystals.Ground.ColdWeightedPairHessian
import ThermalCrystals.Ground.GroundShortForceMajorant
import ThermalCrystals.Ground.TaggedColumn

/-! # Uniform window majorant for the short pair force of a ground mixture -/

noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal NNReal ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard

private theorem level_lintegral {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {F : SectorConfig (M.q*l^3) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂Γ.configurationLaw = ∑' n, ENNReal.ofReal (Γ.weight n) *
      ∫⁻ q, F q * ENNReal.ofReal (‖Γ.cell.ψ n q‖^2) ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
  rw [Γ.lintegral_configurationLaw hF]
  exact tsum_congr fun n => congrArg (_ * ·) (lintegral_congr fun q => mul_comm _ _)

/-- The ground-weighted sum of folded tag densities of the localized partner
gradients majorizes the force on every window. Its cubic norm is uniform
after division by the supercell volume. -/
theorem groundUniformShortForceMajorant_of_pairLocalHessian {Λ : Lattice} {M : NeutralMotif Λ}
    {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile) (H : GroundPairLocalHessian M) :
    GroundUniformShortForceMajorant M η := by
  have ha : 0 < a := hη.radius_pos
  let φ : ContDiffBump (0:Phys) := ⟨2*a, 3*a, by positivity, by linarith⟩
  have hζ : ContDiff ℝ ∞ (φ : Phys → ℝ) := φ.contDiff
  have hc : HasCompactSupport (φ : Phys → ℝ) := φ.hasCompactSupport
  have hts : tsupport (φ : Phys → ℝ) ⊆ closedBall 0 (3*a) := φ.tsupport_eq.le
  have hone : ∀ y : Phys, ‖y‖ ≤ 2*a → φ y = 1 := fun y hy =>
    φ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hy)
  obtain ⟨Mb, hMb⟩ := bump_profile_bound hζ hc hts
  obtain ⟨CT, CT0, hCT⟩ := tag_density_L3 Λ
  obtain ⟨K, hK⟩ := H (3*a) (by positivity)
  obtain ⟨l₀, h₀⟩ := eventual_collision_chart Λ (R := 3*a) (by positivity)
  have vol := vol_pos Λ
  set Z : ℝ := CT * (48 * Mb^2) * 2 with hZ
  have Z0 : 0 ≤ Z := by positivity
  set Q : ℝ := 8 * Z * max K 0 / Λ.vol with hQ
  have Q0 : 0 ≤ Q := by positivity
  refine ⟨Q ^ (3/2:ℝ), ?_⟩
  filter_upwards [hK, eventually_ge_atTop l₀] with l hKl hll hl Γ
  set S := Λ.supercell l hl
  have inside3 : closedBall (0:Phys) (3*a) ⊆ hardyChartRegion S centredChart := h₀ l hll hl
  have inside2 : closedBall (0:Phys) (2*a) ⊆ hardyChartRegion S centredChart :=
    (closedBall_subset_closedBall (by linarith)).trans inside3
  have hD : tsupport (φ : Phys → ℝ) ⊆ hardyChartRegion S centredChart := hts.trans inside3
  set N := M.q*l^3
  set P := compactPhysicalProfile S hζ hc
  have hP : PairProfileBound S centredChart P (3*a) Mb := hMb S centredChart inside3
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hl3 : (0:ℝ) < (l:ℝ)^3 := by positivity
  let g : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Γ.weight n)
  let D : ℕ → Fin N → Fin N → Fin 3 → Cell → ℝ≥0∞ := fun n t c e y =>
    ENNReal.ofReal (tagSquareDensity Λ hl t
      (WardPilot.first S (GateKinetic.mult S (pairProfile c t P.val) (Γ.cell.ψ n)) c e) y)
  have mD (n : ℕ) (t c : Fin N) (e : Fin 3) : Measurable (D n t c e) :=
    (tagSquareDensity_measurable Λ hl t _).ennreal_ofReal
  let F : ℕ → Cell → ℝ≥0∞ := fun n y => ∑ t, ∑ c ∈ Finset.univ.erase t, ∑ e, D n t c e y
  have mF (n : ℕ) : Measurable (F n) := Finset.measurable_sum _ fun t _ =>
    Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun e _ => mD n t c e
  let κ : ℝ≥0∞ := ENNReal.ofReal (8 / ((l:ℝ)^3 * Λ.vol))
  let Ae : Cell → ℝ≥0∞ := fun y => κ * ∑' n, g n * F n y
  have mT : Measurable fun y => ∑' n, g n * F n y :=
    Measurable.tsum fun n => measurable_const.mul (mF n)
  have mAe : Measurable Ae := measurable_const.mul mT
  -- the `L³` bound
  have L3 : (∫⁻ y, Ae y ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) ≤ ENNReal.ofReal Q := by
    have st (n : ℕ) := state_L3_bound Λ hl inside3 hP CT0.le (fun i u hu => hCT hl i u hu)
      (Γ.cell.ψ n) (Γ.cell.graph n)
    calc (∫⁻ y, Ae y ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) =
          κ * (∫⁻ y, (∑' n, g n * F n y) ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) :=
          lintegral_const_mul_Lp (by norm_num) κ mT.aemeasurable
      _ ≤ κ * ∑' n, (∫⁻ y, (g n * F n y) ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) := by
          gcongr
          exact lintegral_tsum_Lp_le (by norm_num) (fun n y => g n * F n y)
            (fun n => (measurable_const.mul (mF n)).aemeasurable)
      _ = κ * ∑' n, g n * (∫⁻ y, F n y ^ (3:ℝ) ∂μcell) ^ (1/3:ℝ) := by
          congr 1
          exact tsum_congr fun n => lintegral_const_mul_Lp (by norm_num) _ (mF n).aemeasurable
      _ ≤ κ * ∑' n, g n * (ENNReal.ofReal Z * pairLocalH2 S (3*a) (Γ.cell.ψ n)) := by
          gcongr with n
          exact st n
      _ = κ * ENNReal.ofReal Z * ∑' n, g n * pairLocalH2 S (3*a) (Γ.cell.ψ n) := by
          rw [mul_assoc κ, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal Z)]
          congr 1
          exact tsum_congr fun n => by ring
      _ ≤ κ * ENNReal.ofReal Z * ENNReal.ofReal (max K 0 * (l:ℝ)^3) := by
          gcongr
          exact (hKl hl Γ).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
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
  -- the majorant
  set A : Cell → ℝ := fun y => (Ae y).toReal with hA
  have mA : Measurable A := mAe.ennreal_toReal
  have pt (y : Cell) : ENNReal.ofReal (A y ^ (3/2:ℝ)) ≤ Ae y ^ (3/2:ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by norm_num)
  have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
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
  -- the window bound
  let G : Cell → ℝ≥0∞ := fun θ => U.indicator (1 : Cell → ℝ≥0∞) (l • θ)
  have mG : Measurable G := (measurable_const.indicator hU).comp (by fun_prop)
  have msplit (t c : Fin N) : Measurable fun q : SectorConfig N =>
      G (q t).1 * shortSplit a (2*a) (shortPairDist S t c q) :=
    (mG.comp (by fun_prop)).mul ((shortSplit_measurable a (2*a)).comp (shortPairDist_measurable S t c))
  have step (t : Fin N) : (∫⁻ q in (fun q : SectorConfig N => l • (q t).1) ⁻¹' U,
      ‖shortPairMark S η.profile t q‖ₑ ∂Γ.configurationLaw) ≤
      ∑ c ∈ Finset.univ.erase t, 8 * ∑' n, g n * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell := by
    have mτ : Measurable fun q : SectorConfig N => l • (q t).1 := by fun_prop
    rw [← lintegral_indicator (mτ hU)]
    calc _ ≤ ∫⁻ q, ∑ c ∈ Finset.univ.erase t, G (q t).1 * shortSplit a (2*a) (shortPairDist S t c q)
          ∂Γ.configurationLaw := lintegral_mono fun q => by
            by_cases hq : l • (q t).1 ∈ U
            · rw [indicator_of_mem (show q ∈ (fun q : SectorConfig N => l • (q t).1) ⁻¹' U from hq)]
              simp only [G, indicator_of_mem hq, Pi.one_apply, one_mul]
              exact shortPairMark_enorm_le S hη inside2 (by positivity : (0:ℝ) < 2*a) t q
            · rw [indicator_of_notMem (show q ∉ (fun q : SectorConfig N => l • (q t).1) ⁻¹' U from hq)]
              exact zero_le
      _ = ∑ c ∈ Finset.univ.erase t, ∫⁻ q, G (q t).1 * shortSplit a (2*a) (shortPairDist S t c q)
          ∂Γ.configurationLaw := lintegral_finsetSum _ fun c _ => msplit t c
      _ ≤ _ := Finset.sum_le_sum fun c hcm => by
          have ht : t ≠ c := (Finset.ne_of_mem_erase hcm).symm
          rw [level_lintegral Γ (msplit t c)]
          calc _ ≤ ∑' n, g n * (8 * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell) :=
                tsum_le_tsum fun n => mul_le_mul_right
                  (state_window_bound Λ hl ha inside2 ht hζ hc hD hone (Γ.cell.ψ n) (Γ.cell.graph n) hU) _
            _ = _ := by
                rw [← ENNReal.tsum_mul_left]
                exact tsum_congr fun n => by ring
  have swap : (∑' n, g n * ∑ t, ∑ c ∈ Finset.univ.erase t, ∑ e, ∫⁻ y in U, D n t c e y ∂μcell) =
      ∑ t, ∑ c ∈ Finset.univ.erase t, ∑' n, g n * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell := by
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  have rhs : (∫⁻ y in U, Ae y ∂cellMeasure Λ) = ENNReal.ofReal Λ.vol * (κ *
      ∑ t, ∑ c ∈ Finset.univ.erase t, ∑' n, g n * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell) := by
    rw [cellMeasure, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← swap]
    congr 1
    rw [lintegral_const_mul _ mT, lintegral_tsum (f := fun n y => g n * F n y)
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
        8 * ∑' n, g n * ∑ e, ∫⁻ y in U, D n t c e y ∂μcell :=
        mul_le_mul_right (Finset.sum_le_sum fun t _ => step t) _
    _ = ∫⁻ y in U, Ae y ∂cellMeasure Λ := by
        rw [rhs, ← mul_assoc, const, mul_assoc]
        congr 1
        simp_rw [← Finset.mul_sum]
    _ ≤ ∫⁻ y in U, ENNReal.ofReal (A y) ∂cellMeasure Λ :=
        lintegral_mono_ae (ae_restrict_of_ae (aefin'.mono fun y hy => (ENNReal.ofReal_toReal hy.ne).ge))

/-- A count-weighted tagged Hessian estimate of degree at least one
supplies the physical short-force majorant. -/
theorem groundUniformShortForceMajorant_of_weightedHessian {Λ : Lattice} {M : NeutralMotif Λ}
    {m : ℕ} (hm : 1 ≤ m) (H : GroundWeightedTaggedHessian M m)
    {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile) :
    GroundUniformShortForceMajorant M η :=
  groundUniformShortForceMajorant_of_pairLocalHessian hη (groundPairLocalHessian_of_weighted hm H)

end ThermalCrystals.Ground
