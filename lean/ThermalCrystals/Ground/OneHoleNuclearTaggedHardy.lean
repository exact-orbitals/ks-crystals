import ThermalCrystals.Ground.OneHoleNuclearCappedHardy
import ThermalCrystals.Ground.OneHoleNuclearTaggedPrice
import ThermalCrystals.Ground.AuxiliaryHoleRemovalStatements
import ThermalCrystals.SharedTaggedHessianShellKinematics

/-! # Old-position pole on the gated spectator sector

The original tag counts as one source. The only excluded source is
the selected spectator itself. The cap is applied to the other sources
and the square-integrable derivative is that of the ungated slice.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "n" => spectators M l

private theorem short_bound {a ρ : ℝ} (ha : 0 < a) (hw : WindowFit S a)
    {η : NeutralSmear} (hη : GreenSmear ρ η.profile) (hρ : 2*ρ ≤ a)
    (y : Phys) (X : SectorConfig N) (z : Cell) (hz : z ∈ countWindow S y (a/2)) :
    let U := countWindow S y a
    let P := hardyChartPosition S (windowChartBase S y)
    let J := Finset.univ.erase (⟨0, particles_pos M hl⟩ : Fin N)
    let _ := M.fintypeSite
    let R (k : (Fin 3 → Fin l) × M.Site) := shortNucleusCell M l hl k.1 k.2
    0 ≤ shortPole M l hl (positiveShort S η) X z ∧
      shortPole M l hl (positiveShort S η) X z ≤
        (∑ i : ↥J, U.indicator (fun _ => (1:ℝ)) (X i.val).1 * ‖P (X i.val).1 - P z‖⁻¹) +
        ∑ k : (Fin 3 → Fin l) × M.Site, M.charge k.2 * U.indicator (fun _ => (1:ℝ)) (R k) * ‖P (R k) - P z‖⁻¹ := by
  classical
  intro U P J inst R
  let w := positiveShort S η
  have hz' : z ∈ U := countWindow_mono S y (by linarith : a/2 ≤ a) hz
  have e : shortPole M l hl w X z =
      (∑ i ∈ J, w ((X i).1 - z)) + ∑ k : (Fin 3 → Fin l) × M.Site, M.charge k.2 * w (z - R k) := by
    unfold shortPole
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [e, ← Finset.sum_coe_sort J]
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => positiveShort_nonneg' S η _)
      (Finset.sum_nonneg fun k _ => mul_nonneg (M.charge_pos k.2).le (positiveShort_nonneg' S η _))
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun k _ => ?_)
  · by_cases h : (X i.val).1 ∈ U
    · rw [indicator_of_mem h, one_mul]
      exact hw.positiveShort_le η hη newtonEnclosedMassLaw hρ ha y h hz'
    · have zero : w ((X i.val).1 - z) = 0 :=
        Classical.byContradiction fun hne => h ((positiveShort_window S η hη newtonEnclosedMassLaw hρ hz).1 hne)
      rw [indicator_of_notMem h, zero_mul, zero]
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (M.charge_pos k.2).le
    by_cases h : R k ∈ U
    · rw [indicator_of_mem h, one_mul, norm_sub_rev]
      exact hw.positiveShort_le η hη newtonEnclosedMassLaw hρ ha y hz' h
    · have zero : w (z - R k) = 0 :=
        Classical.byContradiction fun hne => h ((positiveShort_window S η hη newtonEnclosedMassLaw hρ hz).2 hne)
      rw [indicator_of_notMem h, zero_mul, zero]

/-- The old-position pole in the signed relocation price costs at most
4 K (K+Z)² times the original cut energy, uniformly in all frequencies.
Here Z is the visible nuclear charge, bounded by windowNuclearCharge_bound. -/
theorem oneHoleNuclear_tagged_hardy {a ρ r₀ : ℝ} (ha : 0 < a) (hw : WindowFit S a)
    (hr₀ : 0 < r₀) (fit : ChartFits S (2*r₀)) (wide : 2*r₀ ≤ a)
    {η : NeutralSmear} (hη : GreenSmear ρ η.profile) (hρ : 2*ρ ≤ a)
    (y : Phys) (p : Cell × Fin 2) (hN : 1 ≤ n)
    (u : SpaceSpinL2 S n) (hu : sectorMemH1 S u) (j : ℕ) :
    let i : Fin n := ⟨0,hN⟩
    let K := weightedShellCap j
    let Z := windowNuclearCharge M l hl (countWindow S y a)
    let G (q : SectorConfig n) := shellGate j
      (∑ t, (physicalCountProfile S y (mul_pos two_pos ha)).val (q t).1)
    let V (q : SectorConfig n) := shortPole M l hl (positiveShort S η)
      (oneHoleNuclear_promote M hl hN p q) (q i).1
    (∫⁻ q, ENNReal.ofReal (((1 + taggedCount (countWindow S y (a/2)) q) * G q^2) *
        (s3aNuclearCutoff S hr₀ y (q i).1)^2 * V q^2) * ‖u q‖ₑ^2 ∂fermionConfigMeasure S n) ≤
      4 * ENNReal.ofReal (K * (K+Z)^2) * ∫⁻ q, oneHoleNuclear_cut_energy S i
        (centredChart S y) (fun z => s3aChartBump hr₀ (z-y)) u q ∂fermionConfigMeasure S n := by
  classical
  intro i K Z G V
  let _ := M.fintypeSite
  let i₀ : Fin N := ⟨0, particles_pos M hl⟩
  let J := Finset.univ.erase i₀
  let U := countWindow S y (a/2)
  let W := countWindow S y a
  let P := hardyChartPosition S (centredChart S y)
  let X := oneHoleNuclear_promote M hl hN p
  let R (k : (Fin 3 → Fin l) × M.Site) := shortNucleusCell M l hl k.1 k.2
  let I := Sum ↥J ((Fin 3 → Fin l) × M.Site)
  let source : I → SectorConfig n → Cell :=
    Sum.elim (fun t q => (X q t.val).1) (fun k _ => R k)
  let weight : I → ℝ := Sum.elim (fun _ => 1) (fun k => M.charge k.2)
  let c (k : I) (q : SectorConfig n) := weight k * W.indicator (fun _ => (1:ℝ)) (source k q)
  let A (k : I) (q : SectorConfig n) := P (source k q)
  let w (q : SectorConfig n) := (1 + taggedCount U q) * G q^2
  let χ (z : Phys) := s3aChartBump hr₀ (z-y)
  have hχ : ContDiff ℝ ∞ χ := (s3aChartBump hr₀).contDiff.comp (contDiff_id.sub contDiff_const)
  have hs : tsupport χ ⊆ closedBall y (2*r₀) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have hit : z-y ∈ Function.support (s3aChartBump hr₀ : Phys → ℝ) := hz
    have hsub : tsupport (s3aChartBump hr₀ : Phys → ℝ) ⊆ closedBall (0:Phys) (2*r₀) :=
      (s3aChartBump hr₀).tsupport_eq.subset
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hsub (subset_tsupport _ hit)
  have hc : HasCompactSupport χ := (isCompact_closedBall y (2*r₀)).of_isClosed_subset
    (isClosed_tsupport _) hs
  have inside : tsupport χ ⊆ hardyChartRegion S (centredChart S y) :=
    hs.trans ((closedBall_subset_closedBall (by linarith : 2*r₀ ≤ 2*(2*r₀))).trans
      (closedBall_subset_chartRegion fit y))
  have hJoin : Measurable (fun q : SectorConfig n =>
      tagJoin (particles_succ M hl) (p,q)) :=
    (tagJoin (particles_succ M hl)).measurable.comp
      ((measurable_const (a := p)).prodMk measurable_id)
  have mX : Measurable X := by
    refine measurable_pi_iff.mpr fun t => ?_
    exact (measurable_pi_iff.mp hJoin) (oneHoleNuclear_swap M hl hN t)
  have mP : Measurable P := (measurePreserving_hardyChartPosition S _).measurable
  have mw : MeasurableSet W := measurableSet_radialCoreBall _ _ _
  have ms (k : I) : Measurable (source k) := by
    cases k with
    | inl t => exact measurable_fst.comp ((measurable_pi_apply t.val).comp mX)
    | inr _ => exact measurable_const
  have fs (k : I) (q : SectorConfig n) (r : Cell × Fin 2) :
      source k (Function.update q i r) = source k q := by
    cases k with
    | inl t =>
      have ht : t.val ≠ i₀ := Finset.ne_of_mem_erase t.property
      change (X (Function.update q ⟨0,hN⟩ r) t.val).1 = (X q t.val).1
      unfold X
      rw [oneHoleNuclear_promote_update, Function.update_of_ne ht]
    | inr _ => rfl
  have hw₀ (k : I) : 0 ≤ weight k := by
    cases k with
    | inl _ => exact zero_le_one
    | inr k => exact (M.charge_pos k.2).le
  have hx (q : SectorConfig n) : 0 ≤ 1 + taggedCount U q :=
    add_nonneg zero_le_one (taggedCount_le U q).1
  have hk : 0 ≤ K := zero_le_one.trans (weightedShellCap_one_le j)
  have hm (k : I) : Measurable (c k) :=
    ((measurable_const.indicator mw).comp (ms k)).const_mul _
  refine oneHoleNuclear_capped_hardy S i (centredChart S y) χ hχ hc inside u hu c
    (fun k q => mul_nonneg (hw₀ k) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hm
    (fun k q r => by simp only [c, fs]) A (fun k => mP.comp (ms k))
    (fun k q r => by simp only [A, fs]) w V hk (add_nonneg hk (windowNuclearCharge_nonneg M l hl W)) ?_
  intro q z hactive hz
  have hg : G q ≠ 0 := fun h => hactive (by simp [w, h])
  have hθ : (q i).1 ∈ U := by
    by_contra h
    have hoff : (q i).1 ∉ radialCoreBall S y (2*r₀) :=
      fun hit => h (image_mono (closedBall_subset_closedBall (by linarith : 2*r₀ ≤ 2*(a/2))) hit)
    exact hz (s3aNuclearCutoff_eq_zero_of_notMem S hr₀ y hoff)
  obtain ⟨cap, wideCap⟩ := oneHoleNuclear_promoted_cap (M := M) (hl := hl) hN p q y ha
    (by linarith [hw.fit]) j hg
  refine ⟨?_, ?_, ?_⟩
  · have hG : G q ∈ Icc (0:ℝ) 1 := shellProfile_range _
    exact (mul_le_of_le_one_right (hx q) (show G q^2 ≤ 1 from pow_le_one₀ hG.1 hG.2)).trans cap
  · have charge : (∑ k : (Fin 3 → Fin l) × M.Site, M.charge k.2 * W.indicator (fun _ => (1:ℝ)) (R k)) = Z := by
      unfold Z windowNuclearCharge
      rw [← Finset.univ_product_univ, Finset.sum_product]
      rfl
    simp only [I, Fintype.sum_sum_type, c, weight, source, Sum.elim_inl, Sum.elim_inr, one_mul]
    rw [charge]
    refine add_le_add (le_trans ?_ wideCap) le_rfl
    change (∑ t : ↥J, W.indicator (fun _ => (1:ℝ)) (X q t.val).1) ≤ taggedCount W (X q)
    rw [PhysicalBoundary.taggedCount_eq_sum]
    refine le_trans (Finset.sum_coe_sort J
      (fun t => W.indicator (fun _ => (1:ℝ)) (X q t).1)).le ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · simp only [I, Fintype.sum_sum_type, c, weight, A, source, Sum.elim_inl, Sum.elim_inr, one_mul]
    exact short_bound (M := M) (hl := hl) ha hw hη hρ y (X q) (q i).1 hθ

end ThermalCrystals.Ground
