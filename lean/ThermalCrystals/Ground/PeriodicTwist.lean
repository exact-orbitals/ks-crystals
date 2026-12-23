module

public import ThermalCrystals.Ground.LocalTwistFlow
public import ThermalCrystals.Ground.LocalTwistMoment
public import ThermalCrystals.Ground.AveragedRotationWeights
public import ThermalCrystals.Ground.ColumnTransport
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The local rotation on the supercell -/

@[expose] public noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.AveragedRotation
open Transport Interacting Spectator SmoothMultiplier FieldWeightedJets

private theorem normalized_hole {S : Lattice} {n : ℕ} {c : Phys} {b : ℝ}
    {v : ColumnSpace S n} (hv : HasHole S c b v) : HasHole S c b (normalizeColumn v) := by
  filter_upwards [hv, Lp.coeFn_smul (‖v‖⁻¹ : ℝ) v] with p hp he hne
  apply hp
  intro hz
  apply hne
  change (‖v‖⁻¹ • v : ColumnSpace S n) p = (‖v‖⁻¹ : ℝ) • v p at he
  exact he.trans (by rw [hz, smul_zero])

/-- The normalized cut-off trace vanishes in the hole of the trace. -/
theorem cutoffTrial_hasHole {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hRange : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) (K D : ℝ) (j : ℕ) :
    let E := T.G.ensemble j
    let S := Λ.supercell (T.G.size j) (T.G.size_pos j)
    let n := spectators M (T.G.size j)
    let w := normalizeColumn (oneHoleMaskedTrace E c (centreCharge M c) T.δ T.m (T.i j))
    let J := restoredFieldEnergy E T.η T.a D c
    let u := spectatorMul S n (fun p => χ (J p.2.2 / (K * D ^ 3))) w
    HasHole S c (oneHolePhysRadius Λ T.δ) (normalizeColumn u) := by
  intro E S n w J u
  apply normalized_hole
  have hw : HasHole S c (oneHolePhysRadius Λ T.δ) w :=
    normalized_hole (hasHole_oneHoleMaskedTrace E c (centreCharge M c) T.hδ T.m (T.i j))
  let b := fun p : ColumnIndex n => χ (J p.2.2 / (K * D ^ 3))
  have hm : Measurable b := hχ.comp (((restoredFieldEnergy_measurable E T.η T.a D c).comp
    (measurable_snd.comp measurable_snd)).div_const _)
  have hb : ∀ p, |b p| ≤ 1 := by
    intro p
    have h : 0 ≤ b p ∧ b p ≤ 1 := hRange _
    exact (abs_of_nonneg h.1).le.trans h.2
  filter_upwards [hw, spectatorMul_coe hm hb w] with p hp he hne
  apply hp
  intro hz
  apply hne
  change u p = (b p : ℂ) * w p at he
  exact he.trans (by rw [hz, mul_zero])

/-- Pulling back by a map of the torus that fixes the points of the hole keeps the hole. -/
theorem hasHole_columnPull {S : Lattice} {c : Phys} {r : ℝ} {n : ℕ} {g : Phys → Phys}
    (h : MeasurePreserving (columnPush S c g (n := n)) (columnMeasure S n) (columnMeasure S n))
    (hfix : ∀ θ ∈ torusBall S c r, cellPush S c g θ = θ)
    {v : ColumnSpace S n} (hv : HasHole S c r v) :
    HasHole S c r (columnPull S c g h v) := by
  let B := torusBall S c r
  have he : (fun p => columnPull S c g h v p) =ᵐ[columnMeasure S n]
      fun p => v (columnPush S c g p) := Lp.coeFn_compMeasurePreserving v h
  filter_upwards [he, h.quasiMeasurePreserving.ae hv] with p hp hvp hne
  have hzero : electronCount B (configPush S c g p.2.2) = 0 :=
    hvp (by rwa [← hp])
  refine le_antisymm ?_ (electronCount_nonneg _ _)
  refine le_trans ?_ hzero.le
  rw [electronCount_eq_sum, electronCount_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change B.indicator (fun _ => (1 : ℝ)) (p.2.2 i).1 ≤
    B.indicator (fun _ => (1 : ℝ)) (cellPush S c g (p.2.2 i).1)
  by_cases hi : (p.2.2 i).1 ∈ B
  · exact le_of_eq (by rw [hfix _ hi])
  · rw [indicator_of_notMem hi]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

private theorem compactTwist_distortion {C t ℓ : ℝ} (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hℓ : 0 < ℓ) (hsmall : 2 * C * t ≤ ℓ) :
    0 ≤ distortion (C / ℓ) t ∧ distortion (C / ℓ) t ≤ 1 ∧
      distortion (C / ℓ) t ≤ 2 * C * (t / ℓ) := by
  have hx : 0 ≤ C / ℓ * |t| := by positivity
  have he : 2 * (C / ℓ * |t|) = 2 * C * (t / ℓ) := by rw [abs_of_nonneg ht]; ring
  have h1 : 2 * (C / ℓ * |t|) ≤ 1 := by
    rw [he, ← mul_div_assoc, div_le_one hℓ]
    exact hsmall
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := C / ℓ * |t|)
    (by rw [abs_of_nonneg hx]; linarith)
  have h3 : distortion (C / ℓ) t ≤ 2 * (C / ℓ * |t|) := by
    unfold distortion
    nlinarith [(abs_le.mp h2).2]
  exact ⟨sub_nonneg.mpr (Real.one_le_exp hx), h3.trans h1, h3.trans_eq he⟩

set_option maxHeartbeats 1400000 in
/-- For fixed `t` and large `D`, the rotations with centre in the support of the weight and scale
`D ^ (4 / 5)` are flows of the supercell with small distortion. They are supported in the ball of
radius `3 * D / 2`, preserve the measure, and act so that the transported trial state still
vanishes in the hole. -/
theorem periodic_twist {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) {ψ : Phys → ℝ}
    (hψ : ∀ u, ψ u ≠ 0 → 1 / 2 < ‖u‖ ∧ ‖u‖ < 1)
    {f : Phys → ℝ} (hf : ContDiff ℝ 2 f)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → f x = f y) (hoff : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hRange : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) (K : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ T.a →
    ∀ᶠ D : ℝ in atTop, ∀ j : ℕ,
    let E := T.G.ensemble j
    let S := Λ.supercell (T.G.size j) (T.G.size_pos j)
    let n := spectators M (T.G.size j)
    let w := normalizeColumn (oneHoleMaskedTrace E c (centreCharge M c) T.δ T.m (T.i j))
    let J := restoredFieldEnergy E T.η T.a D c
    let v := normalizeColumn (spectatorMul S n (fun p => χ (J p.2.2 / (K * D ^ 3))) w)
    let ℓ := D ^ (4 / 5 : ℝ)
    let R := 3 * D / 2
    let r := oneHolePhysRadius Λ T.δ
    ChartFits S (2 * D) →
    ∀ a : Phys, ψ (D⁻¹ • (a - c)) ≠ 0 → ∀ rotDir : RotationGroup,
    let φ := fun s x => x + rotationAction rotDir (twistDisplacement ℓ s f
      (ℓ⁻¹ • (rotationAction rotDir).symm (x - a)))
    ∃ K₂ : ℝ, LocalFlow c R (C / ℓ) K₂ (twistVelocity ℓ f a rotDir) φ ∧
      0 ≤ R ∧ R < 2 * D ∧ ChartFits S (R + 5 * T.a) ∧
      0 ≤ distortion (C / ℓ) t ∧ distortion (C / ℓ) t ≤ 1 ∧
      distortion (C / ℓ) t ≤ 2 * C * (t / ℓ) ∧
      ∃ h : MeasurePreserving (columnPush S c (φ (-t)) (n := n))
        (columnMeasure S n) (columnMeasure S n),
        HasHole S c r v ∧ HasHole S c r (columnPull S c (φ (-t)) h v) := by
  obtain ⟨C, hC, hflow⟩ := compactTwist_localFlow hf hrad hoff
  refine ⟨C, hC, ?_⟩
  intro t ht hta
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).eventually_ge_atTop
    (2 * C * t)
  filter_upwards [eventually_ge_atTop (1024 : ℝ), eventually_ge_atTop
    (4 * oneHolePhysRadius Λ T.δ), hlarge] with D hD hrD hsmall
  intro j E S n w J v ℓ R r hfit a ha rotDir φ
  have hD₀ : 0 < D := by linarith
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hD₀ _
  have hscale : ℓ ≤ D / 4 := scaledCutoff_scale_le_quarter hD
  obtain ⟨ha₁, ha₂⟩ := scaledCutoff_annulus (c := c) (x := a) (ρv := fun _ => 1)
    hD₀ hψ (by simpa using ha)
  obtain ⟨K₂, hfield⟩ := hflow ℓ hℓ a rotDir
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR' : R < 2 * D := by dsimp [R]; linarith
  have hfitR := chartFits_mono hfit hR'.le
  have hL : LocalFlow c R (C / ℓ) K₂ (twistVelocity ℓ f a rotDir) φ :=
    hfield c R (by dsimp [R]; linarith)
  have hcol := columnPush_measurePreserving S c (φ (-t))
    (configPush_flow_measurePreserving (n := n) S c R (C / ℓ) K₂ _ φ hL hfitR (-t))
  have hfix (θ : Cell) (hθ : θ ∈ torusBall S c r) : cellPush S c (φ (-t)) θ = θ := by
    have hr : r ≤ D / 4 := by dsimp [r]; linarith
    have hx := (mem_radialCoreBall_iff_chartPoint hfit (show r ≤ 2 * D by linarith) c θ).mp hθ
    have hdist : ℓ ≤ ‖chartPoint S c θ - a‖ := by
      rw [norm_sub_rev]
      linarith [norm_sub_le_norm_sub_add_norm_sub a (chartPoint S c θ) c]
    rw [cellPush, hL.isFlow.apply_of_eq_zero hL.isField
      (twistVelocity_support hoff hℓ a rotDir _ hdist) (-t), reducePosition_chartPoint]
  have hv : HasHole S c r v := cutoffTrial_hasHole T χ hχ hRange K D j
  obtain ⟨hε, hε₁, hε₂⟩ := compactTwist_distortion hC ht.le hℓ hsmall
  refine ⟨K₂, hL, hR, hR', chartFits_mono hfit ?_, hε, hε₁, hε₂, hcol, hv,
    hasHole_columnPull hcol hfix hv⟩
  dsimp [R]
  linarith [T.har, T.hr1]

end ThermalCrystals.Ground.AveragedRotation
