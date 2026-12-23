module

public import ThermalCrystals.Ground.WeightedMask
public import ThermalCrystals.Ground.RegionNorm
public import ThermalCrystals.Ground.TwoHoleTailMomentBound
public import ThermalCrystals.Ground.TwoHoleFieldAmplitudeMoments

/-! # The weighted square mass of the two-tag column

The column under the weighted mask `J_j 𝔐^p 𝔖^q` is square integrable near the two tags, with a
bound that does not depend on the cell size (`exists_weighted_mass`). The bound is the moment of
order `2 m` of the field amplitude at the `j`-th cutoff radius. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.GroundCell
open Interacting Transport SmoothMultiplier SpectatorSymbol LiftRegularity ColumnRegularity

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice}

/-- The column near the two tags is square integrable: there it agrees with its localization by the
cutoffs. -/
private theorem memLp_chartColumn {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (hn : 2 ≤ M.q * l ^ 3) (cut : FieldTagCutoffs (Λ.supercell l hl))
    {c R : Phys} {ρ r s : ℝ} (hχ : EqOn cut.χ 1 (closedBall c ρ))
    (hη : EqOn cut.η 1 (closedBall R ρ)) (hr : r ≤ ρ) (hs : s ≤ ρ) :
    MemLp (Γ.twoHoleChartColumn hn c R) 2
      (volume.restrict (ball (0 : Phys) r ×ˢ ball (0 : Phys) s)) := by
  have localized : MemLp (fun z : Phys × Phys =>
      (cut.χ (z.1 + c) * cut.η (z.2 + R)) • Γ.twoHoleChartColumn hn c R z) 2 volume := by
    have a := (twoTagChartLift_memLp (Λ.supercell l hl) cut.b cut.d cut.sx.continuous
      cut.sy.continuous cut.cx cut.cy cut.ix cut.iy (Γ.twoColumn_memLp hn)).comp_measurePreserving
      ((measurePreserving_add_right (volume : Measure Phys) c).prod
        (measurePreserving_add_right (volume : Measure Phys) R))
    refine a.ae_eq (.of_forall fun p => ?_)
    change (cut.χ (p.1 + c) * cut.η (p.2 + R)) • Γ.twoColumn hn
        (greenProjection (Λ.supercell l hl) (p.1 + c),
          greenProjection (Λ.supercell l hl) (p.2 + R)) =
      (cut.χ (p.1 + c) * cut.η (p.2 + R)) • Γ.twoColumn hn
        (greenProjection (Λ.supercell l hl) c + greenProjection (Λ.supercell l hl) p.1,
          greenProjection (Λ.supercell l hl) R + greenProjection (Λ.supercell l hl) p.2)
    rw [greenProjection_add, greenProjection_add,
      add_comm (greenProjection _ p.1), add_comm (greenProjection _ p.2)]
  refine (localized.restrict _).ae_eq ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with z hz
  have near (x a : Phys) {t : ℝ} (hx : x ∈ ball (0 : Phys) t) (ht : t ≤ ρ) :
      x + a ∈ closedBall a ρ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact (mem_ball_zero_iff.mp hx).le.trans ht
  have h₁ : cut.χ (z.1 + c) = 1 := hχ (near _ _ hz.1 hr)
  have h₂ : cut.η (z.2 + R) = 1 := hη (near _ _ hz.2 hs)
  rw [h₁, h₂, one_mul, one_smul]

/-- A square integral over the product of two balls in the tag positions bounds the square norm
over the product of balls in the six-dimensional chart, after the gauge of the second tag. -/
private theorem squareBound_gauged {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : Phys × Phys → H} {r s σ C ζ : ℝ} (hs : s ≤ σ) (hC : 0 ≤ C)
    (meas : AEStronglyMeasurable F
      (volume.restrict (ball (0 : Phys) r ×ˢ ball (0 : Phys) s)))
    (mass : ∫⁻ z in ball (0 : Phys) r ×ˢ ball (0 : Phys) s, ‖F z‖ₑ ^ 2 ≤ ENNReal.ofReal C) :
    SquareBound (tagBall r s) (Real.exp (|ζ| * σ) * Real.sqrt C)
      (fun z => Real.exp (ζ * ‖tagY z‖) • F (jointTagCoords z)) := by
  refine ⟨by positivity, ?_⟩
  let μ := volume.restrict (ball (0 : Phys) r ×ˢ ball (0 : Phys) s)
  let G := fun z : Phys × Phys => Real.exp (ζ * ‖z.2‖) • F z
  have expCont : Continuous fun z : Phys × Phys => Real.exp (ζ * ‖z.2‖) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd.norm)
  have measG : AEStronglyMeasurable G μ := expCont.aestronglyMeasurable.smul meas
  have normF : eLpNorm F 2 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
    have sq := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero meas
    rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos,
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg C) zero_le_two,
      Real.rpow_two, Real.sq_sqrt hC]
    refine (le_of_eq ?_).trans mass
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using sq
  have normG : eLpNorm G 2 μ ≤ ENNReal.ofReal (Real.exp (|ζ| * σ)) * eLpNorm F 2 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul measG ?_ 2
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with z hz
    change ‖Real.exp (ζ * ‖z.2‖) • F z‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right (le_abs_self ζ) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((mem_ball_zero_iff.mp hz.2).le.trans hs) (abs_nonneg ζ))
  have chart : tagBall r s = jointTagCoords ⁻¹' (ball (0 : Phys) r ×ˢ ball (0 : Phys) s) := by
    ext z
    simp only [mem_preimage, mem_prod, mem_ball_zero_iff]
    exact Iff.rfl
  have preserving := jointTagCoords_preserving.restrict_preimage
    (measurableSet_ball.prod measurableSet_ball :
      MeasurableSet (ball (0 : Phys) r ×ˢ ball (0 : Phys) s))
  rw [chart, ENNReal.ofReal_mul (Real.exp_pos _).le]
  change eLpNorm (G ∘ jointTagCoords) 2 _ ≤ _
  rw [eLpNorm_comp_measurePreserving measG preserving]
  exact normG.trans (mul_le_mul_right normF _)

section Parts

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- The square of the weighted mask is at most the square of the plain mask times the moment
weight `𝔐^(2m) 𝔖^(2A)`. -/
private theorem mask_sq_le (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys)
    (Z ζ r_obs δ : ℝ) {p q A : ℝ} {m : ℕ} (hp : p ≤ m) (hq : q ≤ A) (j : ℕ)
    (x : SectorConfig (M.q * l ^ 3 - 2)) :
    (Γ.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ j x) ^ 2 ≤
      (twoHoleSmoothRep (M.q * l ^ 3 - 2) (greenProjection (Λ.supercell l hl) c)
        (greenProjection (Λ.supercell l hl) R) (fieldLadderRadius (8 * δ) j / (l:ℝ)) x) ^ 2 *
      (Γ.twoHoleFieldFn η c R Z ζ r_obs (fun i => (x i).1) ^ (2 * m) *
        twoHoleCountFn (hl := hl) c R (fun i => (x i).1) ^ (2 * A)) := by
  obtain ⟨y, hy⟩ : ∃ y : Fin (M.q * l ^ 3 - 2) → Cell, y = fun i => (x i).1 := ⟨_, rfl⟩
  have M1 : 1 ≤ Γ.twoHoleFieldFn η c R Z ζ r_obs y := Γ.one_le_twoHoleFieldFn η c R Z ζ r_obs y
  have S1 : 1 ≤ twoHoleCountFn (hl := hl) c R y := one_le_twoHoleCountMajorant l _ _ y
  have M0 := zero_le_one.trans M1
  have S0 := zero_le_one.trans S1
  have weight : (Γ.twoHoleFieldFn η c R Z ζ r_obs y ^ p * twoHoleCountFn (hl := hl) c R y ^ q) ^ 2 ≤
      Γ.twoHoleFieldFn η c R Z ζ r_obs y ^ (2 * m) *
        twoHoleCountFn (hl := hl) c R y ^ (2 * A) := by
    have le : Γ.twoHoleFieldFn η c R Z ζ r_obs y ^ p * twoHoleCountFn (hl := hl) c R y ^ q ≤
        Γ.twoHoleFieldFn η c R Z ζ r_obs y ^ m * twoHoleCountFn (hl := hl) c R y ^ A := by
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le S1 hq) (Real.rpow_nonneg S0 _)
        (pow_nonneg M0 _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le M1 hp
    refine (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg M0 _) (Real.rpow_nonneg S0 _))
      le 2).trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm m 2, mul_comm (2:ℝ) A, Real.rpow_mul S0, Real.rpow_two]
  have value : Γ.twoHoleWeightRep η hη c R Z ζ r_obs p q x =
      Γ.twoHoleFieldFn η c R Z ζ r_obs y ^ p * twoHoleCountFn (hl := hl) c R y ^ q := by
    rw [hy]
    rfl
  rw [weightedMask_apply, mul_pow, value, ← hy]
  exact mul_le_mul_of_nonneg_left weight (sq_nonneg _)

/-- The square mass of the column under a symbol dominated by the mask and the moment weight. -/
private theorem mass_le (hn : 2 ≤ M.q * l ^ 3) (cut : FieldTagCutoffs (Λ.supercell l hl))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) {c R : Phys} (Z ζ r_obs A δc : ℝ)
    (m : ℕ) {ρ' r s : ℝ} (hχ : EqOn cut.χ 1 (closedBall c ρ'))
    (hη' : EqOn cut.η 1 (closedBall R ρ')) (hr : r ≤ ρ') (hs : s ≤ ρ')
    (g : Rep (M.q * l ^ 3 - 2))
    (bound : ∀ x, (g x) ^ 2 ≤ (twoHoleSmoothRep (M.q * l ^ 3 - 2)
        (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) δc x) ^ 2 *
      (Γ.twoHoleFieldFn η c R Z ζ r_obs (fun i => (x i).1) ^ (2 * m) *
        twoHoleCountFn (hl := hl) c R (fun i => (x i).1) ^ (2 * A))) :
    ∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) s,
        ‖symbolMult (Λ.supercell l hl) g (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ≤
      ∫⁻ v, ENNReal.ofReal
          (Γ.twoHoleFieldFn η c R Z ζ r_obs (fun i => (v.2.2.2.2 i).1)) ^ (2 * m) *
        ENNReal.ofReal (twoHoleCountMajorant l (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) (fun i => (v.2.2.2.2 i).1)) ^ (2 * A)
        ∂Γ.twoColumnFieldMeasure hn cut (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) δc := by
  let Mf := fun x : SectorConfig (M.q * l ^ 3 - 2) =>
    Γ.twoHoleFieldFn η c R Z ζ r_obs (fun i => (x i).1)
  let Sf := fun x : SectorConfig (M.q * l ^ 3 - 2) =>
    twoHoleCountFn (hl := hl) c R (fun i => (x i).1)
  have M0 x : 0 ≤ Mf x := zero_le_one.trans (Γ.one_le_twoHoleFieldFn η c R Z ζ r_obs _)
  have S0 x : 0 < Sf x := zero_lt_one.trans_le (one_le_twoHoleCountMajorant l _ _ _)
  have hMc : Continuous Mf := by
    have h : Continuous fun x : SectorConfig (M.q * l ^ 3 - 2) =>
        Γ.twoHoleWeightFn η c R Z ζ r_obs 1 0 (fun i => (x i).1) :=
      (Γ.twoHoleWeightRep η hη c R Z ζ r_obs 1 0).continuous
    simpa only [twoHoleWeightFn, Real.rpow_one, Real.rpow_zero, mul_one] using h
  have hSc : Continuous Sf := by
    have h : Continuous fun x : SectorConfig (M.q * l ^ 3 - 2) =>
        Γ.twoHoleWeightFn η c R Z ζ r_obs 0 1 (fun i => (x i).1) :=
      (Γ.twoHoleWeightRep η hη c R Z ζ r_obs 0 1).continuous
    simpa only [twoHoleWeightFn, Real.rpow_one, Real.rpow_zero, one_mul] using h
  have hw : Measurable fun x => Mf x ^ (2 * m) * Sf x ^ (2 * A) :=
    ((hMc.pow (2 * m)).mul (hSc.rpow_const fun x => Or.inl (S0 x).ne')).measurable
  have hw0 x : 0 ≤ Mf x ^ (2 * m) * Sf x ^ (2 * A) :=
    mul_nonneg (pow_nonneg (M0 x) _) (Real.rpow_nonneg (S0 x).le _)
  refine (twoHole_chart_mass_le_fieldMeasure Γ hn cut c R hχ hη' hr hs δc g
    (fun x => Mf x ^ (2 * m) * Sf x ^ (2 * A)) hw hw0 bound).trans_eq (lintegral_congr fun v => ?_)
  rw [ENNReal.ofReal_mul (pow_nonneg (M0 _) _), ENNReal.ofReal_pow (M0 _),
    ← ENNReal.ofReal_rpow_of_pos (S0 _)]
  rfl

/-- The square bound of the gauged column in the six-dimensional chart. -/
private theorem squareBound_column (hn : 2 ≤ M.q * l ^ 3)
    (cut : FieldTagCutoffs (Λ.supercell l hl)) {c R : Phys} {ρ' r s σ C ζ B : ℝ}
    (hχ : EqOn cut.χ 1 (closedBall c ρ')) (hη : EqOn cut.η 1 (closedBall R ρ'))
    (hr : r ≤ ρ') (hs : s ≤ ρ') (hσ : s ≤ σ) (hσ₀ : 0 ≤ σ) (hC : 0 ≤ C) (hB : |ζ| ≤ B)
    (g : Rep (M.q * l ^ 3 - 2))
    (mass : ∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) s,
      ‖symbolMult (Λ.supercell l hl) g (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ≤
        ENNReal.ofReal C) :
    SquareBound (tagBall r s) (Real.exp (B * σ) * Real.sqrt C) (fun z =>
      symbolMult (Λ.supercell l hl) g (Γ.twoHoleGaugedColumn hn c R ζ (jointTagCoords z))) := by
  have meas := (symbolMult (Λ.supercell l hl) g).continuous.comp_aestronglyMeasurable
    (memLp_chartColumn Γ hn cut hχ hη hr hs).aestronglyMeasurable
  have key := squareBound_gauged (ζ := ζ) hσ hC meas mass
  have same (z : Euclid 6) : symbolMult (Λ.supercell l hl) g
        (Γ.twoHoleGaugedColumn hn c R ζ (jointTagCoords z)) =
      Real.exp (ζ * ‖tagY z‖) •
        symbolMult (Λ.supercell l hl) g (Γ.twoHoleChartColumn hn c R (jointTagCoords z)) :=
    map_smul (symbolMult (Λ.supercell l hl) g) _ _
  rw [funext same]
  exact key.mono subset_rfl (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB hσ₀)) (Real.sqrt_nonneg C))

/-- At one cell size the gauged column is square integrable near the two tags. -/
theorem exists_gauged_squareBound (hn : 2 ≤ M.q * l ^ 3)
    (cut : FieldTagCutoffs (Λ.supercell l hl)) {c R : Phys} {r : ℝ}
    (hχ : EqOn cut.χ 1 (closedBall c r)) (hη : EqOn cut.η 1 (closedBall R r)) (ζ : ℝ) :
    ∃ B : ℝ, SquareBound (tagBall r r) B fun z => Γ.twoHoleGaugedColumn hn c R ζ
        (jointTagCoords z) := by
  have mem := memLp_chartColumn Γ hn cut hχ hη le_rfl le_rfl
  have finite := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    mem.aestronglyMeasurable).mp mem.eLpNorm_lt_top
  have finite' : ∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) r,
      ‖Γ.twoHoleChartColumn hn c R z‖ₑ ^ 2 < ⊤ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using finite
  exact ⟨_, squareBound_gauged le_rfl ENNReal.toReal_nonneg mem.aestronglyMeasurable
    (ENNReal.ofReal_toReal finite'.ne).ge⟩

private theorem weightedMask_finer (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys)
    (Z ζ r_obs p q δ : ℝ) (j k : ℕ) :
    Γ.twoHoleWeightedMask η hη c R Z ζ r_obs p q (δ / 2 ^ k) j =
      Γ.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ (j + k) := by
  have width : (8 * (δ / 2 ^ k)) / (2:ℝ) ^ j = (8 * δ) / (2:ℝ) ^ (j + k) := by
    rw [pow_add, ← mul_div_assoc, div_div, mul_comm ((2:ℝ) ^ k)]
  refine ContinuousMap.ext fun x => ?_
  rw [weightedMask_apply, weightedMask_apply, width]

private theorem norm_mask_le (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys)
    (Z ζ r_obs p q : ℝ) {δ : ℝ} (hδ : 0 < δ) {i j : ℕ} (hij : i + 1 ≤ j) {B : ℝ} {U : Set (Euclid 6)}
    {f : Euclid 6 → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    (h : SquareBound U B fun z =>
      symbolMult (Λ.supercell l hl) (Γ.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ j) (f z)) :
    SquareBound U B fun z =>
      symbolMult (Λ.supercell l hl) (Γ.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i) (f z) := by
  have factor : Γ.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i =
      Γ.twoHoleWeightedMask η hη c R Z ζ r_obs 0 0 δ i * Γ.twoHoleWeightedMask η hη c R Z ζ
          r_obs p q δ j := by
    refine ContinuousMap.ext fun x => ?_
    have h := Γ.weightedMask_mul η hη c R Z ζ r_obs 0 0 p q δ hδ hij x
    rw [zero_add, zero_add] at h
    exact h.symm
  have contract : ‖symbolMult (Λ.supercell l hl) (Γ.twoHoleWeightedMask η hη c R Z ζ r_obs 0 0 δ i)‖ ≤
      1 :=
    norm_symbolMult_le zero_le_one (Γ.abs_weightedMask_le_one η hη c R Z ζ r_obs 0 0 δ le_rfl le_rfl i)
  refine ((h.fibre _ zero_le_one contract).mono subset_rfl (one_mul B).le).congr
    (.of_forall fun z => ?_)
  rw [factor, symbolMult_mul]
  rfl

end Parts

/-- **The weighted square mass of the column.** Near the two tags the column under the mask
`J_j 𝔐^p 𝔖^q`, with `p ≤ m`, `q ≤ A` and `j + 2 m ≤ depth`, has a square norm that does not
depend on the cell size. -/
theorem exists_weighted_mass (M : NeutralMotif Λ) {c R : Phys} (ne : c ≠ R) (depth m : ℕ)
    (hm : 1 ≤ m) : ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → 8 * δ ≤ δ₀ → ∃ a > (0:ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ (A : ℝ) (j : ℕ), j + 2 * m ≤ depth → ∀ r_obs : ℝ, 0 < r_obs → r_obs < a →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q * l ^ 3), GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green →
      ∀ p q : ℝ, p ≤ m → q ≤ A → ∀ r s : ℝ, r ≤ a / 2 → s ≤ a / 2 →
      let Z := twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) c)
      let ζ := twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R)
      SquareBound (tagBall r s) C (fun z =>
        symbolMult (Λ.supercell l hl) (Γ.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ j)
          (Γ.twoHoleGaugedColumn hn c R ζ (jointTagCoords z))) := by
  obtain ⟨δ₀, h₀, mom⟩ := twoColumn_fieldAmplitude_even_moments M ne depth m hm
  refine ⟨δ₀, h₀, fun δ hδ small => ?_⟩
  obtain ⟨a, ha, _, _, rest⟩ := mom (8 * δ) (by positivity) small
  refine ⟨a, ha, fun η ρ hη hρ A j hj r_obs hro0 hro => ?_⟩
  obtain ⟨L, lad, cap⟩ := rest η hη hρ
  have hj' : j < depth + 1 := by omega
  obtain ⟨C, hC, bnd⟩ := cap (2 * A) ⟨j, hj'⟩ hj r_obs hro0 hro
  refine ⟨Real.exp (|centreCharge M R| * (a / 2)) * Real.sqrt C.toReal, by positivity, L, ?_⟩
  intro l large hl Γ hn green p q hp hq r s hr hs Z ζ
  have charge : ζ = centreCharge M R := twoHoleSiteCharge_reducePosition M l hl R
  let cut := (lad l large hl).cut ⟨j, hj'⟩
  have core := (lad l large hl).core ⟨j, hj'⟩
  have mass := (mass_le Γ hn cut η hη Z ζ r_obs A (fieldLadderRadius (8 * δ) j / (l:ℝ)) m
    core.1 core.2 hr hs (Γ.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ j)
    (mask_sq_le Γ η hη c R Z ζ r_obs δ hp hq j)).trans ((bnd l large hl Γ hn green).trans_eq
      (ENNReal.ofReal_toReal hC.ne).symm)
  exact squareBound_column Γ hn cut core.1 core.2 hr hs hs (by positivity) ENNReal.toReal_nonneg
    (congrArg abs charge).le _ mass

/-- The bound of the weighted mass at every width of the masks: a mask is at most the masks of
smaller width. -/
theorem exists_mask_mass (M : NeutralMotif Λ) {c R : Phys} (ne : c ≠ R) {δ : ℝ} (hδ : 0 < δ)
    (m j : ℕ) : ∃ a > (0:ℝ), ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r_obs : ℝ, 0 < r_obs → r_obs < a → ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l)
      (Γ : GroundCell M l hl) (hn : 2 ≤ M.q * l ^ 3),
      GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green →
      ∀ i ≤ j, ∀ p q : ℝ, p ≤ m → q ≤ m → ∀ r : ℝ, r ≤ a →
      let Z := twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) c)
      let ζ := twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R)
      SquareBound (tagBall r r) C (fun z =>
        symbolMult (Λ.supercell l hl) (Γ.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i)
          (Γ.twoHoleGaugedColumn hn c R ζ (jointTagCoords z))) := by
  obtain ⟨δ₀, h₀, mass⟩ := exists_weighted_mass M ne (j + 2 * (m + 1)) (m + 1) (by omega)
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * δ / δ₀)
  have fine : 8 * (δ / 2 ^ (k + 1)) ≤ δ₀ := by
    have h₁ : (k:ℝ) ≤ 2 ^ (k + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right two_pos (Nat.le_succ k))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ h₀] at hk
    nlinarith
  obtain ⟨a, ha, mass⟩ := mass (δ / 2 ^ (k + 1)) (by positivity) fine
  refine ⟨a / 2, half_pos ha, fun η ρ hη hρ r_obs hr hra => ?_⟩
  obtain ⟨C, hC, L, mass⟩ := mass η hη (by linarith) m j le_rfl r_obs hr (by linarith)
  refine ⟨C, hC, L, ?_⟩
  intro l hL hl Γ hn gr i hi p q hp hq r hr' Z ζ
  have key := mass l hL hl Γ hn gr p q (hp.trans (by push_cast; linarith)) hq r r hr' hr'
  have finer := Γ.weightedMask_finer η hη c R Z ζ r_obs p q δ j (k + 1)
  change SquareBound _ _ fun z => symbolMult _ (Γ.twoHoleWeightedMask η hη c R Z ζ r_obs
      p q _ j) _ at key
  rw [finer] at key
  exact Γ.norm_mask_le η hη c R Z ζ r_obs p q hδ (by omega) key

end ThermalCrystals.Ground.GroundCell
