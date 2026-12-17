import ThermalCrystals.Ground.GroundFieldBudgetEnergy
import ThermalCrystals.PhysicalCanonicalFieldOfWeyl
import ThermalCrystals.SharedWardShortPairAssembly
import ThermalCrystals.NewtonShellLaw
import ThermalCrystals.NewtonPoint

/-!
# The ground-state field budget

Ground twin of `physical_canonical_field_of_weyl`: for a small smear `η`, the local
electrostatic field energy of the smeared neutral charge is bounded in every ground ensemble,
uniformly in the supercell size, the ensemble and the chart centre.

* `GroundUniformCollarEnergy M η O`: the uniform bound on a compact collar `O`
  (twin of `UniformGibbsCollarEnergy`). It holds for every `l ≥ 1`; no size threshold occurs.
* `ground_field_collar`: the collar integral of the expected squared field is at most a covering
  number times the field mass per primitive cell. The warm proof averages over the primitive
  translates and then uses the invariance of the Gibbs law. Here the ground profile is itself
  primitive periodic (`GroundCell.expectedFieldSquare_translate`), so it descends directly.
* `ground_field_of_green`: extensive bound and all collars for a prescribed admissible smear
  (twin of `physical_field_of_green`).
* `ground_canonical_field_of_weyl`: the statement without hypotheses for every `d > 0`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-- The intensive ground-state field estimate: a bound on the expected local field energy of
the smeared neutral configuration on the collar `O`, uniform over every supercell size, every
ground ensemble and every chart centre. Ground twin of `UniformGibbsCollarEnergy`. -/
def GroundUniformCollarEnergy (M : NeutralMotif Λ) (η : NeutralSmear) (O : Set Phys) : Prop :=
  ∃ D : NNReal, ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl) (a : Fin 3 → ℝ),
    (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy O (fullSmearChart E.cell η x a))
      ∂E.configurationLaw) ≤ (D : ℝ≥0∞)

/-- A continuous function with every primitive period descends to the primitive cell. -/
private theorem descend_period (l : ℕ) (hl : 1 ≤ l) {f : Cell → ℝ} (hc : Continuous f)
    (periodic : ∀ t : Cell, l • t = 0 → ∀ θ, f (θ + t) = f θ) :
    ∃ F : C(Cell, ℝ), ∀ θ, F (l • θ) = f θ := by
  let q := fun θ : Cell => l • θ
  have surj : Function.Surjective q := by
    simpa only [q, natCast_zsmul] using DivisibleBy.surjective_smul Cell ℤ
      (show (l : ℤ) ≠ 0 by omega)
  let inv := Function.surjInv surj
  let F := f ∘ inv
  have eqn : F ∘ q = f := by
    funext θ
    have h := Function.rightInverse_surjInv surj (q θ)
    have ht : l • (inv (q θ) - θ) = 0 := by
      rw [nsmul_sub]; exact sub_eq_zero.mpr h
    simpa only [F, Function.comp_apply, add_sub_cancel] using periodic _ ht θ
  have hq : Topology.IsQuotientMap q := .of_surjective_continuous surj (continuous_id.const_smul l)
  exact ⟨⟨F, hq.continuous_iff.mpr (eqn ▸ hc)⟩, fun θ => congrFun eqn θ⟩

/-- Each collar of the ground profile obeys the geometric bound: its integral is at most a
covering number, fixed before the motif, the size, the ensemble, the smear and the centre,
times the total field mass per primitive cell. -/
theorem ground_field_collar (Λ : Lattice) {O : Set Phys} (hO : IsCompact O) :
    ∃ K : ℕ, ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) (E : GroundCell M l hl)
      (η : NeutralSmear) (p : Fin 3 → ℝ),
      (∫ v in O, E.expectedFieldSquare η (toCell (p + toCoord (Λ.supercell l hl) v))) ≤
        (K : ℝ) * ((∫ θ, E.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) /
          (l : ℝ) ^ 3) := by
  obtain ⟨K, hK⟩ := primitive_field_collar Λ hO
  refine ⟨K, fun M l hl E η p => ?_⟩
  let S := Λ.supercell l hl
  let f := E.expectedFieldSquare η
  obtain ⟨F, hF⟩ := descend_period l hl (E.continuous_expectedFieldSquare η)
    (fun t ht θ => E.expectedFieldSquare_translate η t ht θ)
  have hpos (θ : Cell) : 0 ≤ F θ := by
    obtain ⟨r, hr⟩ := DivisibleBy.surjective_smul Cell ℤ (show (l : ℤ) ≠ 0 by omega) θ
    have hk : l • r = θ := by simpa only [natCast_zsmul] using hr
    rw [← hk, hF]
    exact E.expectedFieldSquare_nonneg η r
  let b := l • toCell p
  have fold (v : Phys) : l • toCell (p + toCoord S v) = Λ.lift id v + b := by
    have eqn := congrFun (primitive_lift_fold Λ l hl (id : Cell → Cell)) v
    change l • toCell (toCoord S v) = Λ.lift id v at eqn
    change l • (toCell p + toCell (toCoord S v)) = _
    rw [nsmul_add, eqn, add_comm]
  have hf := F.continuous.integrable_of_hasCompactSupport (μ := μcell) (.of_compactSpace _)
  have cover := hK l hl F F.continuous.measurable hf hpos b
  rw [primitive_cover_integral Λ l hl hf] at cover
  have mass : (∫ θ, F θ ∂μcell) = ∫ θ, f θ ∂μcell := by
    rw [← integral_fold l hl F.continuous]
    simp only [hF, f]
  have total : (∫ θ, f θ ∂cellMeasure S) = (l : ℝ) ^ 3 * Λ.vol * ∫ θ, f θ ∂μcell := by
    rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le, smul_eq_mul,
      supercell_volume]
  have point (v : Phys) : f (toCell (p + toCoord S v)) = F (Λ.lift id v + b) := by
    rw [← fold, hF]
  change (∫ v in O, f (toCell (p + toCoord S v))) ≤
    (K : ℝ) * ((∫ θ, f θ ∂cellMeasure S) / (l : ℝ) ^ 3)
  simp_rw [point]
  rw [total, ← mass]
  exact cover

/-- An extensive bound on the ground field energy gives the intensive bound on every compact
collar, for every size, ensemble and chart centre. -/
theorem groundUniformCollarEnergy_of_extensive (M : NeutralMotif Λ) (η : NeutralSmear) {C : ℝ}
    (ext : ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl),
      (∫ θ, E.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (8 * Real.pi) ≤
        C * (l : ℝ) ^ 3)
    {O : Set Phys} (hO : IsCompact O) : GroundUniformCollarEnergy M η O := by
  obtain ⟨K, collar⟩ := ground_field_collar Λ hO
  let D : ℝ := (K : ℝ) * (8 * Real.pi * max C 0)
  refine ⟨D.toNNReal, fun l hl E p => ?_⟩
  let S := Λ.supercell l hl
  let I := ∫ θ, E.expectedFieldSquare η θ ∂cellMeasure S
  have lp : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have vol : 0 < (l : ℝ) ^ 3 := pow_pos lp _
  have pi8 : 0 < 8 * Real.pi := by positivity
  have scaled : I / (8 * Real.pi) ≤ max C 0 * (l : ℝ) ^ 3 :=
    (ext l hl E).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) vol.le)
  have cap : I / (l : ℝ) ^ 3 ≤ 8 * Real.pi * max C 0 := (div_le_iff₀ vol).mpr
    (((div_le_iff₀ pi8).mp scaled).trans_eq (by ring))
  rw [E.collar_expectedFieldSquare η p hO]
  exact ENNReal.ofReal_le_ofReal ((collar M l hl E η p).trans
    (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg K)))

/-- **Ground field for a prescribed admissible smear.** The physical trial and the per-level
short-range stability give the extensive bound and every intensive collar, in every ground
ensemble. Ground twin of `physical_field_of_green`; the analytic inputs are the three stated
Green laws. -/
theorem ground_field_of_green (M : NeutralMotif Λ) (η : NeutralSmear) {δ a d : ℝ}
    (hη : GreenSmear a η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (haδ : 2 * a ≤ δ) (had : 4 * a < d) (hN : NewtonEnclosedMassLaw)
    (hP : NewtonPotentialPoisson) (hLocal : GreenOffPoleLocalLaw) :
    (∃ C : ℝ, ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl),
      (∫ θ, E.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (8 * Real.pi) ≤
        C * (l : ℝ) ^ 3) ∧
      ∀ O : Set Phys, IsCompact O → GroundUniformCollarEnergy M η O := by
  obtain ⟨G₁, h₁, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨A, level⟩ := short_stability_of_green M η h₁ hη hδ hsep haδ had hN hP hLocal
  obtain ⟨K, trial⟩ := ground_trial_energy M
  have ext : ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl),
      (∫ θ, E.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (8 * Real.pi) ≤
        (A + K) * (l : ℝ) ^ 3 := fun l hl E => by
    have h := E.field_le_of_stability η (a := 1 / 2) (by norm_num) (A * (l : ℝ) ^ 3)
      (K * (l : ℝ) ^ 3) (fun n => by linarith [level l hl 1 E.cell 0 n]) (trial l hl E)
    linarith
  exact ⟨⟨A + K, ext⟩, fun O hO => groundUniformCollarEnergy_of_extensive M η ext hO⟩

/-! ### Balls of every radius -/

private theorem toCoord_add_budget (S : Lattice) (x y : Phys) :
    toCoord S (x + y) = toCoord S x + toCoord S y := by
  change S.A⁻¹.mulVec ((fun i => x i) + (fun i => y i)) = _
  rw [Matrix.mulVec_add]
  rfl

/-- Integer grid points with coordinates in `[-m, m]`. -/
private def gridPoint (m : ℕ) (j : Fin 3 → Fin (2 * m + 1)) : Phys :=
  WithLp.toLp 2 fun i => ((j i : ℕ) : ℝ) - m

private theorem ball_cover (c : Phys) (R : ℝ) :
    Metric.closedBall c R ⊆
      ⋃ j : Fin 3 → Fin (2 * ⌈R⌉₊ + 1), Metric.closedBall (c + gridPoint ⌈R⌉₊ j) 2 := by
  intro w hw
  let v : Phys := w - c
  have hv : ‖v‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hm : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have coord (i : Fin 3) : |v i| ≤ R := by
    have h := PiLp.norm_apply_le v i
    rw [Real.norm_eq_abs] at h
    exact h.trans hv
  have low (i : Fin 3) : 0 ≤ v i + ⌈R⌉₊ := by linarith [(abs_le.mp (coord i)).1]
  have up (i : Fin 3) : v i + ⌈R⌉₊ < ((2 * ⌈R⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(abs_le.mp (coord i)).2]
  let j : Fin 3 → Fin (2 * ⌈R⌉₊ + 1) := fun i =>
    ⟨⌊v i + ⌈R⌉₊⌋₊, (Nat.floor_lt (low i)).mpr (up i)⟩
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm,
    show w - (c + gridPoint ⌈R⌉₊ j) = v - gridPoint ⌈R⌉₊ j from sub_add_eq_sub_sub w c _,
    EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have each (i : Fin 3) : ‖(v - gridPoint ⌈R⌉₊ j) i‖ ^ 2 ≤ 1 := by
    have h1 := Nat.floor_le (low i)
    have h2 := Nat.lt_floor_add_one (v i + ⌈R⌉₊)
    have hval : (v - gridPoint ⌈R⌉₊ j) i = v i + ⌈R⌉₊ - (⌊v i + ⌈R⌉₊⌋₊ : ℝ) := by
      simp only [gridPoint, j, PiLp.sub_apply]
      ring
    rw [hval, Real.norm_eq_abs, sq_abs]
    nlinarith
  calc
    (∑ i, ‖(v - gridPoint ⌈R⌉₊ j) i‖ ^ 2) ≤ ∑ _i : Fin 3, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => each i
    _ ≤ 2 ^ 2 := by norm_num

/-- **Volume-linear bound on balls with any centre.** From the collar bound on the single patch
`closedBall 0 2`, the expected field energy on `closedBall c R` is at most `C R³` for every
`R ≥ 1`, every centre `c`, every size, every ground ensemble and every chart centre. The ball is
covered by at most `125 R³` translates of the patch, and a translate of the patch is the patch
itself in the chart with a moved centre. No relation between `R` and `l` is used. -/
theorem ground_ball_field_at_of_collar (M : NeutralMotif Λ) (η : NeutralSmear)
    (collar : GroundUniformCollarEnergy M η (Metric.closedBall 0 2)) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl) (a : Fin 3 → ℝ)
      (c : Phys),
      (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (Metric.closedBall c R)
        (fullSmearChart E.cell η x a)) ∂E.configurationLaw) ≤ ENNReal.ofReal (C * R ^ 3) := by
  obtain ⟨D, hD⟩ := collar
  refine ⟨125 * D, fun R hR l hl E a c => ?_⟩
  let S := Λ.supercell l hl
  let m := ⌈R⌉₊
  have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  have chart (b : Fin 3 → ℝ) : Continuous fun v : Phys =>
      E.expectedFieldSquare η (toCell (b + toCoord S v)) :=
    (E.continuous_expectedFieldSquare η).comp
      ((continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
        (continuous_const.add red))
  have lower (b : Fin 3 → ℝ) (O : Set Phys) (hO : IsCompact O) :
      ENNReal.ofReal (∫ v in O, E.expectedFieldSquare η (toCell (b + toCoord S v))) =
        ∫⁻ v in O, ENNReal.ofReal (E.expectedFieldSquare η (toCell (b + toCoord S v))) :=
    ofReal_integral_eq_lintegral_ofReal ((chart b).continuousOn.integrableOn_compact hO)
      (ae_of_all _ fun v => E.expectedFieldSquare_nonneg η _)
  have patch (j : Fin 3 → Fin (2 * m + 1)) :
      (∫⁻ v in Metric.closedBall (c + gridPoint m j) 2,
        ENNReal.ofReal (E.expectedFieldSquare η (toCell (a + toCoord S v)))) ≤ (D : ℝ≥0∞) := by
    let z := c + gridPoint m j
    have pre : (fun v : Phys => v + z) ⁻¹' Metric.closedBall z 2 = Metric.closedBall 0 2 := by
      ext v
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right,
        sub_zero]
    have moved := (measurePreserving_add_right (volume : Measure Phys) z
      ).setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight z).measurableEmbedding
      (fun v => ENNReal.ofReal (E.expectedFieldSquare η (toCell (a + toCoord S v))))
      (Metric.closedBall z 2)
    change (∫⁻ v in (fun v : Phys => v + z) ⁻¹' Metric.closedBall z 2,
      ENNReal.ofReal (E.expectedFieldSquare η (toCell (a + toCoord S (v + z))))) = _ at moved
    rw [pre] at moved
    have centre (v : Phys) : a + toCoord S (v + z) = a + toCoord S z + toCoord S v := by
      rw [toCoord_add_budget, add_comm (toCoord S v), add_assoc]
    simp_rw [centre] at moved
    rw [← moved, ← lower _ _ (isCompact_closedBall 0 2),
      ← E.collar_expectedFieldSquare η (a + toCoord S z) (isCompact_closedBall 0 2)]
    exact hD l hl E _
  have card : ((2 * m + 1 : ℕ) : ℝ) ≤ 5 * R := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
    push_cast
    linarith
  rw [E.collar_expectedFieldSquare η a (isCompact_closedBall c R),
    lower a _ (isCompact_closedBall c R)]
  calc
    (∫⁻ v in Metric.closedBall c R,
        ENNReal.ofReal (E.expectedFieldSquare η (toCell (a + toCoord S v)))) ≤
        ∫⁻ v in ⋃ j : Fin 3 → Fin (2 * m + 1), Metric.closedBall (c + gridPoint m j) 2,
          ENNReal.ofReal (E.expectedFieldSquare η (toCell (a + toCoord S v))) :=
      lintegral_mono_set (ball_cover c R)
    _ ≤ ∑' j : Fin 3 → Fin (2 * m + 1), ∫⁻ v in Metric.closedBall (c + gridPoint m j) 2,
          ENNReal.ofReal (E.expectedFieldSquare η (toCell (a + toCoord S v))) :=
      lintegral_iUnion_le _ _
    _ = ∑ j : Fin 3 → Fin (2 * m + 1), ∫⁻ v in Metric.closedBall (c + gridPoint m j) 2,
          ENNReal.ofReal (E.expectedFieldSquare η (toCell (a + toCoord S v))) := tsum_fintype _
    _ ≤ ∑ _j : Fin 3 → Fin (2 * m + 1), (D : ℝ≥0∞) := Finset.sum_le_sum fun j _ => patch j
    _ = ENNReal.ofReal (((2 * m + 1 : ℕ) : ℝ) ^ 3 * D) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
        ← Nat.cast_pow, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (125 * D * R ^ 3) := by
      apply ENNReal.ofReal_le_ofReal
      have cube := pow_le_pow_left₀ (Nat.cast_nonneg (2 * m + 1)) card 3
      nlinarith [D.coe_nonneg]

/-! ### The statements without hypotheses -/

/-- **The ground-state field budget.** For every fixed lattice and motif there is a radial unit
smear, as small as any prescribed positive scale, for which the field energy of the smeared neutral
charge is extensive in every ground ensemble and bounded on every compact collar, uniformly in
the supercell size, the ensemble and the chart centre. The smear comes from
`physical_smear_geometry`, as in `physical_canonical_field_of_weyl`. -/
theorem ground_canonical_field_of_weyl (M : NeutralMotif Λ) {d : ℝ} (hd : 0 < d) :
    ∃ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile ∧ 4 * a < d ∧
      (∃ C : ℝ, ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl),
        (∫ θ, E.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (8 * Real.pi) ≤
          C * (l : ℝ) ^ 3) ∧
      ∀ O : Set Phys, IsCompact O → GroundUniformCollarEnergy M η O := by
  obtain ⟨δ, a, η, hη, hδ, sep, small, small'⟩ := physical_smear_geometry Λ hd
  exact ⟨η, a, hη, small', ground_field_of_green M η hη hδ sep small small'
    newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl harmonicWeylLaw euclidean_newton_poisson)⟩

end ThermalCrystals.Ground
