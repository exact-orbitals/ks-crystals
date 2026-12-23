module

public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.Ground.ConfigurationLawInvariance
public import ThermalCrystals.GibbsLocalField

/-!
# The field energy of a ground ensemble

The expected field energy of the smeared charge distribution of a ground ensemble is bounded on
every bounded set, uniformly in the supercell, the ensemble, and the position of the set
(`ground_localFieldBound`).

The ground energy is at most the energy of a localized Slater determinant, which is at most a
constant times the number of primitive cells (`ground_energy_extensive`). The stability of each
eigenstate then bounds its field energy in the same way, and the bound of the field energy per
primitive cell gives the bound on bounded sets because the ensemble is invariant under primitive
translations (`uniformCollarEnergy_of_extensive`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice}

/-- The ground energy of the supercell is at most a constant times the number of primitive cells. -/
theorem ground_energy_extensive (M : NeutralMotif Λ) :
    ∃ K : ℝ, ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl) n, E.weight n ≠ 0 →
      E.cell.levels.energy n ≤ K * (l : ℝ) ^ 3 := by
  obtain ⟨_, K, trial⟩ := gibbs_trial M
  refine ⟨K, fun l hl E n hn => ?_⟩
  obtain ⟨s, sector, unit, graph, bound, energy, -⟩ := trial l hl 1 E.cell
  obtain ⟨H, hH, eq⟩ := exists_trial_graph M l hl E.cell.green_eq _ graph bound
  obtain ⟨mass, sum⟩ := E.cell.hasSum_trial_energy _ H graph sector unit hH
  have low := hasSum_le (fun j => mul_le_mul_of_nonneg_left (E.ground n hn j) (sq_nonneg _))
    (mass.mul_right _) sum
  rw [one_mul, eq] at low
  exact low.trans energy

/-- **The field energy for a given smear.** If the radius of the smear is small enough for the
primitive lattice, the expected field energy on every compact set is bounded uniformly in the
supercell, the ground ensemble, and the position of the set. -/
theorem ground_field_of_green (M : NeutralMotif Λ) (η : NeutralSmear) {δ a : ℝ}
    (hη : GreenSmear a η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (haδ : 2 * a ≤ δ) {O : Set Phys} (hO : IsCompact O) :
    UniformCollarEnergy (groundStates M) η O := by
  obtain ⟨G₁, h₁, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨A, level⟩ := short_stability_of_green M η h₁ hη hδ hsep haδ
  obtain ⟨K, trial⟩ := ground_energy_extensive M
  refine uniformCollarEnergy_of_extensive ?_ η (C := A + K) ?_ hO
  · rintro l hl _ ⟨E, rfl⟩ t ht
    exact E.configurationLaw_primitive t ht
  · rintro l hl _ ⟨E, rfl⟩
    rw [E.toStateMixture.total_expectedFieldSquare_div η]
    have low := hasSum_le (fun n => ?_) (E.toStateMixture.hasSum_levelDirichletEnergy η)
      (E.weight_sum.mul_right ((A + K) * (l : ℝ) ^ 3))
    · simpa only [one_mul] using low
    · by_cases hn : E.weight n = 0
      · simp [hn]
      have kin : 0 ≤ E.cell.levelKineticEnergy n := (sectorKin_self_nonneg _ _).2
      exact mul_le_mul_of_nonneg_left (by linarith [level l hl 1 E.cell n, trial l hl E n hn])
        (E.weight_nonneg n)

/-- **The field energy of the ground ensembles.** For smears of arbitrarily small radius the
expected field energy on every compact set is bounded uniformly in the supercell, the ground
ensemble, and the position of the set. -/
theorem ground_localFieldBound (M : NeutralMotif Λ) : LocalFieldBound (groundStates M) := by
  intro d hd
  obtain ⟨δ, a, η, hη, hδ, sep, small, small'⟩ := exists_smear_radius Λ hd
  exact ⟨η, a, hη, small', fun _ => ground_field_of_green M η hη hδ sep small⟩

namespace LocalEnergy

/-- The grid point `h (j - m)`: integer coordinates `j - m` range over `[-m, m]`. -/
def integerGrid (h : ℝ) (m : ℕ) (j : Fin 3 → Fin (2 * m + 1)) : Phys :=
  WithLp.toLp 2 fun i => h * (((j i : ℕ) : ℝ) - m)

/-- A closed ball of radius `R` is covered by the closed balls of radius `2h` about the grid
points of spacing `h` with integer coordinates in `[-⌈R/h⌉, ⌈R/h⌉]`. -/
theorem closedBall_subset_grid (c : Phys) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    Metric.closedBall c R ⊆ ⋃ j : Fin 3 → Fin (2 * ⌈R / h⌉₊ + 1),
      Metric.closedBall (c + integerGrid h ⌈R / h⌉₊ j) (2 * h) := by
  intro w hw
  let m := ⌈R / h⌉₊
  let v : Phys := w - c
  have hv : ‖v‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hmR : R / h ≤ (m : ℝ) := Nat.le_ceil _
  have coord (i : Fin 3) : |v i| ≤ R := by
    have h1 := PiLp.norm_apply_le v i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hv
  have scaled (i : Fin 3) : |v i / h| ≤ m := by
    rw [abs_div, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right (coord i) hh.le).trans hmR
  have low (i : Fin 3) : 0 ≤ v i / h + m := by linarith [(abs_le.mp (scaled i)).1]
  have up (i : Fin 3) : v i / h + m < ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(abs_le.mp (scaled i)).2]
  let j : Fin 3 → Fin (2 * m + 1) := fun i =>
    ⟨⌊v i / h + m⌋₊, (Nat.floor_lt (low i)).mpr (up i)⟩
  refine mem_iUnion.mpr ⟨j, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm,
    show w - (c + integerGrid h m j) = v - integerGrid h m j from sub_add_eq_sub_sub w c _,
    EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have each (i : Fin 3) : ‖(v - integerGrid h m j) i‖ ^ 2 ≤ h ^ 2 := by
    have h1 := Nat.floor_le (low i)
    have h2 := Nat.lt_floor_add_one (v i / h + m)
    have hval : (v - integerGrid h m j) i = h * (v i / h + m - (⌊v i / h + m⌋₊ : ℝ)) := by
      simp only [integerGrid, j, PiLp.sub_apply]
      field_simp
      ring
    rw [hval, Real.norm_eq_abs, sq_abs, mul_pow]
    have unit : (v i / h + m - (⌊v i / h + m⌋₊ : ℝ)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg h]
  calc
    (∑ i, ‖(v - integerGrid h m j) i‖ ^ 2) ≤ ∑ _i : Fin 3, h ^ 2 :=
      Finset.sum_le_sum fun i _ => each i
    _ = 3 * h ^ 2 := by simp
    _ ≤ (2 * h) ^ 2 := by nlinarith [sq_nonneg h]

end LocalEnergy

open LocalEnergy in
/-- **The field energy in large balls.** If the expected field energy in the ball `closedBall 0 2`
is bounded for a family of mixtures, uniformly in the position of the ball, then the expected field
energy in every ball of radius `R ≥ 1` is at most `C R³`. The ball is covered by at most `125 R³`
translates of `closedBall 0 2`. -/
theorem ball_field_of_collar {M : NeutralMotif Λ} {β : ℝ} {𝒮 : StateFamily M β} {η : NeutralSmear}
    (collar : UniformCollarEnergy 𝒮 η (Metric.closedBall 0 2)) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ l (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ (a : Fin 3 → ℝ) (c : Phys),
      (∫⁻ x, ENNReal.ofReal (CubePartition.fieldEnergy (Metric.closedBall c R)
        (fullSmearChart B.toGibbsCell η x a)) ∂B.configurationLaw) ≤
          ENNReal.ofReal (C * R ^ 3) := by
  obtain ⟨D, hD⟩ := collar
  refine ⟨125 * D, fun R hR l hl B hB a c => ?_⟩
  let S := Λ.supercell l hl
  let m := ⌈R⌉₊
  have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  have chart (b : Fin 3 → ℝ) : Continuous fun v : Phys =>
      B.expectedFieldSquare η (toCell (b + toCoord S v)) :=
    (B.continuous_expectedFieldSquare η).comp
      ((continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
        (continuous_const.add red))
  have lower (b : Fin 3 → ℝ) (O : Set Phys) (hO : IsCompact O) :
      ENNReal.ofReal (∫ v in O, B.expectedFieldSquare η (toCell (b + toCoord S v))) =
        ∫⁻ v in O, ENNReal.ofReal (B.expectedFieldSquare η (toCell (b + toCoord S v))) :=
    ofReal_integral_eq_lintegral_ofReal ((chart b).continuousOn.integrableOn_compact hO)
      (ae_of_all _ fun v => B.expectedFieldSquare_nonneg η _)
  have patch (j : Fin 3 → Fin (2 * m + 1)) :
      (∫⁻ v in Metric.closedBall (c + integerGrid 1 m j) 2,
        ENNReal.ofReal (B.expectedFieldSquare η (toCell (a + toCoord S v)))) ≤ (D : ℝ≥0∞) := by
    let z := c + integerGrid 1 m j
    have pre : (fun v : Phys => v + z) ⁻¹' Metric.closedBall z 2 = Metric.closedBall 0 2 := by
      ext v
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right,
        sub_zero]
    have moved := (measurePreserving_add_right (volume : Measure Phys) z
      ).setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight z).measurableEmbedding
      (fun v => ENNReal.ofReal (B.expectedFieldSquare η (toCell (a + toCoord S v))))
      (Metric.closedBall z 2)
    change (∫⁻ v in (fun v : Phys => v + z) ⁻¹' Metric.closedBall z 2,
      ENNReal.ofReal (B.expectedFieldSquare η (toCell (a + toCoord S (v + z))))) = _ at moved
    rw [pre] at moved
    have centre (v : Phys) : a + toCoord S (v + z) = a + toCoord S z + toCoord S v := by
      rw [toCoord_add, add_comm (toCoord S v), add_assoc]
    simp_rw [centre] at moved
    rw [← moved, ← lower _ _ (isCompact_closedBall 0 2),
      ← B.collar_expectedFieldSquare η (a + toCoord S z) (isCompact_closedBall 0 2)]
    exact hD l hl B hB _
  have card : ((2 * m + 1 : ℕ) : ℝ) ≤ 5 * R := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
    push_cast
    linarith
  have cover := closedBall_subset_grid c R one_pos
  rw [div_one, mul_one] at cover
  rw [B.collar_expectedFieldSquare η a (isCompact_closedBall c R),
    lower a _ (isCompact_closedBall c R)]
  calc
    (∫⁻ v in Metric.closedBall c R,
        ENNReal.ofReal (B.expectedFieldSquare η (toCell (a + toCoord S v)))) ≤
        ∫⁻ v in ⋃ j : Fin 3 → Fin (2 * m + 1), Metric.closedBall (c + integerGrid 1 m j) 2,
          ENNReal.ofReal (B.expectedFieldSquare η (toCell (a + toCoord S v))) :=
      lintegral_mono_set cover
    _ ≤ ∑' j : Fin 3 → Fin (2 * m + 1), ∫⁻ v in Metric.closedBall (c + integerGrid 1 m j) 2,
          ENNReal.ofReal (B.expectedFieldSquare η (toCell (a + toCoord S v))) :=
      lintegral_iUnion_le _ _
    _ = ∑ j : Fin 3 → Fin (2 * m + 1), ∫⁻ v in Metric.closedBall (c + integerGrid 1 m j) 2,
          ENNReal.ofReal (B.expectedFieldSquare η (toCell (a + toCoord S v))) := tsum_fintype _
    _ ≤ ∑ _j : Fin 3 → Fin (2 * m + 1), (D : ℝ≥0∞) := Finset.sum_le_sum fun j _ => patch j
    _ = ENNReal.ofReal (((2 * m + 1 : ℕ) : ℝ) ^ 3 * D) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
        ← Nat.cast_pow, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (125 * D * R ^ 3) := by
      apply ENNReal.ofReal_le_ofReal
      have cube := pow_le_pow_left₀ (Nat.cast_nonneg (2 * m + 1)) card 3
      nlinarith [D.coe_nonneg]

end ThermalCrystals.Ground
