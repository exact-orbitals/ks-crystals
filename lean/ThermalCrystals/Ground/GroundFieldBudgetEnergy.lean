import ThermalCrystals.Ground.GroundFieldBudgetLaw
import ThermalCrystals.Ground.TaggedGraph
import ThermalCrystals.PhysicalSlaterPotential
import ThermalCrystals.GibbsFieldHeatBound

/-!
# Ground-state field energy: variational principle and the extensive bound

Ground twins of the Gibbs-specific steps in the warm extensive field bound
(`canonical_field_of_short_range`).

The warm proof compares the free energy with a trial state and uses a kinetic heat trace.
At `T = 0` the comparison is the Rayleigh–Ritz principle: the ground energy is at most the
energy of any normalized trial vector in the sector. The warm trial vector
(`physical_gibbs_trial`) has extensive energy, so the ground energy is at most extensive
(`ground_trial_energy`). A per-level stability bound then controls the Dirichlet energy of
every weighted level, and the ensemble expectation is their weighted mean.

* `GroundCell.groundEnergy_le_graph_trial`, `GroundCell.groundEnergy_le_bounded_trial`:
  Rayleigh–Ritz for the carried eigensystem.
* `ground_trial_energy`: `E.groundEnergy ≤ K l³`.
* `GroundCell.expectedFieldSquare`: the expected squared field of the ground ensemble, with
  continuity, the collar Fubini identity, the total identity and primitive periodicity.
* `GroundCell.dirichlet_le_of_level_bound`, `GroundCell.field_le_of_stability`: the ground
  replacement of `GibbsCell.field_bound_of_heat`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

namespace GroundCell

/-- **Rayleigh–Ritz.** The ground energy is at most the energy of every normalized graph
trial in the sector of the carried eigensystem. -/
theorem groundEnergy_le_graph_trial (E : GroundCell M l hl)
    (u H : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)) (hu : sectorMemH2 _ u)
    (hsector : u ∈ E.cell.trace.space _) (hnorm : ‖u‖ = 1)
    (hH : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3),
      H x = sectorKinOp _ u hu x + (coulomb M l hl E.cell.green x : ℂ) * u x) :
    E.groundEnergy ≤ (inner ℂ u H).re := by
  let p (j : ℕ) := ‖inner ℂ (E.cell.ψ j) u‖ ^ 2
  have expansion := E.cell.hasSum_sector_expansion u hsector
  have pairing (y : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)) :
      HasSum (fun j => (inner ℂ (E.cell.ψ j) u * inner ℂ y (E.cell.ψ j)).re)
        (inner ℂ y u).re := by
    simpa only [innerSL_apply_apply, inner_smul_right, Complex.reCLM_apply] using
      Complex.reCLM.hasSum ((innerSL ℂ y).hasSum expansion)
  have hmass : HasSum p 1 := by
    convert pairing u using 1
    · funext j
      rw [← inner_conj_symm (𝕜 := ℂ) u (E.cell.ψ j), mul_comm, Complex.conj_mul']
      simp [p, ← Complex.ofReal_pow]
    · rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
  have energy : HasSum (fun j => p j * E.cell.levels.energy j) (inner ℂ u H).re := by
    convert pairing H using 1
    · funext j
      rw [← inner_conj_symm (𝕜 := ℂ) H (E.cell.ψ j), E.cell.trial_graph_overlap u H hu hH,
        map_mul, Complex.conj_ofReal, mul_left_comm, mul_comm _ (starRingEnd ℂ _),
        Complex.conj_mul']
      simp [p, ← Complex.ofReal_pow, mul_comm]
    · simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) H u)
  have low := hasSum_le
    (fun j => mul_le_mul_of_nonneg_left (E.groundEnergy_le j) (sq_nonneg ‖inner ℂ (E.cell.ψ j) u‖))
    (hmass.mul_right E.groundEnergy) energy
  simpa only [one_mul] using low

/-- Rayleigh–Ritz for a normalized bounded `H²` trial: the ground energy is at most its kinetic
form plus its bare Coulomb expectation. -/
theorem groundEnergy_le_bounded_trial (E : GroundCell M l hl)
    (u : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)) (hu : sectorMemH2 _ u)
    (hsector : u ∈ E.cell.trace.space _) (hnorm : ‖u‖ = 1)
    (hb : MemLp (⇑u) ∞ (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3))) :
    E.groundEnergy ≤ (sectorKin (Λ.supercell l hl) u u).re +
      ∫ x, coulomb M l hl E.cell.green x * ‖u x‖ ^ 2
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) := by
  let S := Λ.supercell l hl
  let μ := fermionConfigMeasure S (M.q * l ^ 3)
  let V := coulomb M l hl E.cell.green
  let F (x : SectorConfig (M.q * l ^ 3)) := (V x : ℂ) * u x
  have hF : MemLp F 2 μ := (coulomb_memLp_two M l hl E.cell.green_eq).ofReal.mul hb
  let v := hF.toLp F
  let T := sectorKinOp S u hu
  let H := T + v
  have graph : ∀ᵐ x ∂μ, H x = T x + F x := by
    filter_upwards [Lp.coeFn_add T v, hF.coeFn_toLp] with x h₁ h₂
    exact h₁.trans (congrArg (T x + ·) h₂)
  have energy : (inner ℂ u v).re = ∫ x, V x * ‖u x‖ ^ 2 ∂μ := by
    calc
      _ = ∫ x, (inner ℂ (u x) (v x)).re ∂μ :=
        (integral_re (L2.integrable_inner (𝕜 := ℂ) u v)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hF.coeFn_toLp] with x hx
        change v x = (V x : ℂ) • u x at hx
        rw [hx, inner_smul_right, Complex.re_ofReal_mul]
        exact congrArg (V x * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (u x))
  have hh := E.groundEnergy_le_graph_trial u H hu hsector hnorm graph
  rw [show inner ℂ u H = inner ℂ u T + inner ℂ u v from inner_add_right ..,
    Complex.add_re, energy, ← sectorKin_eq_inner_kinOp S u u hu.memH1 hu] at hh
  exact hh

end GroundCell

/-- The ground energy of every ground cell is at most extensive, with a coefficient depending
only on the lattice and the motif. This replaces the warm trial bound on the partition
function (`physical_trial_partition`). -/
theorem ground_trial_energy (M : NeutralMotif Λ) :
    ∃ K : ℝ, ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl), E.groundEnergy ≤ K * (l : ℝ) ^ 3 := by
  obtain ⟨_, K, h⟩ := physical_gibbs_trial M
  refine ⟨K, fun l hl E => ?_⟩
  obtain ⟨s, sector, unit, graph, bound, energy, -⟩ := h l hl 1 E.cell
  exact (E.groundEnergy_le_bounded_trial _ graph sector unit bound).trans energy

namespace GroundCell

/-- The expected squared field on the reduced supercell, in the ground ensemble. -/
def expectedFieldSquare (E : GroundCell M l hl) (η : NeutralSmear) (θ : Cell) : ℝ :=
  ∫ x, ‖neutralField (Λ.supercell l hl) E.cell.green η (chargeList M hl x) θ‖ ^ 2
    ∂E.configurationLaw

theorem expectedFieldSquare_nonneg (E : GroundCell M l hl) (η : NeutralSmear) (θ : Cell) :
    0 ≤ E.expectedFieldSquare η θ :=
  integral_nonneg fun _ => sq_nonneg _

theorem continuous_expectedFieldSquare (E : GroundCell M l hl) (η : NeutralSmear) :
    Continuous (E.expectedFieldSquare η) := by
  let f := fun θ (x : SectorConfig (M.q * l ^ 3)) =>
    ‖neutralField (Λ.supercell l hl) E.cell.green η (chargeList M hl x) θ‖ ^ 2
  have hf : Continuous f.uncurry := (E.cell.continuous_configurationField η).norm.pow 2
  change Continuous (fun θ => ∫ x, f θ x ∂E.configurationLaw)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := E.configurationLaw) hf isCompact_univ)

/-- Fubini on a bounded collar, including a collar crossing a seam: the expected local field
energy of the chart is the collar integral of the expected squared field. -/
theorem collar_expectedFieldSquare (E : GroundCell M l hl) (η : NeutralSmear)
    (a : Fin 3 → ℝ) {O : Set Phys} (hO : IsCompact O) :
    (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy O (fullSmearChart E.cell η x a))
      ∂E.configurationLaw) =
      ENNReal.ofReal (∫ v in O,
        E.expectedFieldSquare η (toCell (a + toCoord (Λ.supercell l hl) v))) := by
  let S := Λ.supercell l hl
  let q := fun v : Phys => toCell (a + toCoord S v)
  have hc : Continuous q := by
    have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add red)
  let f := fun (x : SectorConfig (M.q * l ^ 3)) (v : Phys) =>
    ‖neutralField S E.cell.green η (chargeList M hl x) (q v)‖ ^ 2
  have hf : Continuous f.uncurry := ((E.cell.continuous_configurationField η).comp
    ((hc.comp continuous_snd).prodMk continuous_fst)).norm.pow 2
  have pos (x v) : 0 ≤ f x v := sq_nonneg _
  have physical (x) : ENNReal.ofReal (WardShell.fieldEnergy O (fullSmearChart E.cell η x a)) =
      ∫⁻ v in O, ENNReal.ofReal (f x v) := by
    rw [fullSmearChart_energy]
    exact ofReal_integral_eq_lintegral_ofReal
      ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hO)
      (ae_of_all _ (pos x))
  have avg (v) : ENNReal.ofReal (E.expectedFieldSquare η (q v)) =
      ∫⁻ x, ENNReal.ofReal (f x v) ∂E.configurationLaw :=
    ofReal_integral_eq_lintegral_ofReal
      ((hf.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (ae_of_all _ fun x => pos x v)
  have int : IntegrableOn (fun v => E.expectedFieldSquare η (q v)) O volume :=
    ((E.continuous_expectedFieldSquare η).comp hc).continuousOn.integrableOn_compact hO
  simp_rw [physical]
  rw [lintegral_lintegral_swap (f := fun x v => ENNReal.ofReal (f x v))
    hf.measurable.ennreal_ofReal.aemeasurable]
  simp_rw [← avg]
  exact (ofReal_integral_eq_lintegral_ofReal int
    (ae_of_all _ fun v => E.expectedFieldSquare_nonneg η (q v))).symm

/-- The ground average of the full physical Dirichlet integral is the physical mass of the
expected-square profile. -/
theorem total_expectedFieldSquare (E : GroundCell M l hl) (η : NeutralSmear) :
    (∫ θ, E.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) =
      ∫ x, (∫ θ, ‖neutralField (Λ.supercell l hl) E.cell.green η (chargeList M hl x) θ‖ ^ 2
        ∂cellMeasure (Λ.supercell l hl)) ∂E.configurationLaw := by
  let f := fun θ (x : SectorConfig (M.q * l ^ 3)) =>
    ‖neutralField (Λ.supercell l hl) E.cell.green η (chargeList M hl x) θ‖ ^ 2
  have hc : Continuous f.uncurry := (E.cell.continuous_configurationField η).norm.pow 2
  exact integral_integral_swap (f := f)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem total_expectedFieldSquare_div (E : GroundCell M l hl) (η : NeutralSmear) :
    (∫ θ, E.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (8 * Real.pi) =
      ∫ x, E.cell.dirichletEnergy η x ∂E.configurationLaw := by
  rw [E.total_expectedFieldSquare η]
  simp only [GibbsCell.dirichletEnergy, div_eq_mul_inv, integral_mul_const]

/-- The expected squared field of the ground ensemble has every primitive period. -/
theorem expectedFieldSquare_translate (E : GroundCell M l hl) (η : NeutralSmear)
    (t : Cell) (ht : l • t = 0) (θ : Cell) :
    E.expectedFieldSquare η (θ + t) = E.expectedFieldSquare η θ := by
  let S := Λ.supercell l hl
  let f (q : Cell) (x : SectorConfig (M.q * l ^ 3)) :=
    ‖neutralField S E.cell.green η (chargeList M hl x) q‖ ^ 2
  have hc (q) : Continuous (f q) :=
    ((E.cell.continuous_configurationField η).comp
      (continuous_const.prodMk continuous_id)).norm.pow 2
  have hT := translateConfig_preserving (N := M.q * l ^ 3) S t
  calc
    _ = ∫ x, f (θ + t) x ∂Measure.map (translateConfig t) E.configurationLaw := by
      rw [E.configurationLaw_primitive t ht]; rfl
    _ = ∫ x, f (θ + t) (translateConfig t x) ∂E.configurationLaw :=
      integral_map hT.measurable.aemeasurable (hc _).aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ fun x => congrArg (fun F : Phys => ‖F‖ ^ 2)
      (E.cell.configurationField_translate η t ht x θ))

private theorem continuous_dirichletEnergy (E : GroundCell M l hl) (η : NeutralSmear) :
    Continuous (E.cell.dirichletEnergy η) := by
  let S := Λ.supercell l hl
  let f (x : SectorConfig (M.q * l ^ 3)) (θ : Cell) :=
    ‖neutralField S E.cell.green η (chargeList M hl x) θ‖ ^ 2
  have hc : Continuous f.uncurry := ((E.cell.continuous_configurationField η).comp
    (continuous_snd.prodMk continuous_fst)).norm.pow 2
  apply Continuous.div_const
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := cellMeasure S) hc isCompact_univ)

/-- The ensemble Dirichlet energy is the weighted sum of the level Dirichlet energies. -/
theorem hasSum_levelDirichletEnergy (E : GroundCell M l hl) (η : NeutralSmear) :
    HasSum (fun n => E.weight n * E.cell.levelDirichletEnergy η n)
      (∫ x, E.cell.dirichletEnergy η x ∂E.configurationLaw) := by
  have hi := (E.continuous_dirichletEnergy η).integrable_of_hasCompactSupport
    (μ := E.configurationLaw) (.of_compactSpace _)
  have sum := hasSum_integral_measure (f := E.cell.dirichletEnergy η)
    (μ := fun n => ENNReal.ofReal (E.weight n) •
      (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)).withDensity
        (fun x => ENNReal.ofReal (‖E.cell.ψ n x‖ ^ 2))) hi
  simpa only [configurationLaw, GibbsCell.levelDirichletEnergy, integral_smul_measure,
    ENNReal.toReal_ofReal (E.weight_nonneg _), smul_eq_mul] using sum

/-- A bound on the Dirichlet energy of every weighted level bounds the ensemble expectation.
This is the ground replacement of `GibbsCell.field_bound_of_heat`. -/
theorem dirichlet_le_of_level_bound (E : GroundCell M l hl) (η : NeutralSmear) (C : ℝ)
    (h : ∀ n, E.weight n ≠ 0 → E.cell.levelDirichletEnergy η n ≤ C) :
    (∫ x, E.cell.dirichletEnergy η x ∂E.configurationLaw) ≤ C := by
  have low := hasSum_le (fun n => ?_) (E.hasSum_levelDirichletEnergy η)
    (E.weight_sum.mul_right C)
  · simpa only [one_mul] using low
  · by_cases hn : E.weight n = 0
    · simp [hn]
    · exact mul_le_mul_of_nonneg_left (h n hn) (E.weight_nonneg n)

/-- Per-level stability with a nonnegative kinetic fraction and an extensive bound on the
ground energy give the extensive field bound of one ground cell. -/
theorem field_le_of_stability (E : GroundCell M l hl) (η : NeutralSmear) {a : ℝ} (ha : 0 ≤ a)
    (A₀ A₁ : ℝ)
    (stability : ∀ n, a * E.cell.levelKineticEnergy n + E.cell.levelDirichletEnergy η n - A₀ ≤
      E.cell.levels.energy n)
    (trial : E.groundEnergy ≤ A₁) :
    (∫ θ, E.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (8 * Real.pi) ≤
      A₀ + A₁ := by
  rw [E.total_expectedFieldSquare_div η]
  apply E.dirichlet_le_of_level_bound η
  intro n hn
  have kin : 0 ≤ E.cell.levelKineticEnergy n :=
    (sectorKin_self_nonneg _ _ (E.cell.graph n).memH1).2
  have level := stability n
  rw [E.energy_eq_groundEnergy hn] at level
  linarith [mul_nonneg ha kin]

end GroundCell

end ThermalCrystals.Ground
