import ThermalCrystals.GibbsCellMass
import ThermalCrystals.GibbsTrialPartition
import ThermalCrystals.Ground.DensityMeasureLimit

/-!
# Physical ground ensembles of the neutral clamped crystal supercell

The zero-temperature statement quantifies over every primitive-translation-invariant ensemble
supported in the unrestricted neutral ground space of the conducting-Ewald supercell
Hamiltonian.

The interacting eigensystem is the one already carried by `GibbsCell`: the trace,
the periodic Green function, a complete orthonormal family of `H²` eigenvectors in the
chosen fermionic sector and the physical graph equation. A `GibbsCell` at `β = 1` is
used only as that carrier. Its Boltzmann weights are never read; only the summability of
`exp (-E_n)` is inherited, which the physical Hamiltonian has at every `β > 0`.

The ensemble is diagonal in the carried eigenbasis. This is no restriction: a density
operator supported in the (finite-dimensional) ground eigenspace diagonalizes in an
orthonormal basis of that eigenspace, and the eigensystem may be chosen to contain it.
Its weights are supported on minimal levels (`ground`). The trace is the full spin trace
(`unrestricted`). Invariance is stated for the ensemble quadratic form
`f ↦ ∑ w_n |⟨ψ_n, f⟩|²` under every primitive translation `t` (`l • t = 0` in reduced
supercell coordinates); this is `T Γ T* = Γ` for the unitary translations.

The physical density per primitive cell is the folded tag marginal `primitiveMeasure`,
normalized exactly as `GibbsCell.primitiveMeasure`. `IsDensity E u` says that a continuous
nonnegative `u` represents it as `A.vol * ∫ f u dμcell`. Such a representative is unique
(`IsDensity.unique`), so pointwise
values `u c` used by the contact statement are well defined.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-- A primitive-translation-invariant ensemble supported in the unrestricted neutral ground
space of the physical supercell Hamiltonian with `M.q * l³` electrons. -/
structure GroundCell (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) where
  /-- The complete interacting eigensystem (Boltzmann weights unused). -/
  cell : GibbsCell M 1 l hl
  /-- Both spins, all spin counts: the unrestricted neutral fermionic space. -/
  unrestricted : cell.trace = .full
  weight : ℕ → ℝ
  weight_nonneg : ∀ n, 0 ≤ weight n
  weight_sum : HasSum weight 1
  /-- Only minimal levels carry weight. -/
  ground : ∀ n, weight n ≠ 0 → ∀ m, cell.levels.energy n ≤ cell.levels.energy m
  /-- Invariance of the ensemble under every primitive translation. -/
  invariant : ∀ t : Cell, l • t = 0 → ∀ f : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3),
    ∑' n, weight n * ‖inner ℂ (cell.ψ n) (spatialTranslate (Λ.supercell l hl) t f)‖ ^ 2 =
      ∑' n, weight n * ‖inner ℂ (cell.ψ n) f‖ ^ 2

namespace GroundCell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The joint law of all positions and spin labels in the ground ensemble. -/
def configurationLaw (E : GroundCell M l hl) : Measure (Fin (M.q * l ^ 3) → Cell × Fin 2) :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (E.weight n) •
    (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)).withDensity
      (fun x => ENNReal.ofReal (‖E.cell.ψ n x‖ ^ 2))

/-- Fold every tag to the primitive cell and divide by the number of primitive cells,
exactly as in `GibbsCell.primitiveMeasure`. -/
def primitiveMeasure (E : GroundCell M l hl) : Measure Cell :=
  ENNReal.ofReal ((l : ℝ) ^ 3)⁻¹ •
    ∑ i : Fin (M.q * l ^ 3), Measure.map (fun x => l • (x i).1) E.configurationLaw

theorem exists_weighted (E : GroundCell M l hl) : ∃ n, E.weight n ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : HasSum E.weight 0 := by
    simp [show E.weight = fun _ => (0 : ℝ) from funext h]
  exact one_ne_zero (E.weight_sum.unique h0)

theorem orbital_mass (E : GroundCell M l hl) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖E.cell.ψ n x‖ ^ 2) ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 := by
  let f := E.cell.ψ n
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  have hnorm : ‖f‖ = 1 := E.cell.ortho.norm_eq_one n
  have hself : inner ℂ f f = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
  rw [MeasureTheory.L2.inner_def] at hself
  simp_rw [inner_self_eq_norm_sq_to_K] at hself
  change (∫ x, (Complex.ofReal ‖f x‖) ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 at hself
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal] at hself
  have : (∫ x, ‖f x‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 := by
    simpa using congrArg Complex.re hself
  simpa [f] using congrArg ENNReal.ofReal this

/-- The ground ensemble is a probability law on configurations. -/
instance probability (E : GroundCell M l hl) : IsProbabilityMeasure E.configurationLaw := by
  constructor
  simp only [configurationLaw, Measure.sum_apply _ MeasurableSet.univ,
    smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    orbital_mass, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg E.weight_nonneg E.weight_sum.summable,
    E.weight_sum.tsum_eq]
  simp

/-- The folded ground density has exactly the motif charge per primitive cell. -/
theorem mass (E : GroundCell M l hl) : E.primitiveMeasure Set.univ = (M.q : ℝ≥0∞) := by
  classical
  have hmap (i : Fin (M.q * l ^ 3)) :
      (Measure.map (fun x : Fin (M.q * l ^ 3) → Cell × Fin 2 => l • (x i).1)
        E.configurationLaw) Set.univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [primitiveMeasure, smul_apply, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [hmap, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  have hpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  rw [ENNReal.ofReal_inv_of_pos (pow_pos hpos 3), ENNReal.ofReal_pow hpos.le]
  simp only [Nat.cast_mul, Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [mul_left_comm, ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one]

instance (E : GroundCell M l hl) : IsFiniteMeasure E.primitiveMeasure :=
  ⟨by rw [E.mass]; exact ENNReal.natCast_lt_top _⟩

/-- `u` is the continuous nonnegative physical density of the ground ensemble per primitive
cell. -/
def IsDensity (E : GroundCell M l hl) (u : Cell → ℝ) : Prop :=
  Continuous u ∧ (∀ x, 0 ≤ u x) ∧ E.primitiveMeasure = physDensityMeasure Λ u

theorem IsDensity.test {E : GroundCell M l hl} {u : Cell → ℝ} (h : E.IsDensity u)
    (f : C(Cell, ℝ)) : (∫ x, f x ∂E.primitiveMeasure) = Λ.vol * (∫ x, f x * u x ∂μcell) := by
  rw [h.2.2]
  exact integral_physDensityMeasure Λ h.1 h.2.1 f

/-- The physical mass identity. -/
theorem IsDensity.mass {E : GroundCell M l hl} {u : Cell → ℝ} (h : E.IsDensity u) :
    Λ.vol * (∫ x, u x ∂μcell) = M.q := by
  have ht := h.test (1 : C(Cell, ℝ))
  simp only [ContinuousMap.one_apply, one_mul, integral_const, smul_eq_mul, mul_one] at ht
  rw [← ht, measureReal_def, E.mass]
  simp

/-- A continuous nonnegative density representative is unique. -/
theorem IsDensity.unique {E : GroundCell M l hl} {u u' : Cell → ℝ} (h : E.IsDensity u)
    (h' : E.IsDensity u') : u = u' := by
  have : Measure.IsOpenPosMeasure μcell := isOpenPosMeasure_μcell
  have hm (v : Cell → ℝ) (hv : Continuous v) :
      AEMeasurable (fun x => ENNReal.ofReal (Λ.vol * v x)) μcell :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul hv)).measurable.aemeasurable
  have heq : physDensityMeasure Λ u = physDensityMeasure Λ u' := h.2.2.symm.trans h'.2.2
  have hae := (withDensity_eq_iff_of_sigmaFinite (hm u h.1) (hm u' h'.1)).1 heq
  have hc := (Continuous.ae_eq_iff_eq μcell
    (ENNReal.continuous_ofReal.comp (continuous_const.mul h.1))
    (ENNReal.continuous_ofReal.comp (continuous_const.mul h'.1))).1 hae
  funext x
  have hx := congrFun hc x
  have hv := vol_pos Λ
  simp only [Function.comp_apply] at hx
  have := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hv.le (h.2.1 x))
    (mul_nonneg hv.le (h'.2.1 x))).1 hx
  exact mul_left_cancel₀ hv.ne' this

end GroundCell

/-- A physical ground sequence: supercell sizes tending to infinity, one admissible ground
ensemble at each size, and its continuous density. -/
structure GroundSequence (M : NeutralMotif Λ) where
  size : ℕ → ℕ
  size_pos : ∀ j, 1 ≤ size j
  size_tendsto : Tendsto size atTop atTop
  ensemble : ∀ j, GroundCell M (size j) (size_pos j)
  density : ℕ → Cell → ℝ
  isDensity : ∀ j, (ensemble j).IsDensity (density j)

/-- A ground limit: a sequence whose folded densities converge against continuous tests,
the `T = 0` analogue of `IsGibbsLimit`. -/
def GroundSequence.Converges {M : NeutralMotif Λ} (G : GroundSequence M) (ν : Measure Cell) :
    Prop :=
  ∀ f : C(Cell, ℝ), Tendsto (fun j => ∫ θ, f θ ∂(G.ensemble j).primitiveMeasure) atTop
    (𝓝 (∫ θ, f θ ∂ν))

theorem GroundSequence.weak {M : NeutralMotif Λ} {G : GroundSequence M} {ν : Measure Cell}
    (h : G.Converges ν) (f : C(Cell, ℝ)) :
    Tendsto (fun j => Λ.vol * (∫ x, f x * G.density j x ∂μcell)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  simpa only [(G.isDensity _).test f] using h f

end ThermalCrystals.Ground
