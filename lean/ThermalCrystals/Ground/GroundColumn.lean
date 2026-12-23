module

public import ThermalCrystals.GibbsCellMass
public import ThermalCrystals.GibbsTrialPartition
public import ThermalCrystals.StateMixture
public import ThermalCrystals.Ground.UniformDensityLimit

/-!
# Ground states that are invariant under the primitive translations

The proof works with a `GroundCell`: a mixture of ground states of the supercell with its neutral
number of electrons that is invariant under the translations of the primitive lattice. By averaging,
every mixture of ground states has the same folded density as an invariant one
(`GroundMixture.exists_invariant`).

The invariance is stated for the quadratic form `f ↦ ∑ w_n |⟨ψ_n, f⟩|²` of the density operator.

`IsDensity E u` says that the continuous nonnegative function `u` is the density of `E`, folded onto
the primitive cell. There is only one such function (`IsDensity.unique`), so its value at a point is
well defined.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice}

theorem physDensityMeasure_eq (A : Lattice) (n : Cell → ℝ) :
    physDensityMeasure A n = (cellMeasure A).withDensity fun x => ENNReal.ofReal (n x) := by
  rw [physDensityMeasure, cellMeasure, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  exact ENNReal.ofReal_mul (vol_pos A).le

/-- A mixture of ground states of the supercell `l Λ` with `M.q * l³` electrons that is invariant
under the translations of the primitive lattice. -/
structure GroundCell (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) extends GroundMixture M l hl where
  /-- The mixture is invariant under every translation of the primitive lattice. -/
  invariant : ∀ t : Cell, l • t = 0 → ∀ f : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3),
    ∑' n, weight n * ‖inner ℂ (ψ n) (spatialTranslate (Λ.supercell l hl) t f)‖ ^ 2 =
      ∑' n, weight n * ‖inner ℂ (ψ n) f‖ ^ 2

namespace GroundCell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- All eigenstates of the supercell and their energies. The Boltzmann weights are not used. -/
abbrev cell (E : GroundCell M l hl) : GibbsCell M 1 l hl :=
  E.toGibbsCell

instance (E : GroundCell M l hl) : IsFiniteMeasure E.primitiveMeasure :=
  ⟨by rw [E.mass]; exact ENNReal.natCast_lt_top _⟩

/-- `u` is the continuous density of the mixture, folded onto the primitive cell and divided by the
number of cells. -/
def IsDensity (E : GroundCell M l hl) (u : Cell → ℝ) : Prop :=
  Continuous u ∧ (∀ x, 0 ≤ u x) ∧ E.primitiveMeasure = physDensityMeasure Λ u

theorem IsDensity.test {E : GroundCell M l hl} {u : Cell → ℝ} (h : E.IsDensity u)
    (f : C(Cell, ℝ)) : (∫ x, f x ∂E.primitiveMeasure) = Λ.vol * (∫ x, f x * u x ∂μcell) := by
  rw [h.2.2]
  exact integral_physDensityMeasure Λ h.1 h.2.1 f

/-- The mass identity. -/
theorem IsDensity.mass {E : GroundCell M l hl} {u : Cell → ℝ} (h : E.IsDensity u) :
    Λ.vol * (∫ x, u x ∂μcell) = M.q := by
  have ht := h.test (1 : C(Cell, ℝ))
  simp only [ContinuousMap.one_apply, one_mul, integral_const, smul_eq_mul, mul_one] at ht
  rw [← ht, measureReal_def, E.mass]
  simp

/-- A continuous nonnegative density representative is unique. -/
theorem IsDensity.unique {E : GroundCell M l hl} {u u' : Cell → ℝ} (h : E.IsDensity u)
    (h' : E.IsDensity u') : u = u' := by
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

/-- The ground ensembles of all supercells. -/
def groundStates (M : NeutralMotif Λ) : StateFamily M 1 :=
  fun _ _ => Set.range fun E : GroundCell M _ _ => E.toStateMixture

/-- Supercells whose sizes tend to infinity, a mixture of ground states for each of them, and its
continuous density. -/
structure GroundSequence (M : NeutralMotif Λ) where
  size : ℕ → ℕ
  size_pos : ∀ j, 1 ≤ size j
  size_tendsto : Tendsto size atTop atTop
  ensemble : ∀ j, GroundCell M (size j) (size_pos j)
  density : ℕ → Cell → ℝ
  isDensity : ∀ j, (ensemble j).IsDensity (density j)

/-- `ν` is a density limit of ground states: the folded densities of the sequence converge to `ν`
against every continuous function on the cell. -/
def GroundSequence.Converges {M : NeutralMotif Λ} (G : GroundSequence M) (ν : Measure Cell) :
    Prop :=
  ∀ f : C(Cell, ℝ), Tendsto (fun j => ∫ θ, f θ ∂(G.ensemble j).primitiveMeasure) atTop
    (𝓝 (∫ θ, f θ ∂ν))

theorem GroundSequence.weak {M : NeutralMotif Λ} {G : GroundSequence M} {ν : Measure Cell}
    (h : G.Converges ν) (f : C(Cell, ℝ)) :
    Tendsto (fun j => Λ.vol * (∫ x, f x * G.density j x ∂μcell)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  simpa only [(G.isDensity _).test f] using h f

/-- A subsequence of the supercells, with the same states and densities. -/
def GroundSequence.subsequence {M : NeutralMotif Λ} (G : GroundSequence M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : GroundSequence M where
  size j := G.size (φ j)
  size_pos j := G.size_pos (φ j)
  size_tendsto := G.size_tendsto.comp hφ.tendsto_atTop
  ensemble j := G.ensemble (φ j)
  density j := G.density (φ j)
  isDensity j := G.isDensity (φ j)

end ThermalCrystals.Ground
