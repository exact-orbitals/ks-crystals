module

public import ThermalCrystals.GibbsPrimitiveDensity
public import ThermalCrystals.GibbsCellMass
public import ThermalCrystals.ForceBalanceFourierTest
public import ThermalCrystals.SpinPart

/-! # The density of the electrons whose spin lies in a given set -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The density of the electrons whose spin lies in `S`, as a measure: folded onto the primitive
cell and divided by the number of cells. -/
def StateMixture.spinMeasure (B : StateMixture M β l hl) (S : Finset (Fin 2)) : Measure Cell :=
  ENNReal.ofReal ((l : ℝ) ^ 3)⁻¹ • ∑ i : Fin (M.q * l ^ 3),
    Measure.map (fun x => l • (x i).1) (B.configurationLaw.restrict {x | (x i).2 ∈ S})

/-- The density of the electrons whose spin lies in `S`, as a function. -/
def StateMixture.spinDensity (B : StateMixture M β l hl) (S : Finset (Fin 2)) (x : Cell) : ℝ :=
  ((B.spinMeasure S).rnDeriv (cellMeasure Λ) x).toReal

/-- The Fourier coefficients of the divergence of the kinetic stress of the electrons whose spin
lies in `S`. -/
def StateMixture.spinStressDivergence (B : StateMixture M β l hl) (S : Finset (Fin 2))
    (m : Fin 3 → ℤ) (j : Fin 3) : ℂ :=
  ∑ a : Fin 3, -(I*(Λ.momentum 0 (-m) a:ℂ)) *
    ((((l:ℝ)^3)⁻¹:ℝ) * ∑' t, (B.weight t:ℂ) *
      ∑ i, ∫ x, (spinMark S i x : ℂ) * tagMode i (l • (-m)) x *
        ((conj (WeightedDerivatives.first (Λ.supercell l hl) (B.ψ t) i j x) *
            WeightedDerivatives.first (Λ.supercell l hl) (B.ψ t) i a x +
          conj (WeightedDerivatives.first (Λ.supercell l hl) (B.ψ t) i a x) *
            WeightedDerivatives.first (Λ.supercell l hl) (B.ψ t) i j x) / 2)
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3))

theorem StateMixture.spinMeasure_univ (B : StateMixture M β l hl) :
    B.spinMeasure Finset.univ = B.primitiveMeasure := by
  simp [StateMixture.spinMeasure, StateMixture.primitiveMeasure]

/-- The integral of a continuous function against the density of the electrons whose spin lies in
`S`. -/
theorem StateMixture.integral_spinMeasure (B : StateMixture M β l hl) (S : Finset (Fin 2)) (f : C(Cell,ℝ)) :
    (∫ θ, f θ ∂B.spinMeasure S) = ((l:ℝ)^3)⁻¹ * ∑ i : Fin (M.q*l^3),
      ∫ x in {x | (x i).2 ∈ S}, f (l • (x i).1) ∂B.configurationLaw := by
  have hm (i : Fin (M.q*l^3)) : Measurable fun x : SectorConfig (M.q*l^3) => l • (x i).1 := by fun_prop
  rw [StateMixture.spinMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_finsetSum_measure fun i _ => f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ =>
    integral_map (hm i).aemeasurable f.continuous.aestronglyMeasurable)

/-- The mean number of electrons whose spin lies in `S` is the mass per primitive cell times the
number of cells. -/
theorem StateMixture.spinMeasure_mass (B : StateMixture M β l hl) (S : Finset (Fin 2)) :
    (l:ℝ)^3 * (B.spinMeasure S).real univ = ∫ x, ∑ i, spinMark S i x ∂B.configurationLaw := by
  have mark (i : Fin (M.q*l^3)) : spinMark S i = {x | (x i).2 ∈ S}.indicator fun _ => (1:ℝ) := by
    ext x; simp [spinMark, indicator_apply]
  have mass := B.integral_spinMeasure S 1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at mass
  rw [mass, mul_inv_cancel_left₀ (by positivity), integral_finsetSum]
  · simp [mark, integral_indicator (measurableSet_spin S _)]
  · intro i _
    rw [mark]
    exact (integrable_const 1).indicator (measurableSet_spin S i)

theorem GibbsCell.integral_spinMeasure (B : GibbsCell M β l hl) (S : Finset (Fin 2)) (f : C(Cell,ℝ)) :
    (∫ θ, f θ ∂B.spinMeasure S) = ((l:ℝ)^3)⁻¹ * ∑ i : Fin (M.q*l^3),
      ∫ x in {x | (x i).2 ∈ S}, f (l • (x i).1) ∂B.configurationLaw :=
  B.toMixture.integral_spinMeasure S f

theorem GibbsCell.spinMeasure_mass (B : GibbsCell M β l hl) (S : Finset (Fin 2)) :
    (l:ℝ)^3 * (B.spinMeasure S).real univ = ∫ x, ∑ i, spinMark S i x ∂B.configurationLaw :=
  B.toMixture.spinMeasure_mass S

theorem StateMixture.spinMeasure_union (B : StateMixture M β l hl) {S T : Finset (Fin 2)}
    (h : Disjoint S T) : B.spinMeasure (S ∪ T) = B.spinMeasure S + B.spinMeasure T := by
  simp only [StateMixture.spinMeasure, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Disjoint {x : SectorConfig (M.q*l^3) | (x i).2 ∈ S} {x | (x i).2 ∈ T} :=
    Set.disjoint_left.2 fun x hS hT => Finset.disjoint_left.1 h hS hT
  have hu : {x : SectorConfig (M.q*l^3) | (x i).2 ∈ S ∪ T} =
      {x | (x i).2 ∈ S} ∪ {x | (x i).2 ∈ T} := by ext x; simp
  have hm : Measurable (fun x : SectorConfig (M.q*l^3) => l • (x i).1) := by fun_prop
  rw [hu, Measure.restrict_union hd (measurableSet_spin T i), Measure.map_add _ _ hm]

theorem StateMixture.spinMeasure_add (B : StateMixture M β l hl) :
    B.spinMeasure {0} + B.spinMeasure {1} = B.primitiveMeasure := by
  rw [← B.spinMeasure_union (by decide), ← B.spinMeasure_univ]
  congr 1

theorem StateMixture.spinMeasure_le (B : StateMixture M β l hl) (S : Finset (Fin 2)) :
    B.spinMeasure S ≤ B.primitiveMeasure := by
  rw [← B.spinMeasure_univ, ← Finset.union_compl S, B.spinMeasure_union disjoint_compl_right]
  exact Measure.le_add_right le_rfl

instance (B : StateMixture M β l hl) (S : Finset (Fin 2)) : IsFiniteMeasure (B.spinMeasure S) :=
  have : IsFiniteMeasure B.primitiveMeasure := ⟨by simp [B.mass]⟩
  isFiniteMeasure_of_le _ (B.spinMeasure_le S)

theorem StateMixture.spinMeasure_ac (B : StateMixture M β l hl) (S : Finset (Fin 2)) :
    B.spinMeasure S ≪ cellMeasure Λ :=
  (Measure.absolutelyContinuous_of_le (B.spinMeasure_le S)).trans B.primitiveMeasure_ac

theorem StateMixture.spinDensity_univ (B : StateMixture M β l hl) :
    B.spinDensity Finset.univ = B.primitiveDensity := by
  ext x; simp [StateMixture.spinDensity, StateMixture.primitiveDensity, B.spinMeasure_univ]

theorem StateMixture.measurable_spinDensity (B : StateMixture M β l hl) (S : Finset (Fin 2)) :
    Measurable (B.spinDensity S) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Integrals against the measure are integrals against the density function. -/
theorem StateMixture.spinDensity_test (B : StateMixture M β l hl) (S : Finset (Fin 2)) (h : C(Cell,ℝ)) :
    (∫ x, h x ∂B.spinMeasure S) = Λ.vol * ∫ x, B.spinDensity S x * h x ∂μcell := by
  rw [← integral_rnDeriv_smul (B.spinMeasure_ac S), cellMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (vol_pos Λ).le]
  rfl

theorem isSpinGibbsLimit_univ {t : ∀ l : ℕ, SpinTrace (M.q * l ^ 3)} {ν : Measure Cell} :
    IsSpinGibbsLimit M β t Finset.univ ν ↔ IsGibbsLimit M β t ν := by
  have h {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) : B.spinMeasure Finset.univ = B.primitiveMeasure :=
    B.toMixture.spinMeasure_univ
  simp only [IsSpinGibbsLimit, IsGibbsLimit, h]

end ThermalCrystals.Interacting
