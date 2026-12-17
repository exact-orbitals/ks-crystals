import ThermalCrystals.GridEnergyBase
import ThermalCrystals.GridStateTopology
import ThermalCrystals.OperatorLayerDensity

/-! # Direct minimization for the actual finite-grid free energy -/
open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.GridMinimizer
open DensityMatrix OperatorLayerEntropy
local instance attainmentOperatorNormedGroup : NormedAddCommGroup (CellHilbert →L[ℂ] CellHilbert) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance attainmentOperatorNormedSpace : NormedSpace ℂ (CellHilbert →L[ℂ] CellHilbert) :=
  ContinuousLinearMap.toNormedSpace

/-- The grid entropy proofs are consequences of finite kinetic energy, rather than data
assumed of an admissible state. -/
theorem gridEntropySummable {L : Lattice} {G : ℕ} (hG : 0 < G) (γ : GridStates L G)
    (j : Fin 3 → Fin G) : Summable (fun i => occupationEntropy ((γ j).matrix.n i)) :=
  entropy_summable (γ j).matrix L (gridPoint_mem_BZ hG j) (γ j).finite_kinetic

/-- The actual objective on every admissible grid state, with A1 entropy finiteness discharged. -/
def gridObjective {L : Lattice} {G : ℕ} (hG : 0 < G) (β : ℝ) (hβ : 0 < β)
    (γ : GridStates L G) : ℝ := gridFreeEnergy hG β hβ γ (gridEntropySummable hG γ)

/-- Integrated density on a measurable set is a bounded multiplication test. -/
theorem density_setIntegral_trace (s : Set Cell) (hs : MeasurableSet s) :
    ∃ B : CellHilbert →L[ℂ] CellHilbert, ∀ γ : DensityMatrix,
      (γ.traceFunctional B).re = ∫ θ in s, γ.density θ ∂μcell := by
  classical
  let f : Cell → ℂ := s.indicator (fun _ => 1)
  have hf : MemLp f ∞ μcell := MemLp.of_bound
    (aestronglyMeasurable_const.indicator hs) 1 (Eventually.of_forall fun θ => by
      by_cases hθ : θ ∈ s <;> simp [f, hθ])
  refine ⟨multiplication (hf.toLp f), fun γ => ?_⟩
  rw [γ.traceFunctional_multiplication]
  have he : (∫ θ, hf.toLp f θ * (γ.density θ : ℂ) ∂μcell) =
      ∫ θ in s, (γ.density θ : ℂ) ∂μcell := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with θ hθ
    rw [hθ]
    by_cases hθs : θ ∈ s <;> simp [f, hθs]
  rw [he]
  have hi : Integrable (fun θ => (γ.density θ : ℂ)) (μcell.restrict s) :=
    γ.density_integrable.restrict.ofReal
  exact (integral_re hi).symm

/-- The physical grid-density constraint is closed in the actual product trace topology. -/
theorem grid_density_closed {L : Lattice} {G : ℕ} (hG : 0 < G)
    {ρ : Cell → ℝ} (hρ : Integrable ρ μcell) :
    IsClosed {γ : GridStates L G | HasGridDensity hG γ ρ} := by
  classical
  choose B hB using density_setIntegral_trace
  let A : GridStates L G → Cell → ℝ := fun γ θ =>
    gridWeight G hG * ∑ j : Fin 3 → Fin G, (γ j).matrix.density θ
  have hAi (γ : GridStates L G) : Integrable (A γ) μcell :=
    (integrable_finsetSum _ (fun j _ => (γ j).matrix.density_integrable)).const_mul _
  have htest (γ : GridStates L G) (s : Set Cell) (hs : MeasurableSet s) :
      (∫ θ in s, A γ θ ∂μcell) = gridWeight G hG *
        ∑ j : Fin 3 → Fin G, ((γ j).matrix.traceFunctional (B s hs)).re := by
    dsimp [A]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => (γ j).matrix.density_integrable.integrableOn)]
    simp only [hB]
  have hcont (s : Set Cell) (hs : MeasurableSet s) :
      Continuous (fun γ : GridStates L G => ∫ θ in s, A γ θ ∂μcell) := by
    have hc : Continuous (fun γ : GridStates L G => gridWeight G hG *
        ∑ j : Fin 3 → Fin G, ((γ j).matrix.traceFunctional (B s hs)).re) := by
      apply continuous_const.mul
      apply continuous_finsetSum
      intro j _
      exact Complex.continuous_re.comp
        (((ContinuousLinearMap.apply ℂ ℂ (B s hs)).continuous).comp
          ((fibreTrace_isInducing L (gridPoint G j)).continuous.comp (continuous_apply j)))
    convert hc using 1
    funext γ
    exact htest γ s hs
  have heq : {γ : GridStates L G | HasGridDensity hG γ ρ} =
      ⋂ s : Set Cell, ⋂ hs : MeasurableSet s,
        {γ : GridStates L G | (∫ θ in s, A γ θ ∂μcell) = ∫ θ in s, L.vol * ρ θ ∂μcell} := by
    ext γ
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h s hs
      apply integral_congr_ae
      apply ae_restrict_of_ae
      filter_upwards [h] with θ hθ
      exact hθ.symm
    · intro h
      exact (Integrable.ae_eq_of_forall_setIntegral_eq (A γ) (fun θ => L.vol * ρ θ)
        (hAi γ) (hρ.const_mul _) (fun s hs _ => h s hs)).symm
  rw [heq]
  exact isClosed_iInter fun s => isClosed_iInter fun hs => isClosed_eq (hcont s hs) continuous_const

/-- Coercivity is uniform over all positive finite grids, because the weights sum to one. -/
theorem gridObjective_coercive (L : Lattice) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ G, ∀ hG : 0 < G, ∀ γ : GridStates L G,
      (1 / 2 : ℝ) * gridKinetic hG γ - C ≤ gridObjective hG β hβ γ := by
  obtain ⟨C, hC⟩ := freeEnergy_coercive L (half_pos hβ) hβ
  refine ⟨C, fun G hG γ => ?_⟩
  have hhalf : 1 - (β / 2) / β = (1 / 2 : ℝ) := by field_simp; ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    hC (gridPoint G j) (gridPoint_mem_BZ hG j) (γ j).matrix (γ j).finite_kinetic)
  rw [hhalf] at h
  have hh := mul_le_mul_of_nonneg_left h (gridWeight_pos hG).le
  have hmass : gridWeight G hG * (∑ _j : Fin 3 → Fin G, C) = C := by
    calc
      _ = ∑ j : Fin 3 → Fin G, gridWeight G hG * C := Finset.mul_sum _ _ _
      _ = (∑ _j : Fin 3 → Fin G, gridWeight G hG) * C := (Finset.sum_mul _ _ _).symm
      _ = C := by rw [sum_gridWeight, one_mul]
  simpa only [gridObjective, gridFreeEnergy, gridKinetic, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_sub, hmass, mul_left_comm (gridWeight G hG) (1 / 2)] using hh

/-- Lower semicontinuity of the actual objective on finite kinetic boxes. -/
theorem gridObjective_lowerSemicontinuousOn {L : Lattice} {G : ℕ} (hG : 0 < G)
    (β : ℝ) (hβ : 0 < β) (R : ℝ) :
    LowerSemicontinuousOn (gridObjective hG β hβ)
      (Set.pi univ (fun j => {γ : FibreState L (gridPoint G j) |
        fibreKinetic γ ≤ R / gridWeight G hG})) := by
  let K := Set.pi univ (fun j => {γ : FibreState L (gridPoint G j) |
    fibreKinetic γ ≤ R / gridWeight G hG})
  have hi (j : Fin 3 → Fin G) : LowerSemicontinuousOn
      (fun γ : GridStates L G => fibreKinetic (γ j) +
        β⁻¹ * fibreEntropy (gridPoint_mem_BZ hG j) (γ j)) K := by
    have ht := ((fibreKinetic_lowerSemicontinuous L (gridPoint_mem_BZ hG j)).comp
      (continuous_apply j)).lowerSemicontinuousOn (s := K)
    have hs := (fibreEntropy_continuousOn L (gridPoint_mem_BZ hG j)
      (R / gridWeight G hG)).comp (continuous_apply j).continuousOn
      (show MapsTo (fun γ : GridStates L G => γ j) K
        {γ | fibreKinetic γ ≤ R / gridWeight G hG} from fun γ hγ => hγ j (mem_univ j))
    exact ht.add (continuousOn_const.mul hs).lowerSemicontinuousOn
  have hsum := lowerSemicontinuousOn_sum (fun j (_ : j ∈ Finset.univ) => hi j)
  have hmul := (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn hsum
    (show Monotone (fun x : ℝ => gridWeight G hG * x) from
      fun _ _ h => mul_le_mul_of_nonneg_left h (gridWeight_pos hG).le)
  exact hmul

/-- Direct minimization over actual finite-grid states. The only constraint premise is
nonemptiness; compactness, density closedness, entropy finiteness and coercivity are proved. -/
theorem attainment_of_grid_feasibility {L : Lattice} {G : ℕ} (hG : 0 < G)
    (β : ℝ) (hβ : 0 < β) {ρ : Cell → ℝ} (hρ : Integrable ρ μcell)
    (hne : ∃ γ : GridStates L G, HasGridDensity hG γ ρ) :
    ∃ γ : GridStates L G, HasGridDensity hG γ ρ ∧
      ∀ η : GridStates L G, HasGridDensity hG η ρ →
        gridObjective hG β hβ γ ≤ gridObjective hG β hβ η := by
  obtain ⟨C, hC⟩ := gridObjective_coercive L hβ
  apply attainment_from_fibre_compactness
    (w := fun _ => gridWeight G hG) (T := fun _ => fibreKinetic)
    (α := 1 / 2) (C := C)
    (fun _ => gridWeight_pos hG) (fun _ _ => ENNReal.toReal_nonneg)
    (fun j => fibre_kinetic_sublevel_compact L (gridPoint_mem_BZ hG j))
    (grid_density_closed hG hρ) hne (by norm_num)
  · intro γ
    simpa only [finiteKinetic, ← Finset.mul_sum, gridKinetic, fibreKinetic] using hC G hG γ
  · exact gridObjective_lowerSemicontinuousOn hG β hβ

end ThermalCrystals.GridMinimizer
