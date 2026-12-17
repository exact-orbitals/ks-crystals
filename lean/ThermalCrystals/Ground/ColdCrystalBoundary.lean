import ThermalCrystals.Ground.GroundWard

/-! # The zero-temperature crystal boundary at a ground density limit

All densities and masses in the row use physical cell volume. The
representing potential, the signed nuclear remainder and gauge uniqueness
refer to a single ground occupation. Competing fillings are unrestricted. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.Ground

/-- Convert the closed level-set estimate for Haar probability to the
open level-set estimate for physical cell volume. -/
theorem WeakCellL3.physical {Λ : Lattice} {v : Cell → ℝ} (hv : WeakCellL3 v) :
    PhysicalBoundary.WeakCellL3 Λ v := by
  obtain ⟨meas,C,fin,tail⟩ := hv
  refine ⟨meas.mono_ac Measure.smul_absolutelyContinuous, Λ.vol*C.toReal, ?_⟩
  intro t ht
  let A := {x | t < |v x|}
  let B := {x | t ≤ ‖v x‖}
  have sub : A ⊆ B := fun x hx => by
    change t ≤ ‖v x‖
    simpa only [Real.norm_eq_abs] using (le_of_lt hx : t ≤ |v x|)
  have bound : t^3 * μcell.real B ≤ C.toReal := by
    have h := ENNReal.toReal_mono fin.ne (tail t ht)
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.le,B] using h
  change t^3 * (cellMeasure Λ).real A ≤ _
  rw [cellMeasure,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (vol_pos Λ).le,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (measureReal_mono sub) (pow_nonneg ht.le 3)).trans bound)
    (vol_pos Λ).le

/-- Agreement with every continuous test identifies the limit with the
same continuous density against physical volume. -/
theorem measure_eq_ground_density {Λ : Lattice} {ν : Measure Cell} [IsFiniteMeasure ν]
    (n : C(Cell,ℝ)) (hn : ∀ x, 0 ≤ n x)
    (test : ∀ f : C(Cell,ℝ), Λ.vol * (∫ x, f x*n x ∂μcell) = ∫ x, f x ∂ν) :
    ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)) := by
  have := isFiniteMeasure_physDensityMeasure Λ n.continuous
  have eq : ν = physDensityMeasure Λ n := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    exact (test f.toContinuousMap).symm.trans (integral_physDensityMeasure Λ n.continuous hn f.toContinuousMap).symm
  rw [eq,physDensityMeasure,cellMeasure,withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  exact ENNReal.ofReal_mul (vol_pos Λ).le

/-- The total physical mass of a represented density fixes even an
initially arbitrary Fermi filling. -/
theorem GroundOccupation.filling_eq_of_density {Λ : Lattice} {w : Cell → ℝ} {μ q : ℝ}
    (O : GroundOccupation Λ w μ q) {n : Cell → ℝ} (same : O.density =ᵐ[μcell] n) :
    q = ∫ x, n x ∂cellMeasure Λ :=
  O.density_mass.symm.trans (integral_congr_ae (Measure.ae_smul_measure same (ENNReal.ofReal Λ.vol)))

/-- Every finite ground limit at this motif and periodic Green kernel has a
positive physical density. Its Kato representative has weak cubic level
sets and a strong cubic nuclear remainder. Any representing occupation at
any filling has the motif filling, and Kato potentials are unique up to a
constant. Strong cubic potentials are excluded at every filling. -/
def ColdCrystalBoundary {Λ : Lattice} (M : NeutralMotif Λ) (green : Cell → ℝ) : Prop :=
  ∀ (ν : Measure Cell) [IsFiniteMeasure ν], (∃ G : GroundSequence M, G.Converges ν) →
    ∃ (n : C(Cell,ℝ)) (v : Cell → ℝ) (μ : ℝ) (O : GroundOccupation Λ v μ M.q),
      InW2p Λ 2 n ∧ (∃ c > (0:ℝ), ∀ x, c ≤ n x) ∧
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)) ∧
      (∫ x, n x ∂cellMeasure Λ) = M.q ∧ O.density =ᵐ[μcell] n ∧ Kato Λ v ∧
      PhysicalBoundary.WeakCellL3 Λ v ∧ MemLp (fun x => v x+PhysicalBoundary.nuclear Λ M green x) 3 μcell ∧
      (∀ (w : Cell → ℝ) (μ' q' : ℝ) (W : GroundOccupation Λ w μ' q'), W.density =ᵐ[μcell] n →
        q' = M.q ∧ (Kato Λ w → ∃ c : ℝ, w =ᵐ[μcell] fun x => v x+c)) ∧
      ∀ (w : Cell → ℝ) (μ' q' : ℝ), MemLp w 3 μcell →
        ¬ ∃ W : GroundOccupation Λ w μ' q', W.density =ᵐ[μcell] n

end ThermalCrystals.Ground
