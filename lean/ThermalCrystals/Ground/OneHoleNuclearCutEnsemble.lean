import ThermalCrystals.Ground.OneHoleNuclearCutModes
import ThermalCrystals.Ground.OneHoleNuclearCutSum
import ThermalCrystals.Ground.OneHoleNuclearSelectedSector
import ThermalCrystals.Ground.OneHoleNuclearSlotColumn
import ThermalCrystals.Ground.OneHoleResidualAssembly

/-! # Joint estimate of the Hardy integral and the signed cutoff commutator

The right side retains exactly the sector integral of the weighted patch
bound. The translated count, derivative constants and threshold are chosen
before the cell, angular coefficient, nucleus, bank and frequency set.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian GateKinetic RadialCountGate Transport

theorem oneHoleNuclear_gradient_le_sector (S : Lattice) {n : ℕ} (y : Phys) (a : ℝ)
    (z : ColumnSpace S n) :
    oneHoleNuclear_gradient_sum (radialCoreBall S y a) z ≤ oneHoleNuclear_sectorEnergy S y a z := by
  refine ENNReal.tsum_le_tsum fun r => Finset.sum_le_sum fun σ _ => lintegral_mono fun q =>
    ENNReal.ofReal_le_ofReal ?_
  exact le_mul_of_one_le_left (oneHoleNuclear_gradient_density_nonneg _ _ _)
    (le_add_of_nonneg_right (LocalBudget.taggedCount_nonneg _ _))

/-- Per anchor, simultaneously for every finite subset of both spin channels.
There is one particle factor on the Hardy integral and none on the mode sum. -/
theorem oneHoleNuclear_cut_ensemble
    (hRes : oneHole_uniform_trace_residual_statement)
    (hCount : oneHole_uniform_trace_count_moments_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀) (k : ℕ) :
    ∃ (A B : ℝ) (L : ℕ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
        (a : Fin (2*k+1)) (y : Phys) (hn : 1 ≤ spectators M l)
        (fit : ChartFits (Λ.supercell l hl) (2*r₀)) {b : ℝ} (hb : 0 < b),
        2*r₀ < b → 2*b < greenInjectivityRadius (Λ.supercell l hl) →
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := oneHoleMaskedTrace E c Z δ k a
      let θ := oneHoleNuclear_original_profile S hr₀ y fit
      let χ := physicalCountProfile S y hb
      ∃ (hf : ∀ r σ, columnSlice z r σ ∈ FermionSpace S n),
      ∀ (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)), (∀ s, ‖g s‖ = 1) →
      ∀ (j : ℕ) (I : Finset (Fin 2 × (Fin 3 → ℤ))),
        (∑' r : ℕ, ∑ σ : Fin 2,
          let u : FermionSpace S n := ⟨columnSlice z r σ, hf r σ⟩
          (n : ℝ≥0∞) * (∫⁻ q, oneHoleNuclear_cut_energy S ⟨0,hn⟩ (centredChart S y)
            (fun t => s3aChartBump hr₀ (t-y)) u.val q ∂fermionConfigMeasure S n) +
          ENNReal.ofReal (∑ p ∈ I, oneHoleNuclear_cut_mode θ g (physicalShell S n χ.val j u) p)) ≤
        ENNReal.ofReal A * (ENNReal.ofReal B + oneHoleNuclear_sectorEnergy S y (2*r₀) z) := by
  obtain ⟨D,hD,hardy⟩ := oneHoleNuclear_cut_sum hr₀
  obtain ⟨C,hC,modes⟩ := oneHoleNuclear_cut_modes hr₀
  obtain ⟨B,Lb,hB,count⟩ := hCount M c ρ_c Z δ hc hδ k (2*r₀) (by positivity) 1
  obtain ⟨_,Lr,_,res⟩ := hRes M c ρ_c Z δ hc hδ k
  refine ⟨D+C,B,max Lb Lr,add_nonneg hD hC,hB,?_⟩
  intro l hl large E a y hn fit b hb wide big S n z θ χ
  obtain ⟨_,hz,_⟩ := res l hl ((le_max_right _ _).trans large) E a
  let hf : ∀ r σ, columnSlice z r σ ∈ FermionSpace S n := hz.opDomain.fermion
  refine ⟨hf,?_⟩
  intro g unit j I
  let U := radialCoreBall S y (2*r₀)
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have hm : oneHoleNuclear_count_sum U z ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (count l hl ((le_max_left _ _).trans large) E a y)
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add hm (oneHoleNuclear_gradient_le_sector S y _ z)))
  apply oneHoleNuclear_column_budget hU z
  intro r σ
  let u : FermionSpace S n := ⟨columnSlice z r σ, hf r σ⟩
  have h₁ := hardy ⟨0,hn⟩ y fit u.val u.property (hz.opDomain.memH1 r σ)
  obtain ⟨sm,h₂⟩ := modes hn y fit hb wide big g unit j u (hz.opDomain.memH2 r σ)
  have h₃ := (sm.sum_le_tsum I (fun p _ => sq_nonneg _)).trans h₂
  rw [ENNReal.ofReal_add hD hC,add_mul]
  refine add_le_add h₁ ((ENNReal.ofReal_le_ofReal h₃).trans_eq ?_)
  exact ENNReal.ofReal_mul hC

end ThermalCrystals.Ground
