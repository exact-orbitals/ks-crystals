module

public import ThermalCrystals.GridTargetEnergy
public import ThermalCrystals.MeasurableEigen
public import ThermalCrystals.InverseCompactProducts

/-! For all densities with a common upper bound and a common `H¹` bound for the square root, there
are density matrices with these densities, occupations strictly between zero and one, and
uniformly bounded kinetic energy. -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.GridMinimizer
open DensityMatrix

/-- The kinetic energy of the state `√σ p(-i∇) √σ` in terms of the squared `H¹` norm of `√σ` and
the second moment of the weights. -/
theorem sandwich_kinetic_size_bound (L : Lattice) (p : FourierWeights)
    (hp : p.FiniteMoment) {σ : Cell → ℝ} (hσ0 : ∀ θ, 0 ≤ σ θ)
    (hσm : AEStronglyMeasurable σ μcell) {M : ℝ} (hM : ∀ θ, σ θ ≤ M)
    (hroot : MemH1 (fun θ => (Real.sqrt (σ θ) : ℂ))) (γ : DensityMatrix)
    (he : γ.operator = sandwichOperator p σ hσ0 (densityFeature_memLp hσm hM))
    {R : ℝ} (hR : SpectralLimit.fourierEnergy (fun θ => (Real.sqrt (σ θ) : ℂ)) ≤ R) :
    ∀ κ ∈ BZ, ∀ hk : γ.FiniteKinetic L κ,
      γ.kineticEnergy L κ hk ≤
        (32 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) * R) *
          (∑' i, p.w i * (1 + ∑ a : Fin 3, (freeEnum i a : ℝ) ^ 2)) := by
  let C := 32 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) * R
  have hb := modulated_kinetic_bound L hroot hR
  let W := ∑' i, p.w i * (1 + ∑ a : Fin 3, (freeEnum i a : ℝ) ^ 2)
  have hW : 0 ≤ W := tsum_nonneg fun i => mul_nonneg (p.nonneg i) (by positivity)
  intro κ hκ hk
  let F (x : ℕ × (Fin 3 → ℤ)) :=
    p.w x.1 * L.kin κ x.2 * ‖coeff (densityFeature σ x.1) x.2‖ ^ 2
  have hF0 (x : ℕ × (Fin 3 → ℤ)) : 0 ≤ F x :=
    mul_nonneg (mul_nonneg (p.nonneg x.1) (kin_nonneg L κ x.2)) (sq_nonneg _)
  have hFs : Summable F := nuclear_kinetic_summable L p hp hroot hκ
  have henergy : γ.kineticEnergy L κ hk = ∑' x, F x := by
    rw [DensityMatrix.kineticEnergy, sandwich_kineticENN L κ p hσ0 hσm hM γ he,
      ← ENNReal.ofReal_tsum_of_nonneg hF0 hFs,
      ENNReal.toReal_ofReal (tsum_nonneg hF0)]
  rw [henergy, hFs.tsum_prod]
  have hrow (i : ℕ) : (∑' m : Fin 3 → ℤ, F (i, m)) ≤
      C * (p.w i * (1 + ∑ a : Fin 3, (freeEnum i a : ℝ) ^ 2)) := by
    change (∑' m : Fin 3 → ℤ, p.w i * L.kin κ m * ‖coeff (densityFeature σ i) m‖ ^ 2) ≤ _
    rw [show (fun m : Fin 3 → ℤ => p.w i * L.kin κ m * ‖coeff (densityFeature σ i) m‖ ^ 2) =
      (fun m => p.w i * (L.kin κ m * ‖coeff (densityFeature σ i) m‖ ^ 2)) by
        funext m; ring, tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left (hb κ hκ (freeEnum i)).2 (p.nonneg i)
    change p.w i * (∑' m : Fin 3 → ℤ, L.kin κ m *
      ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * UnitAddTorus.mFourier (freeEnum i) θ) m‖ ^ 2) ≤ _
    simpa only [C, mul_assoc, mul_left_comm] using h
  simpa only [tsum_mul_left] using hFs.prod.tsum_le_tsum hrow (hp.mul_left C)

/-- For given `M` and `R` there is a bound `B` such that every positive density `σ ≤ M` whose
square root has squared `H¹` norm at most `R` is the density of a density matrix with trivial
kernel, occupations in `(0, 1)` and kinetic energy at most `B` in every fibre. -/
theorem exists_uniform_density_matrix (L : Lattice) {M R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : Cell → ℝ,
      (∀ θ, 0 < σ θ) → AEStronglyMeasurable σ μcell →
      (∀ θ, σ θ ≤ M) → MemH1 (fun θ => (Real.sqrt (σ θ) : ℂ)) →
      SpectralLimit.fourierEnergy (fun θ => (Real.sqrt (σ θ) : ℂ)) ≤ R →
      ∃ γ : DensityMatrix, γ.density =ᵐ[μcell] σ ∧
        (∀ κ ∈ BZ, γ.FiniteKinetic L κ) ∧
        (∀ κ ∈ BZ, ∀ hk : γ.FiniteKinetic L κ, γ.kineticEnergy L κ hk ≤ B) ∧
        (∀ i, 0 < γ.n i ∧ γ.n i < 1) ∧ Function.Injective γ.operator := by
  obtain ⟨p, a, ha, hp0, hpa, hgap, hpm⟩ := faithful_cap_finite_weights M
  let W := ∑' i, p.w i * (1 + ∑ a : Fin 3, (freeEnum i a : ℝ) ^ 2)
  let C := 32 * Real.pi ^ 2 * (∑ j, ∑ i, |L.A⁻¹ i j| ^ 2) * R
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : 0 ≤ W := tsum_nonneg fun i => mul_nonneg (p.nonneg i) (by positivity)
  refine ⟨C * W, mul_nonneg hC hW, ?_⟩
  intro σ hσpos hσm hσM hroot hsize
  obtain ⟨γ, he, _, hn⟩ := exists_sandwich_densityMatrix p (fun θ => (hσpos θ).le)
    hσm ha.le hpa hσM (by linarith)
  have hd := sandwich_density_eq p (fun θ => (hσpos θ).le) hσm hσM γ he
  have hinj : Function.Injective γ.operator := by
    rw [he]
    exact sandwichOperator_injective p hp0 hσpos hσm hσM
  refine ⟨γ, hd, fun κ hκ => sandwich_finiteKinetic L hκ p hpm
    (fun θ => (hσpos θ).le) hσm hσM hroot γ he,
    sandwich_kinetic_size_bound L p hpm (fun θ => (hσpos θ).le) hσm hσM hroot γ he hsize,
    fun i => ⟨occupations_pos_of_injective γ hinj i, (hn i).trans_lt hgap⟩, hinj⟩

end ThermalCrystals.GridMinimizer
