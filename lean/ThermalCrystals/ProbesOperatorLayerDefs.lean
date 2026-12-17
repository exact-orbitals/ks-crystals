import ThermalCrystals.OperatorLayerDefs

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.OperatorLayerProbes
open DensityMatrix

/-- The zero-potential Fermi–Dirac matrix, in precisely the free Fourier eigenbasis of `ProbeFree`. -/
def freeMatrix (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) : DensityMatrix where
  φ := (freeEigenbasis L κ).φ
  n i := fd β μ (L.kin κ (freeEnum i))
  memL2 := (freeEigenbasis L κ).memL2
  orthonormal := (freeEigenbasis L κ).orthonormal
  occ_nonneg i := (fd_pos _ _ _).le
  occ_le_two i := (fd_lt_two _ _ _).le
  trace_summable := freeEnum.summable_iff.mpr (summable_fd_kin_of_mem_BZ L hβ μ hκ)

/-- Rank-one test state; its empty spectral slots are genuine zero occupations. -/
def oneMode (L : Lattice) (κ : Fin 3 → ℝ) (j : ℕ) : DensityMatrix where
  φ := (freeEigenbasis L κ).φ
  n i := if i = j then 1 else 0
  memL2 := (freeEigenbasis L κ).memL2
  orthonormal := (freeEigenbasis L κ).orthonormal
  occ_nonneg i := by split_ifs <;> norm_num
  occ_le_two i := by split_ifs <;> norm_num
  trace_summable := (hasSum_ite_eq j (1 : ℝ)).summable

/-- For a free Fourier family the extended kinetic trace is exactly the expected scalar
mode sum. This also checks the factor 1/2 already present in `Lattice.kin`. -/
theorem kinetic_fourier (γ : DensityMatrix)
    (hφ : ∀ i x, γ.φ i x = UnitAddTorus.mFourier (freeEnum i) x)
    (L : Lattice) (κ : Fin 3 → ℝ) :
    γ.kineticENN L κ = ∑' i, ENNReal.ofReal (γ.n i * L.kin κ (freeEnum i)) := by
  unfold kineticENN
  rw [tsum_prod']
  apply tsum_congr
  intro i
  have hi : γ.φ i = fun x => UnitAddTorus.mFourier (freeEnum i) x := funext (hφ i)
  simp_rw [hi, coeff_mFourier]
  have he : (fun m => ENNReal.ofReal (γ.n i * L.kin κ m *
      ‖(if m = freeEnum i then (1 : ℂ) else 0)‖ ^ 2)) =
      fun m => if m = freeEnum i then ENNReal.ofReal (γ.n i * L.kin κ (freeEnum i)) else 0 := by
    funext m
    split_ifs with h
    · subst m
      simp
    · simp
  rw [he, tsum_ite_eq]

theorem oneMode_trace (L : Lattice) (κ : Fin 3 → ℝ) (j : ℕ) : (oneMode L κ j).trace = 1 := by
  simp [trace, oneMode]

theorem oneMode_kineticENN (L : Lattice) (κ : Fin 3 → ℝ) (j : ℕ) :
    (oneMode L κ j).kineticENN L κ = ENNReal.ofReal (L.kin κ (freeEnum j)) := by
  rw [kinetic_fourier _ (fun _ _ => rfl)]
  simp [oneMode, ite_mul, apply_ite]

theorem oneMode_finiteKinetic (L : Lattice) (κ : Fin 3 → ℝ) (j : ℕ) :
    (oneMode L κ j).FiniteKinetic L κ := by
  rw [FiniteKinetic, oneMode_kineticENN]
  exact ENNReal.ofReal_lt_top

theorem oneMode_kineticEnergy (L : Lattice) (κ : Fin 3 → ℝ) (j : ℕ) :
    (oneMode L κ j).kineticEnergy L κ (oneMode_finiteKinetic L κ j) = L.kin κ (freeEnum j) := by
  simp [kineticEnergy, oneMode_kineticENN, ENNReal.toReal_ofReal (kin_nonneg L κ _)]

theorem oneMode_entropySummable (L : Lattice) (κ : Fin 3 → ℝ) (j : ℕ) :
    Summable (fun i => occupationEntropy ((oneMode L κ j).n i)) := by
  have hz : occupationEntropy 0 = 0 := by simp [occupationEntropy, fdEntropy, Real.negMulLog]
  simpa only [oneMode, apply_ite occupationEntropy, hz] using (hasSum_ite_eq j (occupationEntropy 1)).summable

theorem oneMode_entropy (L : Lattice) (κ : Fin 3 → ℝ) (j : ℕ) :
    (oneMode L κ j).entropy (oneMode_entropySummable L κ j) = occupationEntropy 1 := by
  have hz : occupationEntropy 0 = 0 := by simp [occupationEntropy, fdEntropy, Real.negMulLog]
  simp only [entropy, oneMode, apply_ite occupationEntropy, hz, tsum_ite_eq]

/-- The full free Fermi–Dirac matrix has strictly positive occupations, all below two. -/
theorem probe_freeMatrix (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    ∀ i, 0 < (freeMatrix L hβ μ hκ).n i ∧ (freeMatrix L hβ μ hκ).n i < 2 :=
  fun _ => ⟨fd_pos _ _ _, fd_lt_two _ _ _⟩

end ThermalCrystals.OperatorLayerProbes
