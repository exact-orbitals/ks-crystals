import ThermalCrystals.GridAttainment
import ThermalCrystals.GridEntropyConcavity

/-! # Convex mixtures as actual spectral density-matrix records -/
open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ThermalCrystals.GridMinimizer
open DensityMatrix OperatorLayerEntropy OperatorLayerCompression
local notation "BOp" => CellHilbert →L[ℂ] CellHilbert
local notation "D" => StrongDual ℂ BOp
local instance mixtureOperatorNormedGroup : NormedAddCommGroup BOp :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance mixtureOperatorNormedSpace : NormedSpace ℂ BOp :=
  ContinuousLinearMap.toNormedSpace

/-- An actual positive Pauli-bounded operator mixture has a complete spectral record
with summable occupations; finite Bessel sums bound its trace before diagonalization. -/
theorem exists_operator_mixture (γ η : DensityMatrix) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    ∃ ν : DensityMatrix, ∃ b : HilbertBasis ℕ ℂ CellHilbert,
      (∀ j, ν.vector j = b j) ∧
      ν.operator = (a : ℂ) • γ.operator + (c : ℂ) • η.operator := by
  let T : BOp := (a : ℂ) • γ.operator + (c : ℂ) • η.operator
  have hpos : T.IsPositive :=
    (γ.operator_isPositive.smul_of_nonneg (by exact_mod_cast ha)).add
      (η.operator_isPositive.smul_of_nonneg (by exact_mod_cast hc))
  have hcomp : IsCompactOperator T :=
    ((density_operator_isCompact γ).smul (a : ℂ)).add ((density_operator_isCompact η).smul (c : ℂ))
  have hquad (f : CellHilbert) : (inner ℂ f (T f)).re =
      a * (inner ℂ f (γ.operator f)).re + c * (inner ℂ f (η.operator f)).re := by
    change (inner ℂ f ((a : ℂ) • γ.operator f + (c : ℂ) • η.operator f)).re = _
    simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcap (f : CellHilbert) : (inner ℂ f (T f)).re ≤ 2 * ‖f‖ ^ 2 := by
    rw [hquad]
    have hγ := mul_le_mul_of_nonneg_left (γ.operator_pauli f).2 ha
    have hη := mul_le_mul_of_nonneg_left (η.operator_pauli f).2 hc
    nlinarith
  obtain ⟨b, n, he, hn0, hn2⟩ := cell_positive_eigen_hilbertBasis T hcomp hpos hcap
  have hfinite (s : Finset ℕ) : ∑ i ∈ s, n i ≤ a * γ.trace + c * η.trace := by
    have hdiag (i : ℕ) : n i = (inner ℂ (b i) (T (b i))).re := by
      rw [he i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
      simp
    simp_rw [hdiag, hquad, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (finite_quadratic_le_trace γ b s) ha)
      (mul_le_mul_of_nonneg_left (finite_quadratic_le_trace η b s) hc)
  have hns : Summable n := summable_of_sum_le hn0 hfinite
  exact ⟨basisMatrix b n hn0 hn2 hns, b, basisMatrix_vector b n hn0 hn2 hns,
    basisMatrix_operator b n hn0 hn2 hns T he⟩

/-- Complete spectral projections converge to every vector, including the kernel. -/
theorem complete_spectralProjection_tendsto (δ : DensityMatrix)
    (b : HilbertBasis ℕ ℂ CellHilbert) (hb : ∀ j, δ.vector j = b j) (f : CellHilbert) :
    Tendsto (fun N => δ.spectralProjection N f) atTop (𝓝 f) := by
  have h := (b.hasSum_repr f).tendsto_sum_nat
  simpa only [δ.spectralProjection_apply, hb, b.repr_apply_apply] using h

/-- Nuclear normality against complete projections does not require the test state to
share the projected state's support. -/
theorem complete_compression_tendsto (δ γ : DensityMatrix)
    (b : HilbertBasis ℕ ℂ CellHilbert) (hb : ∀ j, δ.vector j = b j) :
    Tendsto (fun N => γ.compressedFunctional (δ.spectralProjection N)) atTop (𝓝 γ.traceFunctional) := by
  apply tendsto_tsum_of_dominated_convergence γ.trace_summable
  · intro i
    have ht := continuous_vectorFunctional.continuousAt.tendsto.comp
      (complete_spectralProjection_tendsto δ b hb (γ.vector i))
    exact (continuous_const_smul (γ.n i : ℂ)).continuousAt.tendsto.comp ht
  · apply Eventually.of_forall
    intro N i
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (γ.occ_nonneg i)]
    have hp : ‖δ.spectralProjection N (γ.vector i)‖ ≤ 1 := by
      have h := (δ.spectralProjection N).le_opNorm (γ.vector i)
      rw [γ.vector_norm, mul_one] at h
      exact h.trans (δ.spectralProjection_norm_le N)
    have hv : ‖vectorFunctional (δ.spectralProjection N (γ.vector i))‖ ≤ 1 :=
      (norm_vectorFunctional_le _).trans (pow_le_one₀ (norm_nonneg _) hp)
    nlinarith [γ.occ_nonneg i]

/-- Trace pairing is affine for the actual spectral mixture, by finite-compression
expansions and nuclear normality; rank-one agreement alone is not used as uniqueness. -/
theorem traceFunctional_mixture {γ η ν : DensityMatrix}
    (b : HilbertBasis ℕ ℂ CellHilbert) (hb : ∀ j, ν.vector j = b j)
    (a c : ℝ) (hop : ν.operator = (a : ℂ) • γ.operator + (c : ℂ) • η.operator) :
    ν.traceFunctional = (a : ℂ) • γ.traceFunctional + (c : ℂ) • η.traceFunctional := by
  have htest (u v : CellHilbert) : ν.traceFunctional (rankOne ℂ v u) =
      (a : ℂ) * γ.traceFunctional (rankOne ℂ v u) +
        (c : ℂ) * η.traceFunctional (rankOne ℂ v u) := by
    rw [ν.traceFunctional_rankOne, γ.traceFunctional_rankOne, η.traceFunctional_rankOne, hop]
    change inner ℂ u ((a : ℂ) • γ.operator v + (c : ℂ) • η.operator v) = _
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hcomp (N : ℕ) : ν.compressedFunctional (ν.spectralProjection N) =
      (a : ℂ) • γ.compressedFunctional (ν.spectralProjection N) +
        (c : ℂ) • η.compressedFunctional (ν.spectralProjection N) := by
    simp only [compressedFunctional_expansion, htest]
    apply ContinuousLinearMap.ext
    intro B
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hl := complete_compression_tendsto ν ν b hb
  have hr := ((complete_compression_tendsto ν γ b hb).const_smul (a : ℂ)).add
    ((complete_compression_tendsto ν η b hb).const_smul (c : ℂ))
  exact tendsto_nhds_unique hl (by simpa only [hcomp] using hr)

/-- Kinetic energy is affine for actual positive mixtures; the extended identity first
proves finiteness, before taking any real-valued sum. -/
theorem kinetic_mixture {γ η ν : DensityMatrix} {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hF : ν.traceFunctional = (a : ℂ) • γ.traceFunctional + (c : ℂ) • η.traceFunctional)
    (L : Lattice) (κ : Fin 3 → ℝ) (hTγ : γ.FiniteKinetic L κ) (hTη : η.FiniteKinetic L κ) :
    ∃ hTν : ν.FiniteKinetic L κ, ν.kineticEnergy L κ hTν =
      a * γ.kineticEnergy L κ hTγ + c * η.kineticEnergy L κ hTη := by
  have hm (m : Fin 3 → ℤ) : ν.modeOccupation m = a * γ.modeOccupation m + c * η.modeOccupation m := by
    unfold modeOccupation
    rw [hF]
    simp only [add_apply, smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hE : ν.kineticENN L κ = ENNReal.ofReal a * γ.kineticENN L κ +
      ENNReal.ofReal c * η.kineticENN L κ := by
    rw [ν.kineticENN_eq_modes, γ.kineticENN_eq_modes, η.kineticENN_eq_modes]
    have hrow (m : Fin 3 → ℤ) : ENNReal.ofReal (L.kin κ m * ν.modeOccupation m) =
        ENNReal.ofReal a * ENNReal.ofReal (L.kin κ m * γ.modeOccupation m) +
          ENNReal.ofReal c * ENNReal.ofReal (L.kin κ m * η.modeOccupation m) := by
      rw [hm, mul_add,
        show L.kin κ m * (a * γ.modeOccupation m) = a * (L.kin κ m * γ.modeOccupation m) by ring,
        show L.kin κ m * (c * η.modeOccupation m) = c * (L.kin κ m * η.modeOccupation m) by ring,
        ENNReal.ofReal_add (mul_nonneg ha (mul_nonneg (kin_nonneg L κ m) (γ.modeOccupation_nonneg m)))
          (mul_nonneg hc (mul_nonneg (kin_nonneg L κ m) (η.modeOccupation_nonneg m))),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hc]
    simp_rw [hrow]
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  have hA : ENNReal.ofReal a * γ.kineticENN L κ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTγ
  have hC : ENNReal.ofReal c * η.kineticENN L κ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTη
  have hTν : ν.FiniteKinetic L κ := by
    unfold FiniteKinetic
    rw [hE]
    exact ENNReal.add_lt_top.mpr ⟨hA, hC⟩
  refine ⟨hTν, ?_⟩
  change (ν.kineticENN L κ).toReal = a * (γ.kineticENN L κ).toReal + c * (η.kineticENN L κ).toReal
  rw [hE, ENNReal.toReal_add hA.ne hC.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hc]

/-- Density is affine as an a.e. equality, proved from all bounded indicator tests. -/
theorem density_mixture {γ η ν : DensityMatrix} (a c : ℝ)
    (hF : ν.traceFunctional = (a : ℂ) • γ.traceFunctional + (c : ℂ) • η.traceFunctional) :
    ν.density =ᵐ[μcell] fun θ => a * γ.density θ + c * η.density θ := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq ν.density _ ν.density_integrable
    ((γ.density_integrable.const_mul a).add (η.density_integrable.const_mul c))
  intro s hs _
  obtain ⟨B, hB⟩ := density_setIntegral_trace s hs
  change (∫ θ in s, ν.density θ ∂μcell) = ∫ θ in s, a * γ.density θ + c * η.density θ ∂μcell
  rw [integral_add (γ.density_integrable.const_mul a).integrableOn
    (η.density_integrable.const_mul c).integrableOn, integral_const_mul, integral_const_mul,
    ← hB ν, ← hB γ, ← hB η]
  have he : ν.traceFunctional B = (a : ℂ) * γ.traceFunctional B + (c : ℂ) * η.traceFunctional B := by
    rw [hF]
    rfl
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using congrArg Complex.re he

/-- Every convex combination of two finite-kinetic fibre states is represented by an
actual admissible state, with affine density/kinetic energy and convex free energy. -/
theorem fibre_convex_mixture {L : Lattice} {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (β : ℝ) (hβ : 0 < β) (γ η : FibreState L κ) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    ∃ ν : FibreState L κ,
      (ν.matrix.density =ᵐ[μcell] fun θ => a * γ.matrix.density θ + c * η.matrix.density θ) ∧
      fibreKinetic ν = a * fibreKinetic γ + c * fibreKinetic η ∧
      fibreKinetic ν + β⁻¹ * fibreEntropy hκ ν ≤
        a * (fibreKinetic γ + β⁻¹ * fibreEntropy hκ γ) +
          c * (fibreKinetic η + β⁻¹ * fibreEntropy hκ η) := by
  obtain ⟨ν, b, hb, hop⟩ := exists_operator_mixture γ.matrix η.matrix ha hc hac
  have hF := traceFunctional_mixture b hb a c hop
  obtain ⟨hTν, hkin⟩ := kinetic_mixture ha hc hF L κ γ.finite_kinetic η.finite_kinetic
  let ζ : FibreState L κ := ⟨ν, hTν⟩
  have hent := entropy_mixture_le γ.matrix η.matrix ν
    (entropy_summable _ L hκ γ.finite_kinetic) (entropy_summable _ L hκ η.finite_kinetic)
    (entropy_summable _ L hκ hTν) b hb ha hc hac hop
  refine ⟨ζ, density_mixture a c hF, hkin, ?_⟩
  change ν.kineticEnergy L κ hTν + β⁻¹ * ν.entropy _ ≤ _
  have hh := mul_le_mul_of_nonneg_left hent (inv_nonneg.mpr hβ.le)
  dsimp only [fibreKinetic, fibreEntropy] at *
  rw [hkin]
  nlinarith

end ThermalCrystals.GridMinimizer
