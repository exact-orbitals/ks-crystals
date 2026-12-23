module

public import ThermalCrystals.Ground.HarmonicMonomialCoupling
public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.AngularHarmonicTest
public import ThermalCrystals.Ground.AngularTaylorSelection

/-!
# The integral of a coordinate times two spherical harmonics of neighbouring degrees

For a solid harmonic `P` of degree `m + 1` and `Q = ∂_j P`, the polynomial
`H = x_j P - (2m + 3)⁻¹ |x|² Q` is a solid harmonic of degree `m + 2`
(`xMul_sub_normSq_mem_harmSpace`). On the unit sphere `|x|² = 1`, so
`x_j P = H + (2m + 3)⁻¹ Q` there, and `H` is orthogonal to every solid harmonic of degree `m`.
Hence the coupling `∫ Y_{k,b} x_j Y_{k+1,a}` equals `(2k + 3)⁻¹ ∫ Y_{k,b} ∂_j Y_{k+1,a}`
(`harmonicMonomialCoupling_one_eq_gradCoeff`).

* `polyLap_X_mul`: `Δ(x_j p) = 2 ∂_j p + x_j Δp`.
* `polyLap_normSqPoly_mul`: `Δ(|x|² q) = 6 q + 4 x·∇q + |x|² Δq`.
* `polyLap_pderiv`: `Δ(∂_j p) = ∂_j Δp`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set MvPolynomial

namespace ThermalCrystals.Ground

theorem polyLap_X_mul (j : Fin 3) (p : Poly3) :
    polyLap (X j * p) = 2 * pderiv j p + X j * polyLap p := by
  simp only [polyLap_apply, Fin.sum_univ_three, Derivation.leibniz, map_add, pderiv_X, smul_eq_mul]
  fin_cases j <;> simp <;> ring

theorem pderiv_normSqPoly (i : Fin 3) : pderiv i normSqPoly = X i + X i := by
  fin_cases i <;> simp [normSqPoly, Fin.sum_univ_three, pderiv_X] <;> ring

theorem polyLap_normSqPoly_mul (q : Poly3) :
    polyLap (normSqPoly * q) =
      6 * q + 4 * ∑ i : Fin 3, X i * pderiv i q + normSqPoly * polyLap q := by
  have h (i : Fin 3) : pderiv i (pderiv i (normSqPoly * q)) =
      normSqPoly * pderiv i (pderiv i q) + 4 * (X i * pderiv i q) + 2 * q := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_normSqPoly, pderiv_X,
      Pi.single_eq_same]
    ring
  rw [polyLap_apply, polyLap_apply, Finset.sum_congr rfl fun i _ => h i]
  simp only [Fin.sum_univ_three]
  ring

/-- `x_j P - (2m+3)⁻¹ |x|² ∂_j P` is a solid harmonic of degree `m + 2` when `P` is one of
degree `m + 1`. -/
theorem xMul_sub_normSq_mem_harmSpace {m : ℕ} {p : Poly3} (hp : p ∈ harmSpace (m + 1))
    (j : Fin 3) :
    X j * p - (2 * (m : ℝ) + 3)⁻¹ • (normSqPoly * pderiv j p) ∈ harmSpace (m + 2) := by
  obtain ⟨hph, hpl⟩ := mem_harmSpace.1 hp
  have hQ : (pderiv j p).IsHomogeneous m := by
    simpa using hph.pderiv (i := j)
  have h1 : (X j * p).IsHomogeneous (m + 2) := by
    convert (isHomogeneous_X ℝ j).mul hph using 1
    omega
  have h2 : (normSqPoly * pderiv j p).IsHomogeneous (m + 2) := by
    convert isHomogeneous_normSqPoly.mul hQ using 1
    omega
  refine mem_harmSpace.2 ⟨(mem_homogeneousSubmodule _ _).1 (Submodule.sub_mem _
    ((mem_homogeneousSubmodule _ _).2 h1)
    (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 h2))), ?_⟩
  have hc : C (2 * (m : ℝ) + 3)⁻¹ * (2 * (m : Poly3) + 3) = 1 := by
    have : (2 * (m : Poly3) + 3) = C (2 * (m : ℝ) + 3) := by simp [map_ofNat C]
    rw [this, ← C_mul, inv_mul_cancel₀ (by positivity), C_1]
  rw [map_sub, map_smul, polyLap_X_mul, polyLap_normSqPoly_mul, ColumnRegularity.polyLap_pderiv, hpl,
    hQ.sum_X_mul_pderiv, map_zero, smul_eq_C_mul, nsmul_eq_mul]
  linear_combination (-2 * pderiv j p) * hc

theorem peval_normSqPoly_sphere (ω : sphere (0 : Phys) 1) : peval normSqPoly ω = 1 := by
  rw [← sphRestrict_apply, sphRestrict_normSqPoly]
  rfl

/-- **First-order coupling.** `∫ Y_{k,b} x_j Y_{k+1,a} = (2k+3)⁻¹ ∫ Y_{k,b} ∂_j Y_{k+1,a}`. -/
theorem harmonicMonomialCoupling_one_eq_gradCoeff (k : ℕ) (b : Fin (2*k+1)) (a : Fin (2*(k+1)+1))
    (j : Fin 3) :
    harmonicMonomialCoupling k b (fun _ : Fin 1 => j) (k+1) a =
      ((2 * (k:ℝ) + 3)⁻¹) * harmonicGradCoeff k a b j := by
  set c : ℝ := (2 * (k:ℝ) + 3)⁻¹ with hc
  set P := sphHarmPoly (k+1) a
  set Pb := sphHarmPoly k b
  set H := X j * P - c • (normSqPoly * pderiv j P) with hH
  have hHm : H ∈ harmSpace (k + 2) := xMul_sub_normSq_mem_harmSpace (sphHarmPoly_mem (k+1) a) j
  have hpt (ω : sphere (0 : Phys) 1) :
      Yk ⟨k, b⟩ ω * peval (ColumnRegularity.angularJetMonomial fun _ : Fin 1 => j) ω * Yk ⟨k+1, a⟩ ω =
        peval Pb ω * peval H ω + c * (peval Pb ω * peval (pderiv j P) ω) := by
    simp only [Yk, sphHarm, ColumnRegularity.peval_angularJetMonomial, Finset.univ_unique, Finset.prod_singleton, hH,
      peval_sub, peval_mul, peval_X, peval_smul_poly, peval_normSqPoly_sphere]
    ring
  have hcont (q : Poly3) : Continuous fun ω : sphere (0 : Phys) 1 => peval Pb ω * peval q ω :=
    ((continuous_peval _).comp continuous_subtype_val).mul
      ((continuous_peval _).comp continuous_subtype_val)
  have hint (q : Poly3) :
      Integrable (fun ω : sphere (0 : Phys) 1 => peval Pb ω * peval q ω) sphMeasure :=
    (hcont q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold harmonicMonomialCoupling harmonicGradCoeff
  calc ∫ ω, Yk ⟨k, b⟩ ω * peval (ColumnRegularity.angularJetMonomial fun _ : Fin 1 => j) ω * Yk ⟨k+1, a⟩ ω ∂sphMeasure
      = ∫ ω, (peval Pb ω * peval H ω + c * (peval Pb ω * peval (pderiv j P) ω)) ∂sphMeasure :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = c * ∫ ω, peval Pb ω * peval (pderiv j P) ω ∂sphMeasure := by
        rw [integral_add (hint H) ((hint _).const_mul c), integral_const_mul,
          integral_harm_mul_eq_zero (d := k) (e := k + 2) (by omega) (sphHarmPoly_mem k b) hHm,
          zero_add]
    _ = c * ∫ ω, Yk ⟨k, b⟩ ω * fderiv ℝ (Yk ⟨k+1, a⟩) ω (EuclideanSpace.single j 1)
          ∂sphMeasure := by
        simp only [Yk, sphHarm, fderiv_peval_single]
        rfl

end ThermalCrystals.Ground
