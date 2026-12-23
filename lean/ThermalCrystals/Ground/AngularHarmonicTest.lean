module

public import ThermalCrystals.Ground.AngularMomentum

/-! # Solid harmonic test polynomials for differentiated angular coefficients -/

@[expose] public noncomputable section
open MeasureTheory Metric Set MvPolynomial
namespace ThermalCrystals.Ground.ColumnRegularity

theorem polyLap_X (a : Fin 3) (q : Poly3) :
    polyLap (X a*q) = X a*polyLap q + 2*pderiv a q := by
  fin_cases a <;> simp [polyLap_apply,Fin.sum_univ_three,Derivation.leibniz,pderiv_X,
    smul_eq_mul,Pi.single_apply] <;> ring

theorem polyLap_pderiv (a : Fin 3) (q : Poly3) :
    polyLap (pderiv a q) = pderiv a (polyLap q) := by
  rw [polyLap_apply,polyLap_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_comm j a q,pderiv_comm j a (pderiv j q)]

/-- Each infinitesimal rotation preserves the degree and the harmonic equation. -/
theorem angL_mem_harmSpace {d : ℕ} {p : Poly3} (hp : p ∈ harmSpace d) (j : Fin 3) :
    angL j p ∈ harmSpace d := by
  obtain ⟨hh,hz⟩ := mem_harmSpace.mp hp
  refine mem_harmSpace.mpr ⟨isHomogeneous_angMom _ _ hh,?_⟩
  rw [angL,angMom,map_sub,polyLap_X,polyLap_X,polyLap_pderiv,polyLap_pderiv,hz,
    pderiv_comm (angPairA j) (angPairB j)]
  simp

/-- A solid harmonic test has a finite expansion in exactly its own degree in the
physical spherical basis. -/
theorem harmonic_test_expansion {d : ℕ} {p : Poly3} (hp : p ∈ harmSpace d) :
    ∃ c : Fin (2*d+1) → ℝ, ∀ᵐ (w : sphere (0 : Phys) 1) ∂sphMeasure,
      peval p w = ∑ i, c i * Yk ⟨d,i⟩ w := by
  let h : sphL2 p ∈ harmL2 d := Submodule.mem_map_of_mem hp
  let c := (harmBasis d).repr ⟨_,h⟩
  refine ⟨c,?_⟩
  have he : sphL2 p = ∑ i, c i • sphHarmLp d i := by
    have hh := congrArg Subtype.val ((harmBasis d).sum_repr ⟨_,h⟩)
    simpa [sphHarmLp,c] using hh.symm
  have hl : sphL2 p =ᵐ[sphMeasure] fun w => peval p w := by
    rw [sphL2_apply]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (μ := sphMeasure) (sphRestrict p)] with w hw
    rw [hw,sphRestrict_apply]
  rw [he] at hl
  have hsum := (Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • sphHarmLp d i)).symm.trans hl
  have hm := ae_all_iff.mpr fun i => (Lp.coeFn_smul (c i) (sphHarmLp d i))
  have hr := ae_all_iff.mpr fun i => sphHarmLp_ae d i
  filter_upwards [hsum,hm,hr] with w hw hSm hY
  rw [←hw]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hSm i,Pi.smul_apply,smul_eq_mul, hY i]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- All tests in the degree-d harmonic subspace transform by the same scalar as its
orthonormal coordinate tests. -/
theorem harmonic_test_transfer {d : ℕ} {P : Poly3} (hP : P ∈ harmSpace d)
    (c : ℝ) {u v : sphere (0:Phys) 1 → H} (hu : Integrable u sphMeasure) (hv : Integrable v sphMeasure)
    (h : ∀ i : Fin (2*d+1),
      (∫ w : sphere (0:Phys) 1, Yk ⟨d,i⟩ w • u w ∂sphMeasure) =
        c • ∫ w : sphere (0:Phys) 1, Yk ⟨d,i⟩ w • v w ∂sphMeasure) :
    (∫ w : sphere (0:Phys) 1, peval P w • u w ∂sphMeasure) =
      c • ∫ w : sphere (0:Phys) 1, peval P w • v w ∂sphMeasure := by
  obtain ⟨b,hb⟩ := harmonic_test_expansion hP
  have rep (f : sphere (0:Phys) 1 → H) (hf : Integrable f sphMeasure) :
      (∫ w : sphere (0:Phys) 1, peval P w • f w ∂sphMeasure) =
        ∑ i, b i • ∫ w : sphere (0:Phys) 1, Yk ⟨d,i⟩ w • f w ∂sphMeasure := by
    have hi (i : Fin (2*d+1)) :
        Integrable (fun w : sphere (0:Phys) 1 => b i • (Yk ⟨d,i⟩ w • f w)) sphMeasure :=
      (integrable_Yk_smul ⟨d,i⟩ hf).smul (b i)
    calc _ = ∫ w : sphere (0:Phys) 1, ∑ i, b i • (Yk ⟨d,i⟩ w • f w) ∂sphMeasure := by
           apply integral_congr_ae
           filter_upwards [hb] with w hw
           simp only [hw,Finset.sum_smul,smul_smul]
         _ = _ := by simp only [integral_finsetSum _ (fun i _ => hi i), integral_smul]
  rw [rep u hu,rep v hv,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h i,smul_comm (b i) c]

end ThermalCrystals.Ground.ColumnRegularity
