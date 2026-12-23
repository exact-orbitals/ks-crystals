module

public import ThermalCrystals.Ground.AngularTaylorJets

/-! # Angular selection for the coordinate Taylor terms of the chart form -/

@[expose] public noncomputable section
open MeasureTheory MvPolynomial
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The monomial indexed by a word of Cartesian coordinate directions. -/
def angularJetMonomial {j : ℕ} (σ : Fin j → Fin 3) : Poly3 := ∏ i, X (σ i)

theorem angularJetMonomial_homogeneous {j : ℕ} (σ : Fin j → Fin 3) :
    (angularJetMonomial σ).IsHomogeneous j := by
  have h (s : Finset (Fin j)) : (∏ i ∈ s, X (σ i) : Poly3).IsHomogeneous s.card := by
    induction s using Finset.induction_on with
    | empty => simpa using isHomogeneous_one (σ := Fin 3) (R := ℝ)
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.add_comm]
      exact (isHomogeneous_X ℝ (σ i)).mul ih
  simpa [angularJetMonomial] using h Finset.univ

theorem peval_angularJetMonomial {j : ℕ} (σ : Fin j → Fin 3) (x : Phys) :
    peval (angularJetMonomial σ) x = ∏ i, x (σ i) := by
  simp [angularJetMonomial,peval,map_prod]

/-- Expand the iterated derivative into scalar coordinate monomials and
fixed operator coefficients. The basis is the physical orthonormal Cartesian basis. -/
theorem angularTaylorTerm_expansion {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (F : Phys → K) (j : ℕ) (x : Phys) :
    angularTaylorTerm F j x = ∑ σ : Fin j → Fin 3, peval (angularJetMonomial σ) x •
      ((j.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ j F 0 (fun i => EuclideanSpace.single (σ i) (1:ℝ))) := by
  let T := iteratedFDeriv ℝ j F 0
  have e : (∑ i, x i • EuclideanSpace.single i (1:ℝ)) = x := by simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have he := T.toMultilinearMap.map_sum (fun (_ : Fin j) (i : Fin 3) => x i • EuclideanSpace.single i (1:ℝ))
  change T (fun _ => ∑ i, x i • EuclideanSpace.single i (1:ℝ)) = _ at he
  simp only [e] at he
  rw [angularTaylorTerm,show iteratedFDeriv ℝ j F 0 (fun _ => x) = _ from he,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have h := T.toMultilinearMap.map_smul_univ (fun i => x (σ i)) (fun i => EuclideanSpace.single (σ i) (1:ℝ))
  rw [peval_angularJetMonomial,←smul_comm (j.factorial:ℝ)⁻¹]
  exact congrArg ((j.factorial:ℝ)⁻¹ • ·) h

/-- Bounded physical support makes one homogeneous coordinate monomial a valid
multiplier of an ordinary L² column; this applies equally to the Riesz realization
of each scalar-pair jet. -/
theorem angularJetMonomial_memLp {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {j : ℕ} (σ : Fin j → Fin 3)
    (A : Q →L[ℂ] K) (w : Lp Q 2 (volume : Measure Phys)) {R : ℝ}
    (support : ∀ᵐ x ∂(volume : Measure Phys), R < ‖x‖ → w x = 0) :
    MemLp (fun x : Phys => peval (angularJetMonomial σ) x • A (w x)) 2 (volume : Measure Phys) := by
  let P := angularJetMonomial σ
  have hm : MemLp (fun x => A (w x)) 2 (volume : Measure Phys) := A.comp_memLp' (Lp.memLp w)
  have hrad (x : Phys) (hx : ‖x‖ ≤ R) : ‖peval P x‖ ≤ R^j := by
    rw [peval_angularJetMonomial,norm_prod]
    calc _ ≤ ∏ _i : Fin j, R := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
             (fun i _ => (PiLp.norm_apply_le x (σ i)).trans hx)
         _ = _ := by simp
  apply (hm.norm.const_mul (R^j)).mono' ((continuous_peval P).aestronglyMeasurable.smul hm.aestronglyMeasurable)
  filter_upwards [support] with x h
  change ‖peval P x • A (w x)‖ ≤ R^j*‖A (w x)‖
  rw [norm_smul]
  by_cases hx : ‖x‖ ≤ R
  · exact mul_le_mul_of_nonneg_right (hrad x hx) (norm_nonneg _)
  · have hz : w x = 0 := h (lt_of_not_ge hx)
    simp [hz]

end ThermalCrystals.Ground.ColumnRegularity
