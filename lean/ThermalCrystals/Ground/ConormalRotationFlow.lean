module

public import ThermalCrystals.Ground.ConormalTestFlow
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Weak difference quotients along the three physical rotation flows -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

local instance : CompleteSpace (Phys →L[ℝ] Phys) := ContinuousLinearMap.instCompleteSpace

local instance : NormedAlgebra ℚ (Phys →L[ℝ] Phys) := .restrictScalars ℚ ℝ _

/-- Infinitesimal generator of the (A,B)-plane rotation used by the angular test. -/
def rotationGenerator (j : Fin 3) : Phys →L[ℝ] Phys :=
  rankOne ℝ (EuclideanSpace.single (angPairB j) 1) (EuclideanSpace.single (angPairA j) 1) -
  rankOne ℝ (EuclideanSpace.single (angPairA j) 1) (EuclideanSpace.single (angPairB j) 1)

private theorem rotationGenerator_skew (j : Fin 3) : rotationGenerator j ∈ skewAdjoint _ := by
  rw [skewAdjoint.mem_iff]
  simp [rotationGenerator,ContinuousLinearMap.star_eq_adjoint]

/-- Oriented, volume-preserving physical flow at time t. -/
def rotationFlow (j : Fin 3) (t : ℝ) : Phys ≃ₗᵢ[ℝ] Phys :=
  Unitary.linearIsometryEquiv ⟨NormedSpace.exp (t • rotationGenerator j),
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem _ (by exact rotationGenerator_skew j))⟩

@[simp] theorem rotationFlow_zero (j : Fin 3) (x : Phys) : rotationFlow j 0 x = x := by
  change NormedSpace.exp ((0:ℝ) • rotationGenerator j) x = x
  rw [zero_smul ℝ (rotationGenerator j), NormedSpace.exp_zero]
  rfl

theorem rotationFlow_reverse (j : Fin 3) (t : ℝ) (x : Phys) : rotationFlow j (-t) (rotationFlow j t x) = x := by
  change (NormedSpace.exp ((-t) • rotationGenerator j) * NormedSpace.exp (t • rotationGenerator j)) x = x
  let J := t • rotationGenerator j
  have he := NormedSpace.exp_add_of_commute (Commute.refl J).neg_left
  rw [neg_add_cancel,NormedSpace.exp_zero] at he
  rw [neg_smul t (rotationGenerator j)]
  exact congrArg (fun K : Phys →L[ℝ] Phys => K x) he.symm

theorem rotationFlow_hasDerivAt (j : Fin 3) (x : Phys) (t : ℝ) :
    HasDerivAt (fun s => rotationFlow j s x) (rotationGenerator j (rotationFlow j t x)) t := by
  have h := (hasDerivAt_exp_smul_const' (rotationGenerator j) t).clm_apply (hasDerivAt_const t x)
  change HasDerivAt (fun s : ℝ => NormedSpace.exp (s • rotationGenerator j) x)
    (rotationGenerator j (NormedSpace.exp (t • rotationGenerator j) x)) t
  apply h.congr_deriv
  simp [mul_apply_eq_comp]

theorem rotation_testVector (j : Fin 3) (φ : Phys → ℝ) (x : Phys) :
    fderiv ℝ φ x (rotationGenerator j x) = (ConormalGenerator.rotation j).testDerivative φ x := by
  rw [ConormalGenerator.testDerivative_rotation]
  simp [rotationGenerator,EuclideanSpace.inner_single_left]

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem rotation_test_change (u : Phys → H) (j : Fin 3) (φ : Phys → ℝ) (t : ℝ) :
    (∫ x : Phys, φ x • u (rotationFlow j t x)) =
      ∫ x : Phys, φ (rotationFlow j (-t) x) • u x := by
  have h := (rotationFlow j t).measurePreserving.integral_comp
    (rotationFlow j t).toHomeomorph.measurableEmbedding (fun x => φ (rotationFlow j (-t) x) • u x)
  simpa only [Function.comp_apply,rotationFlow_reverse] using h

/-- The difference quotient of the transported column converges distributionally to
the weak rotation, with no divergence correction. -/
theorem rotation_weak_deriv_transport {u : Phys → H} (hu : MemLp u 2 (volume : Measure Phys))
    (j : Fin 3) (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasDerivAt (fun t : ℝ => ∫ x : Phys, φ x • u (rotationFlow j t x))
      (-∫ x, (ConormalGenerator.rotation j).testDerivative φ x • u x) 0 := by
  let p := fun x : Phys => fderiv ℝ φ x (rotationGenerator j x)
  have hp : Continuous p := (hφ.continuous_fderiv (by simp)).clm_apply (rotationGenerator j).continuous
  have hsupp : tsupport p ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    have hn := image_eq_zero_of_notMem_tsupport (fun hw => h (tsupport_fderiv_subset ℝ hw))
    exact hx (by simp [p,hn])
  have hpc : HasCompactSupport p := hc.of_isClosed_subset (isClosed_tsupport _) hsupp
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨C,hC⟩ := hpc.exists_bound_of_continuous hp
  let F := fun (t : ℝ) (x : Phys) => φ (rotationFlow j (-t) x)
  let dF := fun (t : ℝ) (x : Phys) => -p (rotationFlow j (-t) x)
  have hd (x : Phys) (t : ℝ) : HasDerivAt (fun s => F s x) (dF t x) t := by
    have hn : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have hr := (rotationFlow_hasDerivAt j x (-t)).scomp t hn
    have h := ((hφ.differentiable (by simp) (rotationFlow j (-t) x)).hasFDerivAt).comp_hasDerivAt t hr
    simpa [F,dF,p,Function.comp_def] using h
  have bound (x : Phys) (t : ℝ) (_ : t ∈ Ioo (-1:ℝ) 1) :
      |dF t x| ≤ (closedBall (0:Phys) R).indicator (fun _ => C) x := by
    by_cases hx : x ∈ closedBall (0:Phys) R
    · simpa [dF,hx,Real.norm_eq_abs] using (hC (rotationFlow j (-t) x))
    · have hn : rotationFlow j (-t) x ∉ tsupport p := by
        intro h
        have hs := hR (hsupp h)
        simp only [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map] at hs
        exact hx (mem_closedBall_zero_iff.mpr hs)
      simp [dF,hx,image_eq_zero_of_notMem_tsupport hn]
  have h₀ : F 0 = φ := by funext x; simp [F]
  have hd₀ : dF 0 = -p := by funext x; simp [dF]
  have he := local_testFlow_deriv (hu.locallyIntegrable (by norm_num)) F dF
    (fun t => hφ.continuous.comp (rotationFlow j (-t)).continuous) (h₀ ▸ hc) (hd₀ ▸ hp.neg) hd _ _ bound
  simp_rw [rotation_test_change u j φ]
  apply he.congr_deriv
  simp only [hd₀,Pi.neg_apply,neg_smul,integral_neg,p,rotation_testVector]

end
end ThermalCrystals.Ground.ColumnRegularity
