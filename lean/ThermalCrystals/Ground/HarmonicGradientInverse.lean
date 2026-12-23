module

public import ThermalCrystals.Ground.TwoTagSecondTrace

/-!
# Recovering a solid harmonic from its gradient

Let `Y_{d,a}` be an orthonormal basis of the spherical harmonics of degree `d`. The partial
derivative `∂_j Y_{k+1,a}` of a solid harmonic of degree `k + 1` is a solid harmonic of degree
`k`; let `g_{a,b,j}` be its coefficient with respect to `Y_{k,b}`. The map `v ↦ (∑_a v_a
g_{a,b,j})_{j,b}` is injective: if every coefficient vanishes, the gradient of the solid harmonic
`∑_a v_a Y_{k+1,a}` vanishes, and by Euler's identity so does the harmonic itself. The map
therefore has a real left inverse, which recovers every family `V_a` in a complex vector space
from the combinations `∑_a g_{a,b,j} V_a`.
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial Module
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

/-- A partial derivative of a solid harmonic is a solid harmonic of one degree less. -/
theorem pderiv_mem_harmSpace {k : ℕ} {p : Poly3} (hp : p ∈ harmSpace (k + 1)) (j : Fin 3) :
    pderiv j p ∈ harmSpace k := by
  obtain ⟨hh, hl⟩ := mem_harmSpace.1 hp
  refine mem_harmSpace.2 ⟨by simpa using hh.pderiv (i := j), ?_⟩
  rw [polyLap_apply] at hl ⊢
  have h0 : pderiv j (∑ i : Fin 3, pderiv i (pderiv i p)) = 0 := by rw [hl, map_zero]
  rw [map_sum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_comm j i, pderiv_comm j i]

/-- A homogeneous polynomial of positive degree with vanishing partial derivatives is zero. -/
theorem eq_zero_of_pderiv_eq_zero {k : ℕ} {p : Poly3} (hp : p.IsHomogeneous (k + 1))
    (h : ∀ i, pderiv i p = 0) : p = 0 := by
  have e := hp.sum_X_mul_pderiv
  simp only [h, mul_zero, Finset.sum_const_zero] at e
  have e' : ((k + 1 : ℕ) : ℝ) • p = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact e.symm
  exact (smul_eq_zero.1 e').resolve_left (by positivity)

/-- The gradient coefficient as an inner product in `L²(S²)`. -/
theorem harmonicGradCoeff_eq_inner (k : ℕ) (a : Fin (2 * (k + 1) + 1)) (b : Fin (2 * k + 1))
    (j : Fin 3) :
    harmonicGradCoeff k a b j = ⟪sphHarmLp k b, sphL2 (pderiv j (sphHarmPoly (k + 1) a))⟫_ℝ := by
  rw [← sphL2_sphHarmPoly, inner_sphL2]
  unfold harmonicGradCoeff
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change sphHarm k b ω * fderiv ℝ (peval (sphHarmPoly (k + 1) a)) ω (EuclideanSpace.single j 1) = _
  rw [fderiv_peval_single]
  rfl

/-- A spherical harmonic of degree `d` that is orthogonal to the basis `Y_{d,b}` is zero. -/
theorem eq_zero_of_inner_sphHarmLp {d : ℕ} {x : Lp ℝ 2 sphMeasure} (hx : x ∈ harmL2 d)
    (h : ∀ b, ⟪sphHarmLp d b, x⟫_ℝ = 0) : x = 0 := by
  set y : harmL2 d := ⟨x, hx⟩
  have hr : (harmBasis d).repr y = 0 := by
    ext b
    rw [OrthonormalBasis.repr_apply_apply]
    exact h b
  have hy : y = 0 := (harmBasis d).repr.injective (by rw [hr, map_zero])
  exact congrArg Subtype.val hy

/-- The map from a solid harmonic to the coefficients of its partial derivatives is injective. -/
theorem harmonicGradCoeff_injective (k : ℕ) (v : Fin (2 * (k + 1) + 1) → ℝ)
    (h : ∀ b j, ∑ a, v a * harmonicGradCoeff k a b j = 0) : v = 0 := by
  set P : Poly3 := ∑ a, v a • sphHarmPoly (k + 1) a with hPdef
  have hP : P ∈ harmSpace (k + 1) :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (sphHarmPoly_mem _ _)
  have hd : ∀ j, pderiv j P = 0 := by
    intro j
    have hm := pderiv_mem_harmSpace hP j
    have hL : sphL2 (pderiv j P) ∈ harmL2 k := Submodule.mem_map_of_mem hm
    have hz : ∀ b, ⟪sphHarmLp k b, sphL2 (pderiv j P)⟫_ℝ = 0 := by
      intro b
      rw [← h b j]
      simp only [hPdef, map_sum, inner_sum, harmonicGradCoeff_eq_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(pderiv j).map_smul, map_smul, real_inner_smul_right]
    exact eq_zero_of_sphL2_eq_zero (mem_harmSpace.1 hm).1 (eq_zero_of_inner_sphHarmLp hL hz)
  have hP0 : P = 0 := eq_zero_of_pderiv_eq_zero (mem_harmSpace.1 hP).1 hd
  have hL0 : ∑ a, v a • sphHarmLp (k + 1) a = 0 := by
    have := congrArg sphL2 hP0
    simpa only [hPdef, map_sum, map_smul, sphL2_sphHarmPoly, map_zero] using this
  funext a
  have hi := congrArg (fun x => ⟪sphHarmLp (k + 1) a, x⟫_ℝ) hL0
  simp only [inner_sum, real_inner_smul_right, inner_zero_right] at hi
  have ho (a' : Fin (2 * (k + 1) + 1)) :
      ⟪sphHarmLp (k + 1) a, sphHarmLp (k + 1) a'⟫_ℝ = if a = a' then 1 else 0 := by
    have := orthonormal_iff_ite.1 orthonormal_sphHarm ⟨k + 1, a⟩ ⟨k + 1, a'⟩
    simpa [sphHarmFamily] using this
  simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
  simpa using hi

/-- The map from a solid harmonic to the coefficients of its partial derivatives has a real left
inverse. -/
theorem harmonicGradCoeff_leftInverse (k : ℕ) :
    ∃ L : Fin (2 * (k + 1) + 1) → Fin 3 → Fin (2 * k + 1) → ℝ,
      ∀ a a', ∑ j, ∑ b, L a' j b * harmonicGradCoeff k a b j = if a = a' then 1 else 0 := by
  let G : (Fin (2 * (k + 1) + 1) → ℝ) →ₗ[ℝ] (Fin 3 × Fin (2 * k + 1) → ℝ) :=
    { toFun := fun v p => ∑ a, v a * harmonicGradCoeff k a p.2 p.1
      map_add' := fun v w => by funext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext p; simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker G = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    exact harmonicGradCoeff_injective k v fun b j => congrFun hv (j, b)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective G hker
  refine ⟨fun a' j b => g (Pi.single (j, b) 1) a', fun a a' => ?_⟩
  have hv : g (G (Pi.single a 1)) a' = (Pi.single a 1 : Fin (2 * (k + 1) + 1) → ℝ) a' := by
    rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
  have hG1 (p : Fin 3 × Fin (2 * k + 1)) :
      G (Pi.single a 1) p = harmonicGradCoeff k a p.2 p.1 := by
    simp [G, Pi.single_apply]
  have hGv : G (Pi.single a 1) = ∑ p : Fin 3 × Fin (2 * k + 1),
      harmonicGradCoeff k a p.2 p.1 • (Pi.single p 1 : Fin 3 × Fin (2 * k + 1) → ℝ) := by
    rw [pi_eq_sum_univ (G (Pi.single a 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hG1]
    congr 1
    funext q
    simp [Pi.single_apply, eq_comm]
  rw [hGv, map_sum] at hv
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
  rw [Fintype.sum_prod_type] at hv
  have hs : (Pi.single a 1 : Fin (2 * (k + 1) + 1) → ℝ) a' = if a = a' then 1 else 0 := by
    by_cases h : a = a' <;> simp [h, eq_comm]
  rw [← hs, ← hv]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- A family of vectors is recovered from its combinations with the gradient coefficients. -/
theorem eq_sum_gradCoeff_leftInverse {V : Type*} [AddCommGroup V] [Module ℂ V] (k : ℕ)
    (L : Fin (2 * (k + 1) + 1) → Fin 3 → Fin (2 * k + 1) → ℝ)
    (hL : ∀ a a', ∑ j, ∑ b, L a' j b * harmonicGradCoeff k a b j = if a = a' then 1 else 0)
    (W : Fin (2 * (k + 1) + 1) → V) (a' : Fin (2 * (k + 1) + 1)) :
    W a' = ∑ j, ∑ b, ((L a' j b : ℝ) : ℂ) •
      ∑ a, ((harmonicGradCoeff k a b j : ℝ) : ℂ) • W a := by
  have hc : ∀ a, ∑ j, ∑ b, ((L a' j b : ℝ) : ℂ) * ((harmonicGradCoeff k a b j : ℝ) : ℂ) =
      if a = a' then 1 else 0 := by
    intro a
    have := congrArg (fun r : ℝ => (r : ℂ)) (hL a a')
    push_cast at this
    rw [this]; split_ifs <;> simp
  have e1 : (∑ j, ∑ b, ((L a' j b : ℝ) : ℂ) •
      ∑ a, ((harmonicGradCoeff k a b j : ℝ) : ℂ) • W a) =
      ∑ j, ∑ b, ∑ a, (((L a' j b : ℝ) : ℂ) * ((harmonicGradCoeff k a b j : ℝ) : ℂ)) • W a := by
    simp only [Finset.smul_sum, smul_smul]
  have e2 : (∑ j, ∑ b, ∑ a, (((L a' j b : ℝ) : ℂ) * ((harmonicGradCoeff k a b j : ℝ) : ℂ)) • W a)
      = ∑ a, (∑ j, ∑ b, ((L a' j b : ℝ) : ℂ) * ((harmonicGradCoeff k a b j : ℝ) : ℂ)) • W a := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_congr rfl fun j _ => (Finset.sum_comm :
      (∑ b, ∑ a, (((L a' j b : ℝ) : ℂ) * ((harmonicGradCoeff k a b j : ℝ) : ℂ)) • W a) =
      ∑ a, ∑ b, (((L a' j b : ℝ) : ℂ) * ((harmonicGradCoeff k a b j : ℝ) : ℂ)) • W a)]
    exact Finset.sum_comm
  rw [e1, e2]
  simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end ThermalCrystals.Ground
