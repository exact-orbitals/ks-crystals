import ThermalCrystals.Ground.OneHoleResidualKineticStatements

/-! # The first-order cutoff commutator uses only local spectator gradients -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator GateKinetic Transport
open private oneHoleFactorDeriv oneHoleFactorDeriv_proj oneHoleFactorAlong
  from ThermalCrystals.Ground.OneHoleFrozenForm
open private greenProjection_openQuotient greenProjection_zero
  from ThermalCrystals.GreenLocalRepresentative

private theorem oneHoleFactorDeriv_zero_of_far (S : Lattice) (c θ : Cell) {δ : ℝ}
    (hδ : 0 < δ) (hFar : 4 * δ < dist c θ) (j : Fin 3) :
    oneHoleFactorDeriv S c δ j θ = 0 := by
  obtain ⟨x, rfl⟩ := (greenProjection_openQuotient S).surjective θ
  let e : Phys := EuclideanSpace.single j 1
  let g : ℝ → Cell := fun t => greenProjection S (t • e) + greenProjection S x
  have hcont : Continuous g :=
    ((greenProjection_openQuotient S).continuous.comp (continuous_id.smul continuous_const)).add_const _
  have hg0 : g 0 = greenProjection S x := by simp [g, greenProjection_zero]
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), 4 * δ < dist c (g t) := by
    apply (isOpen_lt continuous_const (continuous_const.dist hcont)).mem_nhds
    simpa only [mem_ofPred_eq, hg0] using hFar
  have heq : (fun t => holeFactor c δ (g t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 :=
    hNear.mono fun t ht => holeFactor_eq_one hδ ht.le
  have hderiv := (oneHoleFactorAlong S c δ j x 0).deriv
  have h' : deriv (fun t => holeFactor c δ (g t)) 0 = 0 := by
    rw [heq.deriv_eq, deriv_const]
  rw [oneHoleFactorDeriv_proj]
  exact (by simpa only [zero_smul, zero_add] using hderiv.symm :
    fderiv ℝ (oneHoleFactorPhys S c δ) x e = deriv (fun t => holeFactor c δ (g t)) 0).trans h'

/-- The first-order commutator coefficient is supported in the exact kinetic budget
window, and its contraction with any spectator gradient has a uniform pointwise bound. -/
theorem oneHole_residual_mask_gradient_local_bound {Λ : Lattice} (c : Phys) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (n : ℕ) (q : SectorConfig n)
      (v : Fin n → Fin 3 → ℂ),
      let S := Λ.supercell l hl
      let W := radialCoreBall S c (s3aBoxConst Λ * (2 * δ))
      let D := oneHoleSmoothFirstDerivatives S n (cellPoint S c) (δ / (l : ℝ))
      ‖∑ i, ∑ j, (D.d i j q : ℂ) * v i j‖ ^ 2 ≤
        C * ∑ i, ∑ j, W.indicator (fun _ => ‖v i j‖ ^ 2) (q i).1 := by
  classical
  obtain ⟨A, hA, hgrad⟩ := oneHoleSmoothFirstDerivatives_grad_sq_le
  refine ⟨A * ‖toCoordCLM Λ‖ ^ 2 / δ ^ 2, by positivity, ?_⟩
  intro l hl n q v S W D
  let w (i : Fin n) (j : Fin 3) := W.indicator (fun _ => v i j) (q i).1
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have ha : 0 < δ / (l : ℝ) := div_pos hδ hl0
  have hprod (i : Fin n) (j : Fin 3) : (D.d i j q : ℂ) * v i j = (D.d i j q : ℂ) * w i j := by
    by_cases hi : (q i).1 ∈ W
    · simp [w, hi]
    · have hFar : 4 * (δ / (l : ℝ)) < dist (cellPoint S c) (q i).1 := by
        by_contra! hn
        have hh : 4 * (δ / (l : ℝ)) < 4 * ((2 * δ) / (l : ℝ)) := by gcongr; linarith
        exact hi (mem_radialCoreBall_of_dist_lt_supercell Λ hl c (by positivity) le_rfl (hn.trans_lt hh))
      have hzero : D.d i j q = 0 := by
        change (∏ m ∈ Finset.univ.erase i, holeFactor (cellPoint S c) (δ / (l : ℝ)) (q m).1) *
          oneHoleFactorDeriv S (cellPoint S c) (δ / (l : ℝ)) j (q i).1 = 0
        rw [oneHoleFactorDeriv_zero_of_far S _ _ ha hFar j, mul_zero]
      simp [hzero]
  have hnorm : ‖∑ i, ∑ j, (D.d i j q : ℂ) * v i j‖ ≤
      ∑ i, ∑ j, |D.d i j q| * ‖w i j‖ := by
    simp_rw [hprod]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin 3))
    (fun p => |D.d p.1 p.2 q|) (fun p => ‖w p.1 p.2‖)
  simp only [← Finset.univ_product_univ, Finset.sum_product, sq_abs] at hcs
  have hs (i : Fin n) (j : Fin 3) : ‖w i j‖ ^ 2 =
      W.indicator (fun _ => ‖v i j‖ ^ 2) (q i).1 := by
    by_cases hi : (q i).1 ∈ W <;> simp [w, hi]
  calc
    _ ≤ (∑ i, ∑ j, |D.d i j q| * ‖w i j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ i, ∑ j, (D.d i j q) ^ 2) * (∑ i, ∑ j, ‖w i j‖ ^ 2) := hcs
    _ ≤ _ := by
      simp_rw [← hs]
      exact mul_le_mul_of_nonneg_right (hgrad Λ l hl (cellPoint S c) δ hδ n q)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem sector_gradient_contraction_le {S : Lattice} {n : ℕ} {W : Set Cell}
    (d : Fin n → Fin 3 → Rep n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (q : SectorConfig n) (v : Fin n → Fin 3 → ℂ),
      ‖∑ i, ∑ j, (d i j q : ℂ) * v i j‖ ^ 2 ≤
        C * ∑ i, ∑ j, W.indicator (fun _ => ‖v i j‖ ^ 2) (q i).1)
    (u : SpaceSpinL2 S n) :
    ‖∑ i, ∑ j, mult S (d i j) (hardySectorGradient S u i j)‖ₑ ^ 2 ≤
      ENNReal.ofReal C * kineticBudget S W u := by
  classical
  let V := ∑ i, ∑ j, mult S (d i j) (hardySectorGradient S u i j)
  have hCoe : ⇑V =ᵐ[fermionConfigMeasure S n]
      fun q => ∑ i, ∑ j, (d i j q : ℂ) * hardySectorGradient S u i j q := by
    have hInner (i : Fin n) :
        ⇑(∑ j, mult S (d i j) (hardySectorGradient S u i j)) =ᵐ[fermionConfigMeasure S n]
          (fun q => ∑ j, (d i j q : ℂ) * hardySectorGradient S u i j q) := by
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      exact eventuallyEq_sum fun j _ => mult_ae S (d i j) (hardySectorGradient S u i j)
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    refine (eventuallyEq_sum (s := Finset.univ) (fun i _ => hInner i)).trans ?_
    exact ae_of_all _ fun q => by simp only [Finset.sum_apply]
  change ‖V‖ₑ ^ 2 ≤ _
  have hNorm : ‖V‖ₑ ^ 2 = ∫⁻ q, ‖V q‖ₑ ^ 2 ∂fermionConfigMeasure S n := by
    rw [Lp.eNorm_def]
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
      (Lp.aestronglyMeasurable V)
  rw [hNorm, kineticBudget, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hCoe] with q hq
  rw [hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (h q fun i j => hardySectorGradient S u i j q)).trans_eq ?_
  rw [ENNReal.ofReal_mul hC]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (q i).1 ∈ W <;> simp [hi, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]

/-- The squared slice norms of the first-order commutator are controlled by the
localized column kinetic budget on the frozen physical window. -/
theorem oneHole_residual_mask_gradient_budget_bound {Λ : Lattice} (c : Phys) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (n : ℕ),
      let S := Λ.supercell l hl
      let W := radialCoreBall S c (s3aBoxConst Λ * (2 * δ))
      let D := oneHoleSmoothFirstDerivatives S n (cellPoint S c) (δ / (l : ℝ))
      ∀ v : ColumnSpace S n,
        (∑' a : ℕ, ∑ σ : Fin 2,
          ‖∑ i, ∑ j, mult S (D.d i j) (hardySectorGradient S (columnSlice v a σ) i j)‖ₑ ^ 2) ≤
            ENNReal.ofReal C * columnKineticBudget S W v := by
  obtain ⟨C, hC, h⟩ := oneHole_residual_mask_gradient_local_bound c hδ
  refine ⟨C, hC, ?_⟩
  intro l hl n S W D v
  unfold columnKineticBudget
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ =>
    sector_gradient_contraction_le D.d hC (h l hl n) (columnSlice v k σ)

end ThermalCrystals.Ground
