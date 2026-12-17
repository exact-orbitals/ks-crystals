import ThermalCrystals.PassageDensity
import ThermalCrystals.OperatorLayerEntropy
import ThermalCrystals.Uniqueness.Competitor

/-! Fixed-fibre Gibbs comparison for the actual Fermi–Dirac density matrix
and an injective finite-kinetic trial. -/

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.GridGibbs
open ThermalCrystals.Uniqueness

private theorem total (γ : DensityMatrix) (hi : Function.Injective γ.operator) :
    (Submodule.span ℂ (range γ.vector))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  apply hi
  rw [map_zero,γ.operator_apply]
  have h (i) : inner ℂ (γ.vector i) f = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (mem_range_self i))
  simp [h]

private def trialBasis (γ : DensityMatrix) (hi : Function.Injective γ.operator) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 μcell) :=
  HilbertBasis.mkOfOrthogonalEqBot γ.orthonormal_vector (total γ hi)

private lemma trial_ae (γ : DensityMatrix) (hi : Function.Injective γ.operator) (j : ℕ) :
    ((trialBasis γ hi) j : Cell → ℂ) =ᵐ[μcell] γ.φ j := by
  simpa [trialBasis,DensityMatrix.vector] using (γ.memL2 j).coeFn_toLp

private theorem kinetic_rows (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (γ : DensityMatrix) (hT : γ.FiniteKinetic L κ) :
    (∀ j, γ.n j ≠ 0 → MemH1 (γ.φ j)) ∧
      HasSum (fun j => γ.n j * (kinForm L κ (γ.φ j) (γ.φ j)).re) (γ.kineticEnergy L κ hT) := by
  let F (q : ℕ × (Fin 3 → ℤ)) := γ.n q.1 * L.kin κ q.2 * ‖coeff (γ.φ q.1) q.2‖^2
  have hF0 (q) : 0 ≤ F q := mul_nonneg (mul_nonneg (γ.occ_nonneg _) (kin_nonneg ..)) (sq_nonneg _)
  have hF : Summable F := OperatorLayerMajorization.summable_of_ofReal_tsum_lt_top hF0 hT
  obtain ⟨hrows,htot⟩ := (summable_prod_of_nonneg hF0).mp hF
  have hrow (j) (hj : γ.n j ≠ 0) : Summable (fun m => L.kin κ m * ‖coeff (γ.φ j) m‖^2) := by
    have hs := (hrows j).mul_left (γ.n j)⁻¹
    apply hs.congr
    intro m
    dsimp [F]
    field_simp
  have hH (j) (hj : γ.n j ≠ 0) : MemH1 (γ.φ j) := by
    refine ⟨γ.memL2 j,?_⟩
    let c := kinCoercConst L
    have hc : 0 < c := kinCoercConst_pos L
    have h := ((hrow j hj).add ((parseval (γ.memL2 j)).summable.mul_left (7*c))).div_const c
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ h
    intro m
    apply (le_div_iff₀ hc).mpr
    have hk := kin_ge_of_mem_BZ L hκ m
    change c * (∑ i : Fin 3, (m i : ℝ)^2) - 6*c ≤ L.kin κ m at hk
    nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg ‖coeff (γ.φ j) m‖)]
  refine ⟨hH,?_⟩
  have ht : γ.kineticEnergy L κ hT = ∑' q, F q := by
    unfold DensityMatrix.kineticEnergy DensityMatrix.kineticENN
    rw [← ENNReal.ofReal_tsum_of_nonneg hF0 hF,ENNReal.toReal_ofReal (tsum_nonneg hF0)]
  rw [ht,hF.tsum_prod]
  apply htot.hasSum.congr_fun
  intro j
  by_cases hj : γ.n j = 0
  · simp [F,hj]
  · simp only [F,mul_assoc,tsum_mul_left]
    rw [(hasSum_kinetic_norm_sq L κ (hH j hj)).tsum_eq]

private theorem potential_rows (v : Cell → ℝ) (hv : AEStronglyMeasurable v μcell)
    (γ : DensityMatrix) (hV : Integrable (fun x => |v x| * γ.density x) μcell) :
    (∀ j, γ.n j ≠ 0 → Integrable (fun x => |v x| * ‖γ.φ j x‖^2) μcell) ∧
      HasSum (fun j => γ.n j * ∫ x, v x * ‖γ.φ j x‖^2 ∂μcell) (∫ x, v x * γ.density x ∂μcell) := by
  let b (j : ℕ) (x : Cell) := |v x| * (γ.n j * ‖γ.φ j x‖^2)
  have hb0 (j x) : 0 ≤ b j x := mul_nonneg (abs_nonneg _) (mul_nonneg (γ.occ_nonneg _) (sq_nonneg _))
  have hs : ∀ᵐ x ∂μcell, HasSum (fun j => b j x) (|v x| * γ.density x) := by
    filter_upwards [γ.density_series_summable_ae] with x hx
    rw [γ.density_eq_tsum]
    exact hx.hasSum.mul_left _
  have hb (j) : Integrable (b j) μcell := by
    apply hV.mono' (hv.norm.mul (aestronglyMeasurable_const.mul ((γ.memL2 j).aestronglyMeasurable.norm.pow 2)))
    filter_upwards [hs] with x hx
    change ‖b j x‖ ≤ _
    rw [Real.norm_of_nonneg (hb0 j x),←hx.tsum_eq]
    exact hx.summable.le_tsum j (fun k _ => hb0 k x)
  refine ⟨?_,?_⟩
  · intro j hj
    refine ((hb j).const_mul (γ.n j)⁻¹).congr (.of_forall fun x => ?_)
    change (γ.n j)⁻¹ * b j x = _
    dsimp [b]
    field_simp
  · have h := hasSum_integral_of_dominated_convergence (μ := μcell)
        (F := fun j x => γ.n j * (v x * ‖γ.φ j x‖^2)) (f := fun x => v x * γ.density x) b
    simp only [integral_const_mul] at h
    apply h
    · exact fun j => aestronglyMeasurable_const.mul (hv.mul ((γ.memL2 j).aestronglyMeasurable.norm.pow 2))
    · intro j
      filter_upwards with x
      simp [b,Real.norm_eq_abs,abs_of_nonneg (γ.occ_nonneg j),mul_left_comm]
    · exact hs.mono (fun x hx => hx.summable)
    · exact hV.congr (hs.mono fun x hx => hx.tsum_eq.symm)
    · filter_upwards [γ.density_series_summable_ae] with x hx
      rw [γ.density_eq_tsum]
      exact (hx.hasSum.mul_left (v x)).congr_fun (fun j => by ring)

private theorem form_rows (L : Lattice) {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hκ : κ ∈ BZ) (hv : AEStronglyMeasurable v μcell)
    (γ : DensityMatrix) (hT : γ.FiniteKinetic L κ)
    (hV : Integrable (fun x => |v x| * γ.density x) μcell) :
    (∀ j, γ.n j ≠ 0 → FormDom v (γ.φ j)) ∧
    HasSum (fun j => γ.n j * (form L v κ (γ.φ j) (γ.φ j)).re)
      (γ.kineticEnergy L κ hT + ∫ x, v x * γ.density x ∂μcell) := by
  obtain ⟨hH,hK⟩ := kinetic_rows L hκ γ hT
  obtain ⟨hI,hP⟩ := potential_rows v hv γ hV
  have hd (j) (hj : γ.n j ≠ 0) : FormDom v (γ.φ j) := ⟨hH j hj,hI j hj⟩
  refine ⟨hd,(hK.add hP).congr_fun (fun j => ?_)⟩
  by_cases hj : γ.n j = 0
  · simp [hj]
  · rw [(form_self_re L v κ hv (hd j hj)).2]
    exact mul_add ..

/-- The genuine zero-chemical-potential FD state minimizes the fixed-fibre
free energy with the original potential. The lower form bound is used only
inside the Gibbs inequality, and drops out of the result. -/
theorem fd_freeEnergy_potential_le (L : Lattice) {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hκ : κ ∈ BZ) (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    {β : ℝ} (hβ : 0 < β) (hs : Summable fun i => fd β 0 (E.ε i))
    (γ : DensityMatrix) (hi : Function.Injective γ.operator)
    (hδ : (Passage.fdMatrix β 0 E hs).FiniteKinetic L κ) (hγ : γ.FiniteKinetic L κ)
    (hVδ : Integrable (fun x => |v x| * (Passage.fdMatrix β 0 E hs).density x) μcell)
    (hVγ : Integrable (fun x => |v x| * γ.density x) μcell) (C : ℝ)
    (hbound : ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re) :
    let δ := Passage.fdMatrix β 0 E hs
    δ.freeEnergy L κ β hδ (OperatorLayerEntropy.entropy_summable δ L hκ hδ)
        + (∫ x, v x * δ.density x ∂μcell) ≤
      γ.freeEnergy L κ β hγ (OperatorLayerEntropy.entropy_summable γ L hκ hγ)
        + (∫ x, v x * γ.density x ∂μcell) := by
  intro δ
  have hS (a : DensityMatrix) (hT : a.FiniteKinetic L κ) :
      HasSum (fun i => fdEntropy (a.n i)) (-a.entropy (OperatorLayerEntropy.entropy_summable a L hκ hT)) := by
    simpa only [DensityMatrix.entropy,DensityMatrix.occupationEntropy,neg_neg] using
      (OperatorLayerEntropy.entropy_summable a L hκ hT).hasSum.neg
  obtain ⟨hdom,hform⟩ := form_rows L hκ hv γ hγ hVγ
  let c := trialBasis γ hi
  have hD j (hj : γ.n j ≠ 0) : FormDom v (c j) :=
    MeasurableEigen.formDom_congr_ae (trial_ae γ hi j).symm (hdom j hj)
  have hQ : HasSum (fun j => γ.n j * (form L v κ (c j) (c j)).re)
      (γ.kineticEnergy L κ hγ + ∫ x, v x * γ.density x ∂μcell) := by
    exact hform.congr_fun (fun j => by rw [MeasurableEigen.form_congr_ae L v κ (trial_ae γ hi j) (trial_ae γ hi j)])
  have he (i) : (form L v κ (E.φ i) (E.φ i)).re = E.ε i := by
    rw [(E.eigen i).2 _ (E.eigen i).1,E.orthonormal]
    simp
  have hE : HasSum (fun i => E.ε i * fd β 0 (E.ε i))
      (δ.kineticEnergy L κ hδ + ∫ x, v x * δ.density x ∂μcell) :=
    (form_rows L hκ hv δ hδ hVδ).2.congr_fun (fun j => by
      change _ = fd β 0 (E.ε j) * (form L v κ (E.φ j) (E.φ j)).re
      rw [he,mul_comm])
  have hG := hE.sub ((hS δ hδ).div_const β)
  have hocc (j) : δ.n j = fd β 0 (E.ε j) := rfl
  simp only [hocc] at hG
  have h := canonical_basis_gibbs_le hv E c hβ C 0 hbound γ.n
    (fun j => ⟨γ.occ_nonneg j,γ.occ_le_two j⟩) γ.trace_summable hD hQ.summable
    (hS γ hγ).summable (by simpa only [sub_zero] using hG.summable)
  simp only [sub_zero,zero_mul] at h
  rw [hG.tsum_eq,hQ.tsum_eq,(hS γ hγ).tsum_eq] at h
  unfold DensityMatrix.freeEnergy
  simp only [div_eq_inv_mul] at h
  linarith

/-- The physical form pairing summed over all occupied orbitals. -/
theorem occupied_form_rows (L : Lattice) {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hκ : κ ∈ BZ) (hv : AEStronglyMeasurable v μcell)
    (γ : DensityMatrix) (hT : γ.FiniteKinetic L κ)
    (hV : Integrable (fun x => |v x| * γ.density x) μcell) :
    (∀ j, γ.n j ≠ 0 → FormDom v (γ.φ j)) ∧
    HasSum (fun j => γ.n j * (form L v κ (γ.φ j) (γ.φ j)).re)
      (γ.kineticEnergy L κ hT + ∫ x, v x * γ.density x ∂μcell) :=
  form_rows L hκ hv γ hT hV

end ThermalCrystals.GridGibbs
