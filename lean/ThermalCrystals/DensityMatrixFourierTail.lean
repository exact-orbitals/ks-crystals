module

public import ThermalCrystals.DensityMatrixCompression
public import ThermalCrystals.DensityMatrixMajorization
public import ThermalCrystals.OneModeDensityMatrix

/-! The mass of a density matrix in high Fourier modes is small, uniformly for bounded kinetic
energy. -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.OperatorLayerFourierTail
open DensityMatrix OperatorLayerCompression OperatorLayerMajorization OneModeDensityMatrix
local notation "H" => Lp ℂ 2 μcell
local notation "BOp" => H →L[ℂ] H
local instance fourierTailOperatorNormedGroup : NormedAddCommGroup BOp := ContinuousLinearMap.toNormedAddCommGroup
local instance fourierTailOperatorNormedSpace : NormedSpace ℂ BOp := ContinuousLinearMap.toNormedSpace

lemma fourier_vector (L : Lattice) (κ : Fin 3 → ℝ) (i : ℕ) :
    (oneMode L κ 0).vector i = (UnitAddTorus.mFourierBasis (d := Fin 3)) (freeEnum i) := by
  rw [UnitAddTorus.coe_mFourierBasis]
  apply Lp.ext
  exact ((oneMode L κ 0).memL2 i).coeFn_toLp.trans
    (UnitAddTorus.coeFn_mFourierLp 2 (freeEnum i)).symm

lemma projection_idempotent (δ : DensityMatrix) (N : ℕ) (u : H) :
    δ.spectralProjection N (δ.spectralProjection N u) = δ.spectralProjection N u := by
  rw [δ.spectralProjection_apply N u, map_sum]
  simp only [map_smul, δ.spectralProjection_vector]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ite_eq_left (Finset.mem_range.mp hi)]

lemma projection_quadratic (δ : DensityMatrix) (N : ℕ) (u : H) :
    (inner ℂ u (δ.spectralProjection N u)).re = ‖δ.spectralProjection N u‖ ^ 2 := by
  have he := δ.spectralProjection_symmetric N u (δ.spectralProjection N u)
  rw [projection_idempotent] at he
  have hh := congrArg Complex.re he
  have ht : (inner ℂ (δ.spectralProjection N u) (δ.spectralProjection N u)).re =
      ‖δ.spectralProjection N u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact hh.symm.trans ht

lemma defectMass_eq_trace_sub (γ δ : DensityMatrix) (N : ℕ) :
    defectMass γ δ N = γ.trace - (γ.traceFunctional (δ.spectralProjection N)).re := by
  let P := δ.spectralProjection N
  have hquad (u : H) : (inner ℂ u (P u)).re = ‖P u‖ ^ 2 := projection_quadratic δ N u
  have hsC : Summable (fun i => (γ.n i : ℂ) * inner ℂ (γ.vector i) (P (γ.vector i))) :=
    γ.functional_summable.map (ContinuousLinearMap.apply ℂ ℂ P) (ContinuousLinearMap.apply ℂ ℂ P).continuous
  have he := Complex.reCLM.map_tsum hsC
  have hsR : Summable (fun i => γ.n i * ‖P (γ.vector i)‖ ^ 2) := by
    have h := hsC.map Complex.reCLM Complex.reCLM.continuous
    change Summable (fun i => ((γ.n i : ℂ) * inner ℂ (γ.vector i) (P (γ.vector i))).re) at h
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hquad] using h
  change (∑' i, (γ.n i : ℂ) * inner ℂ (γ.vector i) (P (γ.vector i))).re =
    ∑' i, ((γ.n i : ℂ) * inner ℂ (γ.vector i) (P (γ.vector i))).re at he
  rw [γ.traceFunctional_apply]
  change defectMass γ δ N = γ.trace - (∑' i, (γ.n i : ℂ) * inner ℂ (γ.vector i) (P (γ.vector i))).re
  rw [he]
  change (∑' i, γ.n i * ‖γ.vector i - P (γ.vector i)‖ ^ 2) =
    (∑' i, γ.n i) - ∑' i, ((γ.n i : ℂ) * inner ℂ (γ.vector i) (P (γ.vector i))).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hquad]
  rw [← γ.trace_summable.tsum_sub hsR]
  apply tsum_congr
  intro i
  rw [projection_defect_sq, γ.vector_norm, one_pow, ← projection_norm_sq]
  ring

/-- The mass omitted by the first `N` plane waves is the sum of the occupations of the other plane
waves. -/
theorem fourier_defectMass (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ) (N : ℕ) :
    defectMass γ (oneMode L κ 0) N = ∑' i, γ.modeOccupation (freeEnum (i + N)) := by
  rw [defectMass_eq_trace_sub]
  have hP : (γ.traceFunctional ((oneMode L κ 0).spectralProjection N)).re =
      ∑ i ∈ Finset.range N, γ.modeOccupation (freeEnum i) := by
    simp only [spectralProjection, map_sum]
    change Complex.reCLM (∑ i ∈ Finset.range N, γ.traceFunctional (rankOne ℂ ((oneMode L κ 0).vector i) ((oneMode L κ 0).vector i))) = _
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [fourier_vector]
    rfl
  rw [hP]
  have hs : Summable (fun i => γ.modeOccupation (freeEnum i)) :=
    (freeEnum.summable_iff (f := γ.modeOccupation)).mpr (mode_trace_summable γ)
  have hh := hs.sum_add_tsum_nat_add N
  rw [freeEnum.tsum_eq γ.modeOccupation, mode_trace] at hh
  linarith

/-- A finite Fourier cutoff contains every kinetic mode below a prescribed threshold. -/
lemma exists_fourier_cutoff (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {R : ℝ} (hR : 0 ≤ R) : ∃ N : ℕ, ∀ i : ℕ, R ≤ L.kin κ (freeEnum (i + N)) := by
  classical
  obtain ⟨C, hc⟩ := card_kin_le L
  have hf := (hc κ hκ R hR).1
  let S := hf.toFinset
  let N := S.sup (fun m => freeEnum.symm m) + 1
  refine ⟨N, ?_⟩
  intro i
  by_contra h
  have hm : freeEnum (i + N) ∈ S := by
    exact hf.mem_toFinset.mpr (le_of_lt (lt_of_not_ge h))
  have hh : freeEnum.symm (freeEnum (i + N)) ≤ S.sup (fun m => freeEnum.symm m) :=
    Finset.le_sup (f := fun m => freeEnum.symm m) hm
  rw [freeEnum.symm_apply_apply] at hh
  dsimp [N] at hh
  omega

/-- Markov's inequality: if all omitted plane waves have kinetic energy at least `R`, then `R`
times the omitted mass is at most the kinetic energy. -/
theorem fourier_defectMass_le (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ)
    (hT : γ.FiniteKinetic L κ) {R : ℝ} (N : ℕ)
    (hN : ∀ i : ℕ, R ≤ L.kin κ (freeEnum (i + N))) :
    R * defectMass γ (oneMode L κ 0) N ≤ γ.kineticEnergy L κ hT := by
  have hd : Summable (fun i => γ.modeOccupation (freeEnum i)) :=
    (freeEnum.summable_iff (f := γ.modeOccupation)).mpr (mode_trace_summable γ)
  have hk : Summable (fun i => L.kin κ (freeEnum i) * γ.modeOccupation (freeEnum i)) :=
    (freeEnum.summable_iff (f := fun m => L.kin κ m * γ.modeOccupation m)).mpr (kinetic_modes_summable γ L κ hT)
  have hdt := (summable_nat_add_iff N).2 hd
  have hkt := (summable_nat_add_iff N).2 hk
  have hb : (∑' i, L.kin κ (freeEnum (i + N)) * γ.modeOccupation (freeEnum (i + N))) ≤
      γ.kineticEnergy L κ hT := by
    have hh := hk.sum_add_tsum_nat_add N
    rw [freeEnum.tsum_eq (fun m => L.kin κ m * γ.modeOccupation m), ← kineticEnergy_eq_modes γ L κ hT] at hh
    have hp : 0 ≤ ∑ i ∈ Finset.range N, L.kin κ (freeEnum i) * γ.modeOccupation (freeEnum i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (kin_nonneg L κ _) (γ.modeOccupation_nonneg _))
    linarith
  rw [fourier_defectMass, ← tsum_mul_left]
  exact ((hdt.mul_left R).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_right (hN i) (γ.modeOccupation_nonneg _)) hkt).trans hb

/-- The mass outside finitely many plane waves is small, uniformly over density matrices of
kinetic energy at most `K`. -/
theorem uniform_fourier_defectMass (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ,
    ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ,
      γ.kineticEnergy L κ hT ≤ K → defectMass γ (oneMode L κ 0) N < ε := by
  let R := (|K| + 1) / ε
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨N, hN⟩ := exists_fourier_cutoff L hκ hR.le
  refine ⟨N, ?_⟩
  intro γ hT hTH
  have hb := (fourier_defectMass_le γ L κ hT N hN).trans hTH
  have hh : K < R * ε := by
    dsimp [R]
    rw [div_mul_cancel₀ _ hε.ne']
    linarith [le_abs_self K]
  exact (mul_lt_mul_iff_right₀ hR).mp (hb.trans_lt hh)

end ThermalCrystals.OperatorLayerFourierTail
