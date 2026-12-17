import ThermalCrystals.OperatorLayerSorting
import ThermalCrystals.OperatorLayerMajorization
import ThermalCrystals.OperatorLayerOrder

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.OperatorLayerEntropy
open DensityMatrix OperatorLayerSorting OperatorLayerMajorization OperatorLayerOrder

lemma fdEntropy_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : 0 ≤ fdEntropy t := by
  rw [fdEntropy_eq_two_mul_binEntropy]
  exact mul_nonneg (by norm_num) (Real.binEntropy_nonneg (by linarith) (by linarith))

lemma occupationEntropy_zero : occupationEntropy 0 = 0 := by
  simp [occupationEntropy, fdEntropy, Real.negMulLog]

/-- Scalar Gibbs domination at any positive inverse temperature. -/
lemma entropy_le_gibbs {δ t : ℝ} (hδ : 0 < δ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (a : ℝ) :
    fdEntropy t ≤ δ * (a * t) + 2 * Real.exp (-(δ * a)) := by
  have h := fd_gibbs hδ ⟨ht0, ht2⟩ 0 a
  rw [fd_gibbs_value hδ] at h
  simp only [sub_zero] at h
  have hh : fdEntropy t ≤ δ * (a * t) + 2 * Real.log (1 + Real.exp (-(δ * a))) := by
    have hm := mul_le_mul_of_nonneg_left h hδ.le
    field_simp at hm
    nlinarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(δ * a)) by positivity)
  linarith

/-- The Gibbs/heat majorant is summable in an increasing complete free-mode ordering. -/
theorem sorted_entropy_summable (γ : DensityMatrix) (L : Lattice) {κ : Fin 3 → ℝ}
    (hκ : κ ∈ BZ) (hT : γ.FiniteKinetic L κ) (hn : Antitone γ.n) :
    Summable (fun i => occupationEntropy (γ.n i)) := by
  obtain ⟨e, he⟩ := exists_monotone_kin_equiv L hκ
  obtain ⟨hKS, _⟩ := kyFan_bound γ L κ hT hn e he
  obtain ⟨_, hheat⟩ := tsum_exp_neg_kin_le L (by norm_num : (0 : ℝ) < 1)
  have hs : Summable (fun i => L.kin κ (e i) * γ.n i + 2 * Real.exp (-(1 * L.kin κ (e i)))) :=
    hKS.add (((e.summable_iff (f := fun m => Real.exp (-(1 * L.kin κ m)))).mpr (hheat κ hκ).1).mul_left 2)
  apply Summable.of_norm_bounded hs
  intro i
  rw [occupationEntropy, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (fdEntropy_nonneg (γ.occ_nonneg i) (γ.occ_le_two i))]
  simpa only [one_mul] using entropy_le_gibbs (by norm_num : (0 : ℝ) < 1)
    (γ.occ_nonneg i) (γ.occ_le_two i) (L.kin κ (e i))

/-- Finite kinetic energy implies finite trace entropy for every spectral presentation.
The support-sorting transfer uses s(0)=0 and preserves the actual operator. -/
theorem entropy_summable (γ : DensityMatrix) (L : Lattice) {κ : Fin 3 → ℝ}
    (hκ : κ ∈ BZ) (hT : γ.FiniteKinetic L κ) :
    Summable (fun i => occupationEntropy (γ.n i)) := by
  obtain ⟨η, hn, hop, hsum⟩ := exists_sorted_matrix_with_sums γ
  have hTη : η.FiniteKinetic L κ := by
    unfold FiniteKinetic
    rw [kineticENN_eq_of_operator_eq hop L κ]
    exact hT
  exact (hsum occupationEntropy occupationEntropy_zero).1.mp
    (sorted_entropy_summable η L hκ hTη hn)

/-- Uniform Gibbs coercivity constant for the positive entropy, in a sorted presentation. -/
theorem sorted_entropy_bound (L : Lattice) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ κ ∈ BZ, ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ,
      Antitone γ.n →
      (∑' i, fdEntropy (γ.n i)) ≤ δ * γ.kineticEnergy L κ hT + C := by
  obtain ⟨C, hheat⟩ := tsum_exp_neg_kin_le L hδ
  refine ⟨2 * C, ?_⟩
  intro κ hκ γ hT hn
  obtain ⟨e, he⟩ := exists_monotone_kin_equiv L hκ
  obtain ⟨hKS, hKB⟩ := kyFan_bound γ L κ hT hn e he
  have hE : Summable (fun i => Real.exp (-(δ * L.kin κ (e i)))) :=
    (e.summable_iff (f := fun m => Real.exp (-(δ * L.kin κ m)))).mpr (hheat κ hκ).1
  have hS : Summable (fun i => fdEntropy (γ.n i)) := by
    simpa only [occupationEntropy, neg_neg] using (sorted_entropy_summable γ L hκ hT hn).neg
  calc
    _ ≤ ∑' i, (δ * (L.kin κ (e i) * γ.n i) + 2 * Real.exp (-(δ * L.kin κ (e i)))) :=
      hS.tsum_le_tsum (fun i => entropy_le_gibbs hδ (γ.occ_nonneg i) (γ.occ_le_two i) _)
        ((hKS.mul_left δ).add (hE.mul_left 2))
    _ = δ * (∑' i, L.kin κ (e i) * γ.n i) + 2 * (∑' m, Real.exp (-(δ * L.kin κ m))) := by
      rw [(hKS.mul_left δ).tsum_add (hE.mul_left 2), tsum_mul_left, tsum_mul_left,
        e.tsum_eq (fun m => Real.exp (-(δ * L.kin κ m)))]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hKB hδ.le)
      (mul_le_mul_of_nonneg_left (hheat κ hκ).2 (by norm_num))

/-- Uniform entropy bound for all density matrices of finite kinetic energy. -/
theorem entropy_bound (L : Lattice) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ κ, ∀ hκ : κ ∈ BZ, ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ,
      -(γ.entropy (entropy_summable γ L hκ hT)) ≤ δ * γ.kineticEnergy L κ hT + C := by
  obtain ⟨C, hc⟩ := sorted_entropy_bound L hδ
  refine ⟨C, ?_⟩
  intro κ hκ γ hT
  obtain ⟨η, hn, hop, hsum⟩ := exists_sorted_matrix_with_sums γ
  have hTη : η.FiniteKinetic L κ := by
    unfold FiniteKinetic
    rw [kineticENN_eq_of_operator_eq hop L κ]
    exact hT
  have hsumS := (hsum occupationEntropy occupationEntropy_zero).2
  have hkin : η.kineticEnergy L κ hTη = γ.kineticEnergy L κ hT :=
    congrArg ENNReal.toReal (kineticENN_eq_of_operator_eq hop L κ)
  have hb := hc κ hκ η hTη hn
  rw [← hkin]
  change -(∑' i, occupationEntropy (γ.n i)) ≤ _
  rw [← hsumS]
  simpa only [occupationEntropy, tsum_neg, neg_neg] using hb

/-- A1 free-energy coercivity with an arbitrary positive kinetic loss δ and β>0.
The constant depends only on the lattice, δ and β, uniformly in the fibre. -/
theorem freeEnergy_coercive (L : Lattice) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    ∃ C : ℝ, ∀ κ, ∀ hκ : κ ∈ BZ, ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ,
      (1 - δ / β) * γ.kineticEnergy L κ hT - C ≤
        γ.freeEnergy L κ β hT (entropy_summable γ L hκ hT) := by
  obtain ⟨C, hc⟩ := entropy_bound L hδ
  refine ⟨β⁻¹ * C, ?_⟩
  intro κ hκ γ hT
  have h := mul_le_mul_of_nonneg_left (hc κ hκ γ hT) (inv_nonneg.mpr hβ.le)
  unfold freeEnergy
  rw [div_eq_mul_inv]
  nlinarith

end ThermalCrystals.OperatorLayerEntropy
