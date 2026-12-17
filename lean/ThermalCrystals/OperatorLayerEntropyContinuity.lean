import ThermalCrystals.OperatorLayerEntropy
import ThermalCrystals.OperatorLayerEigenvalues

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.OperatorLayerEntropyContinuity
open DensityMatrix OperatorLayerEntropy OperatorLayerEigenvalues OperatorLayerMajorization OperatorLayerOrder
local instance entropyContinuityOperatorNormedGroup : NormedAddCommGroup (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance entropyContinuityOperatorNormedSpace : NormedSpace ℂ (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

lemma sorted_entropy_tail_bound (γ : DensityMatrix) (L : Lattice) {κ : Fin 3 → ℝ}
    (hκ : κ ∈ BZ) (hT : γ.FiniteKinetic L κ) (hn : Antitone γ.n)
    (e : ℕ ≃ (Fin 3 → ℤ)) (he : Monotone (fun i => L.kin κ (e i)))
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (∑' i, fdEntropy (γ.n (i + N))) ≤ δ * γ.kineticEnergy L κ hT +
      2 * (∑' i, Real.exp (-(δ * L.kin κ (e (i + N))))) := by
  obtain ⟨hKS, hKB⟩ := kyFan_bound γ L κ hT hn e he
  obtain ⟨_, hheat⟩ := tsum_exp_neg_kin_le L hδ
  have hE : Summable (fun i => Real.exp (-(δ * L.kin κ (e i)))) :=
    (e.summable_iff (f := fun m => Real.exp (-(δ * L.kin κ m)))).mpr (hheat κ hκ).1
  have hS : Summable (fun i => fdEntropy (γ.n i)) := by
    simpa only [occupationEntropy, neg_neg] using (sorted_entropy_summable γ L hκ hT hn).neg
  have hKtail : (∑' i, L.kin κ (e (i + N)) * γ.n (i + N)) ≤ γ.kineticEnergy L κ hT := by
    have hsplit := hKS.sum_add_tsum_nat_add N
    have hpre : 0 ≤ ∑ i ∈ Finset.range N, L.kin κ (e i) * γ.n i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (kin_nonneg L κ _) (γ.occ_nonneg i)
    linarith
  have hSt := (summable_nat_add_iff N).2 hS
  have hKt := (summable_nat_add_iff N).2 hKS
  have hEt := (summable_nat_add_iff N).2 hE
  calc
    _ ≤ ∑' i, (δ * (L.kin κ (e (i + N)) * γ.n (i + N)) +
        2 * Real.exp (-(δ * L.kin κ (e (i + N))))) :=
      hSt.tsum_le_tsum (fun i => entropy_le_gibbs hδ (γ.occ_nonneg _) (γ.occ_le_two _) _)
        ((hKt.mul_left δ).add (hEt.mul_left 2))
    _ = δ * (∑' i, L.kin κ (e (i + N)) * γ.n (i + N)) +
        2 * (∑' i, Real.exp (-(δ * L.kin κ (e (i + N))))) := by
      rw [(hKt.mul_left δ).tsum_add (hEt.mul_left 2), tsum_mul_left, tsum_mul_left]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hKtail hδ.le) le_rfl

/-- Entropy tails are uniformly small on a fixed-fibre kinetic sublevel. -/
theorem uniform_sorted_entropy_tails (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (H : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ,
    ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ,
      γ.kineticEnergy L κ hT ≤ H → Antitone γ.n →
      (∑' i, fdEntropy (γ.n (i + N))) < ε := by
  let δ : ℝ := ε / (2 * (|H| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδH : δ * H < ε / 2 := by
    have hh : H < |H| + 1 := by linarith [le_abs_self H]
    have hm := mul_lt_mul_of_pos_left hh hδ
    have he : δ * (|H| + 1) = ε / 2 := by dsimp [δ]; field_simp
    linarith
  obtain ⟨e, he⟩ := exists_monotone_kin_equiv L hκ
  have ht := tendsto_sum_nat_add (fun i => Real.exp (-(δ * L.kin κ (e i))))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε / 4) (by positivity)
  refine ⟨N, ?_⟩
  intro γ hT hTH hn
  have hb := sorted_entropy_tail_bound γ L hκ hT hn e he hδ N
  have hh := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => (Real.exp_pos _).le))] at hh
  have hTδ := mul_le_mul_of_nonneg_left hTH hδ.le
  linarith

/-- An elementary uniform-tail criterion for convergence of nonnegative real series. -/
lemma tsum_tendsto_of_uniform_tails {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hu : ∀ k, Summable (u k)) (hv : Summable v)
    (hu0 : ∀ k i, 0 ≤ u k i) (hv0 : ∀ i, 0 ≤ v i)
    (hpoint : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (v i)))
    (htails : ∀ ε > 0, ∃ N, (∀ k, (∑' i, u k (i + N)) < ε) ∧
      (∑' i, v (i + N)) < ε) :
    Tendsto (fun k => ∑' i, u k i) atTop (𝓝 (∑' i, v i)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hNu, hNv⟩ := htails (ε / 3) (by positivity)
  have hp : Tendsto (fun k => ∑ i ∈ Finset.range N, u k i) atTop
      (𝓝 (∑ i ∈ Finset.range N, v i)) := tendsto_finsetSum _ (fun i _ => hpoint i)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hp (ε / 3) (by positivity)
  refine ⟨K, ?_⟩
  intro k hk
  have hsplitu := (hu k).sum_add_tsum_nat_add N
  have hsplitv := hv.sum_add_tsum_nat_add N
  have htu : 0 ≤ ∑' i, u k (i + N) := tsum_nonneg (fun i => hu0 k _)
  have htv : 0 ≤ ∑' i, v (i + N) := tsum_nonneg (fun i => hv0 _)
  have hp' := hK k hk
  rw [Real.dist_eq, abs_lt] at hp' ⊢
  constructor <;> linarith [hNu k, hNv]

/-- Positive entropy is continuous on a kinetic sublevel for decreasing presentations. -/
theorem sorted_entropy_tendsto (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {γ : ℕ → DensityMatrix} {η : DensityMatrix}
    (hT : ∀ k, (γ k).FiniteKinetic L κ) (hTη : η.FiniteKinetic L κ)
    (hn : ∀ k, Antitone (γ k).n) (hnη : Antitone η.n) (H : ℝ)
    (hH : ∀ k, (γ k).kineticEnergy L κ (hT k) ≤ H)
    (hHη : η.kineticEnergy L κ hTη ≤ H)
    (hconv : Tendsto (fun k => (γ k).traceFunctional) atTop (𝓝 η.traceFunctional)) :
    Tendsto (fun k => ∑' i, fdEntropy ((γ k).n i)) atTop
      (𝓝 (∑' i, fdEntropy (η.n i))) := by
  have hs (ξ : DensityMatrix) (hξ : ξ.FiniteKinetic L κ) :
      Summable (fun i => fdEntropy (ξ.n i)) := by
    simpa only [occupationEntropy, neg_neg] using (entropy_summable ξ L hκ hξ).neg
  apply tsum_tendsto_of_uniform_tails (fun k => hs (γ k) (hT k)) (hs η hTη)
    (fun k i => fdEntropy_nonneg ((γ k).occ_nonneg i) ((γ k).occ_le_two i))
    (fun i => fdEntropy_nonneg (η.occ_nonneg i) (η.occ_le_two i))
    (fun i => (continuous_fdEntropy.tendsto _).comp (occupation_tendsto hn hnη hconv i))
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_sorted_entropy_tails L hκ H hε
  exact ⟨N, fun k => hN (γ k) (hT k) (hH k) (hn k), hN η hTη hHη hnη⟩

/-- A1 entropy continuity in the variational trace norm, on every fixed-fibre kinetic
sublevel, with absolute summability derived from finite kinetic energy. -/
theorem entropy_tendsto (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {γ : ℕ → DensityMatrix} {η : DensityMatrix}
    (hT : ∀ k, (γ k).FiniteKinetic L κ) (hTη : η.FiniteKinetic L κ) (H : ℝ)
    (hH : ∀ k, (γ k).kineticEnergy L κ (hT k) ≤ H)
    (hHη : η.kineticEnergy L κ hTη ≤ H)
    (hconv : Tendsto (fun k => (γ k).traceFunctional) atTop (𝓝 η.traceFunctional)) :
    Tendsto (fun k => (γ k).entropy (entropy_summable (γ k) L hκ (hT k))) atTop
      (𝓝 (η.entropy (entropy_summable η L hκ hTη))) := by
  choose γs hanti hop hsum using (fun k => OperatorLayerSorting.exists_sorted_matrix_with_sums (γ k))
  obtain ⟨ηs, hantiη, hopη, hsumη⟩ := OperatorLayerSorting.exists_sorted_matrix_with_sums η
  have hTs (k : ℕ) : (γs k).FiniteKinetic L κ := by
    unfold FiniteKinetic
    rw [kineticENN_eq_of_operator_eq (hop k) L κ]
    exact hT k
  have hTsη : ηs.FiniteKinetic L κ := by
    unfold FiniteKinetic
    rw [kineticENN_eq_of_operator_eq hopη L κ]
    exact hTη
  have hKs (k : ℕ) : (γs k).kineticEnergy L κ (hTs k) = (γ k).kineticEnergy L κ (hT k) :=
    congrArg ENNReal.toReal (kineticENN_eq_of_operator_eq (hop k) L κ)
  have hKsη : ηs.kineticEnergy L κ hTsη = η.kineticEnergy L κ hTη :=
    congrArg ENNReal.toReal (kineticENN_eq_of_operator_eq hopη L κ)
  have hFs : (fun k => (γs k).traceFunctional) = (fun k => (γ k).traceFunctional) :=
    funext (fun k => traceFunctional_eq_of_operator_eq (hop k))
  have hFsη := traceFunctional_eq_of_operator_eq hopη
  have ht := sorted_entropy_tendsto L hκ hTs hTsη hanti hantiη H
    (fun k => by rw [hKs]; exact hH k) (by rw [hKsη]; exact hHη)
    (by rw [hFs, hFsη]; exact hconv)
  have heq (k : ℕ) : -(∑' i, fdEntropy ((γs k).n i)) =
      (γ k).entropy (entropy_summable (γ k) L hκ (hT k)) := by
    rw [← tsum_neg]
    exact (hsum k occupationEntropy occupationEntropy_zero).2
  have heqη : -(∑' i, fdEntropy (ηs.n i)) =
      η.entropy (entropy_summable η L hκ hTη) := by
    rw [← tsum_neg]
    exact (hsumη occupationEntropy occupationEntropy_zero).2
  simpa only [heq, heqη] using ht.neg

/-- Entropy descends from spectral records to the represented operator. -/
theorem entropy_eq_of_operator_eq {γ η : DensityMatrix} (hop : γ.operator = η.operator)
    (hγ : Summable (fun i => occupationEntropy (γ.n i)))
    (hη : Summable (fun i => occupationEntropy (η.n i))) : γ.entropy hγ = η.entropy hη :=
  (spectral_sum_eq_of_operator_eq hop occupationEntropy occupationEntropy_zero).2

end ThermalCrystals.OperatorLayerEntropyContinuity
