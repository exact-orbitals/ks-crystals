import ThermalCrystals.GridSpectralState
import ThermalCrystals.OperatorLayerCompactness
import ThermalCrystals.OperatorLayerBounds

/-!
# Recovery of an admissible spectral record at a kinetic-bounded trace limit

This supplies the closed-image step needed in addition to the relative compactness
theorem of the operator layer.
-/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.GridMinimizer
open DensityMatrix OperatorLayerCompactness OperatorLayerCompression OperatorLayerProbes
local notation "BOp" => CellHilbert →L[ℂ] CellHilbert
local notation "D" => StrongDual ℂ BOp
local instance closureOperatorNormedGroup : NormedAddCommGroup BOp :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance closureOperatorNormedSpace : NormedSpace ℂ BOp :=
  ContinuousLinearMap.toNormedSpace

/-- The trace norm controls the operator norm, proved from rank-one tests. -/
theorem operator_distance_le (γ η : DensityMatrix) :
    ‖γ.operator - η.operator‖ ≤ ‖γ.traceFunctional - η.traceFunctional‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let w := (γ.operator - η.operator) v
  have hh := (γ.traceFunctional - η.traceFunctional).le_opNorm (rankOne ℂ v w)
  have he : (γ.traceFunctional - η.traceFunctional) (rankOne ℂ v w) = inner ℂ w w := by
    simp only [sub_apply, traceFunctional_rankOne, ← inner_sub_right]
    rfl
  rw [he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, norm_rankOne] at hh
  by_cases hw : ‖w‖ = 0
  · change ‖w‖ ≤ _
    rw [hw]
    positivity
  · have hw0 : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    change ‖w‖ ≤ _
    nlinarith

/-- Every recorded density operator is compact, including records with a missing kernel. -/
theorem density_operator_isCompact (γ : DensityMatrix) : IsCompactOperator γ.operator := by
  apply isCompactOperator_of_tendsto γ.operator_summable.hasSum
  apply Eventually.of_forall
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : CellHilbert → CellHilbert))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hc : IsCompactOperator (rankOne ℂ (γ.vector i) (γ.vector i) : BOp) := by
      rw [rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (ContinuousLinearMap.toSpanSingleton ℂ (γ.vector i))).comp_clm (innerSL ℂ (γ.vector i))
    exact (hc.smul (γ.n i : ℂ)).add ih

/-- A trace-convergent sequence has a compact positive Pauli-bounded operator limit. -/
theorem trace_limit_operator {γ : ℕ → DensityMatrix} {F : D}
    (hconv : Tendsto (fun j => (γ j).traceFunctional) atTop (𝓝 F)) :
    ∃ T : BOp, Tendsto (fun j => (γ j).operator) atTop (𝓝 T) ∧
      IsCompactOperator T ∧ T.IsPositive ∧
      (∀ f, (inner ℂ f (T f)).re ≤ 2 * ‖f‖ ^ 2) ∧
      (∀ u v, F (rankOne ℂ v u) = inner ℂ u (T v)) := by
  have hc : CauchySeq (fun j => (γ j).operator) := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hconv.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd : dist (γ m).operator (γ n).operator ≤
        dist (γ m).traceFunctional (γ n).traceFunctional := by
      simpa only [dist_eq_norm] using operator_distance_le (γ m) (γ n)
    exact hd.trans_lt (hN m hm n hn)
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hc
  have hentry (u v : CellHilbert) : Tendsto (fun j => inner ℂ u ((γ j).operator v))
      atTop (𝓝 (inner ℂ u (T v))) := by
    have hcont : Continuous (fun A : BOp => inner ℂ u (A v)) := by fun_prop
    exact hcont.continuousAt.tendsto.comp hT
  have hcap (f : CellHilbert) : (inner ℂ f (T f)).re ≤ 2 * ‖f‖ ^ 2 :=
    le_of_tendsto ((Complex.continuous_re.tendsto _).comp (hentry f f))
      (Eventually.of_forall fun j => ((γ j).operator_pauli f).2)
  have hp : T.IsPositive := by
    apply (ContinuousLinearMap.isPositive_iff_complex T).mpr
    intro f
    have him : (inner ℂ f (T f)).im = 0 := by
      exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hentry f f))
        (show Tendsto (fun j => (inner ℂ f ((γ j).operator f)).im) atTop (𝓝 0) by
          simpa only [DensityMatrix.operator_quadratic_im_zero] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    have hre : 0 ≤ (inner ℂ f (T f)).re :=
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hentry f f))
        (Eventually.of_forall fun j => ((γ j).operator_pauli f).1)
    change ((inner ℂ (T f) f).re : ℂ) = inner ℂ (T f) f ∧ 0 ≤ (inner ℂ (T f) f).re
    have hswap : inner ℂ (T f) f = conj (inner ℂ f (T f)) :=
      (inner_conj_symm (T f) f).symm
    rw [hswap]
    constructor
    · apply Complex.ext
      · rfl
      · change 0 = -(inner ℂ f (T f)).im
        rw [him, neg_zero]
    · exact hre
  refine ⟨T, hT, isCompactOperator_of_tendsto hT
    (Eventually.of_forall fun j => density_operator_isCompact (γ j)), hp, hcap, ?_⟩
  intro u v
  have hF := ((ContinuousLinearMap.apply ℂ ℂ (rankOne ℂ v u)).continuous.tendsto F).comp hconv
  change Tendsto (fun j => (γ j).traceFunctional (rankOne ℂ v u)) atTop
    (𝓝 (F (rankOne ℂ v u))) at hF
  simp only [traceFunctional_rankOne] at hF
  exact tendsto_nhds_unique hF (hentry u v)

/-- Finite orthonormal tests of a positive recorded operator are bounded by its trace. -/
theorem finite_quadratic_le_trace (γ : DensityMatrix)
    (b : HilbertBasis ℕ ℂ CellHilbert) (s : Finset ℕ) :
    ∑ j ∈ s, (inner ℂ (b j) (γ.operator (b j))).re ≤ γ.trace := by
  have hs (j : ℕ) : Summable (fun i => γ.n i * ‖inner ℂ (γ.vector i) (b j)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) _ γ.trace_summable
    intro i
    have hi : ‖inner ℂ (γ.vector i) (b j)‖ ≤ 1 := by
      simpa only [γ.vector_norm, b.orthonormal.norm_eq_one, one_mul] using
        norm_inner_le_norm (𝕜 := ℂ) (γ.vector i) (b j)
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hi) (γ.occ_nonneg i)).trans_eq (mul_one _)
  calc
    _ = ∑' i, ∑ j ∈ s, γ.n i * ‖inner ℂ (γ.vector i) (b j)‖ ^ 2 := by
      simp_rw [γ.operator_quadratic]
      exact (Summable.tsum_finsetSum (fun j _ => hs j)).symm
    _ ≤ ∑' i, γ.n i := by
      apply (summable_sum (fun j _ => hs j)).tsum_le_tsum _ γ.trace_summable
      intro i
      rw [← Finset.mul_sum]
      have hB := b.orthonormal.sum_inner_products_le (γ.vector i) (s := s)
      simp only [γ.vector_norm, one_pow] at hB
      have hh : (∑ j ∈ s, ‖inner ℂ (γ.vector i) (b j)‖ ^ 2) ≤ 1 := by
        simpa only [norm_inner_symm] using hB
      exact (mul_le_mul_of_nonneg_left hh (γ.occ_nonneg i)).trans_eq (mul_one _)
    _ = _ := rfl

/-- A norm limit has summable spectral occupations. The trace bound follows by finite
Bessel sums before taking the complete spectral sum. -/
theorem trace_limit_spectral_record {γ : ℕ → DensityMatrix} {F : D}
    (hconv : Tendsto (fun j => (γ j).traceFunctional) atTop (𝓝 F)) :
    ∃ η : DensityMatrix, ∃ T : BOp,
      Tendsto (fun j => (γ j).operator) atTop (𝓝 T) ∧ η.operator = T ∧
      (∀ u v, F (rankOne ℂ v u) = η.traceFunctional (rankOne ℂ v u)) := by
  obtain ⟨T, hT, hcompact, hpos, hcap, hentry⟩ := trace_limit_operator hconv
  obtain ⟨b, n, he, hn0, hn2⟩ := cell_positive_eigen_hilbertBasis T hcompact hpos hcap
  have hfinite (s : Finset ℕ) : ∑ i ∈ s, n i ≤ ‖F‖ := by
    have hc : Tendsto (fun j => ∑ i ∈ s, (inner ℂ (b i) ((γ j).operator (b i))).re)
        atTop (𝓝 (∑ i ∈ s, n i)) := by
      have hcont : Continuous (fun A : BOp => ∑ i ∈ s, (inner ℂ (b i) (A (b i))).re) := by
        fun_prop
      have hh := hcont.continuousAt.tendsto.comp hT
      have heq (i : ℕ) : (inner ℂ (b i) (T (b i))).re = n i := by
        rw [he i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
        simp
      convert hh using 1 <;> first | rfl | simp only [heq]
    apply le_of_tendsto_of_tendsto hc hconv.norm
    exact Eventually.of_forall fun j => by
      change (∑ i ∈ s, (inner ℂ (b i) ((γ j).operator (b i))).re) ≤ ‖(γ j).traceFunctional‖
      rw [(γ j).norm_traceFunctional]
      exact finite_quadratic_le_trace (γ j) b s
  have hns : Summable n := summable_of_sum_le hn0 hfinite
  let η := basisMatrix b n hn0 hn2 hns
  have hop : η.operator = T := basisMatrix_operator b n hn0 hn2 hns T he
  refine ⟨η, T, hT, hop, ?_⟩
  intro u v
  rw [traceFunctional_rankOne, hop]
  exact hentry u v

/-- Matrix-entry convergence already preserves a bounded kinetic sublevel. This does not
presuppose that the limiting record's trace functional is the original trace limit. -/
theorem kinetic_sublevel_of_entry_limit {γ : ℕ → DensityMatrix} {η : DensityMatrix}
    {F : D} (hconv : Tendsto (fun j => (γ j).traceFunctional) atTop (𝓝 F))
    (he : ∀ u v, F (rankOne ℂ v u) = η.traceFunctional (rankOne ℂ v u))
    (L : Lattice) (κ : Fin 3 → ℝ) (K : ℝ)
    (hT : ∀ j, (γ j).FiniteKinetic L κ)
    (hK : ∀ j, (γ j).kineticEnergy L κ (hT j) ≤ K) :
    ∃ hTη : η.FiniteKinetic L κ, η.kineticEnergy L κ hTη ≤ K := by
  let b : (Fin 3 → ℤ) → CellHilbert := UnitAddTorus.mFourierBasis (d := Fin 3)
  have hc (m : Fin 3 → ℤ) : Tendsto
      (fun j => ENNReal.ofReal (L.kin κ m * (γ j).modeOccupation m)) atTop
      (𝓝 (ENNReal.ofReal (L.kin κ m * η.modeOccupation m))) := by
    have hh := ((ContinuousLinearMap.apply ℂ ℂ (rankOne ℂ (b m) (b m))).continuous.tendsto F).comp hconv
    change Tendsto (fun j => (γ j).traceFunctional (rankOne ℂ (b m) (b m))) atTop
      (𝓝 (F (rankOne ℂ (b m) (b m)))) at hh
    rw [he (b m) (b m)] at hh
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((Complex.continuous_re.tendsto _).comp hh).const_mul (L.kin κ m))
  have hf := lintegral_liminf_le (u := (atTop : Filter ℕ))
    (μ := (Measure.count : Measure (Fin 3 → ℤ)))
    (f := fun j m => ENNReal.ofReal (L.kin κ m * (γ j).modeOccupation m))
    (fun _ => measurable_of_countable _)
  simp only [lintegral_count, (hc _).liminf_eq] at hf
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg.trans (hK 0)
  have hE (j : ℕ) : (γ j).kineticENN L κ ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal (hT j).ne]
    exact ENNReal.ofReal_le_ofReal (hK j)
  have hh : η.kineticENN L κ ≤ ENNReal.ofReal K := by
    have hi : η.kineticENN L κ ≤ liminf (fun j => (γ j).kineticENN L κ) atTop := by
      simpa only [kineticENN_eq_modes] using hf
    exact hi.trans (liminf_le_of_frequently_le (Frequently.of_forall hE))
  have hTη : η.FiniteKinetic L κ := hh.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hTη, ?_⟩
  simpa only [kineticEnergy, ENNReal.toReal_ofReal hK0] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

/-- Uniform finite Fourier compressions identify the recovered record's trace pairing
with the given trace-norm limit. No spectral representability is assumed. -/
theorem trace_limit_recovery (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (K : ℝ)
    {γ : ℕ → DensityMatrix} {F : D}
    (hT : ∀ j, (γ j).FiniteKinetic L κ)
    (hK : ∀ j, (γ j).kineticEnergy L κ (hT j) ≤ K)
    (hconv : Tendsto (fun j => (γ j).traceFunctional) atTop (𝓝 F)) :
    ∃ η : DensityMatrix, ∃ hTη : η.FiniteKinetic L κ,
      η.kineticEnergy L κ hTη ≤ K ∧ F = η.traceFunctional := by
  classical
  obtain ⟨η, T, _, _, he⟩ := trace_limit_spectral_record hconv
  obtain ⟨hTη, hKη⟩ := kinetic_sublevel_of_entry_limit hconv he L κ K hT hK
  refine ⟨η, hTη, hKη, ?_⟩
  have hc (N : ℕ) : Tendsto
      (fun j => (γ j).compressedFunctional ((oneMode L κ 0).spectralProjection N))
      atTop (𝓝 (η.compressedFunctional ((oneMode L κ 0).spectralProjection N))) := by
    let δ := oneMode L κ 0
    let Q : D → D := fun H => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      H (rankOne ℂ (δ.vector i) (δ.vector j)) • mixedFunctional (δ.vector i) (δ.vector j)
    have hQ : Continuous Q := by dsimp [Q]; fun_prop
    have hQγ (j : ℕ) : Q (γ j).traceFunctional =
        (γ j).compressedFunctional (δ.spectralProjection N) :=
      (compressedFunctional_expansion (γ j) δ N).symm
    have hQF : Q F = η.compressedFunctional (δ.spectralProjection N) := by
      rw [compressedFunctional_expansion]
      dsimp [Q]
      simp only [he]
    have hh := hQ.continuousAt.tendsto.comp hconv
    change Tendsto (fun j => Q (γ j).traceFunctional) atTop (𝓝 (Q F)) at hh
    simpa only [hQγ, hQF] using hh
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_fourier_compression L hκ K (show 0 < ε / 3 by positivity)
  have hb : ‖F - η.compressedFunctional ((oneMode L κ 0).spectralProjection N)‖ ≤ ε / 3 :=
    le_of_tendsto (hconv.sub (hc N)).norm (Eventually.of_forall fun j => (hN (γ j) (hT j) (hK j)).le)
  have hη := (hN η hTη hKη).le
  have htri := norm_sub_le_norm_sub_add_norm_sub F
    (η.compressedFunctional ((oneMode L κ 0).spectralProjection N)) η.traceFunctional
  rw [norm_sub_rev (η.compressedFunctional _) η.traceFunctional] at htri
  linarith

/-- The actual finite-kinetic spectral-state image is closed in trace norm. -/
theorem kinetic_state_image_closed (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (K : ℝ) :
    IsClosed {F : D | ∃ γ : DensityMatrix, ∃ hT : γ.FiniteKinetic L κ,
      γ.kineticEnergy L κ hT ≤ K ∧ F = γ.traceFunctional} := by
  apply IsSeqClosed.isClosed
  intro f F hf hconv
  choose γ hT hK he using hf
  have hconv' : Tendsto (fun j => (γ j).traceFunctional) atTop (𝓝 F) := by
    simpa only [← he] using hconv
  exact trace_limit_recovery L hκ K hT hK hconv'

/-- Compactness of the actual admissible image, rather than merely its closure. -/
theorem kinetic_state_image_compact (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (K : ℝ) :
    IsCompact {F : D | ∃ γ : DensityMatrix, ∃ hT : γ.FiniteKinetic L κ,
      γ.kineticEnergy L κ hT ≤ K ∧ F = γ.traceFunctional} := by
  have hc := kinetic_sublevel_compact_closure L hκ K
  rwa [(kinetic_state_image_closed L hκ K).closure_eq] at hc

end ThermalCrystals.GridMinimizer
