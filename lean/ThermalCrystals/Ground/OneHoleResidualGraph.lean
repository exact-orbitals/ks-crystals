module

public import ThermalCrystals.Ground.SobolevTraceEmbedding
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! # A bounded residual passes to the trace of the column -/

@[expose] public noncomputable section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace ThermalCrystals.Ground

/-- In a closed convex graph, strong convergence of the first coordinate and a
uniform bound on the second give a point of the graph with the same bound. -/
theorem exists_closed_graph_residual_of_tendsto {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F : Filter ι} [NeBot F] {G : Set (H × H)}
    (hConv : Convex ℝ G) (hClosed : IsClosed G) {u v : ι → H} {z : H} {C : ℝ}
    (hGraph : ∀ᶠ i in F, (u i, v i) ∈ G) (hU : Tendsto u F (𝓝 z))
    (hV : ∀ᶠ i in F, ‖v i‖ ≤ C) : ∃ w, (z, w) ∈ G ∧ ‖w‖ ≤ C := by
  let d : ι → WeakDual ℝ H := fun i => (InnerProductSpace.toDual ℝ H (v i)).toWeakDual
  have hBall : Filter.map d F ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' closedBall 0 C) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [hV] with i hi
    simpa [d, mem_closedBall, dist_zero_right] using hi
  obtain ⟨f, hf, hCluster⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C).exists_mapClusterPt hBall
  let F' := F ⊓ Filter.comap d (𝓝 f)
  have : NeBot F' := neBot_inf_comap_iff_map.mpr (by
    simpa only [ClusterPt, inf_comm] using hCluster.clusterPt)
  have hD : Tendsto d F' (𝓝 f) := tendsto_iff_comap.mpr inf_le_right
  let w := (InnerProductSpace.toDual ℝ H).symm f.toStrongDual
  have hW : ‖w‖ ≤ C := by
    change f.toStrongDual ∈ closedBall 0 C at hf
    simpa [w, mem_closedBall, dist_zero_right] using hf
  refine ⟨w, ?_, hW⟩
  by_contra hNot
  obtain ⟨L, b, hL, hb⟩ := geometric_hahn_banach_closed_point hConv hClosed hNot
  let a := (InnerProductSpace.toDual ℝ H).symm (L.comp (ContinuousLinearMap.inr ℝ H H))
  have hEval (x : H) : inner ℝ x a = L (0, x) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have h₂ : Tendsto (fun i => L (0, v i)) F' (𝓝 (L (0, w))) := by
    have hh := (WeakDual.eval_continuous (𝕜 := ℝ) a).continuousAt.tendsto.comp hD
    have hlim : f a = L (0, w) := by
      rw [← hEval]
      exact (InnerProductSpace.toDual_symm_apply (x := a) (y := f.toStrongDual)).symm
    rw [← hlim]
    apply hh.congr
    intro i
    exact hEval (v i)
  have h₁ : Tendsto (fun i => L (u i, 0)) F' (𝓝 (L (z, 0))) :=
    (L.comp (ContinuousLinearMap.inl ℝ H H)).continuous.continuousAt.tendsto.comp
      (hU.mono_left inf_le_left)
  have hLsum (x y : H) : L (x, y) = L (x, 0) + L (0, y) := by
    rw [← map_add]
    simp
  have hConvL : Tendsto (fun i => L (u i, v i)) F' (𝓝 (L (z, w))) := by
    rw [hLsum z w]
    exact (h₁.add h₂).congr fun i => (hLsum (u i) (v i)).symm
  exact (not_lt_of_ge (le_of_tendsto hConvL ((hGraph.filter_mono inf_le_left).mono fun i hi =>
    (hL _ hi).le))) hb

private theorem hardyJetIntegral_word_le {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (i : ℕ) (w : List (Fin n)) :
    hardyJetIntegral J i w ≤ hardyJetIntegral J (i + w.length) [] := by
  induction w generalizing i with
  | nil => simp
  | cons j w ih =>
    calc
      _ ≤ hardyJetIntegral J (i + 1) w := by
        rw [hardyJetIntegral]
        exact Finset.single_le_sum (fun a _ => hardyJetIntegral_nonneg J i (a :: w))
          (Finset.mem_univ j)
      _ ≤ _ := by simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] using ih (i + 1)

/-- The ambient one-hole jet controls every weak derivative through order two
in the uniform norm, with a bound depending only on degree and jet energy. -/
theorem oneHole_second_order_jet_sup_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (J : List (Fin (2 * k + 3)) → EuclideanSpace ℝ (Fin (2 * k + 3)) → H),
      IsHilbertSobolevJet (k + 4) J → ∀ w, w.length ≤ 2 →
      ∀ X, ‖hilbertRep (J w) X‖ ^ 2 ≤ C * hilbertJetNormSq J (k + 4) := by
  obtain ⟨A, hA, hEmbed⟩ := jet_embedding (2 * k + 3) (k + 2) (by omega)
  refine ⟨2 * A, by positivity, ?_⟩
  intro H _ _ _ _ _ J hJ w hw X
  let Jw := fun v => J (v ++ w)
  have hJw : IsHilbertSobolevJet (k + 2) Jw := hJ.from_component w (by omega)
  have hPoint := (hEmbed H Jw hJw).2.2 1 zero_lt_one X
  simp only [one_pow, one_mul, div_one, Jw, List.nil_append] at hPoint
  rw [hardyJetIntegral_append, hardyJetIntegral_append, List.nil_append] at hPoint
  have hTerm (i : ℕ) (hi : i + w.length ≤ k + 4) :
      hardyJetIntegral J i w ≤ hilbertJetNormSq J (k + 4) := by
    refine (hardyJetIntegral_word_le J i w).trans ?_
    unfold hilbertJetNormSq
    exact Finset.single_le_sum (fun a _ => hardyJetIntegral_nonneg J a [])
      (Finset.mem_range.mpr (by omega))
  calc
    _ ≤ A * (hardyJetIntegral J 0 w + hardyJetIntegral J (k + 2) w) := hPoint
    _ ≤ A * (hilbertJetNormSq J (k + 4) + hilbertJetNormSq J (k + 4)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hTerm 0 (by omega)) (hTerm (k + 2) (by omega))) hA
    _ = _ := by ring

end ThermalCrystals.Ground
