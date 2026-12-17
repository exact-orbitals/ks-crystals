import ThermalCrystals.LocalBlobCellWindow

/-! # Physical differentiation of compact supercell periodizations -/
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ContDiff
namespace ThermalCrystals.BlobBudget
private abbrev Z₃ := Fin 3 → ℤ

private theorem lifted (S : Lattice) (f : Phys → ℝ) (x : Phys) :
    S.lift (periodizedSmear S f) x = ∑' m : Z₃, f (x + greenLatticeVector S m) := by
  change periodizedSmear S f (toCell (toCoord S x)) = _
  rw [periodizedSmear_toCell]
  apply tsum_congr
  intro m
  apply congrArg f
  rw [show ∀ p q : Fin 3 → ℝ, fromCoord S (p+q) = fromCoord S p + fromCoord S q from
    fun p q => by simp only [fromCoord,Matrix.mulVec_add,WithLp.toLp_add],fromCoord_toCoord]
  rfl

private theorem finite_images (S : Lattice) (b : ℝ) :
    {m : Z₃ | ‖greenLatticeVector S m‖ ≤ b}.Finite := by
  let e : (Fin 3 → ℝ) ≃ₜ Phys := {
    toFun := fromCoord S, invFun := toCoord S
    left_inv := toCoord_fromCoord S, right_inv := fromCoord_toCoord S
    continuous_toFun := continuous_fromCoord S
    continuous_invFun := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous }
  have emb : IsClosedEmbedding (fun m : Z₃ => fun i => (m i : ℝ)) :=
    IsClosedEmbedding.piMap fun _ => Real.isClosedEmbedding_intCast
  have closed : IsClosedEmbedding (greenLatticeVector S) := e.isClosedEmbedding.comp emb
  simpa only [Set.preimage,mem_closedBall,dist_zero_right] using
    (closed.isProperMap.isCompact_preimage (isCompact_closedBall (0:Phys) b)).finite_of_discrete

/-- The physical directional derivative of the periodized orbital equals the
periodization of its Euclidean derivative at every point and in every direction. -/
theorem window_periodized_derivative (S : Lattice) {f : Phys → ℝ}
    (hf : Differentiable ℝ f) (hc : HasCompactSupport f) (x v : Phys) :
    fderiv ℝ (S.lift (periodizedSmear S f)) x v =
      S.lift (periodizedSmear S (fun p => fderiv ℝ f p v)) x := by
  classical
  obtain ⟨C,hC⟩ := hc.isBounded.subset_closedBall (0:Phys)
  let F := (finite_images S (C+‖x‖+1)).toFinset
  have away (m : Z₃) (hm : m ∉ F) {z : Phys} (hz : z ∈ ball x 1) :
      z + greenLatticeVector S m ∉ tsupport f := by
    intro mem
    apply hm
    apply (Set.Finite.mem_toFinset _).mpr
    have hn : ‖z+greenLatticeVector S m‖ ≤ C := by simpa using hC mem
    have hz' : ‖z‖ ≤ ‖x‖+1 := by
      have := norm_sub_norm_le z x
      rw [mem_ball,dist_eq_norm] at hz
      linarith
    have tr := norm_sub_le (z+greenLatticeVector S m) z
    rw [add_sub_cancel_left] at tr
    change ‖greenLatticeVector S m‖ ≤ _
    linarith
  let g (m : Z₃) (z : Phys) := f (z + greenLatticeVector S m)
  have near : S.lift (periodizedSmear S f) =ᶠ[𝓝 x] fun z => ∑ m ∈ F, g m z := by
    filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with z hz
    rw [lifted]
    exact tsum_eq_sum fun m hm => by_contra fun h => away m hm hz (subset_tsupport _ h)
  have deriv (m) : HasFDerivAt (g m) (fderiv ℝ f (x+greenLatticeVector S m)) x := by
    simpa [g,Function.comp_def] using (hf _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (greenLatticeVector S m))
  rw [near.fderiv_eq,(HasFDerivAt.fun_sum (u:=F) (fun m _ => deriv m)).fderiv,lifted,
    tsum_eq_sum (s:=F),ContinuousLinearMap.sum_apply]
  intro m hm
  rw [fderiv_of_notMem_tsupport ℝ (away m hm (mem_ball_self (by norm_num : (0:ℝ)<1)))]
  rfl

end ThermalCrystals.BlobBudget
