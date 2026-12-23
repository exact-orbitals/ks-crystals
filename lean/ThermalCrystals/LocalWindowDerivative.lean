module

public import ThermalCrystals.LocalBumpCellWindow

/-! The derivative of a periodization is the periodization of the derivative. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ContDiff
namespace ThermalCrystals.Crowding
private theorem lifted (S : Lattice) (f : Phys → ℝ) (x : Phys) :
    S.lift (periodizedSmear S f) x = ∑' m : FourierMode, f (x + greenLatticeVector S m) := by
  change periodizedSmear S f (toCell (toCoord S x)) = _
  rw [periodizedSmear_toCell]
  apply tsum_congr
  intro m
  apply congrArg f
  rw [show ∀ p q : Fin 3 → ℝ, fromCoord S (p+q) = fromCoord S p + fromCoord S q from
    fun p q => by simp only [fromCoord,Matrix.mulVec_add,WithLp.toLp_add],fromCoord_toCoord]
  rfl

/-- For a differentiable function with compact support, directional derivatives commute with
periodization. -/
theorem window_periodized_derivative (S : Lattice) {f : Phys → ℝ}
    (hf : Differentiable ℝ f) (hc : HasCompactSupport f) (x v : Phys) :
    fderiv ℝ (S.lift (periodizedSmear S f)) x v =
      S.lift (periodizedSmear S (fun p => fderiv ℝ f p v)) x := by
  classical
  obtain ⟨C,hC⟩ := hc.isBounded.subset_closedBall (0:Phys)
  let F := (finite_short_greenVectors S (C+‖x‖+1)).toFinset
  have away (m : FourierMode) (hm : m ∉ F) {z : Phys} (hz : z ∈ ball x 1) :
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
  let g (m : FourierMode) (z : Phys) := f (z + greenLatticeVector S m)
  have near : S.lift (periodizedSmear S f) =ᶠ[𝓝 x] fun z => ∑ m ∈ F, g m z := by
    filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with z hz
    rw [lifted]
    exact tsum_eq_sum fun m hm => by_contra fun h => away m hm hz (subset_tsupport _ h)
  have deriv (m) : HasFDerivAt (g m) (fderiv ℝ f (x+greenLatticeVector S m)) x := by
    simpa [g,Function.comp_def] using (hf _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (greenLatticeVector S m))
  rw [near.fderiv_eq,(HasFDerivAt.fun_sum (u:=F) (fun m _ => deriv m)).fderiv,lifted,
    tsum_eq_sum (s:=F),sum_apply]
  intro m hm
  rw [fderiv_of_notMem_tsupport ℝ (away m hm (mem_ball_self (by norm_num : (0:ℝ)<1)))]
  rfl

end ThermalCrystals.Crowding
