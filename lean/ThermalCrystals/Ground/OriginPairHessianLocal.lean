import ThermalCrystals.Ground.OriginReadLocal

/-! Match the nested-fderiv output of pairField_limit to the bare Hessian.
Interchange the centres in the physical limit and use evenness only on
the explicit free Hessian. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)

/-- Apply on the final common subsequence, to the nested derivative
convergence in TheoremJRowSplitPair:341–342. -/
theorem origin_pair_hessian (green : T.TestGreen) {φ : ℕ → ℕ} (mono : StrictMono φ)
    {H : Fin 3 → Fin 3 → ℝ}
    (h : ∀ i j, Tendsto (fun n => fderiv ℝ (fun x =>
      fderiv ℝ (S(φ n).lift (green (φ n)).value) x (EuclideanSpace.single j 1))
      (R-c) (EuclideanSpace.single i 1)) atTop (𝓝 (H i j))) :
    H = fun i => cfinalGDHessian (fun z => ‖z‖⁻¹) (c-R) i := by
  obtain ⟨A,lim,agree⟩ := cfinalGD_pairHessian_limit Λ R c T.pair.ne_centre
  have rad : cfinalGDRadial (-(R-c)) = cfinalGDRadial (R-c) := by
    ext i j
    simp only [cfinalGDRadial,Matrix.of_apply,PiLp.neg_apply,neg_mul_neg,norm_neg]
  have even : cfinalGDHessian (fun z => ‖z‖⁻¹) (R-c) =
      cfinalGDHessian (fun z => ‖z‖⁻¹) (c-R) := by
    rw [cfinalGD_coulomb_hessian (sub_ne_zero.mpr T.pair.ne_centre),
      cfinalGD_coulomb_hessian (sub_ne_zero.mpr T.pair.ne_centre.symm),
      ← neg_sub R c, norm_neg, rad]
  rw [even] at lim
  have sizes : Tendsto (fun n => T.seq.size (φ n)) atTop atTop :=
    T.seq.size_tendsto.comp mono.tendsto_atTop
  funext i j
  refine tendsto_nhds_unique (h i j) ?_
  have conv : Tendsto (fun n => A (T.seq.size (φ n)) i j) atTop
      (𝓝 (cfinalGDHessian (fun z => ‖z‖⁻¹) (c-R) i j)) :=
    ((continuous_id.matrix_elem i j).continuousAt.tendsto.comp lim).comp sizes
  refine conv.congr' ?_
  filter_upwards [sizes.eventually agree] with n hn
  exact hn (T.seq.size_pos (φ n)) (T.seq.ensemble (φ n)) (green (φ n)) i j

end ThermalCrystals.Ground.CFinalGDRetained
