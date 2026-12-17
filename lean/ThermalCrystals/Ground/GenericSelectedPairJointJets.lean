import ThermalCrystals.Ground.GenericSelectedPairDerivativeBounds

/-! # Physical x and joint jets of the pair and its x increment -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private affine_jet_bound from ThermalCrystals.Ground.GenericSelectedPairDerivativeBounds
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

private theorem affine_pair_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Phys} (op : IsOpen U) {f : Phys → ℝ} (sm : ContDiffOn ℝ ∞ f U)
    {C : ℕ→ℝ} (cap : ∀ j z, z∈U → ‖iteratedFDeriv ℝ j f z‖≤C j)
    (T V : E →L[ℝ] Phys) (d : Phys) (p : E) (ht : d+T p∈U) (hv : d+V p∈U) :
    let h := fun z => f (d+T z)-f (d+V z)
    ContDiffAt ℝ ∞ h p ∧ ∀ j, ‖iteratedFDeriv ℝ j h p‖≤C j*(‖T‖^j+‖V‖^j) := by
  intro h
  have smooth (A : E →L[ℝ] Phys) (ha : d+A p∈U) : ContDiffAt ℝ ∞ (fun x => f (d+A x)) p := by
    simpa only [Function.comp_def] using (sm.contDiffAt (op.mem_nhds ha)).comp p
      ((contDiff_const.add A.contDiff).contDiffAt : ContDiffAt ℝ ∞ (fun x => d+A x) p)
  refine ⟨(smooth T ht).sub (smooth V hv),?_⟩
  intro j
  change ‖iteratedFDeriv ℝ j ((fun z => f (d+T z))-(fun z => f (d+V z))) p‖≤_
  rw [iteratedFDeriv_sub_apply ((smooth T ht).of_le (by simp)) ((smooth V hv).of_le (by simp)),mul_add]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact (affine_jet_bound T d op sm p ht j).trans (mul_le_mul_of_nonneg_right (cap j _ ht) (by positivity))
  · exact (affine_jet_bound V d op sm p hv j).trans (mul_le_mul_of_nonneg_right (cap j _ hv) (by positivity))

/-- One positive chart and one cell threshold work uniformly at all orders for
both the selected pair and the increment obtained by freezing only x. The
joint operator norm bounds all mixed directions, including at order zero. -/
theorem twoHoleSelectedPairIncrement_joint_jets (Λ : Lattice) {c R : Phys} (ne : c≠R) :
    ∃ a > (0:ℝ), ∃ C : ℕ→ℝ, (∀ j, 0≤C j) ∧ ∃ L : ℕ, ∀ l≥L, ∀ (hl : 1≤l) {H : Cell → ℝ}
      (_hH : IsPeriodicGreen (Λ.supercell l hl) H) (g : GreenLocalRepresentative (Λ.supercell l hl) H),
      let S := Λ.supercell l hl
      let P := twoHoleSelectedPairIncrement g (greenProjection S c) (greenProjection S R)
      ∀ x y : Phys, ‖x‖≤a → ‖y‖≤a →
        ContDiffAt ℝ ∞ (fun z : Phys × Phys => P z.1 z.2) (x,y) ∧
        ContDiffAt ℝ ∞ (fun z : Phys × Phys => P z.1 z.2-P 0 z.2) (x,y) ∧
        ∀ j, ‖iteratedFDeriv ℝ j (fun z : Phys × Phys => P z.1 z.2) (x,y)‖ ≤ C j ∧
          ‖iteratedFDeriv ℝ j (fun z : Phys × Phys => P z.1 z.2-P 0 z.2) (x,y)‖ ≤ C j := by
  let d := R-c
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  obtain ⟨C,nn,L,green⟩ := separated_green_derivative_bounds Λ d (sub_ne_zero.mpr ne.symm)
  let Y := ContinuousLinearMap.snd ℝ Phys Phys
  let T := Y - ContinuousLinearMap.fst ℝ Phys Phys
  let O : (Phys × Phys) →L[ℝ] Phys := 0
  let B := fun j : ℕ => C j*((‖T‖^j+‖O‖^j)+‖Y‖^j)
  refine ⟨‖d‖/8,by positivity,B,fun j => mul_nonneg (nn j) (by positivity),L,?_⟩
  intro l large hl H hH g S P x y hx hy
  let f := S.lift g.value
  let U := ball d (‖d‖/2)
  have op : IsOpen U := isOpen_ball
  have sm : ContDiffOn ℝ ∞ f U := fun z h => (green l large hl hH g z (ball_subset_closedBall h)).1.contDiffWithinAt
  have cap (j : ℕ) (z : Phys) (h : z∈U) := (green l large hl hH g z (ball_subset_closedBall h)).2 j
  have ht : d+T (x,y)∈U := by
    change d+(y-x) ∈ ball d _
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact (norm_sub_le y x).trans_lt (by dsimp [d] at *; linarith)
  have hy' : d+Y (x,y)∈U := by
    change d+y∈ball d _
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hy.trans_lt (by dsimp [d] at *; linarith)
  have ho : d+O (x,y)∈U := by
    change d+(0:Phys)∈ball d _
    simp only [add_zero]
    exact mem_ball_self (by positivity)
  have vsub (x y : Phys) : P x y=f (d+(y-x))-f d := by
    change g.value ((greenProjection S R + greenProjection S y)-(greenProjection S c+greenProjection S x)) -
      g.value (greenProjection S R-greenProjection S c)=g.value (greenProjection S ((R-c)+(y-x)))-g.value (greenProjection S (R-c))
    simp only [greenProjection_add,greenProjection_sub]
    congr 2 <;> abel
  have orig : (fun z : Phys × Phys => P z.1 z.2) = (fun z => f (d+T z)-f (d+O z)) := by
    funext z
    simpa [O,T,Y] using vsub z.1 z.2
  have inc : (fun z : Phys × Phys => P z.1 z.2-P 0 z.2)=(fun z => f (d+T z)-f (d+Y z)) := by
    funext z
    rw [vsub,vsub]
    change f (d+(z.2-z.1))-f d-(f (d+(z.2-0))-f d)=f (d+(z.2-z.1))-f (d+z.2)
    rw [sub_zero]
    abel
  rw [orig,inc]
  have p := affine_pair_difference op sm cap T O d (x,y) ht ho
  have q := affine_pair_difference op sm cap T Y d (x,y) ht hy'
  refine ⟨p.1,q.1,fun j => ⟨(p.2 j).trans ?_,(q.2 j).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (nn j)
  · apply mul_le_mul_of_nonneg_left _ (nn j)
    change ‖T‖^j+‖Y‖^j≤(‖T‖^j+‖O‖^j)+‖Y‖^j
    linarith [pow_nonneg (norm_nonneg O) j]

end ThermalCrystals.Ground
