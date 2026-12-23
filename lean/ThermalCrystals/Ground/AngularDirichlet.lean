module

public import ThermalCrystals.Ground.AngularGradientProjection

/-! # Dirichlet symmetry, orthogonality and contraction of the angular projections -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem three_gradient_pair (p : Fin 3 → ℝ) (u v : Fin 3 → H) :
    ⟪∑ i, p i • u i, ∑ i, p i • v i⟫_ℂ +
      ∑ j, ⟪p (angPairA j) • u (angPairB j) - p (angPairB j) • u (angPairA j),
              p (angPairA j) • v (angPairB j) - p (angPairB j) • v (angPairA j)⟫_ℂ =
        (∑ i, (p i)^2) • ∑ i, ⟪u i, v i⟫_ℂ := by
  simp only [Fin.sum_univ_three,angPairA,angPairB,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_two,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,inner_smul_left_eq_smul,inner_smul_right_eq_smul,
    Algebra.smul_def, map_add,map_pow]
  ring

omit [CompleteSpace H] in
/-- Orthogonal polar splitting of the full complex Cartesian Dirichlet pairing. -/
theorem cartesian_dirichlet_polar (g h : Fin 3 → Lp H 2 (volume : Measure Phys)) :
    (∑ i, ⟪g i,h i⟫_ℂ) = ⟪radialGradLp g,radialGradLp h⟫_ℂ +
      ∑ j, ⟪rotationGradLp g j, rotationGradLp h j⟫_ℂ := by
  have hi (v w : Lp H 2 (volume : Measure Phys)) := L2.integrable_inner (𝕜 := ℂ) v w
  simp only [L2.inner_def]
  rw [←integral_finsetSum _ (fun i _ => hi (g i) (h i)),
    ←integral_finsetSum _ (fun j _ => hi (rotationGradLp g j) (rotationGradLp h j)),
    ←integral_add (hi (radialGradLp g) (radialGradLp h))
      (integrable_finsetSum _ (fun j _ => hi (rotationGradLp g j) (rotationGradLp h j)))]
  have hr (v : Fin 3 → Lp H 2 (volume : Measure Phys)) :
      radialGradLp v =ᵐ[volume] radialGradientField (fun i => v i) :=
    (radialGradientField_memLp (fun i => Lp.memLp (v i))).coeFn_toLp
  have ho (v : Fin 3 → Lp H 2 (volume : Measure Phys)) : ∀ᵐ x ∂(volume : Measure Phys), ∀ j,
      rotationGradLp v j x = rotationGradientField (fun i => v i) j x :=
    ae_all_iff.mpr fun j => (rotationGradientField_memLp (fun i => Lp.memLp (v i)) j).coeFn_toLp
  apply integral_congr_ae
  filter_upwards [hr g, hr h, ho g, ho h, volume.ae_ne (0:Phys)] with x rg rh og oh hx
  have hn : ∑ i : Fin 3, (x i/‖x‖)^2 = 1 := by
    simp only [div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  have hp := three_gradient_pair (fun i => x i/‖x‖) (fun i => g i x) (fun i => h i x)
  rw [hn,one_smul] at hp
  simpa only [rg,rh,og,oh,radialGradientField,rotationGradientField] using hp.symm

omit [CompleteSpace H] in
theorem cartesian_dirichlet_energy (g : Fin 3 → Lp H 2 (volume : Measure Phys)) :
    (∑ i, ‖g i‖^2) = ‖radialGradLp g‖^2 + ∑ j, ‖rotationGradLp g j‖^2 := by
  have h := cartesian_dirichlet_polar g g
  simp only [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

variable [TopologicalSpace.SeparableSpace H]

/-- The high angular tail is self-adjoint for the complex Dirichlet form. -/
theorem angularTail_dirichlet (k : ℕ) (u v : Lp H 2 (volume : Measure Phys))
    (g h gu hv : Fin 3 → Lp H 2 (volume : Measure Phys))
    (wu : HasHilbertWeakGradient u (fun j => g j)) (wv : HasHilbertWeakGradient v (fun j => h j))
    (wg : HasHilbertWeakGradient (angularTail k u) (fun j => gu j))
    (wh : HasHilbertWeakGradient (angularTail k v) (fun j => hv j)) :
    (∑ i, ⟪gu i,h i⟫_ℂ) = ∑ i, ⟪g i,hv i⟫_ℂ := by
  obtain ⟨rg,og⟩ := gradient_angularTail k u g gu wu wg
  obtain ⟨rh,oh⟩ := gradient_angularTail k v h hv wv wh
  rw [cartesian_dirichlet_polar gu h,cartesian_dirichlet_polar g hv]
  simp only [rg,rh,og,oh,inner_angularTail_left]

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_angularTail_le (k : ℕ) (v : Lp H 2 (volume : Measure Phys)) : ‖angularTail k v‖ ≤ ‖v‖ := by
  have h := norm_sub_sum_angularProj_sq k v
  have hn : 0 ≤ ∑ d ∈ Finset.range k, ‖angularProj d v‖^2 := Finset.sum_nonneg fun d _ => sq_nonneg _
  simp only [angularTail,sub_apply,one_apply_eq_self,sum_apply]
  nlinarith [norm_nonneg (v-∑ d ∈ Finset.range k, angularProj d v),norm_nonneg v]

/-- The original H¹ input supplies a gradient for the tail with Dirichlet
contraction constant one.  -/
theorem angularTail_H1_contraction (k : ℕ) (u : Lp H 2 (volume : Measure Phys))
    (g : Fin 3 → Lp H 2 (volume : Measure Phys)) (wu : HasHilbertWeakGradient u (fun j => g j)) :
    ∃ h : Fin 3 → Lp H 2 (volume : Measure Phys), HasHilbertWeakGradient (angularTail k u) (fun j => h j) ∧
      (∑ i, ‖h i‖^2) ≤ ∑ i, ‖g i‖^2 := by
  obtain ⟨h,wh⟩ := angularTail_mem_spaceH1 k (show u ∈ spaceH1 H from ⟨g,wu⟩)
  refine ⟨h,wh,?_⟩
  obtain ⟨hr,ho⟩ := gradient_angularTail k u g h wu wh
  rw [cartesian_dirichlet_energy h,cartesian_dirichlet_energy g]
  simp only [hr,ho]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_angularTail_le k _) _)
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_angularTail_le k _) _)

end ThermalCrystals.Ground.ColumnRegularity
