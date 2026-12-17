import ThermalCrystals.Ground.TwoHoleTailPhysicalSphereCoefficients

/-! The finite angular tail in L² of the second tag has the
joint partial-wave representative on the physical core. -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]

private theorem sphere_projection_read (d : ℕ) (u : Lp (Lp K 2 μ) 2 μ) (f : Phys × Phys → K)
    (mf : MemLp f 2 (Measure.prod μ μ)) (B : ℝ) (out : ∀ x y, B < ‖y‖ → f (x,y) = 0)
    (read : ∀ᵐ x ∂μ, ⇑(u x) =ᵐ[μ] fun y => f (x,y)) :
    ∀ᵐ x ∂μ, ⇑(angularProj d u x) =ᵐ[μ] fun y => partialWave d (fun z => f (z,y)) x := by
  have coeff := ae_of_ae_radius (physical_sphere_coefficients u f mf B out read)
  filter_upwards [coeFn_angularProj d u, coeff] with x hx he
  rw [hx]
  let a := fun i : Fin (2*d+1) => Yk ⟨d,i⟩ (‖x‖⁻¹ • x)
  let c := fun i : Fin (2*d+1) => angCoeff ⟨d,i⟩ u ‖x‖
  have one (i : Fin (2*d+1)) : ⇑(a i • c i) =ᵐ[μ] fun y =>
      a i • angCoeff ⟨d,i⟩ (fun z => f (z,y)) ‖x‖ := by
    filter_upwards [Lp.coeFn_smul (a i) (c i), he ⟨d,i⟩] with y h hy
    exact h.trans (congrArg (fun v => a i • v) hy)
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i • c i)).trans ?_
  filter_upwards [ae_all_iff.mpr one] with y hy
  exact Finset.sum_congr rfl fun i _ => hy i

theorem physical_sphere_tail (k : ℕ) (u : Lp (Lp K 2 μ) 2 μ) (f : Phys × Phys → K)
    (mf : MemLp f 2 (Measure.prod μ μ)) (B : ℝ) (out : ∀ x y, B < ‖y‖ → f (x,y) = 0)
    (read : ∀ᵐ x ∂μ, ⇑(u x) =ᵐ[μ] fun y => f (x,y)) :
    ∀ᵐ x ∂μ, ⇑(angularTail k u x) =ᵐ[μ] fun y =>
      f (x,y) - ∑ d ∈ Finset.range k, partialWave d (fun z => f (z,y)) x := by
  have modes := ae_all_iff.mpr fun d => sphere_projection_read d u f mf B out read
  have tail : angularTail k u = u - ∑ d ∈ Finset.range k, angularProj d u := by
    simp only [angularTail, sub_apply, one_apply_eq_self, sum_apply]
  rw [tail]
  filter_upwards [Lp.coeFn_sub u (∑ d ∈ Finset.range k, angularProj d u),
    Lp.coeFn_fun_finsetSum (Finset.range k) (fun d => angularProj d u), read, modes]
    with x hs ht hx hm
  change (u - ∑ d ∈ Finset.range k, angularProj d u) x =
    u x - (∑ d ∈ Finset.range k, angularProj d u) x at hs
  rw [hs, ht]
  let g := fun d => angularProj d u x
  filter_upwards [Lp.coeFn_sub (u x) (∑ d ∈ Finset.range k, g d),
    Lp.coeFn_fun_finsetSum (Finset.range k) g, hx, ae_all_iff.mpr hm] with y ha hb hy hd
  refine ha.trans ?_
  change u x y - (∑ d ∈ Finset.range k, g d) y =
    f (x,y) - ∑ d ∈ Finset.range k, partialWave d (fun z => f (z,y)) x
  rw [hy, hb]
  exact congrArg (fun v => f (x,y) - v) (Finset.sum_congr rfl fun d _ => hd d)

omit [TopologicalSpace.SeparableSpace K] in
theorem physical_partial_wave_core (d : ℕ) (u v : Phys → K) (a R : ℝ)
    (same : ∀ x ∈ closedBall (0:Phys) R, u x = a • v x)
    {x : Phys} (hx : x ∈ closedBall (0:Phys) R) :
    partialWave d u x = a • partialWave d v x := by
  have coeff (e : SphIdx) : angCoeff e u ‖x‖ = a • angCoeff e v ‖x‖ := by
    unfold angCoeff
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with ω
    have inside : ‖x‖ • (ω : Phys) ∈ closedBall (0:Phys) R := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
        norm_eq_of_mem_sphere ω, mul_one]
      exact mem_closedBall_zero_iff.mp hx
    rw [same _ inside, smul_comm (Yk e ω)]
  simp only [partialWave, coeff, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

end ThermalCrystals.Ground.ColumnEngine
