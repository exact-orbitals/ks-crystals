import ThermalCrystals.GreenLocalRepresentative
import ThermalCrystals.NuclearCriticalPole

/-! # The actual primitive Ewald potential of a positive motif fails strong L³ -/
noncomputable section
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.PhysicalBoundary

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance

/-- The same primitive Green function is bounded below almost everywhere
and fails the strong cubic test at its actual pole. -/
theorem primitive_green_pole {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (reg : GreenEuclideanRegularity) : (∃ K : ℝ, ∀ᵐ θ ∂μcell, 0 ≤ G θ + K) ∧ ¬ MemLp G 3 μcell := by
  obtain ⟨g⟩ := green_local_regular reg hG
  let r := min 1 (greenInjectivityRadius Λ/2)
  have hrad := (greenInjectivityRadius_spec Λ).1
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hsmall : r < greenInjectivityRadius Λ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨C,hC,lower,near⟩ := g.base_bounds hr hsmall
  constructor
  · refine ⟨max C (-g.value 0), ?_⟩
    filter_upwards [g.ae_eq] with θ he
    rw [← he]
    by_cases hθ : θ = 0
    · subst θ; linarith [le_max_right C (-g.value 0)]
    · linarith [lower θ hθ, le_max_left C (-g.value 0)]
  · intro cubic
    let μ := volume.restrict (ball (0 : Phys) r)
    letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have lifted := lift_cubic_on_ball Λ cubic 0 hr₁
    have rem : MemLp (fun x => Λ.lift G x - 1/‖x‖) 3 μ := by
      apply MemLp.of_bound (lifted.aestronglyMeasurable.sub
        (measurable_const.div measurable_norm).aestronglyMeasurable) C
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Phys)) isOpen_ball.measurableSet,
        ae_restrict_of_ae (ae_lift_eq_of_ae Λ g.ae_eq),
        ae_restrict_of_ae (show ∀ᵐ x : Phys ∂volume, x ≠ 0 by simp [ae_iff])] with x hx he hx₀
      change |Λ.lift G x - 1/‖x‖| ≤ C
      rw [← he,one_div]
      exact near x (norm_pos_iff.mpr hx₀) (mem_ball_zero_iff.mp hx).le
    exact cell_not_cubic_of_coulomb_expansion Λ one_ne_zero hr hr₁ rem cubic

/-- Adding a lower bound makes every translated nuclear summand nonnegative.
Membership of their finite sum in strong L³ would force membership of
each translated positive charge times the primitive Green function. -/
theorem motif_nuclear_not_cubic {Λ : Lattice} (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) (reg : GreenEuclideanRegularity) : ¬ MemLp (nuclear Λ M G) 3 μcell := by
  classical
  letI := M.fintypeSite
  obtain ⟨⟨K,hK⟩,pole⟩ := primitive_green_pole hG reg
  let s (i : M.Site) := toCell (toCoord Λ (M.site i))
  let F (i : M.Site) (x : Cell) := M.charge i * (G (x-s i) + K)
  have nonneg (i : M.Site) : ∀ᵐ x ∂μcell, 0 ≤ F i x := by
    filter_upwards [(measurePreserving_sub_right μcell (s i)).quasiMeasurePreserving.ae hK] with x hx
    exact mul_nonneg (M.charge_pos i).le hx
  intro cubic
  have total : MemLp (fun x => ∑ i, F i x) 3 μcell := by
    have h := cubic.add (memLp_const (μ := μcell) (∑ i, M.charge i*K))
    apply h.ae_eq
    apply ae_of_all
    intro x
    simp only [nuclear,F,s,mul_add,Finset.sum_add_distrib,Pi.add_apply]
  let i : M.Site := Classical.choice M.nonemptySite
  have meas := (hG.1.comp_sub_right (s i)).aestronglyMeasurable
  have member : MemLp (F i) 3 μcell := by
    apply total.mono' (aestronglyMeasurable_const.mul (meas.add aestronglyMeasurable_const))
    filter_upwards [ae_all_iff.mpr nonneg] with x hx
    change |F i x| ≤ ∑ j, F j x
    rw [abs_of_nonneg (hx i)]
    exact Finset.single_le_sum (f := fun j => F j x) (fun j _ => hx j) (Finset.mem_univ i)
  have translated : MemLp (fun x => G (x-s i)) 3 μcell := by
    apply ((member.const_mul (M.charge i)⁻¹).sub (memLp_const (μ := μcell) K)).ae_eq
    apply ae_of_all
    intro x
    change (M.charge i)⁻¹ * (M.charge i * (G (x-s i) + K)) - K = _
    rw [← mul_assoc,inv_mul_cancel₀ (M.charge_pos i).ne',one_mul,add_sub_cancel_right]
  apply pole
  simpa only [Function.comp_def,add_sub_cancel_right] using
    translated.comp_measurePreserving (measurePreserving_add_right μcell (s i))

end ThermalCrystals.PhysicalBoundary
