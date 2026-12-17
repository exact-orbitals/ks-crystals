import ThermalCrystals.Ground.LiftDriftDerivatives

/-! # Square integrability of the differentiated radial drift against the lifted gradient -/

noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal ContDiff
namespace ThermalCrystals.Ground

private abbrev LiftE (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem driftTerm_memLp {b : LiftE n → ℝ} {u : LiftE n → H} {p : ℕ}
    (bm : AEStronglyMeasurable b volume) (um : AEStronglyMeasurable u volume)
    {C : ℝ} (bound : ∀ᵐ x ∂volume, |b x| ≤ C * ‖x‖⁻¹ ^ p)
    (moment : Integrable (fun x => ‖u x‖^2 * ‖x‖^(-(2*(p:ℝ)))) volume) :
    MemLp (fun x => b x • u x) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (f := fun x => b x • u x) (bm.smul um)).2
  apply (moment.const_mul (C^2)).mono' ((bm.smul um).norm.pow 2)
  filter_upwards [bound] with x hx
  change ‖‖b x • u x‖^2‖ ≤ C^2 * (‖u x‖^2 * ‖x‖^(-(2*(p:ℝ))))
  rw [Real.norm_of_nonneg (sq_nonneg _),norm_smul,Real.norm_eq_abs,mul_pow]
  have h := sq_le_sq' ((neg_nonpos.mpr ((abs_nonneg _).trans hx)).trans (abs_nonneg _)) hx
  have power : ‖x‖^(-(2*(p:ℝ))) = (‖x‖⁻¹ ^ p)^2 := by
    rw [Real.rpow_neg (norm_nonneg _),mul_comm (2:ℝ),Real.rpow_mul (norm_nonneg _)]
    norm_cast
    simp [inv_pow]
  rw [power]
  calc |b x|^2 * ‖u x‖^2 ≤ (C * ‖x‖⁻¹ ^ p)^2 * ‖u x‖^2 :=
         mul_le_mul_of_nonneg_right h (sq_nonneg _)
       _ = _ := by ring

/-- The two cases of the differentiated drift. For short coefficient words the ordinary
iterated Hardy inequality applies to the remaining column component. At the highest
coefficient order the component must be a first derivative, and radial Hardy takes over. -/
theorem liftDriftTerm_memLp (k : ℕ) {J : List (Fin (2*k+3)) → LiftE (2*k+3) → H}
    (jet : IsHilbertSobolevJet (k+3) J) {profile : ℝ → H}
    (radial : J [] =ᵐ[volume] fun x => profile ‖x‖)
    (κ : ℝ) (j : Fin (2*k+3)) (a u : List (Fin (2*k+3))) (i : Fin (2*k+3))
    (budget : a.length + u.length ≤ k+2) :
    MemLp (fun x => hardyCartesianDerivative (liftDriftComponent κ j) a x • J (u++[i]) x) 2 volume := by
  let b := hardyCartesianDerivative (liftDriftComponent κ j) a
  have sm : ContinuousOn b ({0}ᶜ : Set (LiftE (2*k+3))) := by
    intro x hx
    exact (liftDriftComponent_derivative_smooth κ j a hx).continuousAt.continuousWithinAt
  have bm : AEStronglyMeasurable b volume := by
    have h := sm.aestronglyMeasurable (μ := volume) (measurableSet_singleton (0:LiftE (2*k+3))).compl
    simpa using h
  have um := (jet.memLp (u++[i]) (by simp only [List.length_append,List.length_singleton]; omega)).aestronglyMeasurable
  obtain ⟨C,_,bound⟩ := liftDriftComponent_derivative_bound κ j a
  have ae0 : ∀ᵐ x : LiftE (2*k+3) ∂volume, x ≠ 0 := volume.ae_ne 0
  apply driftTerm_memLp bm um (ae0.mono (fun x hx => bound x hx))
  by_cases short : a.length ≤ k+1
  · have row := jet.from_component (i := a.length) (u++[i])
      (by simp only [List.length_append,List.length_singleton]; omega)
    exact (hilbert_hardy_iterate_integral row (by omega)).1
  · have full : a.length = k+2 := by omega
    have nil : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst u
    simp only [List.nil_append,full,Nat.cast_add,Nat.cast_ofNat]
    have main := (hilbert_hardy_gradient_top_integral k jet radial).1
    apply main.mono' ((um.norm.pow 2).mul (measurable_norm.pow_const _).aestronglyMeasurable)
    apply ae_of_all
    intro x
    change ‖‖J [i] x‖^2 * ‖x‖^(-(2*((k:ℝ)+2)))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun q => ‖J [q] x‖^2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ i)) (Real.rpow_nonneg (norm_nonneg _) _)

end ThermalCrystals.Ground
