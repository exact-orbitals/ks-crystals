import ThermalCrystals.Ground.LiftDriftProduct

/-! # Subcritical differentiated drift at the regularity of the current induction step -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private sum_memLp splits_length from ThermalCrystals.Ground.HilbertSobolevCutoff
open private driftTerm_memLp from ThermalCrystals.Ground.LiftDriftCommutator

/-- A single coefficient constant works for every column, its components and the
induction order. It is bounded on the unit sphere in the fixed lifted dimension. -/
def liftDriftConstant (κ : ℝ) (j : Fin n) (a : List (Fin n)) : ℝ :=
  (liftDriftComponent_derivative_bound κ j a).choose

private theorem coefficient_sq_le (κ : ℝ) (j : Fin n) (a : List (Fin n)) (v : E n → H)
    {x : E n} (hx : x ≠ 0) :
    ‖hardyCartesianDerivative (liftDriftComponent κ j) a x • v x‖^2 ≤
      (liftDriftConstant κ j a)^2 * (‖v x‖^2 * ‖x‖^(-(2*(a.length:ℝ)))) := by
  have h := (liftDriftComponent_derivative_bound κ j a).choose_spec.2 x hx
  have power : ‖x‖^(-(2*(a.length:ℝ))) = (‖x‖⁻¹ ^ a.length)^2 := by
    rw [Real.rpow_neg (norm_nonneg _),mul_comm (2:ℝ),Real.rpow_mul (norm_nonneg _)]
    norm_cast
    simp [inv_pow]
  rw [power,norm_smul,Real.norm_eq_abs,mul_pow]
  have sq : |hardyCartesianDerivative (liftDriftComponent κ j) a x| ^2 ≤
      (liftDriftConstant κ j a * ‖x‖⁻¹ ^ a.length)^2 := by
    exact sq_le_sq' ((neg_nonpos.mpr ((abs_nonneg _).trans h)).trans (abs_nonneg _)) h
  calc _ ≤ (liftDriftConstant κ j a * ‖x‖⁻¹ ^ a.length)^2 * ‖v x‖^2 :=
         mul_le_mul_of_nonneg_right sq (sq_nonneg _)
       _ = _ := by ring

private theorem coeff_measurable (κ : ℝ) (j : Fin n) (a : List (Fin n)) (hd : 0 < n) :
    AEStronglyMeasurable (hardyCartesianDerivative (liftDriftComponent κ j) a) volume := by
  letI : Nonempty (Fin n) := ⟨⟨0,hd⟩⟩
  have sm : ContinuousOn (hardyCartesianDerivative (liftDriftComponent κ j) a) ({0}ᶜ : Set (E n)) :=
    fun _ hx => (liftDriftComponent_derivative_smooth κ j a hx).continuousAt.continuousWithinAt
  simpa using sm.aestronglyMeasurable (μ := volume) (measurableSet_singleton (0:E n)).compl

/-- For short coefficient words, the term is controlled by derivatives of exactly
the available component. The dimension condition is local to this coefficient. -/
theorem liftDriftTerm_subcritical {p : ℕ} {J : List (Fin n) → E n → H}
    (jet : IsHilbertSobolevJet (p+1) J) (κ : ℝ) (j i : Fin n) (a u : List (Fin n))
    (budget : a.length + u.length ≤ p) (hd : 2*a.length < n) :
    MemLp (fun x => hardyCartesianDerivative (liftDriftComponent κ j) a x • J (u++[i]) x) 2 volume ∧
    (∫ x, ‖hardyCartesianDerivative (liftDriftComponent κ j) a x • J (u++[i]) x‖^2) ≤
      (liftDriftConstant κ j a)^2 * ((hardyIterationConstant n a.length).toReal *
        hardyJetIntegral (fun z => J (z++(u++[i]))) a.length []) := by
  letI : Nonempty (Fin n) := ⟨i⟩
  have row := jet.from_component (i := a.length) (u++[i]) (by simp only [List.length_append,List.length_singleton]; omega)
  have h := hilbert_hardy_iterate_integral row hd
  have um := (row.memLp [] (by simp)).aestronglyMeasurable
  have ae0 : ∀ᵐ x : E n ∂volume, x ≠ 0 := volume.ae_ne 0
  have hm := driftTerm_memLp (coeff_measurable κ j a (by omega)) um
    (ae0.mono fun x hx => (liftDriftComponent_derivative_bound κ j a).choose_spec.2 x hx) h.1
  refine ⟨hm,?_⟩
  calc _ ≤ ∫ x, (liftDriftConstant κ j a)^2 * (‖J (u++[i]) x‖^2 * ‖x‖^(-(2*(a.length:ℝ)))) :=
         integral_mono_ae (hm.integrable_norm_pow (by norm_num)) (h.1.const_mul _)
           (ae0.mono fun x hx => coefficient_sq_le κ j a (J (u++[i])) hx)
       _ ≤ _ := by
         rw [integral_const_mul]
         exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

/-- At each short step only p+1 derivatives of the preceding column are needed.
The result holds without radial symmetry throughout 2p < n. -/
theorem liftDrift_gradient_product_subcritical {p : ℕ} {J : List (Fin n) → E n → H}
    (jet : IsHilbertSobolevJet (p+1) J) (dimension : 2 ≤ n) (subcritical : 2*p < n)
    (κ : ℝ) (j i : Fin n) :
    IsHilbertSobolevJet p (chartCutoffJet (liftDriftComponent κ j) (fun w => J (w++[i]))) := by
  have component := jet.from_component (i := p) [i] (by simp)
  apply component.puncturedProduct dimension (fun x hx => liftDriftComponent_smooth κ j hx)
  intro w hw
  unfold chartCutoffJet
  apply sum_memLp
  intro t ht
  have budget := (splits_length ht).le.trans hw
  exact (liftDriftTerm_subcritical jet κ j i t.1 t.2 budget (by omega)).1

/-- At the critical coefficient order the radial top-gradient inequality supplies the
bound with its finite dimension-only Hardy constant, including dimension three. -/
theorem liftDriftTerm_critical_bound (k : ℕ)
    {J : List (Fin (2*k+3)) → E (2*k+3) → H} (jet : IsHilbertSobolevJet (k+3) J)
    {profile : ℝ → H} (radial : J [] =ᵐ[volume] fun x => profile ‖x‖)
    (κ : ℝ) (j i : Fin (2*k+3)) (a : List (Fin (2*k+3))) (full : a.length = k+2) :
    (∫ x, ‖hardyCartesianDerivative (liftDriftComponent κ j) a x • J [i] x‖^2) ≤
      (liftDriftConstant κ j a)^2 *
        ((4 * hardyIterationConstant (2*k+3) (k+1)).toReal * hardyJetIntegral J (k+3) []) := by
  have h := hilbert_hardy_gradient_top_integral k jet radial
  have hm := liftDriftTerm_memLp k jet radial κ j a [] i (by simp [full])
  let C := liftDriftConstant κ j a
  have ae0 : ∀ᵐ x : E (2*k+3) ∂volume, x ≠ 0 := volume.ae_ne 0
  calc _ ≤ ∫ x : E (2*k+3), C^2 * ((∑ b, ‖J [b] x‖^2) * ‖x‖^(-(2*((k:ℝ)+2)))) := by
         apply integral_mono_ae (hm.integrable_norm_pow (by norm_num)) (h.1.const_mul _)
         filter_upwards [ae0] with x hx
         have b := coefficient_sq_le κ j a (J [i]) hx
         simp only [full,Nat.cast_add,Nat.cast_ofNat] at b
         exact b.trans (mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun q => ‖J [q] x‖^2)
             (fun q _ => sq_nonneg _) (Finset.mem_univ i)) (Real.rpow_nonneg (norm_nonneg _) _))
           (sq_nonneg C))
       _ ≤ _ := by
         rw [integral_const_mul]
         exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg C)

open private term splits from ThermalCrystals.Ground.HilbertSobolevCutoff

/-- With zero charge all ordered drift terms vanish at every point and every order. -/
theorem liftDrift_zero_charge (j : Fin n) (J : List (Fin n) → E n → H) (w : List (Fin n))
    (x : E n) : chartCutoffJet (liftDriftComponent 0 j) J w x = 0 := by
  have derivZero (a : List (Fin n)) : hardyCartesianDerivative (liftDriftComponent 0 j) a = 0 := by
    induction a with
    | nil => funext y; simp [hardyCartesianDerivative,liftDriftComponent]
    | cons b u ih => funext y; simp [hardyCartesianDerivative,ih]
  unfold chartCutoffJet
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
  simp [term,derivZero]

end ThermalCrystals.Ground
