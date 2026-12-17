import ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerDrift

/-! # Ordered drift on the measured unweighted receiver column -/

/-! # Pay the last X drift coefficient from LiftedDriftCommutator evenness -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private liftedDrift_hardy_top_even_integral from ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator
open private coefficient_sq_le coeff_measurable from ThermalCrystals.Ground.LiftDriftSubcritical
open private term_norm tower_bound subcritical_term_bound from ThermalCrystals.Ground.LiftPhysicalDriftBudget

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 950000 in
/-- At length d+2 only the full coefficient word can miss the short
Hardy range. Evenness of the receiver column suffices for this word. -/
theorem m2_receiver_drift_term (d : ℕ) (κ B : ℝ) (hB : 0 ≤ B)
    {J : List (Fin (2*d+3)) → Space (2*d+3) → H} (jet : IsHilbertSobolevJet (d+3) J)
    (even : ∀ᵐ x ∂volume, J [] (-x) = J [] x)
    (budget : ∀ w : List (Fin (2*d+3)), w.length ≤ d+3 → (∫ x, ‖J w x‖^2) ≤ B^2)
    (j : Fin (2*d+3)) (a v : List (Fin (2*d+3))) (len : a.length + v.length ≤ d+2) :
    let f := fun x => hardyCartesianDerivative (liftDriftComponent κ j) a x • J (v++[j]) x
    MemLp f 2 volume ∧ ‖jetColumn f‖ ≤ Real.sqrt (driftFactorSq κ j a)*B := by
  by_cases short : 2*a.length < 2*d+3
  · exact subcritical_term_bound (p := d+2) jet κ B hB budget j a v len short
  have full : a.length = d+2 := by omega
  have nil : v = [] := List.length_eq_zero_iff.mp (by omega)
  subst v
  intro f
  let C := liftDriftConstant κ j a
  let W := fun x => (∑ i, ‖J [i] x‖^2) * ‖x‖^(-(2*((d:ℝ)+2)))
  have hard := liftedDrift_hardy_top_even_integral d jet even
  have major : ∀ᵐ x ∂volume, ‖f x‖^2 ≤ C^2 * W x := by
    filter_upwards [volume.ae_ne (0 : Space (2*d+3))] with x hx
    have b := coefficient_sq_le κ j a (J [j]) hx
    simp only [full,Nat.cast_add,Nat.cast_ofNat] at b
    exact b.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ‖J [i] x‖^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)) (Real.rpow_nonneg (norm_nonneg _) _))
      (sq_nonneg C))
  have mf : AEStronglyMeasurable f volume :=
    (coeff_measurable κ j a (by omega)).smul (jet.memLp [j] (by simp)).aestronglyMeasurable
  have hf : MemLp f 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm mf).2
    apply (hard.1.const_mul (C^2)).mono' (mf.norm.pow 2)
    filter_upwards [major] with x hx
    change ‖‖f x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have h := integral_mono_ae (hf.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
    (hard.1.const_mul (C^2)) major
  rw [integral_const_mul] at h
  have bound := h.trans (mul_le_mul_of_nonneg_left hard.2 (sq_nonneg C))
  have tower := tower_bound J (d+3) B budget (d+3) [] (by simp)
  refine ⟨hf,term_norm hf _ B hB (bound.trans ?_)⟩
  simp only [driftFactorSq,ite_eq_right short]
  simp only [full,show d+2-1=d+1 by omega]
  calc _ ≤ C^2 * ((4*hardyIterationConstant (2*d+3) (d+1)).toReal * (((2*d+3:ℕ):ℝ)^(d+3) * B^2)) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tower ENNReal.toReal_nonneg) (sq_nonneg _)
       _ = _ := by unfold C; ring

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
namespace ThermalCrystals.Ground.LiftRegularity

open private total_nonneg term_le_total from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Drift
open private column_norm_sq drift_bound from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private weak_on_open from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal
open private source_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private sum_memLp splits_length from ThermalCrystals.Ground.HilbertSobolevCutoff

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "N" => 2*d+3

set_option maxHeartbeats 1350000 in
/-- The W₁ drift budget continues to p = d+2 for an even kinetic
column. Both derivatives on the incoming letter are ordered on the
right. Only the supplied kinetic measurement enters the price. -/
theorem m2_receiver_ordered_drift (hn : 2 < N) (κ : ℝ) (χ : Cutoff N)
    {v : Column N H} {b : List (Fin N) → ℝ} (DX : Fin N → Column N H)
    (h : TopZeroHasRows (d+3) v b) (weak : HasHilbertWeakGradientN v (fun i => DX i))
    (even : ∀ᵐ x ∂volume, v (-x) = v x) :
    TopZeroHasRows (d+2) (cutColumn χ ((κ^2/2) • v - ∑ i, x_component hn κ i (DX i)))
      (fun a => topZeroCutCost χ a * topZeroDriftBudget N (d+2) κ (topZeroWordSum (d+3) b)) := by
  obtain ⟨U,e,du,cu⟩ := h
  let J := fun a => ⇑(U a)
  let B := topZeroWordSum (d+3) b
  let G : List (Fin N) → Space N → H := fun _ _ => 0
  let D := physicalDriftSource κ G J
  have even' : ∀ᵐ x ∂volume, J [] (-x) = J [] x := by
    change ∀ᵐ x ∂volume, U [] (-x) = U [] x
    rw [e]
    exact even
  have jet : IsHilbertSobolevJet (d+3) J := ⟨fun _ _ => Lp.memLp _,du⟩
  have coe (u : Column N H) : jetColumn (⇑u) = u := by simp [jetColumn,Lp.memLp]
  have cap (a) (ha : a.length ≤ d+3) : ‖U a‖ ≤ B :=
    (cu a ha).trans (term_le_total (d+3) b a ha)
  have budget (a) (ha : a.length ≤ d+3) : (∫ x, ‖J a x‖^2) ≤ B^2 := by
    unfold J
    rw [← column_norm_sq (Lp.memLp (U a)),coe]
    exact pow_le_pow_left₀ (norm_nonneg _) (cap a ha) 2
  have terms := m2_receiver_drift_term d κ B (total_nonneg _ _) jet even' budget
  have src : IsHilbertSobolevJet (d+2) G := isHilbertSobolevJet_zero (d+2)
  have jetD : IsHilbertSobolevJet (d+2) (fun a => ⇑(D a)) := by
    refine ⟨fun _ _ => Lp.memLp _,source_gradient (κ := κ) src
      (J := J) ⟨fun w h => jet.memLp w (by omega),fun w h => jet.weak w (by omega)⟩ ?_⟩
    intro j
    apply (jet.from_component (i := d+2) [j] (by simp)).puncturedProduct
      (by omega) (fun x hx => liftDriftComponent_smooth κ j hx)
    intro w hw
    unfold chartCutoffJet
    apply sum_memLp
    intro t ht
    exact (terms j t.1 t.2 ((splits_length ht).le.trans hw)).1
  have zero (a) : jetColumn (G a) = 0 := by
    apply Lp.ext
    exact (jetColumn_ae (MemLp.zero (ε := H) (μ := volume) (p := 2))).trans
      (Lp.coeFn_zero H 2 volume).symm
  have size (a : List (Fin N)) (ha : a.length ≤ d+2) :
      ‖jetColumn (⇑(D a))‖ ≤ topZeroDriftBudget N (d+2) κ B := by
    have bd := drift_bound (κ := κ) (B := B) (G := G) (J := J) a
      (fun j t ht => terms j t.1 t.2 ((splits_length ht).le.trans ha))
    rw [zero a,norm_zero,zero_add] at bd
    have ja : jetColumn (J a) = U a := coe _
    rw [ja] at bd
    rw [coe (D a)]
    exact bd.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap a (by omega))
      (abs_nonneg _))).trans (term_le_total (d+2)
        (fun t => physicalDriftFactor κ t * B + |κ^2/2| * B) a ha))
  have base : ⇑v =ᵐ[volume.restrict univ] ⇑(U []) := by rw [e] <;> exact .of_forall fun _ => rfl
  have first (i) : DX i = U [i] := by
    apply Lp.ext
    simpa only [Measure.restrict_univ] using weak_on_open isOpen_univ weak (du [] (by simp)) base i
  have hit (j : Fin N) :
      jetColumn (chartCutoffJet (liftDriftComponent κ j) (fun w => J (w++[j])) []) =
        x_component hn κ j (DX j) := by
    have slot : chartCutoffJet (liftDriftComponent κ j) (fun w => J (w++[j])) [] =
        fun x => liftDriftComponent κ j x • U [j] x := funext fun x => chartCutoffJet_nil _ _ x
    rw [slot,first]
    let m := liftDriftComponent_memLp_top hn κ j
    have z := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).coeFn_holder (r := 2) (m.toLp _) (U [j])
    apply Lp.ext
    refine (jetColumn_ae (m.smul (Lp.memLp (U [j])))).trans ?_
    filter_upwards [z,m.coeFn_toLp] with x hx hc
    exact (hx.trans (congrArg (fun c : ℝ => c • U [j] x) hc)).symm
  obtain ⟨V,root,grad,price⟩ := topZero_cut_rows_budget χ jetD size
  refine ⟨V,root.trans ?_,grad,price⟩
  rw [coe]
  have eq : jetColumn (J []) = v := (coe _).trans e
  simp only [D,physicalDriftSource,zero,zero_add,hit,eq,neg_one_smul,neg_add_eq_sub]

end ThermalCrystals.Ground.LiftRegularity
