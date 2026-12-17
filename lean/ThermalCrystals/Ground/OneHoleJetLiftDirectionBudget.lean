import ThermalCrystals.Ground.LiftPhysicalDriftBudget
import Mathlib.Data.Set.Finite.List

/-! # Subcritical radial direction on an arbitrary column

Differentiating the exponential once produces the direction times the
value itself. Thus each direction must act on a general column, without
assuming that the column already represents a gradient. The top Hardy
order on this product is one less than the order of the exponential.
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private splits splits_length term from ThermalCrystals.Ground.HilbertSobolevCutoff
open private coeff_measurable coefficient_sq_le from ThermalCrystals.Ground.LiftDriftSubcritical
open private driftTerm_memLp from ThermalCrystals.Ground.LiftDriftCommutator
open private column_norm_sq tower_bound term_norm bounded_sum
  from ThermalCrystals.Ground.LiftPhysicalDriftBudget

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A single number for all ordered words at a prescribed finite order.
The choice uses only dimension, order and gauge coefficient. -/
theorem oneHole_drift_factor_bound (n p : ℕ) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List (Fin n), w.length ≤ p → physicalDriftFactor κ w ≤ C := by
  have fin : {w : List (Fin n) | w.length ≤ p}.Finite := List.finite_length_le (Fin n) p
  obtain ⟨C,hC⟩ := (fin.image (physicalDriftFactor κ)).bddAbove
  exact ⟨max C 0,le_max_right _ _,fun w hw => (hC ⟨w,hw,rfl⟩).trans (le_max_left _ _)⟩

private theorem direction_term (hn : 2 ≤ n) (hp : 2*p < n)
    {J : List (Fin n) → Space n → H} (jet : IsHilbertSobolevJet p J)
    (κ B : ℝ) (hB : 0 ≤ B) (cost : ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (J w)‖ ≤ B)
    (j : Fin n) (a u : List (Fin n)) (len : a.length + u.length ≤ p) :
    let f := fun x => hardyCartesianDerivative (liftDriftComponent κ j) a x • J u x
    MemLp f 2 volume ∧ ‖jetColumn f‖ ≤ Real.sqrt (driftFactorSq κ j a)*B := by
  intro f
  letI : Nonempty (Fin n) := ⟨j⟩
  have short : 2*a.length < n := by omega
  have row := jet.from_component (i := a.length) u len
  have h := hilbert_hardy_iterate_integral row short
  have ae0 : ∀ᵐ x : Space n ∂volume, x ≠ 0 := volume.ae_ne 0
  have hm : MemLp f 2 volume := driftTerm_memLp (coeff_measurable κ j a (by omega))
    (jet.memLp u (by omega)).aestronglyMeasurable
    (ae0.mono fun x hx => (liftDriftComponent_derivative_bound κ j a).choose_spec.2 x hx) h.1
  have tower := tower_bound (fun z => J (z++u)) a.length B (fun z l => by
    have wz : (z++u).length ≤ p := by rw [List.length_append]; omega
    rw [← column_norm_sq (jet.memLp (z++u) wz)]
    exact pow_le_pow_left₀ (norm_nonneg _) (cost _ wz) 2) a.length [] (by simp)
  refine ⟨hm,term_norm hm _ B hB ?_⟩
  rw [driftFactorSq,if_pos short]
  calc
    _ ≤ ∫ x, (liftDriftConstant κ j a)^2 *
        (‖J u x‖^2 * ‖x‖^(-(2*(a.length:ℝ)))) :=
      integral_mono_ae (hm.integrable_norm_pow (by norm_num)) (h.1.const_mul _)
        (ae0.mono fun x hx => coefficient_sq_le κ j a (J u) hx)
    _ ≤ (liftDriftConstant κ j a)^2 *
        ((hardyIterationConstant n a.length).toReal * ((n:ℝ)^a.length * B^2)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h.2.trans
        (mul_le_mul_of_nonneg_left tower ENNReal.toReal_nonneg)) (sq_nonneg _)
    _ = _ := by ring

-- Compare a single component with the full sum before inserting the Hardy factors.
private theorem direction_factor_le {ι : Type*} (s : List ι) (d : Fin n → ι → ℝ) (j : Fin n) :
    (s.map fun t => Real.sqrt (d j t)).sum ≤
      ∑ i : Fin n, (s.map fun t => Real.sqrt (d i t)).sum := by
  refine Finset.single_le_sum (f := fun i : Fin n => (s.map fun t => Real.sqrt (d i t)).sum)
    ?_ (Finset.mem_univ j)
  intro i _
  apply List.sum_nonneg
  exact List.forall_mem_map.2 fun t _ => Real.sqrt_nonneg (d i t)

private theorem direction_word (hn : 2 ≤ n) (hp : 2*p < n)
    {J : List (Fin n) → Space n → H} (jet : IsHilbertSobolevJet p J)
    (κ B : ℝ) (hB : 0 ≤ B) (cost : ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (J w)‖ ≤ B)
    (j : Fin n) (w : List (Fin n)) (hw : w.length ≤ p) :
    MemLp (chartCutoffJet (liftDriftComponent κ j) J w) 2 volume ∧
      ‖jetColumn (chartCutoffJet (liftDriftComponent κ j) J w)‖ ≤ physicalDriftFactor κ w * B := by
  let d := fun (i : Fin n) (t : List (Fin n) × List (Fin n)) => driftFactorSq κ i t.1
  have parts := bounded_sum (splits w) (term (liftDriftComponent κ j) J)
    (fun t => Real.sqrt (d j t)) B
    (fun t ht => direction_term hn hp jet κ B hB cost j t.1 t.2 ((splits_length ht).le.trans hw))
  have cap : ((splits w).map fun t => Real.sqrt (d j t)).sum ≤ physicalDriftFactor κ w :=
    direction_factor_le (splits w) d j
  exact ⟨parts.1,parts.2.trans (mul_le_mul_of_nonneg_right cap hB)⟩

/-- Multiplication by a Cartesian component of κ X/|X| costs no
derivatives provided the requested order p satisfies 2p < n. -/
theorem oneHole_direction_columns (hn : 2 ≤ n) (hp : 2*p < n)
    {J : List (Fin n) → Space n → H} (jet : IsHilbertSobolevJet p J)
    (κ B : ℝ) (hB : 0 ≤ B) (cost : ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (J w)‖ ≤ B)
    (j : Fin n) :
    let U := chartCutoffJet (liftDriftComponent κ j) J
    IsHilbertSobolevJet p U ∧ ∀ w : List (Fin n), w.length ≤ p →
      ‖jetColumn (U w)‖ ≤ physicalDriftFactor κ w * B := by
  intro U
  have one := direction_word hn hp jet κ B hB cost j
  exact ⟨jet.puncturedProduct hn (c := liftDriftComponent κ j)
    (fun _ hx => liftDriftComponent_smooth κ j hx) (fun w hw => (one w hw).1),
    fun w hw => (one w hw).2⟩

end ThermalCrystals.Ground.LiftRegularity
