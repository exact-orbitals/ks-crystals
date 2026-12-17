import ThermalCrystals.Ground.TwoHoleFirstLiftStatements
import Mathlib.MeasureTheory.Function.Holder

/-!
# First-lift cost of the lower modes in the receiver space

Curry the empty receiver word of the mixed jet, act on its receiver
coordinate and sum the signed angular coefficients. Only the base
identity needs the local chart. All X derivatives use the same
receiver operator, with no differentiation in the receiver variable.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary

local notation:max "SpaceX" n:max => EuclideanSpace ℝ (Fin n)
local notation "volY" => (volume : Measure Phys)

section FiniteSum

variable {n p : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem lower_sum_jet {I : Type} (s : Finset I)
    (J : I → List (Fin n) → SpaceX n → H) (hj : ∀ i, IsHilbertSobolevJet p (J i)) :
    IsHilbertSobolevJet p (fun w X => ∑ i ∈ s, J i w X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (isHilbertSobolevJet_zero (n := n) (H := H) p)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hj i).add ih

private theorem lower_sum_local {I : Type} (s : Finset I) (U : Set (SpaceX n))
    (J : I → List (Fin n) → SpaceX n → H) (hj : ∀ i, IsHilbertSobolevJet p (J i)) :
    let G := fun w X => ∑ i ∈ s, J i w X
    IsHilbertSobolevJetOn U p G ∧
      localJetNormSq U G p ≤ (s.card : ℝ) * ∑ i ∈ s, hilbertJetNormSq (J i) p := by
  intro G
  have hg : IsHilbertSobolevJet p G := lower_sum_jet s J hj
  refine ⟨⟨fun w hw => (hg.memLp w hw).mono_measure Measure.restrict_le_self,
    fun w hw φ hd hc _ v => hg.weak w hw φ hd hc v⟩, ?_⟩
  have level (k : ℕ) (w : List (Fin n)) (hw : k + w.length ≤ p) :
      localJetIntegral U G k w ≤ (s.card : ℝ) * ∑ i ∈ s, hardyJetIntegral (J i) k w := by
    induction k generalizing w with
    | zero =>
      have hw' : w.length ≤ p := by omega
      have hG : Integrable (fun X => ‖G w X‖^2) :=
        (hg.memLp w hw').integrable_norm_pow (by norm_num)
      have hi (i : I) : Integrable (fun X => ‖J i w X‖^2) :=
        ((hj i).memLp w hw').integrable_norm_pow (by norm_num)
      simp only [localJetIntegral, hardyJetIntegral]
      have h0 : 0 ≤ᵐ[volume] (fun X => ‖G w X‖^2) := .of_forall fun _ => sq_nonneg _
      refine (setIntegral_le_integral (s := U) hG h0).trans ?_
      rw [← integral_finsetSum s (f := fun i X => ‖J i w X‖^2) (fun i _ => hi i),
        ← integral_const_mul]
      have hs := integrable_finsetSum s (f := fun i X => ‖J i w X‖^2) (fun i _ => hi i)
      refine integral_mono hG (hs.const_mul _) ?_
      intro X
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun i => J i w X)) 2).trans ?_
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖J i w X‖)
    | succ k ih =>
      simp only [localJetIntegral, hardyJetIntegral]
      rw [Finset.sum_comm (s := s), Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => ih (j :: w) (by simp only [List.length_cons]; omega)
  unfold localJetNormSq hilbertJetNormSq
  rw [Finset.sum_comm (s := s), Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => level k [] (by
    simpa only [List.length_nil, add_zero] using Nat.le_of_lt_succ (Finset.mem_range.mp hk))

end FiniteSum

section Receiver

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Restriction and a uniformly bounded receiver multiplier act together
on the curried jet. The multiplier may vary with y. -/
private theorem lower_receiver_action (Y : Set Phys) (A : Phys → K →L[ℝ] K) {D : ℝ}
    (hd : 0 ≤ D) (hm : AEStronglyMeasurable A ((volY).restrict Y))
    (hb : ∀ᵐ y ∂((volY).restrict Y), ‖A y‖ ≤ D) :
    ∃ T : Lp K 2 volY →L[ℝ] Lp K 2 ((volY).restrict Y), ‖T‖ ≤ D ∧
      ∀ f, ∀ᵐ y ∂((volY).restrict Y), T f y = A y (f y) := by
  let ν := (volY).restrict Y
  have hν : ν ≤ (1 : ℝ≥0∞) • volY := by rw [one_smul]; exact Measure.restrict_le_self
  let P : Lp K 2 volY →L[ℝ] Lp K 2 ν := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν
  have hp (f : Lp K 2 volY) : ‖P f‖ ≤ ‖f‖ := by
    have le : ‖P‖ ≤ 1 := by
      simpa only [ENNReal.toReal_one, Real.one_rpow] using
        (Lp.norm_LpToLpOfMeasureLeSMul_le (E := K) (p := 2) ENNReal.one_ne_top hν)
    exact (P.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) le)
  have hA : MemLp A ∞ ν := memLp_top_of_bound hm D hb
  let B : (K →L[ℝ] K) →L[ℝ] K →L[ℝ] K := ContinuousLinearMap.id ℝ _
  let L := B.holderL ν ∞ 2 2 (hA.toLp A)
  have read (f : Lp K 2 ν) : ∀ᵐ y ∂ν, L f y = A y (f y) := by
    have eq : ⇑(L f) =ᵐ[ν] fun y => B (hA.toLp A y) (f y) :=
      B.coeFn_holder (r := 2) (hA.toLp A) f
    filter_upwards [eq, hA.coeFn_toLp] with y hy ha
    exact hy.trans (congrArg (fun b : K →L[ℝ] K => b (f y)) ha)
  refine ⟨L.comp P, ContinuousLinearMap.opNorm_le_bound _ hd ?_, ?_⟩
  · intro f
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp f) hd)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [read (P f), hb] with y hy hD
    change ‖L (P f) y‖ ≤ D * ‖P f y‖
    rw [hy]
    exact ((A y).le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  · intro f
    have eq : ⇑(P f) =ᵐ[ν] f := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν f
    filter_upwards [read (P f), eq] with y hy he
    exact hy.trans (congrArg (A y) he)

end Receiver
end ThermalCrystals.Ground
