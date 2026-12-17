import ThermalCrystals.Ground.ShortPairDiff

/-! Combine the signed receiver terms on a common set of chart points. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

section
variable {d : ℕ} {L : ℝ} {f g : ℕ → Chart d → ℂ}

private theorem receiver_combine (op : ℂ → ℂ → ℂ)
    (bound : ∀ x y a b, ‖op x y - op a b‖ ≤ ‖x - a‖ + ‖y - b‖)
    (h : ReceiverDifference L f) (hg : ReceiverDifference L g) :
    ReceiverDifference L (fun n z => op (f n z) (g n z)) := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg⟩ := hg
  refine ⟨fun z => p z ∧ q z,hp.and hq,?_⟩
  intro ε hε
  filter_upwards [hf (ε/2) (half_pos hε),hg (ε/2) (half_pos hε)] with z hz hz'
  rintro ⟨h₁,h₂⟩ δ hδ
  filter_upwards [hz h₁ (δ/2) (half_pos hδ),hz' h₂ (δ/2) (half_pos hδ)] with n hn hn'
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hn'
  refine ⟨op a b,?_⟩
  filter_upwards [ha,hb] with ω hw hw'
  exact (bound _ _ a b).trans ((add_le_add hw hw').trans_eq (by ring))

theorem ReceiverDifference.add (h : ReceiverDifference L f) (hg : ReceiverDifference L g) :
    ReceiverDifference L (fun n z => f n z + g n z) := by
  refine receiver_combine (· + ·) (fun x y a b => ?_) h hg
  rw [add_sub_add_comm]
  exact norm_add_le _ _

theorem ReceiverDifference.sub (h : ReceiverDifference L f) (hg : ReceiverDifference L g) :
    ReceiverDifference L (fun n z => f n z - g n z) := by
  refine receiver_combine (· - ·) (fun x y a b => ?_) h hg
  rw [sub_sub_sub_comm]
  exact norm_sub_le _ _

end

theorem receiver_sum {I : Type} [Fintype I] {d : ℕ} {L : ℝ} (f : I → ℕ → Chart d → ℂ)
    (h : ∀ i, ReceiverDifference L (f i)) :
    ReceiverDifference L (fun n z => ∑ i, f i n z) := by
  classical
  suffices ∀ s : Finset I, ReceiverDifference L (fun n z => ∑ i ∈ s, f i n z) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => True,Eventually.of_forall (fun _ => trivial),?_⟩
    intro ε hε
    refine Eventually.of_forall fun z _ δ hδ => Eventually.of_forall fun _ => ⟨0,?_⟩
    refine Eventually.of_forall fun _ => ?_
    rw [sub_zero,norm_zero]
    exact add_nonneg (mul_nonneg hε.le (norm_nonneg _)) hδ.le
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end ThermalCrystals.Ground.JOrigin
