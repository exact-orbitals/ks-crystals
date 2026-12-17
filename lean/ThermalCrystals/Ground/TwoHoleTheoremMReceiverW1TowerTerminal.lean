import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerRetained
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Root

/-! # The outgoing energy graph also pays the last kinetic X derivative -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] GraphTransport.graphInner
variable {n p : ℕ} {Q H Y : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private def terminalRows (J : Q →L[ℝ] H) (k : ℕ) (C : ℝ) (u : Column n H) : Prop :=
  ∃ R : List (Fin n) → Column n H, R [] = u ∧
    (∀ a, a.length < k+1 → HasHilbertWeakGradientN (R a) (fun j => R (j::a))) ∧
    (∀ a, a.length ≤ k+1 → ‖R a‖ ≤ C) ∧
    ∀ a, a.length ≤ k → ∃ z : energyGraph n J, energyValue (n := n) J z = R a ∧
      ‖z‖ ≤ C ∧ Real.sqrt 2 * ‖z‖ ≤ C

/-- Keep a reference energy vector through order k and its kinetic
values through k+1. The last row needs no additional transverse value. -/
def M1TowerTerminal (I : Q →L[ℝ] H) (k : ℕ) (C : ℝ) (u : Column n (Column 3 H)) : Prop :=
  terminalRows (n := n) (Q := ↥(energyGraph 3 I)) (H := Column 3 H)
    (energyValue (n := 3) I) k C u

set_option maxHeartbeats 650000 in
private theorem terminal_gradient (J : Q →L[ℝ] H) {C : ℝ}
    (U : List (Fin n) → Column n H)
    (grad : ∀ a, a.length < p → HasHilbertWeakGradientN (U a) (fun j => U (j::a)))
    (cost : ∀ a, a.length ≤ p → ‖U a‖ ≤ C)
    (ref : ∀ a, a.length ≤ p →
      ∃ z : energyGraph n J, energyValue (n := n) J z = U a ∧
        ‖z‖ ≤ C ∧ Real.sqrt 2 * ‖z‖ ≤ C) :
    terminalRows (n := n) J p C (U []) := by
  have select (a : List (Fin n)) : ∃ z : energyGraph n J, a.length ≤ p →
      energyValue (n := n) J z = U a ∧ ‖z‖ ≤ C ∧ Real.sqrt 2 * ‖z‖ ≤ C := by
    by_cases h : a.length ≤ p
    · obtain ⟨z,hz⟩ := ref a h
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun ha => (h ha).elim⟩
  choose z hz using select
  let R : List (Fin n) → Column n H
    | [] => U []
    | i::a => if a.length < p then U (i::a) else energyGradient (n := n) J i (z a)
  have low (a : List (Fin n)) (ha : a.length ≤ p) : R a = U a := by
    cases a with
    | nil => rfl
    | cons i a => simp only [R, ite_eq_left (show a.length < p from ha)]
  refine ⟨R,rfl,?_,?_,fun a ha => ⟨z a,(hz a ha).1.trans (low a ha).symm,(hz a ha).2⟩⟩
  · intro a ha
    have le : a.length ≤ p := Nat.le_of_lt_succ ha
    rw [low a le]
    by_cases h : a.length < p
    · simpa only [R, ite_eq_left h] using grad a h
    · have row := energyValue_gradient (n := n) J (z a)
      rw [(hz a le).1] at row
      simpa only [R, ite_eq_right h] using row
  · intro a ha
    cases a with
    | nil => exact cost [] (Nat.zero_le _)
    | cons i a =>
      have le : a.length ≤ p := Nat.le_of_succ_le_succ ha
      by_cases h : a.length < p
      · simpa only [R, ite_eq_left h] using cost (i::a) h
      · simp only [R, ite_eq_right h]
        exact ((energyGradient (n := n) J i).le_of_opNorm_le
          (energyGradient_norm_le (n := n) J i) (z a)).trans (hz a le).2.2

/-- In the last X step both the source and the flux stop at their
original orders. Retain the gradient of the graph supplied by that
step instead of differentiating the source again. -/
theorem m1_tower_terminal (I : Q →L[ℝ] H)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    {D : ℝ} (hD : 1 ≤ D)
    (bounds : ∀ᵐ y ∂volume, ∀ z : Q, (1/D) * ‖z‖^2 ≤ inner ℝ (B y z) z ∧
      inner ℝ (B y z) z ≤ D * ‖z‖^2)
    (A : T.Carrier →L[ℝ] T.Carrier) (P : Column 3 H →L[ℝ] Column 3 H)
    (N : Column 3 H →L[ℝ] Y) {C : ℝ} :
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    ∀ cmp : J.comp A = P.comp J, P.toLinearMap.IsSymmetric →
    (∀ z, ‖A z‖^2 ≤ inner ℝ z (A (A z)) + ‖N (J z)‖^2) →
    ∀ (w : energyGraph n J) (G : Column n (Column 3 H)) (S : Column n T.Carrier),
      M1ReceiverEquation J A P cmp w G S →
    ∀ (g s u l : List (Fin n) → ℝ), TopZeroHasRows p G g → TopZeroHasRows (p+1) S s →
      TopZeroHasRows (p+1) (P.compLpL 2 volume (energyValue J w)) u →
      TopZeroHasRows (p+1) (N.compLpL 2 volume (energyValue J w)) l →
      (∀ a, a.length ≤ p+1 → u a ≤ C ∧ m1ReceiverPrice D g s u l a ≤ C ∧
        Real.sqrt 2 * m1ReceiverPrice D g s u l a ≤ C) →
      M1TowerTerminal I (p+1) C (P.compLpL 2 volume (energyValue J w)) := by
  intro J cmp sym ims w G S law g s u l hg hs hu hl cap
  obtain ⟨R,er,dr,nr⟩ := hg
  obtain ⟨F,ef,df,nf⟩ := hs
  obtain ⟨U,eu,du,nu⟩ := hu
  obtain ⟨L,el,dl,nl⟩ := hl
  rw [← eu]
  refine terminal_gradient (n := n) (p := p+1) (Q := ↥(energyGraph 3 I))
    (H := Column 3 H) (C := C) (energyValue (n := 3) I) U du
    (fun a ha => (nu a ha).trans (cap a ha).1) ?_
  intro a ha
  suffices h : ∃ z : energyGraph n J, energyValue (n := n) J z = U a ∧
      Real.sqrt D * ‖z‖ ≤ m1ReceiverPrice D g s u l a by
    obtain ⟨z,ez,nz⟩ := h
    refine (topZero_reference_graph I B T hD bounds z).elim fun y hy => ?_
    have price := hy.2.2.2.trans nz
    exact ⟨y,hy.1.trans ez,price.trans (cap a ha).2.1,
      (mul_le_mul_of_nonneg_left price (Real.sqrt_nonneg _)).trans (cap a ha).2.2⟩
  cases a with
  | nil =>
    have bd := m1_receiver_root_gain J A P N cmp sym ims w G S law
      (g := g []) (s := s []) (u := u []) (l := l [])
      (by rw [← er]; exact nr [] (by simp)) (by rw [← ef]; exact nf [] (by simp))
      (by rw [← eu]; exact nu [] (by simp)) (by rw [← el]; exact nl [] (by simp))
    exact ⟨transverseMask J A P cmp w,(transverseMask_value J A P cmp w).trans eu.symm,
      mul_le_mul_of_nonneg_left bd (Real.sqrt_nonneg _)⟩
  | cons i b =>
    have hb : b.length ≤ p := by simpa using ha
    refine (m1_receiver_ordered_gain J A P N cmp sym ims w b i R U L F
      (by rw [er,ef]; exact law) eu el (fun x h => dr x (h.trans_le hb))
      (fun x h => du x (by omega)) (fun x h => dl x (by omega))
      (fun x h => df x (by omega))).elim fun z hz => ?_
    exact ⟨z,hz.1,mul_le_mul_of_nonneg_left (hz.2.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (nr b hb) (Real.sqrt_nonneg 2)) (nf _ ha)) (nl _ ha)))
      (Real.sqrt_nonneg _)⟩

end ThermalCrystals.Ground.LiftRegularity
