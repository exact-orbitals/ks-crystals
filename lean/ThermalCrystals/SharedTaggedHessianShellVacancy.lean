import ThermalCrystals.SharedTaggedHessianGateTransfer
import ThermalCrystals.SharedTaggedHessianGate
import ThermalCrystals.SharedTaggedHessianWindows

/-! Vacancy and bounded overlap for the actual smooth dyadic selectors
applied to physical alternating kets. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary.TaggedHessian
open PhysicalSpectator

def physicalShell (S : Lattice) (n : ℕ) (χ : C(Cell,ℝ)) (j : ℕ) : FermionSpace S n →L[ℂ] FermionSpace S n :=
  countMultiplier S n χ ⟨shellGate j,shellProfile_smooth.continuous.comp (continuous_const.add continuous_id |>.div_const _)⟩

theorem physicalShell_cap (S : Lattice) {n : ℕ} (χ : C(Cell,ℝ)) (nonneg : ∀ x,0≤χ x)
    (j : ℕ) (W : Set Cell) (plateau : ∀ x ∈ W,χ x=1) (u : FermionSpace S n) :
    ∀ᵐ q ∂fermionConfigMeasure S n, (physicalShell S n χ j u).val q ≠ 0 →
      taggedCount W q ≤ 4*(2:ℝ)^j := by
  let F : C(ℝ,ℝ) := ⟨shellGate j,shellProfile_smooth.continuous.comp (continuous_const.add continuous_id |>.div_const _)⟩
  filter_upwards [countMultiplier_ae S χ F u] with q h
  intro alive
  let m := ∑ i,χ (q i).1
  have high : 1+m ≤ 4*(2:ℝ)^j := by
    by_contra! ht
    have zero : shellGate j m=0 := shellProfile_vanish (.inr ((le_div_iff₀ (by positivity : (0:ℝ)<2^j)).mpr ht.le))
    change (physicalShell S n χ j u).val q = (shellGate j m:ℂ)*_ at h
    exact alive (h.trans (by rw [zero];simp))
  have le : taggedCount W q ≤ m := by
    classical
    rw [show taggedCount W q = ∑ i, if (q i).1∈W then (1:ℝ) else 0 by simp [taggedCount,regionTagCount]]
    exact Finset.sum_le_sum fun i _ => by split_ifs with e; rw [plateau _ e]; exact nonneg _
  linarith

theorem physicalShell_vacancy (S : Lattice) {n J : ℕ} (χ : C(Cell,ℝ)) (nonneg : ∀ x,0≤χ x) (j : ℕ)
    (f : Lp ℂ 2 (spaceSpinMeasure S)) (g : Fin J → Lp ℂ 2 (spaceSpinMeasure S))
    (unit : ∀ t, ‖g t‖=1) (E : Fin J → Set Cell) (hm : ∀ t, MeasurableSet (E t))
    (supp : ∀ t, ∀ᵐ x ∂spaceSpinMeasure S,x.1∉E t → g t x=0)
    (W : Set Cell) (plateau : ∀ x ∈ W,χ x=1) (inside : ∀ t,E t⊆W)
    (distinct : Pairwise fun i k => Disjoint (E i) (E k)) (enough : 8*(2:ℝ)^j≤J) (hJ : 0<J)
    (u : FermionSpace S (n+2)) :
    let v := physicalShell S (n+2) χ j u
    ‖(createMode f).adjoint v‖^2 / 2 ≤ (J:ℝ)⁻¹ * ∑ k,‖createMode (g k) ((createMode f).adjoint v)‖^2 :=
  replacement_vacancy S _ f g unit E hm supp W inside distinct (by linarith : 2*(4*(2:ℝ)^j) ≤ J) hJ
    (physicalShell_cap S χ nonneg j W plateau u)
end ThermalCrystals.PhysicalBoundary.TaggedHessian
