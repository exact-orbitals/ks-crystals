module

public import ThermalCrystals.TaggedHessianCutoffTerm
public import ThermalCrystals.TaggedHessianKernel

/-! # The change of the Coulomb energy, summed over the plane waves

The removed orbitals are localized plane waves. By Parseval's identity, the sum over the plane
waves of the squared commutators with the Coulomb energy is an integral of the squared kernel

`K(x, t) = (V(x) - V(x with electron 0 at t)) g(x₀) θ(t) u(x with electron 0 at t)`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier


/-- **Sum over the plane waves.** The commutators of the moves with the potential are given by a
square summable family of vectors. The sum of their squared norms is at most `N` times the `L²`
integral of the kernel weighted with the number of electrons in the support `U` of the new
orbital. -/
theorem coulomb_columns {S : Lattice} {N : ℕ} (hN : 1 ≤ N) (V : SectorConfig N → ℝ) (g : SpinOrbital S)
    (θ : C(Cell,ℝ)) (s : Fin 2) (u : FermionSpace S N) (U : Set Cell) (hm : MeasurableSet U)
    (supp : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ U → g t = 0)
    (joint : MemLp (relocKernel S hN V g θ u) 2 ((fermionConfigMeasure S N).prod (spaceSpinMeasure S))) :
    ∃ R : (Fin 3 → ℤ) → FermionSpace S N,
      (∀ p z, inner ℂ z (R p) = replacementKernel S (cutoffPlaneWave S θ s p) g V z u) ∧
      Summable (fun p => ‖R p‖^2) ∧
      ∑' p, ‖R p‖^2 ≤ (N:ℝ) * ∫ q, electronCount U q *
        (∫ t, ‖relocKernel S hN V g θ u (q, t)‖^2 ∂spaceSpinMeasure S) ∂fermionConfigMeasure S N := by
  obtain ⟨n, rfl⟩ : ∃ m, N = m+1 := ⟨N-1, by omega⟩
  have i2 : Integrable (fun x => ‖relocKernel S hN V g θ u x‖^2)
      ((fermionConfigMeasure S (n+1)).prod (spaceSpinMeasure S)) :=
    joint.integrable_norm_pow (by norm_num)
  have i1 := i2.integral_prod_left
  have hc : Integrable (fun q => electronCount U q *
      ∫ t, ‖relocKernel S hN V g θ u (q, t)‖^2 ∂spaceSpinMeasure S) (fermionConfigMeasure S (n+1)) :=
    i1.bdd_mul (measurable_electronCount hm).aestronglyMeasurable (c := (n+1 : ℕ))
      (.of_forall fun q => by
        rw [Real.norm_of_nonneg (electronCount_le U q).1]; exact (electronCount_le U q).2)
  obtain ⟨R, hR, sm, bd⟩ := relocation_columns S V g θ s u U hm supp joint _ hc (.of_forall fun q => le_rfl)
  exact ⟨R, hR, sm, by push_cast at bd ⊢; exact bd⟩

theorem fin_prod_tsum {ι : Type*} (f : Fin 2 × ι → ℝ) (hf : ∀ e, 0 ≤ f e)
    (sf : ∀ s, Summable fun p => f (s, p)) : Summable f ∧ ∑' e, f e = ∑ s, ∑' p, f (s, p) := by
  have hs : Summable f := (summable_prod_of_nonneg hf).mpr ⟨sf, Summable.of_finite⟩
  exact ⟨hs, by rw [hs.tsum_prod' sf, tsum_fintype]⟩

theorem particles_pos {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) : 1 ≤ M.q*l^3 :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (pow_ne_zero 3 (by omega)))

end ThermalCrystals.Interacting
