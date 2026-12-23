module

public import ThermalCrystals.TaggedHessianShellKinematics
public import ThermalCrystals.TaggedHessianPositionExchange

/-! # Averages over the electrons

The squared absolute value of an antisymmetric function is invariant under permutations of the
electrons. In an integral with a symmetric function, a weight in one electron may therefore be
replaced by the average of this weight over all electrons. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ThermalCrystals.Interacting

/-- The integral of a symmetric function times a weight in one electron is the same for every
electron. -/
theorem lintegral_tag_perm (S : Lattice) {N : ℕ} (hN : 1 ≤ N)
    (θ : Cell → ℝ≥0∞) (hθ : Measurable θ)
    (F : SectorConfig N → ℝ≥0∞) (hF : Measurable F)
    (hFperm : ∀ x (σ : Equiv.Perm (Fin N)), F (x ∘ σ) = F x)
    (ψ : SpaceSpinL2 S N) (hψ : ψ ∈ FermionSpace S N) (i : Fin N) :
    (∫⁻ x, θ (x i).1 * F x * ‖ψ x‖ₑ^2 ∂fermionConfigMeasure S N) =
      ∫⁻ x, θ (x ⟨0, hN⟩).1 * F x * ‖ψ x‖ₑ^2 ∂fermionConfigMeasure S N := by
  let i0 : Fin N := ⟨0, hN⟩
  let σ := Equiv.swap i0 i
  have mp : MeasurePreserving (fun x : SectorConfig N => x ∘ σ)
      (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl (Cell × Fin 2)) (fun _ => MeasurePreserving.id _)
  have hnorm : ∀ᵐ x ∂fermionConfigMeasure S N, ‖ψ (x ∘ σ)‖ₑ^2 = ‖ψ x‖ₑ^2 := by
    have perm := fermionPerm_apply_ae σ ψ
    rw [(mem_fermionSpace _).mp hψ σ] at perm
    have signed := perm.symm.trans (Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) ψ)
    filter_upwards [signed] with x hx
    change ψ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ x at hx
    rw [hx, eNorm_mul, mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hmeas : Measurable (fun x : SectorConfig N => θ (x i0).1 * F x * ‖ψ x‖ₑ^2) :=
    ((hθ.comp (measurable_fst.comp (measurable_pi_apply i0))).mul hF).mul
      ((Lp.stronglyMeasurable ψ).measurable.eNorm.pow_const 2)
  calc
    (∫⁻ x, θ (x i).1 * F x * ‖ψ x‖ₑ^2 ∂fermionConfigMeasure S N) =
        ∫⁻ x, θ ((x ∘ σ) i0).1 * F (x ∘ σ) * ‖ψ (x ∘ σ)‖ₑ^2
          ∂fermionConfigMeasure S N := by
      apply lintegral_congr_ae
      filter_upwards [hnorm] with x hx
      rw [hFperm, hx]
      simp [σ, i0]
    _ = _ := mp.lintegral_comp hmeas

/-- The number of electrons times the integral with a weight in the first electron is the integral
with the sum of the weights over all electrons. -/
theorem lintegral_tag_symmetrize (S : Lattice) {N : ℕ} (hN : 1 ≤ N)
    (θ : Cell → ℝ≥0∞) (hθ : Measurable θ)
    (F : SectorConfig N → ℝ≥0∞) (hF : Measurable F)
    (hFperm : ∀ x (σ : Equiv.Perm (Fin N)), F (x ∘ σ) = F x)
    (ψ : SpaceSpinL2 S N) (hψ : ψ ∈ FermionSpace S N) :
    (N : ℝ≥0∞) * ∫⁻ x, θ (x ⟨0, hN⟩).1 * F x * ‖ψ x‖ₑ^2 ∂fermionConfigMeasure S N =
      ∫⁻ x, (∑ i, θ (x i).1) * F x * ‖ψ x‖ₑ^2 ∂fermionConfigMeasure S N := by
  have hmeas (i : Fin N) : Measurable (fun x : SectorConfig N => θ (x i).1 * F x * ‖ψ x‖ₑ^2) :=
    ((hθ.comp (measurable_fst.comp (measurable_pi_apply i))).mul hF).mul
      ((Lp.stronglyMeasurable ψ).measurable.eNorm.pow_const 2)
  calc
    (N : ℝ≥0∞) * ∫⁻ x, θ (x ⟨0, hN⟩).1 * F x * ‖ψ x‖ₑ^2 ∂fermionConfigMeasure S N =
        ∑ _i : Fin N, ∫⁻ x, θ (x ⟨0, hN⟩).1 * F x * ‖ψ x‖ₑ^2 ∂fermionConfigMeasure S N := by
      simp
    _ = ∑ i : Fin N, ∫⁻ x, θ (x i).1 * F x * ‖ψ x‖ₑ^2 ∂fermionConfigMeasure S N := by
      apply Finset.sum_congr rfl
      intro i _
      exact (lintegral_tag_perm S hN θ hθ F hF hFperm ψ hψ i).symm
    _ = ∫⁻ x, ∑ i : Fin N, θ (x i).1 * F x * ‖ψ x‖ₑ^2 ∂fermionConfigMeasure S N := by
      rw [lintegral_finsetSum Finset.univ (fun i _ => hmeas i)]
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [Finset.sum_mul, Finset.sum_mul]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The same identity for the Gibbs eigenfunctions. -/
theorem GibbsCell.lintegral_tag_symmetrize (B : GibbsCell M β l hl)
    (θ : Cell → ℝ≥0∞) (hθ : Measurable θ)
    (F : SectorConfig (M.q*l^3) → ℝ≥0∞) (hF : Measurable F)
    (hFperm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), F (x ∘ σ) = F x) (t : ℕ) :
    ((M.q*l^3 : ℕ) : ℝ≥0∞) *
        ∫⁻ x, θ (x ⟨0, particles_pos M hl⟩).1 * F x * ‖B.ψ t x‖ₑ^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) =
      ∫⁻ x, (∑ i, θ (x i).1) * F x * ‖B.ψ t x‖ₑ^2
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) :=
  _root_.ThermalCrystals.Interacting.lintegral_tag_symmetrize
    (Λ.supercell l hl) (particles_pos M hl) θ hθ F hF hFperm
    (B.ψ t) (B.orbitalKets_fermionic t)

end ThermalCrystals.Interacting
