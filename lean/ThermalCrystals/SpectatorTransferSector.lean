module

public import ThermalCrystals.SpectatorGibbsTransfer
public import ThermalCrystals.SpectatorFixedSpin

/-! # The transfer preserves the spin sector, for orbitals of any norm -/

@[expose] public noncomputable section
open MeasureTheory NormedSpace ThermalCrystals.Interacting
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
theorem replacement_spinSector (S : Lattice) {n : ℕ} (s : Fin 2) (f u : SpinOrbital S) (hu : ‖u‖ = 1)
    (hfs : modeSpin s f) (hus : modeSpin s u) {ε : ℝ} (he : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (k : ℕ) (ψ : FermionSpace S (n+1))
    (hs : ψ.val ∈ SpinSector S (n+1) k) :
    (replacement S n u hu (sectorDamping S n he hh hp) f ψ).val ∈ SpinSector S (n+1) k := by
  let J := sectorDamping S n he hh hp
  let T := singleInsertionColumn S n u hu J ψ
  change (T f).val ∈ _
  by_cases hf : f = 0
  · simp [hf]
  have hu' := norm_normalize hf
  have hfs' : modeSpin s (normalize f) := by
    filter_upwards [hfs,Lp.coeFn_smul (‖f‖⁻¹) f] with t ht eqn ne
    change (‖f‖⁻¹ • f) t = 0
    rw [eqn]
    change ‖f‖⁻¹ • f t = 0
    rw [ht ne,smul_zero]
  have mem := dampedTransfer_all_spinSectors s (normalize f) u hu' hu hfs' hus he hh hp k ψ hs
  have unit : (T (normalize f)).val ∈ SpinSector S (n+1) k := by
    change (replacement S n u hu J (normalize f) ψ).val ∈ _
    rwa [replacement_unit _ _ hu' hu J]
  have scale : (‖f‖ : ℂ) • normalize f = f := norm_smul_normalize f
  have eqn : T f = (‖f‖ : ℂ) • T (normalize f) := by rw [← map_smul,scale]
  rw [eqn]
  exact (SpinSector S (n+1) k).smul_mem (‖f‖ : ℂ) unit

theorem insertionColumn_trace (S : Lattice) {N : ℕ} (τ : SpinTrace N) (s : Fin 2) (f u : SpinOrbital S)
    (hu : ‖u‖ = 1) (hfs : modeSpin s f) (hus : modeSpin s u) {ε : ℝ} (he : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (ψ : FermionSpace S N) (hs : ψ.val ∈ τ.space S) :
    (insertionColumn S u hu (fun n => sectorDamping S n he hh hp) ψ f).val ∈ τ.space S := by
  cases N with
  | zero => simp [insertionColumn]
  | succ n =>
    cases τ with
    | full => exact (replacement S n u hu _ f ψ).property
    | fixed k => exact replacement_spinSector S s f u hu hfs hus he hh hp k ψ hs

end ThermalCrystals.Spectator
