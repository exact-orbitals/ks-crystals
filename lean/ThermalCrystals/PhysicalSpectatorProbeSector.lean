import ThermalCrystals.PhysicalSpectatorThermalProbe
import ThermalCrystals.PhysicalSpectatorFixedSpin

/-! # The physical output sector for arbitrary probe normalization -/
noncomputable section
open MeasureTheory NormedSpace ThermalCrystals.PhysicalBoundary
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

theorem probeTransfer_spinSector (S : Lattice) {n : ℕ} (s : Fin 2) (f u : Mode S) (hu : ‖u‖ = 1)
    (hfs : modeSpin s f) (hus : modeSpin s u) {ε : ℝ} (he : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (k : ℕ) (ψ : FermionSpace S (n+1))
    (hs : ψ.val ∈ SpinSector S (n+1) k) :
    (probeTransfer S n u hu (sectorDamping S n he hh hp) f ψ).val ∈ SpinSector S (n+1) k := by
  let J := sectorDamping S n he hh hp
  let T := probeColumn S n u hu J ψ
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
    change (probeTransfer S n u hu J (normalize f) ψ).val ∈ _
    rwa [probeTransfer_unit _ _ hu' hu J]
  have scale : (‖f‖ : ℂ) • normalize f = f := norm_smul_normalize f
  have eqn : T f = (‖f‖ : ℂ) • T (normalize f) := by rw [← map_smul,scale]
  rw [eqn]
  exact (SpinSector S (n+1) k).smul_mem (‖f‖ : ℂ) unit

theorem allProbeColumn_trace (S : Lattice) {N : ℕ} (τ : SpinTrace N) (s : Fin 2) (f u : Mode S)
    (hu : ‖u‖ = 1) (hfs : modeSpin s f) (hus : modeSpin s u) {ε : ℝ} (he : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (ψ : FermionSpace S N) (hs : ψ.val ∈ τ.space S) :
    (allProbeColumn S u hu (fun n => sectorDamping S n he hh hp) ψ f).val ∈ τ.space S := by
  cases N with
  | zero => simp [allProbeColumn]
  | succ n =>
    cases τ with
    | full => exact (probeTransfer S n u hu _ f ψ).property
    | fixed k => exact probeTransfer_spinSector S s f u hu hfs hus he hh hp k ψ hs

end ThermalCrystals.PhysicalSpectator
