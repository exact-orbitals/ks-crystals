import ThermalCrystals.Ground.TwoHoleOrbitalInsertion
import ThermalCrystals.PhysicalSpectatorTransferGraph

/-! # Kinetic testing of a fermionic creator on a vacant hole -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

variable {S : Lattice} {n : ℕ} {C : Set (Cell × Fin 2)}

private theorem inserted_head_support (g : OneMode S) (z : SpaceSpinL2 S n)
    (hg : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → g p = 0) :
    ∀ᵐ q ∂fermionConfigMeasure S (n+1), q 0 ∉ C → insertMode S n g z q = 0 := by
  have h := (Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) 0).quasiMeasurePreserving).ae hg
  filter_upwards [insertMode_ae S g z, h] with q he hq hmem
  exact he.trans (by rw [show g (q 0) = 0 from hq hmem, zero_mul])

/-- Only the bra needs a vacant hole. The labelled ket may have arbitrary spectator support,
so this equality applies to Fourier truncations of a spectator ket. -/
theorem inner_creator_projection_of_vacancy (f : OneMode S) (u : FermionSpace S n)
    (hu : VacantSpinHole C u) (X : SpaceSpinL2 S (n+1))
    (hX : ∀ᵐ q ∂fermionConfigMeasure S (n+1), q 0 ∉ C → X q = 0) :
    inner ℂ (createMode f u).val
      ((Real.sqrt ((n:ℝ)+1) : ℂ) • ((FermionSpace S (n+1)).orthogonalProjectionOnto X).val) =
      inner ℂ (insertMode S n f u.val) X := by
  let P := (FermionSpace S (n+1)).orthogonalProjectionOnto
  let w := insertMode S n f u.val
  let c := Real.sqrt ((n:ℝ)+1)
  change inner ℂ ((c:ℂ) • (P w).val) ((c:ℂ) • (P X).val) = inner ℂ w X
  have proj : inner ℂ (P w).val (P X).val = inner ℂ w (P X).val :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (P X) w
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, proj,
    inner_insert_projection f u C hu X hX]
  have hc : (c:ℂ)^2 = (n:ℂ)+1 := by
    have hc' : c^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
    exact_mod_cast hc'
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
  field_simp
  linear_combination (inner ℂ w X) * hc

/-- Cross kinetic energy against a smooth spectator test. The testing ket needs only
the kinetic graph; its Fourier truncations need not vanish on the hole. -/
theorem inner_creator_kinOp_of_vacancy (f : OneMode S) (hf : sectorMemH2 S (oneElectron S f))
    (u : FermionSpace S n) (hu : VacantSpinHole C u)
    (supp : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → f p = 0)
    (ksupp : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → probeKinOp S f hf p = 0)
    (z : FermionSpace S n) (hz : sectorMemH2 S z.val) :
    ∃ H : sectorMemH2 S (createMode f z).val,
    inner ℂ (createMode f u).val (sectorKinOp S (createMode f z).val H) =
      inner ℂ f (probeKinOp S f hf) * inner ℂ u.val z.val +
      (‖f‖^2 : ℝ) * inner ℂ u.val (sectorKinOp S z.val hz) := by
  obtain ⟨H,he⟩ := createMode_graph S f hf z hz
  refine ⟨H, ?_⟩
  rw [he]
  let X := insertMode S n (probeKinOp S f hf) z.val
  let Y := insertMode S n f (sectorKinOp S z.val hz)
  have suppSum : ∀ᵐ q ∂fermionConfigMeasure S (n+1), q 0 ∉ C → (X+Y) q = 0 := by
    filter_upwards [Lp.coeFn_add X Y, inserted_head_support _ z.val ksupp,
      inserted_head_support _ (sectorKinOp S z.val hz) supp] with q he hx hy hab
    exact he.trans (show X q + Y q = 0 by rw [show X q = 0 from hx hab, show Y q = 0 from hy hab, add_zero])
  rw [inner_creator_projection_of_vacancy f u hu (X+Y) suppSum, inner_add_right,
    inner_insertMode, inner_insertMode, inner_self_eq_norm_sq_to_K]
  norm_cast

end ThermalCrystals.Ground
