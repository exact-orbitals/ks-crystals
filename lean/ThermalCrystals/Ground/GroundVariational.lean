import ThermalCrystals.Ground.TaggedGraph
import ThermalCrystals.GibbsTrialPartition
import ThermalCrystals.PhysicalSpectatorInsertionGraph
import ThermalCrystals.PhysicalSpectatorCreationSum
import ThermalCrystals.PhysicalSpectatorProjectionGraph
import ThermalCrystals.PhysicalSpectatorCoulombAssembly

/-!
# The variational principle on the actual ground ensembles

`GroundCell.variational_lower`: for every antisymmetric `N`-electron vector `Φ` in the physical
`H²` graph domain whose Coulomb column is square integrable (so that `HΦ = KΦ + VΦ` is a vector
of `SpaceSpinL2`), the ground energy bounds the energy expectation from below:

`E₀ ‖Φ‖² ≤ Re ⟪Φ, KΦ + VΦ⟫`.

Proof: the eigensystem `ψ_n` of the `GibbsCell` is complete in the full fermionic sector
(`GroundCell.unrestricted`), so Parseval expands `⟪Φ, HΦ⟫ = ∑ conj ⟪ψ_n, Φ⟫ ⟪ψ_n, HΦ⟫`. The
symmetry of the physical graph (`GibbsCell.trial_graph_overlap`) gives `⟪ψ_n, HΦ⟫ = E_n ⟪ψ_n, Φ⟫`,
and every level is at least the ground energy (`GroundCell.groundEnergy_le`).

This is the operator-domain form of the variational principle. It is the form used by the
empty-shell trial states (`EmptyShellForm.lean`), which are built in the graph domain.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

namespace GroundCell

local notation "S" => Λ.supercell l hl
local notation "NN" => M.q * l ^ 3

private instance fermion_complete (N : ℕ) : CompleteSpace (FermionSpace S N) :=
  (fermionSpace_isClosed S N).completeSpace_coe

theorem ψ_mem_fermion (E : GroundCell M l hl) (n : ℕ) : E.cell.ψ n ∈ FermionSpace S NN := by
  have h := E.cell.member n
  rw [E.unrestricted] at h
  exact h

private def basisVec (E : GroundCell M l hl) (n : ℕ) : FermionSpace S NN :=
  ⟨E.cell.ψ n, E.ψ_mem_fermion n⟩

private theorem basisVec_ortho (E : GroundCell M l hl) : Orthonormal ℂ E.basisVec := by
  refine ⟨fun n => ?_, fun i j hij => ?_⟩
  · have := E.cell.ortho.1 n
    simpa [basisVec] using this
  · have := E.cell.ortho.2 hij
    simpa [basisVec, Submodule.coe_inner] using this

private theorem basisVec_span (E : GroundCell M l hl) :
    (Submodule.span ℂ (Set.range E.basisVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hf' : ∀ n, inner ℂ (E.cell.ψ n) (f : SpaceSpinL2 S NN) = 0 := by
    intro n
    have := (Submodule.mem_orthogonal' _ _).1 hf (E.basisVec n)
      (Submodule.subset_span ⟨n, rfl⟩)
    rw [← inner_conj_symm] at this
    simpa [basisVec, Submodule.coe_inner] using congrArg (starRingEnd ℂ) this
  have h0 := E.cell.complete (f : SpaceSpinL2 S NN) (by rw [E.unrestricted]; exact f.2) hf'
  exact Subtype.ext h0

/-- The eigensystem as a Hilbert basis of the full fermionic sector. -/
def groundBasis (E : GroundCell M l hl) : HilbertBasis ℕ ℂ (FermionSpace S NN) :=
  HilbertBasis.mkOfOrthogonalEqBot E.basisVec_ortho E.basisVec_span

theorem groundBasis_apply (E : GroundCell M l hl) (n : ℕ) :
    ((E.groundBasis n : FermionSpace S NN) : SpaceSpinL2 S NN) = E.cell.ψ n := by
  rw [groundBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

/-- **Variational principle (operator form).** For an antisymmetric vector `Φ` in the physical
`H²` graph domain with `H = KΦ + VΦ` square integrable, `E₀ ‖Φ‖² ≤ Re ⟪Φ, H⟫`. -/
theorem variational_lower (E : GroundCell M l hl) (Φ H : SpaceSpinL2 S NN)
    (hΦ : Φ ∈ FermionSpace S NN) (hg : sectorMemH2 S Φ)
    (hH : ∀ᵐ c ∂fermionConfigMeasure S NN,
      H c = sectorKinOp S Φ hg c + (coulomb M l hl E.cell.green c : ℂ) * Φ c) :
    E.groundEnergy * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ H).re := by
  let K := FermionSpace S NN
  let b := E.groundBasis
  let φ : K := ⟨Φ, hΦ⟩
  let P := K.orthogonalProjectionOnto
  let h : K := P H
  -- Parseval in the fermionic sector
  have hsum := b.hasSum_inner_mul_inner φ h
  have hφh : inner ℂ φ h = inner ℂ Φ H := by
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left φ H
  have hcoef : ∀ n, inner ℂ (b n) h = inner ℂ (E.cell.ψ n) H := by
    intro n
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b n) H, groundBasis_apply]
  have hcoefΦ : ∀ n, inner ℂ (b n) φ = inner ℂ (E.cell.ψ n) Φ := by
    intro n
    change inner ℂ ((b n : K) : SpaceSpinL2 S NN) Φ = _
    rw [groundBasis_apply]
  have heig : ∀ n, inner ℂ (E.cell.ψ n) H =
      (E.cell.levels.energy n : ℂ) * inner ℂ (E.cell.ψ n) Φ :=
    fun n => E.cell.trial_graph_overlap Φ H hg hH n
  have hconj : ∀ n, inner ℂ φ (b n) = conj (inner ℂ (E.cell.ψ n) Φ) := by
    intro n; rw [← hcoefΦ]; exact (inner_conj_symm (𝕜 := ℂ) φ (b n)).symm
  have hsq : ∀ n, (conj (inner ℂ (E.cell.ψ n) Φ) * inner ℂ (E.cell.ψ n) Φ).re =
      ‖inner ℂ (E.cell.ψ n) Φ‖ ^ 2 := by
    intro n; rw [mul_comm, Complex.mul_conj']; simp [← Complex.ofReal_pow]
  have hre : HasSum (fun n => E.cell.levels.energy n * ‖inner ℂ (E.cell.ψ n) Φ‖ ^ 2)
      (inner ℂ Φ H).re := by
    have := Complex.reCLM.hasSum hsum
    rw [hφh] at this
    refine this.congr_fun fun n => ?_
    simp only [Complex.reCLM_apply, hcoef, heig, hconj]
    rw [mul_left_comm, Complex.re_ofReal_mul, hsq]
  have hnorm : HasSum (fun n => ‖inner ℂ (E.cell.ψ n) Φ‖ ^ 2) (‖Φ‖ ^ 2) := by
    have := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner φ φ)
    have hφφ : (inner ℂ φ φ).re = ‖Φ‖ ^ 2 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) φ
      exact this.trans (by rfl)
    rw [Complex.reCLM_apply, hφφ] at this
    refine this.congr_fun fun n => ?_
    simp only [Complex.reCLM_apply, hconj, hcoefΦ, hsq]
  have hle : HasSum (fun n => E.groundEnergy * ‖inner ℂ (E.cell.ψ n) Φ‖ ^ 2)
      (E.groundEnergy * ‖Φ‖ ^ 2) := hnorm.mul_left _
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_right (E.groundEnergy_le n) (sq_nonneg _))
    hle hre

end GroundCell

/-! ## Packet insertion

A trial state for the empty-shell bound inserts a one-electron packet `f` in front of an
antisymmetric spectator vector `u` and antisymmetrizes. If `f` and its kinetic image vanish
outside a set `C` and `u` vanishes whenever a spectator lies in `C`, then all exchange terms of
the antisymmetrized state vanish: its norm, kinetic energy and potential energy are those of the
labelled product `f ⊗ u`, divided by the particle number. Combined with the variational principle
this is the energy test `insertion_energy_test`. -/

section Insertion

open PhysicalSpectator

variable {S : Lattice} {n : ℕ}

/-- One-electron space-spin modes of the supercell. -/
abbrev OneMode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

private instance fermion_complete' (S : Lattice) (N : ℕ) : CompleteSpace (FermionSpace S N) :=
  (fermionSpace_isClosed S N).completeSpace_coe

theorem perm_measurePreserving (S : Lattice) {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun x : Fin N → Cell × Fin 2 => x ∘ σ)
      (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
  measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

private theorem head_qmp (S : Lattice) (n : ℕ) :
    QuasiMeasurePreserving (fun q : Fin (n + 1) → Cell × Fin 2 => q 0)
      (fermionConfigMeasure S (n + 1)) (spaceSpinMeasure S) :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => spaceSpinMeasure S) 0).quasiMeasurePreserving

private theorem tail_qmp (S : Lattice) (n : ℕ) :
    QuasiMeasurePreserving (fun q : Fin (n + 1) → Cell × Fin 2 => q ∘ Fin.succ)
      (fermionConfigMeasure S (n + 1)) (fermionConfigMeasure S n) :=
  Measure.quasiMeasurePreserving_snd.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => spaceSpinMeasure S) 0).quasiMeasurePreserving

theorem inner_fermionPerm_left {N : ℕ} (σ : Equiv.Perm (Fin N)) (a b : SpaceSpinL2 S N) :
    inner ℂ (fermionPerm S σ a) b = inner ℂ a (fermionPerm S σ⁻¹ b) := by
  conv_lhs => rw [show b = fermionPerm S σ (fermionPerm S σ⁻¹ b) by
    rw [← fermionPerm_mul, mul_inv_cancel, fermionPerm_one]]
  exact fermionPerm_unitary σ a _

/-- **Exchange terms vanish.** If `u` vanishes whenever a spectator lies in `C` and `X` vanishes
whenever its first particle lies outside `C`, then `f ⊗ u` is orthogonal to every relabelling of
`X` that moves the first slot. -/
theorem inner_insert_perm_eq_zero (f : OneMode S) (u : SpaceSpinL2 S n) (C : Set (Cell × Fin 2))
    (hu : ∀ᵐ Y ∂fermionConfigMeasure S n, (∃ j, Y j ∈ C) → u Y = 0)
    (X : SpaceSpinL2 S (n + 1)) (hX : ∀ᵐ q ∂fermionConfigMeasure S (n + 1), q 0 ∉ C → X q = 0)
    (σ : Equiv.Perm (Fin (n + 1))) (hσ : σ 0 ≠ 0) :
    inner ℂ (insertMode S n f u) (fermionPerm S σ X) = 0 := by
  rw [L2.inner_def]
  have hX' := (perm_measurePreserving S σ).quasiMeasurePreserving.ae hX
  have hu' := (tail_qmp S n).ae hu
  refine integral_eq_zero_of_ae ?_
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hσ
  filter_upwards [insertMode_ae S f u, fermionPerm_apply_ae σ X, hX', hu'] with q h1 h2 h3 h4
  rw [h1, h2]
  by_cases hc : q (σ 0) ∈ C
  · have : u (q ∘ Fin.succ) = 0 := h4 ⟨j, by simpa [hj] using hc⟩
    simp [this]
  · have : X (q ∘ σ) = 0 := h3 (by simpa using hc)
    simp [this]

/-- Inner product of two labelled insertions. -/
theorem inner_insertMode (f g : OneMode S) (u z : SpaceSpinL2 S n) :
    inner ℂ (insertMode S n f u) (insertMode S n g z) = inner ℂ f g * inner ℂ u z := by
  let μ := spaceSpinMeasure S
  have hd := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (0 : Fin (n + 1))
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul,
    ← hd.integral_comp' (fun p : (Cell × Fin 2) × (Fin n → Cell × Fin 2) =>
      inner ℂ (f p.1) (g p.1) * inner ℂ (u p.2) (z p.2))]
  apply integral_congr_ae
  filter_upwards [insertMode_ae S f u, insertMode_ae S g z] with q h1 h2
  change inner ℂ _ _ = inner ℂ (f (q 0)) (g (q 0)) * inner ℂ (u (q ∘ Fin.succ)) (z (q ∘ Fin.succ))
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul]
  ring

/-- **Projection pairing.** For `X` supported where the first particle lies in `C`,
`⟪f ⊗ u, P X⟫ = (n+1)⁻¹ ⟪f ⊗ u, X⟫`, with `P` the fermionic projection. -/
theorem inner_insert_projection (f : OneMode S) (u : FermionSpace S n) (C : Set (Cell × Fin 2))
    (hu : ∀ᵐ Y ∂fermionConfigMeasure S n, (∃ j, Y j ∈ C) → u.val Y = 0)
    (X : SpaceSpinL2 S (n + 1)) (hX : ∀ᵐ q ∂fermionConfigMeasure S (n + 1), q 0 ∉ C → X q = 0) :
    inner ℂ (insertMode S n f u.val)
        (((FermionSpace S (n + 1)).orthogonalProjectionOnto X : FermionSpace S (n + 1)) :
          SpaceSpinL2 S (n + 1)) =
      ((n + 1 : ℂ)⁻¹) * inner ℂ (insertMode S n f u.val) X := by
  classical
  let w := insertMode S n f u.val
  have h1 : inner ℂ w (((FermionSpace S (n + 1)).orthogonalProjectionOnto X :
      FermionSpace S (n + 1)) : SpaceSpinL2 S (n + 1)) =
      inner ℂ (((FermionSpace S (n + 1)).orthogonalProjectionOnto w : FermionSpace S (n + 1)) :
        SpaceSpinL2 S (n + 1)) X :=
    (Submodule.inner_starProjection_left_eq_right _ w X).symm
  rw [h1, insertion_projection_slots S f u, inner_smul_left, sum_inner]
  have hterm : ∀ i : Fin (n + 1), inner ℂ (signedRelabel S (Equiv.swap 0 i) w) X =
      if i = 0 then inner ℂ w X else 0 := by
    intro i
    split_ifs with hi
    · subst hi
      change inner ℂ (((Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) 0) : ℤ) : ℂ) •
        fermionPerm S (Equiv.swap 0 0) w) X = _
      rw [Equiv.swap_self, show (Equiv.refl (Fin (n + 1)) : Equiv.Perm (Fin (n + 1))) = 1 from rfl,
        fermionPerm_one, Equiv.Perm.sign_one]
      simp
    · rw [signedRelabel, inner_smul_left, inner_fermionPerm_left, Equiv.swap_inv,
        inner_insert_perm_eq_zero f u.val C hu X hX _ (by simpa [Equiv.swap_apply_left] using hi), mul_zero]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 1)),
    show (starRingEnd ℂ) ((n + 1 : ℂ)⁻¹) = (n + 1 : ℂ)⁻¹ by simp]
  simp only [Finset.mem_univ, ite_true]; rfl

/-- A configuration potential that is symmetric almost everywhere commutes with the fermionic
projection. -/
theorem projection_mul_ae {N : ℕ} (V : (Fin N → Cell × Fin 2) → ℝ)
    (hV : ∀ σ : Equiv.Perm (Fin N), ∀ᵐ q ∂fermionConfigMeasure S N, V (q ∘ σ) = V q)
    (w Y : SpaceSpinL2 S N) (hY : Y =ᵐ[fermionConfigMeasure S N] fun q => (V q : ℂ) * w q) :
    ((((FermionSpace S N).orthogonalProjectionOnto Y : FermionSpace S N)) : SpaceSpinL2 S N) =ᵐ[
      fermionConfigMeasure S N]
      fun q => (V q : ℂ) * ((((FermionSpace S N).orthogonalProjectionOnto w :
        FermionSpace S N)) : SpaceSpinL2 S N) q := by
  rw [fermionProjection_eq_wedge, fermionProjection_eq_wedge]
  unfold chamberWedge
  have hall : ∀ᵐ q ∂fermionConfigMeasure S N, ∀ σ : Equiv.Perm (Fin N),
      (fermionPerm S σ Y) q = Y (q ∘ σ) ∧ (fermionPerm S σ w) q = w (q ∘ σ) ∧
      Y (q ∘ σ) = (V (q ∘ σ) : ℂ) * w (q ∘ σ) ∧ V (q ∘ σ) = V q := by
    rw [ae_all_iff]
    intro σ
    filter_upwards [fermionPerm_apply_ae σ Y, fermionPerm_apply_ae σ w,
      (perm_measurePreserving S σ).quasiMeasurePreserving.ae_eq_comp hY, hV σ] with q h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hsumY := Lp.coeFn_finsetSum Finset.univ (fun σ : Equiv.Perm (Fin N) =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ Y)
  have hsumw := Lp.coeFn_finsetSum Finset.univ (fun σ : Equiv.Perm (Fin N) =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ w)
  have hsY : ∀ᵐ q ∂fermionConfigMeasure S N, ∀ σ : Equiv.Perm (Fin N),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ Y) q =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (fermionPerm S σ Y) q := by
    rw [ae_all_iff]; intro σ; exact Lp.coeFn_smul _ _
  have hsw : ∀ᵐ q ∂fermionConfigMeasure S N, ∀ σ : Equiv.Perm (Fin N),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ w) q =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (fermionPerm S σ w) q := by
    rw [ae_all_iff]; intro σ; exact Lp.coeFn_smul _ _
  filter_upwards [Lp.coeFn_smul (((chamberStabilizer (∅ : Finset (Fin N))).card : ℂ)⁻¹)
      (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ Y),
    Lp.coeFn_smul (((chamberStabilizer (∅ : Finset (Fin N))).card : ℂ)⁻¹)
      (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ w),
    hsumY, hsumw, hsY, hsw, hall] with q e1 e2 e3 e4 e5 e6 e7
  rw [e1, e2, Pi.smul_apply, Pi.smul_apply, e3, e4, Finset.sum_apply, Finset.sum_apply,
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [e5 σ, e6 σ, (e7 σ).1, (e7 σ).2.1, (e7 σ).2.2.1, (e7 σ).2.2.2]
  ring

private theorem inner_self_ofReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- **Energy test of an inserted packet.** Let `V` be an almost everywhere symmetric
configuration potential for `N = n + 1` electrons whose Hamiltonian `K + V` satisfies the
variational principle at `E₀` on the antisymmetric graph domain. Insert a packet `f` in front of
an antisymmetric graph vector `u`, where `f` and its kinetic image vanish outside `C` and `u`
vanishes whenever a spectator lies in `C`. If `V · (f ⊗ u)` is square integrable (`Y`), then

`E₀ ‖f‖² ‖u‖² ≤ Re ⟪f, Kf⟫ ‖u‖² + ‖f‖² Re ⟪u, Ku⟫ + Re ⟪f ⊗ u, V (f ⊗ u)⟫`.

The trial state is the fermionic projection of `f ⊗ u`; all its exchange terms vanish. -/
theorem insertion_energy_test {N : ℕ} (hN : N = n + 1) (V : (Fin N → Cell × Fin 2) → ℝ)
    (hV : ∀ σ : Equiv.Perm (Fin N), ∀ᵐ q ∂fermionConfigMeasure S N, V (q ∘ σ) = V q)
    (E₀ : ℝ)
    (hvar : ∀ (Φ H : SpaceSpinL2 S N), Φ ∈ FermionSpace S N → ∀ hg : sectorMemH2 S Φ,
      (∀ᵐ c ∂fermionConfigMeasure S N, H c = sectorKinOp S Φ hg c + (V c : ℂ) * Φ c) →
      E₀ * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ H).re)
    (f : OneMode S) (hf : sectorMemH2 S (oneElectron S f))
    (u : FermionSpace S n) (hu : sectorMemH2 S u.val) (C : Set (Cell × Fin 2))
    (hfC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → f p = 0)
    (hKfC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → probeKinOp S f hf p = 0)
    (huC : ∀ᵐ Y ∂fermionConfigMeasure S n, (∃ j, Y j ∈ C) → u.val Y = 0)
    (Y : SpaceSpinL2 S (n + 1))
    (hY : Y =ᵐ[fermionConfigMeasure S (n + 1)]
      fun q => (V (q ∘ Fin.cast hN) : ℂ) * insertMode S n f u.val q) :
    E₀ * (‖f‖ ^ 2 * ‖u.val‖ ^ 2) ≤
      (inner ℂ f (probeKinOp S f hf)).re * ‖u.val‖ ^ 2 +
        ‖f‖ ^ 2 * (inner ℂ u.val (sectorKinOp S u.val hu)).re +
          (inner ℂ (insertMode S n f u.val) Y).re := by
  subst hN
  have hcast : ∀ q : Fin (n + 1) → Cell × Fin 2, q ∘ Fin.cast rfl = q := fun q => by
    funext i; simp
  simp only [hcast] at hY
  set w := insertMode S n f u.val with hw_def
  obtain ⟨hw, hKw⟩ := insertMode_graph S f hf u.val hu
  let K := FermionSpace S (n + 1)
  let P := K.orthogonalProjectionOnto
  obtain ⟨hΨ, hKΨ⟩ := fermionProjection_graph S w hw
  let H : SpaceSpinL2 S (n + 1) := (P (sectorKinOp S w hw) : SpaceSpinL2 S (n + 1)) + (P Y : _)
  have hH : ∀ᵐ c ∂fermionConfigMeasure S (n + 1),
      H c = sectorKinOp S (P w : SpaceSpinL2 S (n + 1)) hΨ c +
        (V c : ℂ) * (P w : SpaceSpinL2 S (n + 1)) c := by
    filter_upwards [Lp.coeFn_add (P (sectorKinOp S w hw) : SpaceSpinL2 S (n + 1)) (P Y : _),
      projection_mul_ae V hV w Y hY] with c h1 h2
    rw [h1, Pi.add_apply, h2, hKΨ]
  have key := hvar (P w : SpaceSpinL2 S (n + 1)) H (P w).2 hΨ hH
  -- supports in the first slot
  have hhead := head_qmp S n
  have hwC : ∀ᵐ q ∂fermionConfigMeasure S (n + 1), q 0 ∉ C → w q = 0 := by
    filter_upwards [insertMode_ae S f u.val, hhead.ae hfC] with q h1 h2 hq
    rw [hw_def, h1, h2 hq, zero_mul]
  have hKwC : ∀ᵐ q ∂fermionConfigMeasure S (n + 1), q 0 ∉ C → sectorKinOp S w hw q = 0 := by
    rw [hKw]
    filter_upwards [Lp.coeFn_add (insertMode S n (probeKinOp S f hf) u.val)
        (insertMode S n f (sectorKinOp S u.val hu)),
      insertMode_ae S (probeKinOp S f hf) u.val, insertMode_ae S f (sectorKinOp S u.val hu),
      hhead.ae hfC, hhead.ae hKfC] with q h0 h1 h2 h3 h4 hq
    rw [h0, Pi.add_apply, h1, h2, h3 hq, h4 hq, zero_mul, zero_mul, add_zero]
  have hYC : ∀ᵐ q ∂fermionConfigMeasure S (n + 1), q 0 ∉ C → Y q = 0 := by
    filter_upwards [hY, hwC] with q h1 h2 hq
    rw [h1, h2 hq, mul_zero]
  have proj := fun X hX => inner_insert_projection f u C huC X hX
  -- the norm and the energy of the trial state
  have hnorm : ‖(P w : SpaceSpinL2 S (n + 1))‖ ^ 2 = ((n : ℝ) + 1)⁻¹ * ‖w‖ ^ 2 := by
    have h1 : inner ℂ (P w : SpaceSpinL2 S (n + 1)) (P w : SpaceSpinL2 S (n + 1)) =
        inner ℂ w (P w : SpaceSpinL2 S (n + 1)) :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (P w) w
    rw [proj w hwC, inner_self_ofReal, inner_self_ofReal] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.ofReal_re] at h2
    rw [h2, show ((n : ℂ) + 1)⁻¹ = (((n : ℝ) + 1)⁻¹ : ℝ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  have henergy : inner ℂ (P w : SpaceSpinL2 S (n + 1)) H =
      ((n : ℂ) + 1)⁻¹ * (inner ℂ w (sectorKinOp S w hw) + inner ℂ w Y) := by
    simp only [H, inner_add_right]
    have a1 : inner ℂ (P w : SpaceSpinL2 S (n + 1)) (P (sectorKinOp S w hw) : SpaceSpinL2 S (n + 1))
        = inner ℂ w (P (sectorKinOp S w hw) : SpaceSpinL2 S (n + 1)) :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ w
    have a2 : inner ℂ (P w : SpaceSpinL2 S (n + 1)) (P Y : SpaceSpinL2 S (n + 1))
        = inner ℂ w (P Y : SpaceSpinL2 S (n + 1)) :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ w
    change inner ℂ (P w : SpaceSpinL2 S (n + 1)) (P (sectorKinOp S w hw) : SpaceSpinL2 S (n + 1)) +
      inner ℂ (P w : SpaceSpinL2 S (n + 1)) (P Y : SpaceSpinL2 S (n + 1)) = _
    rw [a1, a2, proj _ hKwC, proj Y hYC, mul_add]
  rw [hnorm, henergy, show ((n : ℂ) + 1)⁻¹ = (((n : ℝ) + 1)⁻¹ : ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.add_re] at key
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have key' : E₀ * ‖w‖ ^ 2 ≤ (inner ℂ w (sectorKinOp S w hw)).re + (inner ℂ w Y).re := by
    have := key
    rw [mul_left_comm] at this
    exact le_of_mul_le_mul_left this hpos
  -- product formulas
  have hww : ‖w‖ ^ 2 = ‖f‖ ^ 2 * ‖u.val‖ ^ 2 := by
    have h := inner_insertMode f f u.val u.val
    rw [inner_self_ofReal, inner_self_ofReal, inner_self_ofReal] at h
    rw [← Complex.ofReal_mul] at h
    exact Complex.ofReal_injective h
  have hKww : (inner ℂ w (sectorKinOp S w hw)).re =
      (inner ℂ f (probeKinOp S f hf)).re * ‖u.val‖ ^ 2 +
        ‖f‖ ^ 2 * (inner ℂ u.val (sectorKinOp S u.val hu)).re := by
    rw [hKw, inner_add_right, inner_insertMode, inner_insertMode, inner_self_ofReal,
      inner_self_ofReal, Complex.add_re, mul_comm, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [hww, hKww] at key'
  exact key'

end Insertion

/-! ## Permutation symmetry of the physical Coulomb energy -/

section Symmetry

private theorem pairSum_eq_half {N : ℕ} (F : Fin N → Fin N → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j ∈ Finset.Iio i, F i j = (∑ i, ∑ j, if i ≠ j then F i j else 0) / 2 := by
  classical
  have h1 : ∀ i, ∑ j ∈ Finset.Iio i, F i j = ∑ j, if j < i then F i j else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp
  simp only [h1]
  have h2 : (∑ i, ∑ j, if j < i then F i j else 0) = ∑ i, ∑ j, if i < j then F i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hF]
  have h3 : (∑ i, ∑ j, if i ≠ j then F i j else 0) =
      (∑ i, ∑ j, if j < i then F i j else 0) + ∑ i, ∑ j, if i < j then F i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  rw [h3, ← h2]; ring

/-- The physical Coulomb energy with an everywhere even Green representative is symmetric under
every relabelling of the electrons. -/
theorem coulomb_perm_of_even {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : ∀ x, G (-x) = G x) (σ : Equiv.Perm (Fin (M.q * l ^ 3)))
    (q : Fin (M.q * l ^ 3) → Cell × Fin 2) :
    coulomb M l hl G (q ∘ σ) = coulomb M l hl G q := by
  classical
  letI := M.fintypeSite
  have hF : ∀ (x : Fin (M.q * l ^ 3) → Cell × Fin 2) i j,
      G ((x i).1 - (x j).1) = G ((x j).1 - (x i).1) := fun x i j => by
    rw [← hG, neg_sub]
  have hpair : (∑ i, ∑ j ∈ Finset.Iio i, G (((q ∘ σ) i).1 - ((q ∘ σ) j).1)) =
      ∑ i, ∑ j ∈ Finset.Iio i, G ((q i).1 - (q j).1) := by
    rw [pairSum_eq_half _ (hF (q ∘ σ)), pairSum_eq_half _ (hF q)]
    congr 1
    simp only [Function.comp_apply]
    rw [← Equiv.sum_comp σ (fun i => ∑ j, if i ≠ j then G ((q i).1 - (q j).1) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then G ((q (σ i)).1 - (q j).1) else 0)]
    simp [σ.injective.ne_iff]
  unfold coulomb
  simp only at hpair ⊢
  rw [hpair]
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

/-- **Permutation symmetry.** The Coulomb energy of the actual Green function of a ground cell
is symmetric under every relabelling, almost everywhere. -/
theorem GroundCell.coulomb_perm_ae {M : NeutralMotif Λ} (E : GroundCell M l hl)
    (σ : Equiv.Perm (Fin (M.q * l ^ 3))) :
    ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3),
      coulomb M l hl E.cell.green (q ∘ σ) = coulomb M l hl E.cell.green q := by
  let G := E.cell.green
  let G' : Cell → ℝ := fun x => (G x + G (-x)) / 2
  have hG' : ∀ x, G' (-x) = G' x := fun x => by simp only [G', neg_neg]; ring
  have hae : G =ᵐ[μcell] G' := by
    filter_upwards [periodicGreen_ae_even E.cell.green_eq] with x hx
    change E.cell.green x = (E.cell.green x + E.cell.green (-x)) / 2
    rw [hx]; ring
  have h := coulomb_congr_ae M l hl hae
  have hσ := (perm_measurePreserving (Λ.supercell l hl) σ).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h, hσ] with q h1 h2
  simp only [Function.comp_apply] at h2
  rw [h2, h1, coulomb_perm_of_even M l hl hG' σ q]

end Symmetry

end ThermalCrystals.Ground
