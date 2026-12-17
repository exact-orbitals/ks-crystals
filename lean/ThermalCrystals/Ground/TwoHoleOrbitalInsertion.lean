import ThermalCrystals.Ground.GroundVariational

/-! # Isometric insertion of two orbitals into disjoint spectator holes -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

variable {S : Lattice} {n : ℕ}

/-- The spectator ket has zero amplitude whenever any particle is in the specified hole. -/
def VacantSpinHole (C : Set (Cell × Fin 2)) (u : FermionSpace S n) : Prop :=
  ∀ᵐ Y ∂fermionConfigMeasure S n, (∃ i, Y i ∈ C) → u.val Y = 0

private theorem insert_head_qmp (S : Lattice) (n : ℕ) :
    QuasiMeasurePreserving (fun q : Fin (n+1) → Cell × Fin 2 => q 0)
      (fermionConfigMeasure S (n+1)) (spaceSpinMeasure S) :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) 0).quasiMeasurePreserving

private theorem insert_tail_qmp (S : Lattice) (n : ℕ) :
    QuasiMeasurePreserving (fun q : Fin (n+1) → Cell × Fin 2 => q ∘ Fin.succ)
      (fermionConfigMeasure S (n+1)) (fermionConfigMeasure S n) :=
  Measure.quasiMeasurePreserving_snd.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) 0).quasiMeasurePreserving

/-- Creation in one mode preserves a disjoint empty hole, including after antisymmetrization. -/
theorem VacantSpinHole.createMode {C : Set (Cell × Fin 2)} {u : FermionSpace S n}
    (hu : VacantSpinHole C u) (f : OneMode S)
    (hf : ∀ᵐ z ∂spaceSpinMeasure S, z ∈ C → f z = 0) :
    VacantSpinHole C (PhysicalSpectator.createMode f u) := by
  classical
  let w := insertMode S n f u.val
  let m (q : Fin (n+1) → Cell × Fin 2) : ℝ := if ∃ i, q i ∈ C then 0 else 1
  have hw : ∀ᵐ q ∂fermionConfigMeasure S (n+1), (∃ i, q i ∈ C) → w q = 0 := by
    filter_upwards [insertMode_ae S f u.val, (insert_head_qmp S n).ae hf,
      (insert_tail_qmp S n).ae hu] with q hq hhead htail
    rintro ⟨i,hi⟩
    change (insertMode S n f u.val) q = 0
    rw [hq]
    cases i using Fin.cases with
    | zero => rw [hhead hi, zero_mul]
    | succ a => rw [htail ⟨a,hi⟩, mul_zero]
  have hm (σ : Equiv.Perm (Fin (n+1))) :
      ∀ᵐ q ∂fermionConfigMeasure S (n+1), m (q ∘ σ) = m q := by
    refine ae_of_all _ fun q => ?_
    have he : (∃ i, (q ∘ σ) i ∈ C) ↔ ∃ i, q i ∈ C := by
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨σ i,hi⟩
      · rintro ⟨i,hi⟩
        exact ⟨σ.symm i, by simpa using hi⟩
    simp only [m,he]
  have hmw : w =ᵐ[fermionConfigMeasure S (n+1)] fun q => (m q : ℂ) * w q := by
    filter_upwards [hw] with q hq
    by_cases h : ∃ i, q i ∈ C
    · simp [m,h,hq h]
    · simp [m,h]
  let P := (FermionSpace S (n+1)).orthogonalProjectionOnto
  have hp := projection_mul_ae m hm w w hmw
  let c : ℂ := Real.sqrt ((n:ℝ)+1)
  have hc : (PhysicalSpectator.createMode f u).val = c • (P w).val := rfl
  unfold VacantSpinHole
  rw [hc]
  filter_upwards [hp, Lp.coeFn_smul c (P w).val] with q hq hval h
  change (P w).val q = (m q : ℂ) * (P w).val q at hq
  simp [m,h] at hq
  rw [hval]
  simp [hq]

/-- The normalized creator multiplies the norm by the one-particle norm on a vacant hole. -/
theorem norm_sq_createMode_of_hole {C : Set (Cell × Fin 2)} (u : FermionSpace S n) (hu : VacantSpinHole C u)
    (f : OneMode S) (hf : ∀ᵐ z ∂spaceSpinMeasure S, z ∉ C → f z = 0) :
    ‖PhysicalSpectator.createMode f u‖^2 = ‖f‖^2 * ‖u‖^2 := by
  let w := insertMode S n f u.val
  let P := (FermionSpace S (n+1)).orthogonalProjectionOnto
  have hw : ∀ᵐ q ∂fermionConfigMeasure S (n+1), q 0 ∉ C → w q = 0 := by
    filter_upwards [insertMode_ae S f u.val, (insert_head_qmp S n).ae hf] with q hq hz h
    exact hq.trans (by rw [hz h, zero_mul])
  have a : inner ℂ (P w).val (P w).val = inner ℂ w (P w).val :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (P w) w
  rw [inner_insert_projection f u C hu w hw, inner_insertMode] at a
  simp only [inner_self_eq_norm_sq_to_K] at a
  have hp : ‖P w‖^2 = ((n : ℝ)+1)⁻¹ * (‖f‖^2 * ‖u‖^2) := by
    apply Complex.ofReal_injective
    push_cast
    exact a
  change ‖(Real.sqrt ((n:ℝ)+1) : ℂ) • (P w : FermionSpace S (n+1))‖^2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), hp]
  field_simp

/-- Two physical creation operators in disjoint holes act isometrically for normalized
orbitals. Each spin may be selected independently, since the holes are space-spin sets. -/
theorem norm_sq_twoHoleInsertion {C₁ C₂ : Set (Cell × Fin 2)} (hdis : Disjoint C₁ C₂)
    (u : FermionSpace S n) (hu₁ : VacantSpinHole C₁ u) (hu₂ : VacantSpinHole C₂ u)
    (f₁ f₂ : OneMode S)
    (hf₁ : ∀ᵐ z ∂spaceSpinMeasure S, z ∉ C₁ → f₁ z = 0)
    (hf₂ : ∀ᵐ z ∂spaceSpinMeasure S, z ∉ C₂ → f₂ z = 0) :
    ‖PhysicalSpectator.createMode f₁ (PhysicalSpectator.createMode f₂ u)‖^2 =
      ‖f₁‖^2 * (‖f₂‖^2 * ‖u‖^2) := by
  have havoid : ∀ᵐ z ∂spaceSpinMeasure S, z ∈ C₁ → f₂ z = 0 := hf₂.mono
    fun z hz hin => hz (fun h => Set.disjoint_left.mp hdis hin h)
  rw [norm_sq_createMode_of_hole _ (hu₁.createMode f₂ havoid) f₁ hf₁,
    norm_sq_createMode_of_hole u hu₂ f₂ hf₂]

end ThermalCrystals.Ground
