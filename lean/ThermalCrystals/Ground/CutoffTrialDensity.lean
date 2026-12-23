module

public import ThermalCrystals.Ground.AveragedRotationTrialCutoff
public import ThermalCrystals.Ground.AveragedRotationTrialDensity
public import ThermalCrystals.Ground.RestoredField

/-!
# The density of the cut-off state

The density of the cut-off state near the nuclei is bounded by twice the density at the nuclei of
the original state, plus a Hölder term.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport FieldWeightedJets


/-- The energy of the electric field is a symmetric function of the electrons. -/
theorem restoredFieldEnergy_comp_perm {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) (a D : ℝ) (c : Phys)
    (q : Fin (spectators M l) → Cell × Fin 2) (σ : Equiv.Perm (Fin (spectators M l))) :
    restoredFieldEnergy E η a D c (q ∘ σ) = restoredFieldEnergy E η a D c q := by
  let S := Λ.supercell l hl
  let z := reducePosition S c
  let q₁ := tagJoin (particles_succ M hl) ((z, 0), q ∘ σ)
  let q₂ := tagJoin (particles_succ M hl) ((z, 0), q)
  have hcharge (θ : Cell) :
      smearedCharge S η (chargeList M hl q₁) θ = smearedCharge S η (chargeList M hl q₂) θ := by
    change smearedCharge S η (clampedCharges M l hl ++ electronCharges q₁) θ =
      smearedCharge S η (clampedCharges M l hl ++ electronCharges q₂) θ
    rw [show electronCharges q₁ = ((-1 : ℝ), z) :: electronCharges (q ∘ σ) from
        electronCharges_tagJoin_eq (particles_succ M hl) z 0 (q ∘ σ),
      show electronCharges q₂ = ((-1 : ℝ), z) :: electronCharges q from
        electronCharges_tagJoin_eq (particles_succ M hl) z 0 q]
    simp only [smearedCharge, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      electronCharges, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => (-1 : ℝ) * periodizedSmear S η.profile (θ - (q i).1))]
  have hchart :
      smearChart S E.cell.green η (chargeList M hl q₁) (toCoord S c) =
        smearChart S E.cell.green η (chargeList M hl q₂) (toCoord S c) := by
    funext x
    unfold smearChart smearedPotential
    simp only [hcharge]
  change CubePartition.fieldEnergy (closedBall (0 : Phys) (2 * D + a))
      (smearChart S E.cell.green η (chargeList M hl q₁) (toCoord S c)) =
    CubePartition.fieldEnergy (closedBall (0 : Phys) (2 * D + a))
      (smearChart S E.cell.green η (chargeList M hl q₂) (toCoord S c))
  rw [hchart]

private theorem masked_column_symmetric {S : Lattice} {n : ℕ}
    (v w : ColumnSpace S n) (hSym : ColumnNormSymm S w)
    (b : ColumnIndex n → ℝ) (hPerm : ∀ σ p, b (spectatorPermIndex σ p) = b p)
    (m : ℝ) (hMask : ∀ᵐ p ∂columnMeasure S n, v p = (b p / m) • w p) :
    ColumnNormSymm S v := by
  intro σ
  have hPermMask := (measurePreserving_spectatorPermIndex S σ).quasiMeasurePreserving.ae hMask
  filter_upwards [hMask, hPermMask, hSym σ] with p hp hπ hwp
  change ‖v (spectatorPermIndex σ p)‖ = ‖v p‖
  change ‖w (spectatorPermIndex σ p)‖ = ‖w p‖ at hwp
  rw [hπ, hp, norm_smul, norm_smul, hPerm σ p, hwp]

/-- The normalized cut-off state has a measurable density. Near every nucleus it is nonnegative
and at most twice the density of the original state at the nucleus plus a Hölder term of exponent
`1/8`. -/
theorem cutoffTrial_density {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    {m : ℕ} (hn : spectators M l = m + 1)
    (w : ColumnSpace (Λ.supercell l hl) (spectators M l))
    (hSym : ColumnNormSymm (Λ.supercell l hl) w)
    (ρw : Cell → ℝ) (hw : IsColumnDensity (Λ.supercell l hl) w ρw)
    (η : NeutralSmear) (a : ℝ) (c : Phys) {D C r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hHolder : NuclearHolder M (Λ.supercell l hl) c (3 * D) ρw C (1 / 8 : ℝ) r₀)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hRange : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hOne : ∀ s ≤ 1, χ s = 1) {T : ℝ} (hT : 0 < T) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let F := fun p : ColumnIndex n => restoredFieldEnergy E η a D c p.2.2
    let b := fun p => χ (F p / T)
    let u := spectatorMul S n b w
    let v := normalizeColumn u
    ENNReal.ofReal (1 / 2 : ℝ) ≤ ∫⁻ p in {p | F p ≤ T}, ‖w p‖ₑ ^ 2 ∂columnMeasure S n →
    ∃ ρ : Cell → ℝ, IsColumnDensity S v ρ ∧ Measurable ρ ∧ ‖v‖ = 1 ∧
      Measurable (ρ ∘ reducePosition S) ∧ (∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρ (reducePosition S x)) ∧
      (∀ i ∈ nucleiBall M c (3 * D), ρw (reducePosition S (crystalNucleus M i)) ≤ C) ∧
      (∀ i ∈ nucleiBall M c (3 * D), ∀ᵐ x ∂(volume : Measure Phys),
        ‖x - crystalNucleus M i‖ ≤ r₀ →
          ρ (reducePosition S x) ≤ 2 * ρw (reducePosition S (crystalNucleus M i)) +
            (2 * C) * ‖x - crystalNucleus M i‖ ^ (1 / 8 : ℝ)) := by
  intro S n F b u v hGood
  have hF : Measurable F :=
    (restoredFieldEnergy_measurable E η a D c).comp (measurable_snd.comp measurable_snd)
  obtain ⟨hu, hvNorm, hMask⟩ :=
    normalized_field_cutoff_trial w F hF χ hχ hRange hOne hT hGood
  have hb (σ) (p : ColumnIndex n) : b (spectatorPermIndex σ p) = b p := by
    change χ (restoredFieldEnergy E η a D c (p.2.2 ∘ σ) / T) =
      χ (restoredFieldEnergy E η a D c p.2.2 / T)
    rw [restoredFieldEnergy_comp_perm]
  have hvSym : ColumnNormSymm S v :=
    masked_column_symmetric v w hSym b hb ‖u‖ (hMask.mono fun _ hp => hp.2)
  let ρslice := fun θ => (n : ℝ) * ‖columnFirstSpectator S hn v θ‖ ^ 2
  have hs : IsColumnDensity S v ρslice := columnDensity_isColumnDensity_slice S hn v hvSym
  obtain ⟨ρ, hρm, hρeq⟩ := hs.1.aestronglyMeasurable.aemeasurable
  have hv : IsColumnDensity S v ρ := columnDensity_isColumnDensity_congr_ae S v hs hρeq
  have hNonneg : ∀ᵐ θ ∂cellMeasure S, 0 ≤ ρ θ := hρeq.mono fun θ hθ => by
    rw [← hθ]
    exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  obtain ⟨hTrace, hComparison⟩ :=
    trial_nuclear_density_of_masked_column M v w ρ ρw hv hw b hu hMask c hr₀ hHolder
  exact ⟨ρ, hv, hρm, hvNorm, hρm.comp (measurable_reducePosition S),
    ae_reducePosition_of_ae_cellMeasure S hNonneg, hTrace, hComparison⟩

end ThermalCrystals.Ground.AveragedRotation
