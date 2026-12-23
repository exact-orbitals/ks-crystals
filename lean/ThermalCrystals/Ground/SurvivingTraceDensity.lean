module

public import ThermalCrystals.Ground.GluedNuclearDensity
public import ThermalCrystals.Ground.OneHoleRegularity
public import ThermalCrystals.Ground.NuclearChartRegularity

/-! # Density of the normalized trace near the nuclei -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace ThermalCrystals.Ground

open Interacting FieldWeightedJets

variable {Λ : Lattice}

/-- The normalized trace has a density that is Hölder continuous of exponent `1 / 8` near every
nucleus of a ball, with a constant uniform along the sequence, and whose value at each nucleus is
the contact of the trace there. -/
theorem normalizedTrace_density_holder
    (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ r₀ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (h2ρ : 2 * r₀ ≤ ρ_c) (h2δ : 2 * r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ)
    (G : GroundSequence M)
    (hn : ∀ j, spectators M (G.size j) = (spectators M (G.size j) - 1) + 1)
    (a : ℕ → Fin (2 * k + 1)) {κ : ℝ} (hκ : 0 < κ)
    (hfloor : ∀ j, κ ≤ ‖oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)‖) :
    let S := fun j => Λ.supercell (G.size j) (G.size_pos j)
    let z := fun j => oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D > (0 : ℝ), ∀ᶠ j in atTop, ∃ ρ : Cell → ℝ,
      Transport.IsColumnDensity (S j) (normalizeColumn (z j)) ρ ∧
      Transport.NuclearHolder M (S j) c (3 * D) ρ C (1 / 8 : ℝ) r₀ ∧
      ∀ p ∈ nucleiBall M c (3 * D),
        ρ (reducePosition (S j) (crystalNucleus M p)) =
          secondElectronDensity (S j) (hn j) hr₀ (crystalNucleus M p) (z j) / ‖z j‖ ^ 2 := by
  classical
  intro S z
  obtain ⟨K, hK, hsite⟩ := nuclearFractionalBound_of_trace
    M c hc hδ hr₀ h2ρ h2δ
    k G hn a
  have ht : (3 / 2 : ℝ) < 7 / 4 := by norm_num
  obtain ⟨C, hC, hnear⟩ := Transport.exists_columnDensity_holder_near Λ
    (t := (7 / 4 : ℝ)) (γ := (1 / 8 : ℝ)) ht (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L, hfit⟩ := Transport.chartFits_supercell Λ r₀
  refine ⟨C * (K / κ ^ 2), mul_nonneg hC (div_nonneg hK (sq_nonneg κ)), ?_⟩
  intro D _
  let s := nucleiBall M c (3 * D)
  have hall : ∀ᶠ j in atTop, ∀ p : {p // p ∈ s},
      OneHoleNuclearFractionalSplitBound (S j) (hn j) hr₀ (7 / 4 : ℝ) (crystalNucleus M p.1) K
        (z j) :=
    eventually_all.2 (fun p => hsite p.1)
  filter_upwards [G.size_tendsto.eventually_ge_atTop L, hall] with j hj hsites
  let v := normalizeColumn (z j)
  have hfitj : Transport.ChartFits (S j) r₀ := hfit _ (G.size_pos j) hj
  have hinv : (‖z j‖⁻¹) ^ 2 * K ≤ K / κ ^ 2 := by
    rw [div_eq_inv_mul, inv_pow]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le (hfloor j) 2)) hK
  have hv (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : ‖crystalNucleus M p - c‖ ≤ 3 * D) :
      OneHoleNuclearFractionalSplitBound (S j) (hn j) hr₀ (7 / 4 : ℝ) (crystalNucleus M p)
        (K / κ ^ 2) v :=
    ((hsites ⟨p, mem_nucleiBall.mpr hp⟩).real_smul ‖z j‖⁻¹).mono_K hinv
  have hsum (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : ‖crystalNucleus M p - c‖ ≤ 3 * D) :=
    (summable_columnSpectatorCoeff_iff_nuclearChartCutoff (S j) (hn j) hr₀ (7 / 4 : ℝ)
      (crystalNucleus M p) v).mpr (hv p hp).1.1
  have hsym : Transport.ColumnNormSymm (S j) v :=
    Transport.columnNormSymm_smul _
      (columnSpectatorAntisymm_oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j))
  obtain ⟨hdens, hhold⟩ := hnear M (G.size_pos j) (hn j) v hr₀ (K / κ ^ 2) c
    (3 * D) hfitj hsym hsum (fun p hp =>
      (mul_supercellSobolevNormSq_columnSpectatorCoeff (S j) (hn j) hr₀ (7 / 4 : ℝ)
        (crystalNucleus M p) v).le.trans (hv p hp).1.2)
  refine ⟨_, hdens, hhold, fun p hp => ?_⟩
  refine (gluedDensity_near_contact M (S j) (hn j) v hr₀ hfitj c (3 * D)
    (fun q hq => Transport.columnDensity_summable_norm_of (S j) ht _ (hsum q hq))
    p (mem_nucleiBall.mp hp)).trans ?_
  unfold v normalizeColumn
  rw [secondElectronDensity_real_smul, inv_pow, div_eq_inv_mul]

end ThermalCrystals.Ground
