module

public import ThermalCrystals.Ground.PerNucleusHolder
public import ThermalCrystals.Ground.PointTraceGlue

/-!
# Hölder continuity of the density near the nuclei, uniformly in the ball

Densities of a column near the single nuclei, each obtained with a cutoff at this nucleus, are
combined into one density of the column. It is Hölder continuous near the nuclei within `r` of `c`
with the constant `C B`. The constant `C` depends only on the lattice and the exponents, and `B`
bounds the Sobolev norms of the column near the nuclei within `r` of `c`. Neither depends on `c`,
`r` or the number of these nuclei.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-- A density of `v` that is Hölder continuous near the nuclei within `r` of `c`, with a constant
that does not depend on `c` or `r`. The cutoffs of the other nuclei are replaced by `0`, so the
density depends on `c` and `r`. -/
theorem exists_columnDensity_holder_near (Λ : Lattice) {t γ : ℝ}
    (ht : 3 / 2 < t) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγt : γ < t - 3 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1)
      (v : ColumnSpace (Λ.supercell l hl) n) {r₀ : ℝ} (hr₀ : 0 < r₀) (B : ℝ) (c : Phys) (r : ℝ),
      ChartFits (Λ.supercell l hl) r₀ → ColumnNormSymm (Λ.supercell l hl) v →
      (∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
        Summable (fun k => supercellFourierWeight (Λ.supercell l hl) k ^ t *
          ‖columnSpectatorCoeff (Λ.supercell l hl) hn
            (nucleusCutoff (Λ.supercell l hl) hr₀ (crystalNucleus M p)) v k‖ ^ 2)) →
      (∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
        (n : ℝ) * supercellSobolevNormSq (Λ.supercell l hl) t
          (columnSpectatorCoeff (Λ.supercell l hl) hn
            (nucleusCutoff (Λ.supercell l hl) hr₀ (crystalNucleus M p)) v) ≤ B) →
      IsColumnDensity (Λ.supercell l hl) v (gluedColumnDensity (Λ.supercell l hl) hn
        (fun p => if ‖crystalNucleus M p - c‖ ≤ r then
          nucleusCutoff (Λ.supercell l hl) hr₀ (crystalNucleus M p) else fun _ => 0) v) ∧
      NuclearHolder M (Λ.supercell l hl) c r (gluedColumnDensity (Λ.supercell l hl) hn
        (fun p => if ‖crystalNucleus M p - c‖ ≤ r then
          nucleusCutoff (Λ.supercell l hl) hr₀ (crystalNucleus M p) else fun _ => 0) v)
        (C * B) γ r₀ := by
  obtain ⟨C, hC0, hH⟩ := nuclearHolder_nucleusCutoff Λ ht hγ0 hγ1 hγt
  refine ⟨C, hC0, fun M {l} hl {n m} hn v {r₀} hr₀ B c r hfit hsym hzs hB => ?_⟩
  refine gluedColumnDensity_holder_near M _ hn v hsym _ (fun _ => B) c r r₀ C B γ hC0
    (fun p _ => measurable_nucleusCutoff hr₀ _ _)
    (fun p _ => ⟨1, abs_nucleusCutoff_le_one hr₀ _ _⟩)
    (fun p hp => columnDensity_summable_norm_of _ ht _ (hzs p hp)) (fun p _ => ?_)
    (fun p hp => hH M hl hn v hr₀ B hfit p (hzs p hp) (hB p hp)) (fun _ _ => le_rfl)
  refine columnDensity_chartBall_mem_interior _ _ _ r₀ (isOpen_reducePosition_image_ball _ _ _)
    (nucleusCutoff_eq_one_on_ball hr₀ hfit _) fun y hy => ?_
  refine reducePosition_image_closedBall_subset_ball hr₀ _ _ ⟨_, ?_, rfl⟩
  rw [mem_closedBall_iff_norm, add_sub_cancel_left]
  exact hy

end Transport

end ThermalCrystals.Ground
