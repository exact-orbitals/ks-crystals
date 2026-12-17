import ThermalCrystals.Ground.PerNucleusHolder
import ThermalCrystals.Ground.PointTraceGlue

/-!
# The D-uniform density premises of `signed_transport`

The one-bump cutoffs `nucleusCutoff S hr₀ (crystalNucleus M p)` of `PerNucleusHolder`, glued by
`gluedColumnDensity` of `PointTraceGlue`, give one density `ρ` that is a column density of `v`
and has the (C2) modulus on every ball `B_r(c)` with the constant `C B`. The constant `C` depends
only on `(Λ, t, γ)` and is chosen first; `B` bounds the physical `H^t` norms of the per-nucleus
localised coefficients and does not depend on `c`, `r` or the number of nuclei in `B_r(c)`.

* `colTrace_transport_premises_nucleusCutoff_near`: the same with per-nucleus hypotheses only
  for the nuclei within `r` of `c`; the cutoffs of the other nuclei are replaced by `0`.
-/

noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

/-- **D-uniform density premises, near nuclei only.** The per-nucleus hypotheses are needed
only for the nuclei within `r` of `c`. The density glues the one-bump cutoffs of those nuclei,
with the cutoff `0` for the others, so it depends on `c` and `r`. -/
theorem colTrace_transport_premises_nucleusCutoff_near (Λ : Lattice) {t γ : ℝ}
    (ht : 3 / 2 < t) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγt : γ < t - 3 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1)
      (v : ColumnSpace (Λ.supercell l hl) n) {r₀ : ℝ} (hr₀ : 0 < r₀) (B : ℝ) (c : Phys) (r : ℝ),
      ChartFits (Λ.supercell l hl) r₀ → ColumnSpectatorSymm (Λ.supercell l hl) v →
      (∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
        Summable (fun k => physicalFourierWeight (Λ.supercell l hl) k ^ t *
          ‖columnSpectatorCoeff (Λ.supercell l hl) hn
            (nucleusCutoff (Λ.supercell l hl) hr₀ (crystalNucleus M p)) v k‖ ^ 2)) →
      (∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
        (n : ℝ) * physicalSpectatorSobolevNormSq (Λ.supercell l hl) t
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
  refine colTrace_transport_premises_glued_near M _ hn v hsym _ (fun _ => B) c r r₀ C B γ hC0
    (fun p _ => measurable_nucleusCutoff hr₀ _ _)
    (fun p _ => ⟨1, abs_nucleusCutoff_le_one hr₀ _ _⟩)
    (fun p hp => colTrace_summable_norm_of_physical _ ht _ (hzs p hp)) (fun p _ => ?_)
    (fun p hp => hH M hl hn v hr₀ B hfit p (hzs p hp) (hB p hp)) (fun _ _ => le_rfl)
  refine colTrace_chartBall_mem_interior _ _ _ r₀ (isOpen_cellPoint_image_ball _ _ _)
    (nucleusCutoff_eq_one_on_ball hr₀ hfit _) fun y hy => ?_
  refine cellPoint_image_closedBall_subset_ball hr₀ _ _ ⟨_, ?_, rfl⟩
  rw [mem_closedBall_iff_norm, add_sub_cancel_left]
  exact hy

end Transport

end ThermalCrystals.Ground
