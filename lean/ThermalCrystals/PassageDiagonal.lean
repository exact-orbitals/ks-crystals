import ThermalCrystals.Passage
import ThermalCrystals.PassageSingular

/-!
# The diagonal grid family for the Bloch inverse

Fix any positive mesh
sizes tending to infinity. Select the grid inverses at those sizes *before*
extracting the residuals. Keep the same subsequence, potentials, and grid
eigenbases in the weak limit, the common potential bounds, and the exact
finite-mesh density identity.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace ThermalCrystals.Passage

/-- Along any diverging mesh, the actual approximating grid potentials have a
uniform potential-exponent bound. Their singular pieces converge strongly and
their residuals converge weakly on one subsequence. The normalized grid
identities hold simultaneously off one cell-null set. -/
theorem diagonal_grid_witnesses {L : Lattice} {β p C : ℝ} {ρ : Cell → ℝ}
    (hp : 3 / 2 < p) (hρ : R1Target L p ρ) (A : SmoothApprox L p ρ)
    (G : ℕ → ℕ) (hG : ∀ j, 0 < G j) (hGlim : Tendsto G atTop atTop)
    (hgrid : ∀ j, ∀ n : ℕ, 0 < n → ∃ v : Cell → ℝ, Kato L v ∧
      Nonempty (GridFDRep L β 0 v (A.ρs j) n) ∧
      eLpNorm (fun x => v x - A.gs j x / (4 * A.ρs j x)) (residExp p) μcell ≤
        ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (v : ℕ → Cell → ℝ) (b : Cell → ℝ)
      (E : ∀ j, GridFDRep L β 0 (v j) (A.ρs (φ j)) (G (φ j))),
      StrictMono φ ∧ Tendsto (G ∘ φ) atTop atTop ∧
      (∀ᵐ x ∂μcell, ∀ j, L.vol * A.ρs (φ j) x =
        ((G (φ j) : ℝ) ^ 3)⁻¹ * ∑ i : Fin 3 → Fin (G (φ j)),
          fibreDensity β 0 ((E j).E (gridPoint (G (φ j)) i)) x) ∧
      (∀ j, Kato L (v j)) ∧
      (∀ j, eLpNorm (v j) (ENNReal.ofReal (p0 p)) μcell ≤
        ENNReal.ofReal (4 * A.m)⁻¹ * ENNReal.ofReal A.K + ENNReal.ofReal C) ∧
      (∀ j, eLpNorm (fun x => v j x - A.gs (φ j) x / (4 * A.ρs (φ j) x))
        (residExp p) μcell ≤ ENNReal.ofReal C) ∧
      MemLp b (residExp p) μcell ∧ eLpNorm b (residExp p) μcell ≤ ENNReal.ofReal C ∧
      (∀ h : Cell → ℝ,
        MemLp h (ENNReal.ofReal ((3 * p0 p / (2 * (3 - p0 p))) /
          ((3 * p0 p / (2 * (3 - p0 p))) - 1))) μcell →
        Tendsto (fun j => ∫ x, (v j x - A.gs (φ j) x / (4 * A.ρs (φ j) x)) * h x ∂μcell)
          atTop (𝓝 (∫ x, b x * h x ∂μcell))) ∧
      Tendsto (fun j => eLpNorm (fun x => A.gs (φ j) x / (4 * A.ρs (φ j) x) -
        A.g x / (4 * ρ x)) (ENNReal.ofReal (p0 p)) μcell) atTop (𝓝 0) ∧
      Kato L (fun x => A.g x / (4 * ρ x) + b x) ∧
      eLpNorm (fun x => A.g x / (4 * ρ x) + b x) (ENNReal.ofReal (p0 p)) μcell ≤
        ENNReal.ofReal (4 * A.m)⁻¹ * ENNReal.ofReal A.K + ENNReal.ofReal C := by
  classical
  choose w hw E₀ hB using fun j => hgrid j (G j) (hG j)
  let s (j : ℕ) (x : Cell) := A.gs j x / (4 * A.ρs j x)
  let r (j : ℕ) := w j - s j
  have hr (j : ℕ) : MemLp (r j) (residExp p) μcell := (hB j).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨φ, b, hφ, hb, hbC, hweak⟩ := residual_weak_subseq hp hr hB
  let E (j : ℕ) := (E₀ (φ j)).some
  have hq : 1 ≤ ENNReal.ofReal (p0 p) :=
    ENNReal.one_le_ofReal.mpr (by linarith [p0_gt_three_halves hp])
  have hexp : ENNReal.ofReal (p0 p) ≤ residExp p :=
    ENNReal.ofReal_le_ofReal (residual_exponent_gt_p0 hp).le
  have hwb (j : ℕ) : eLpNorm (w j) (ENNReal.ofReal (p0 p)) μcell ≤
      ENNReal.ofReal (4 * A.m)⁻¹ * ENNReal.ofReal A.K + ENNReal.ofReal C := by
    have hid : w j = s j + r j := by simp [r]
    rw [hid]
    exact (eLpNorm_add_le hq).trans (add_le_add (A.singular_norm_le hp j)
      ((eLpNorm_le_eLpNorm_of_exponent_le hexp).trans (hB j)))
  obtain ⟨m, hm, hfloor⟩ := hρ.floor
  have hK := limit_potential_kato (L := L) (g := A.g) hp
    ((A.laplacian_limit_norm_le hp).trans_lt ENNReal.ofReal_lt_top)
    hρ.bounded.aestronglyMeasurable hm hfloor hb
  refine ⟨φ, w ∘ φ, b, E, hφ, hGlim.comp hφ.tendsto_atTop,
    ae_all_iff.mpr (fun j => (E j).density), fun j => hw (φ j), fun j => hwb (φ j),
    fun j => hB (φ j), hb, hbC, hweak, (A.singular_tendsto hρ hp).comp hφ.tendsto_atTop,
    hK.2, ?_⟩
  exact (eLpNorm_add_le hq).trans (add_le_add (A.singular_limit_norm_le hρ hp)
    ((eLpNorm_le_eLpNorm_of_exponent_le hexp).trans hbC))

end ThermalCrystals.Passage
