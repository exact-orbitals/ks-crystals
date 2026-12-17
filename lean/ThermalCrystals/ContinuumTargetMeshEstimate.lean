import ThermalCrystals.QuotientUniformNegative

/-! A priori norm control for a specified forward finite sampling of a
potential. The density is any continuous representative, with any mass. -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell
local notation "R" => C(Cell,ℝ)

/-- The same bound applies to every represented mesh, before its order,
density, or representing potential are specified. -/
theorem uniform_represented_mesh_bound (L : Lattice) {β m M K : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M) :
    ∃ P ≥ (0:ℝ), ∀ {v : V} {r : R} {l : V} {G : ℕ}, GridFDRep L β 0 v r G →
      0 < G → IsLaplacian L r l → (∀ x, m ≤ r x ∧ r x ≤ M) → ‖l‖ ≤ K → ‖v‖ ≤ P := by
  obtain ⟨C,hC,est⟩ := Interior.uniform_residual_of_campanato_of_continuous L
    (K:=K) (Interior.canonicalCampanatoGradient L) hβ hm hM
  let A := C + ENNReal.ofReal (1/(4*m))*ENNReal.ofReal K
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC.ne,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  refine ⟨A.toReal,ENNReal.toReal_nonneg,?_⟩
  intro v r l G B hG hLap box hl
  have hl' : eLpNorm (l : Cell → ℝ) 2 μcell ≤ ENNReal.ofReal K := by
    rw [←ofReal_lpNorm (Lp.memLp l)]
    exact ENNReal.ofReal_le_ofReal hl
  have hr := est B hG (Lp.memLp v) r.continuous hLap box hl'
  have h := Interior.potential_two_of_residual hm r.continuous.aestronglyMeasurable
    (.of_forall fun x => (box x).1) (le_refl (2:ℝ≥0∞)) (by norm_num : (2:ℝ≥0∞) ≤ 3)
    ENNReal.ofReal_lt_top hC hl' hr.2
  have hn : eLpNorm (v : Cell → ℝ) 2 μcell ≤ A := h.2.1
  exact ENNReal.toReal_mono hA hn

end ThermalCrystals.ContinuumTarget
