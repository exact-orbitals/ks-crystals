import ThermalCrystals.GridAffineEstimates
import ThermalCrystals.GridFDKineticBootstrap
import ThermalCrystals.GridFaithfulGibbs

/-! Variational estimates for the concrete Fermi–Dirac matrices of a given
finite-grid inverse, with its own potential, basis, and spin occupations. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- Assemble the very matrices of the inverse witness into an admissible grid
state using its fixed-grid kinetic bootstrap. -/
def representedGridState {L : Lattice} {β : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hβ : 0 < β) (hG : 0 < G)
    (hρ : Integrable ρ μcell) (hV : Integrable (fun x => |v x| * ρ x) μcell) :
    GridStates L G := fun j =>
  ⟨Passage.fdMatrix β 0 (R.E (gridPoint G j)) (Passage.grid_fd_summable R hρ hG j),
    (BottomLower.fdMatrix_kinetic_of_form _ _ (BottomLower.grid_fd_kinetic_summable hβ R hG hρ hV j)).choose⟩

theorem representedGridState_density {L : Lattice} {β : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hβ : 0 < β) (hG : 0 < G)
    (hρ : Integrable ρ μcell) (hV : Integrable (fun x => |v x| * ρ x) μcell) :
    HasGridDensity hG (representedGridState R hβ hG hρ hV) ρ := by
  filter_upwards [R.density] with x hx
  simpa only [representedGridState,Passage.fdMatrix_density,gridWeight] using hx

/-- The fixed-grid Gibbs comparison for the actual FD witness, summed at
weight G⁻³ with both physical density pairings identified. -/
theorem representedGridState_gibbs {L : Lattice} {β M : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hβ : 0 < β) (hG : 0 < G) (hρ : Integrable ρ μcell)
    (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hv : Integrable v μcell)
    (hV : Integrable (fun x => |v x| * ρ x) μcell) {S : ℝ}
    (hs : ∀ κ ∈ BZ, ∀ f, FormDom v f → -S * (inner2 f f).re ≤ (form L v κ f f).re) :
    GridGibbsComparison hG hβ v ρ (representedGridState R hβ hG hρ hV) := by
  let γ := representedGridState R hβ hG hρ hV
  have hd := representedGridState_density R hβ hG hρ hV
  intro σ η hη hi hU
  obtain ⟨U,hU⟩ := hU
  have ha := grid_density_pair_integrable hG γ hd hM hv
  have hb := grid_density_pair_integrable hG η hη hU hv
  have hj (j : Fin 3 → Fin G) := GridGibbs.fd_freeEnergy_potential_le L (gridPoint_mem_BZ hG j)
    hv.aestronglyMeasurable (R.E (gridPoint G j)) hβ (Passage.grid_fd_summable R hρ hG j)
    (η j).matrix (hi j) (γ j).finite_kinetic (η j).finite_kinetic (ha j).1 (hb j).1
    S (hs _ (gridPoint_mem_BZ hG j))
  have H := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j))
    (gridWeight_pos hG).le
  change gridObjective hG β hβ γ + _ ≤ gridObjective hG β hβ η + _
  rw [← grid_potential_integral hG γ hd (fun j => (ha j).2),
    ← grid_potential_integral hG η hη (fun j => (hb j).2)]
  simpa only [gridObjective,gridFreeEnergy,Finset.sum_add_distrib,mul_add,γ,representedGridState] using H

/-- Upper and lower pointwise bounds on the target make both signed and
absolute integrals against a fixed L¹ potential legitimate. -/
theorem target_potential_integrable {v ρ : Cell → ℝ} {m M : ℝ}
    (hv : Integrable v μcell) (hρ : Integrable ρ μcell) (hm : 0 ≤ m)
    (h : ∀ x, m ≤ ρ x ∧ ρ x ≤ M) :
    Integrable (fun x => |v x| * ρ x) μcell ∧ Integrable (fun x => v x * ρ x) μcell := by
  have htop := memLp_top_of_bound hρ.aestronglyMeasurable M (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hm.trans (h x).1)]; exact (h x).2)
  exact ⟨(memLp_one_iff_integrable.mpr hv.abs).integrable_mul htop,
    (memLp_one_iff_integrable.mpr hv).integrable_mul htop⟩

/-- The mesh size and target approach only after the constant is fixed. The
semibound may depend on the individual potential or mesh and need not be
estimated in terms of the data. -/
theorem represented_uniform_kinetic_and_means (L : Lattice) {β m M K p : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hp : 1 < p) :
    ∃ C ≥ (0 : ℝ), ∀ ρ g : Cell → ℝ, ∀ hlap : IsLaplacian L ρ g,
      ∀ hρ : ∀ x, m ≤ ρ x ∧ ρ x ≤ M, eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∀ {G}, ∀ hG : 0 < G, ∀ v : Cell → ℝ, ∀ hv : Integrable v μcell,
      ∀ R : GridFDRep L β 0 v ρ G, ∀ S : ℝ,
      (∀ κ ∈ BZ, ∀ f, FormDom v f → -S * (inner2 f f).re ≤ (form L v κ f f).re) →
      let hV := (target_potential_integrable hv hlap.1 hm.le hρ).1
      gridKinetic hG (representedGridState R hβ hG hlap.1 hV) ≤ C ∧
        |L.vol*(∫ x, v x*ρ x ∂μcell)| ≤ C ∧ |∫ x, v x ∂μcell| ≤ C := by
  obtain ⟨C,hC,h⟩ := uniform_gibbs_kinetic_and_means L (M := M) (K := K) hβ hm hp
  refine ⟨C,hC,?_⟩
  intro ρ g hlap hρ hK G hG v hv R S hs
  obtain ⟨ha,hb⟩ := target_potential_integrable hv hlap.1 hm.le hρ
  exact h ρ g hlap hρ hK hG v _ hv hb (representedGridState_gibbs R hβ hG hlap.1
    (Eventually.of_forall fun x => (hρ x).2) hv ha hs)

end ThermalCrystals.GridMinimizer
