import ThermalCrystals.GridSelectedGround
import ThermalCrystals.Uniqueness.Coercivity

/-! Specializations to fixed L² potentials and to the retained Euclidean
Kato form input. Both use the exact potential and basis of the grid inverse. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer
open QuotientThermal

/-- Bottom energy, actual occupation powers, and all absolute moments
uniform over the prescribed target class and positive mesh sizes. -/
def SelectedGroundEstimates (L : Lattice) (β m M K p : ℝ) (P : (Cell → ℝ) → Prop) : Prop :=
  ∃ B ≥ (0 : ℝ), ∃ Q ≥ (0 : ℝ), ∃ A : {r : ℝ // 0 ≤ r} → ℝ, (∀ r, 0 ≤ A r) ∧
    ∀ ρ g : Cell → ℝ, IsLaplacian L ρ g → (∀ x, m ≤ ρ x ∧ ρ x ≤ M) →
    eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K → ∀ {G}, 0 < G →
    ∀ v : Cell → ℝ, P v → ∀ R : GridFDRep L β 0 v ρ G,
    ∃ i₀ u, IsCanonicalGridGround R i₀ u ∧ |(R.E 0).ε i₀| ≤ B ∧
      ((∀ j, Summable fun n => fd β 0 (energy R j n)^(3/4 : ℝ)) ∧ occupationPower R (3/4) ≤ Q) ∧
      ∀ r : {s : ℝ // 0 ≤ s},
        (∀ j, Summable fun n => fd β 0 (energy R j n) * |energy R j n|^(r:ℝ)) ∧
        moment R (fun j n => |energy R j n|^(r:ℝ)) ≤ A r

private theorem selected_ground_of_class (L : Lattice) {β m M K p : ℝ} (hβ : 0 < β)
    (hm : 0 < m) (hp : 1 < p) (P : (Cell → ℝ) → Prop)
    (H : ∀ v, P v → Integrable v μcell ∧ ∃ S : ℝ,
      ∀ κ ∈ BZ, ∀ f, FormDom v f → -S * (inner2 f f).re ≤ (form L v κ f f).re) :
    SelectedGroundEstimates L β m M K p P := by
  obtain ⟨B,hB,Q,hQ,H₁⟩ := selected_ground_and_absolute_moments L (M := M) (K := K) hβ hm hp
  classical
  choose A hA H₂ using fun r : {s : ℝ // 0 ≤ s} => H₁ (r:ℝ) r.property
  refine ⟨B,hB,Q,hQ,A,hA,?_⟩
  intro ρ g hlap hρ hK G hG v hv R
  obtain ⟨hi,S,hs⟩ := H v hv
  have hh (r : {s : ℝ // 0 ≤ s}) := H₂ r ρ g hlap hρ hK hG v hi R S hs
  obtain ⟨i₀,u,hground,henergy,hocc,_⟩ := hh ⟨0,le_rfl⟩
  refine ⟨i₀,u,hground,henergy,hocc,?_⟩
  intro r
  obtain ⟨_,_,_,_,_,habs⟩ := hh r
  exact habs

/-- No uniform assumption on the L² norm of the inverse potentials. -/
theorem l2_selected_ground_and_absolute_moments (L : Lattice) {β m M K p : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hp : 1 < p) :
    SelectedGroundEstimates L β m M K p (fun v => MemLp v 2 μcell) :=
  selected_ground_of_class L hβ hm hp _ (fun v hv =>
    ⟨hv.integrable (by norm_num),fixed_l2_semibounded L hv⟩)

end ThermalCrystals.GridMinimizer
