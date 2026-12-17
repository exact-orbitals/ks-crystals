import ThermalCrystals.GroundMoserFloor
import ThermalCrystals.GroundUniformCoefficient
import ThermalCrystals.GroundRegularizedMass

/-! Complete ground and occupation bounds, for one selected
finite-grid inverse. The direct L² specialization uses no elliptic input. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer
open QuotientThermal

/-- All bounds are chosen before the target, grid and representing inverse.
A single Γ index and its nonnegative normalized real modulus realize the
energy and the strictly positive essential lower bound for all moments. -/
def StrictGridGroundEstimates (L : Lattice) (β m M K p : ℝ) (P : (Cell → ℝ) → Prop) : Prop :=
  ∃ d > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ Q ≥ (0 : ℝ), ∃ A : {s : ℝ // 0 ≤ s} → ℝ, (∀ s, 0 ≤ A s) ∧
    ∀ ρ lap : Cell → ℝ, IsLaplacian L ρ lap → (∀ x, m ≤ ρ x ∧ ρ x ≤ M) →
    eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K → ∀ {G}, 0 < G →
    ∀ v : Cell → ℝ, P v → ∀ R : GridFDRep L β 0 v ρ G, ∃ i₀ u,
    IsCanonicalGridGround R i₀ u ∧ (∀ᵐ x ∂μcell, d ≤ u x) ∧ |(R.E 0).ε i₀| ≤ B ∧
    ((∀ j, Summable fun n => fd β 0 (energy R j n)^(3/4 : ℝ)) ∧ occupationPower R (3/4) ≤ Q) ∧
    ∀ s : {r : ℝ // 0 ≤ r},
      (∀ j, Summable fun n => fd β 0 (energy R j n) * |energy R j n|^(s:ℝ)) ∧
      moment R (fun j n => |energy R j n|^(s:ℝ)) ≤ A s

theorem strict_ground_of_selected (L : Lattice) {β m M K p : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hp : 3/2 < p) (P : (Cell → ℝ) → Prop) (hi : ∀ v, P v → Integrable v μcell)
    (H : SelectedGroundEstimates L β m M K p P) : StrictGridGroundEstimates L β m M K p P := by
  obtain ⟨B,hB,W,hW,hground⟩ := selected_uniform_ground_majorant L hβ hm (by linarith) P hi H
  obtain ⟨_,_,Q,hQ,A,hA,hmom⟩ := H
  have hP : 3/2 < p0 p := lt_min hp (by norm_num)
  obtain ⟨d,hd,hfloor⟩ := uniform_torus_ground_floor L hP hW
  refine ⟨d,hd,B,hB,Q,hQ,A,hA,?_⟩
  intro ρ lap hlap hb hK G hG v hv R
  obtain ⟨i₀,u,hu,he,_,hc⟩ := hground ρ lap hlap hb hK hG v hv R
  obtain ⟨_,_,_,_,hq,ha⟩ := hmom ρ lap hlap hb hK hG v hv R
  have ht := canonicalGround_memLp_top R hG (Eventually.of_forall fun x => (hb x).2) hu
  exact ⟨i₀,u,hu,hfloor v u _ (hi _ hv) hu.2.2.2.1 hu.2.1 hu.2.2.1 ht hc,he,hq,ha⟩

theorem l2_strict_ground_and_thermal_moments (L : Lattice) {β m M K p : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hp : 3/2 < p) :
    StrictGridGroundEstimates L β m M K p (fun v => MemLp v 2 μcell) :=
  strict_ground_of_selected L hβ hm hp _ (fun _ hv => hv.integrable (by norm_num))
    (l2_selected_ground_and_absolute_moments L hβ hm (by linarith))

end ThermalCrystals.GridMinimizer
