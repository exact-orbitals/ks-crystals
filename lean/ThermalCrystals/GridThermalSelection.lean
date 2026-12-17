import ThermalCrystals.GridSelectedFD
import ThermalCrystals.BottomLower.GridMoments
import ThermalCrystals.BottomLower.Energy

/-! Actual inverse occupations and positive thermal moments. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer
open QuotientThermal BottomLower

/-- Occupation power sum, distinct from an occupation-weighted energy moment. -/
def occupationPower {L : Lattice} {β : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (q : ℝ) : ℝ :=
  ((G:ℝ)^3)⁻¹ * ∑ j, ∑' i, fd β 0 (energy R j i)^q

theorem represented_occupation_bound {L : Lattice} {β M C : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hβ : 0 < β) (hG : 0 < G) (hρ : Integrable ρ μcell)
    (hV : Integrable (fun x => |v x| * ρ x) μcell) (hM : ∀ x, ρ x ≤ M)
    (hK : gridKinetic hG (representedGridState R hβ hG hρ hV) ≤ C) :
    (∀ j, Summable fun i => fd β 0 (energy R j i) ^ (3/4 : ℝ)) ∧
      occupationPower R (3/4) ≤ (L.vol*M+C) ^ (3/4 : ℝ) * (occupationFreeTail L) ^ (1/4 : ℝ) := by
  let γ := representedGridState R hβ hG hρ hV
  have ha := grid_matrix_occupation_three_quarters L hG γ
  have ht := grid_trace_eq_integral hG γ (representedGridState_density R hβ hG hρ hV)
  have hi : (∫ x, ρ x ∂μcell) ≤ M := by
    simpa using integral_mono hρ (integrable_const M) hM
  have hmass : 0 ≤ gridWeight G hG * ∑ j, (γ j).matrix.trace :=
    mul_nonneg (gridWeight_pos hG).le (Finset.sum_nonneg fun j _ => tsum_nonneg (γ j).matrix.occ_nonneg)
  refine ⟨ha.1,ha.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (occupationFreeTail_nonneg L) _)
  apply Real.rpow_le_rpow (add_nonneg hmass (gridKinetic_nonneg hG γ)) _ (by norm_num)
  exact add_le_add (ht.le.trans (mul_le_mul_of_nonneg_left hi (vol_pos L).le)) hK

theorem represented_positive_moment (β r : ℝ) (hβ : 0 < β) (hr : 0 ≤ r) :
    ∃ D ≥ (0 : ℝ), ∀ {L v ρ G} (R : GridFDRep L β 0 v ρ G), ∀ hG : 0 < G,
      (∀ j, Summable fun i => fd β 0 (energy R j i) ^ (3/4 : ℝ)) →
      (∀ j, Summable fun i => fd β 0 (energy R j i) * (max (energy R j i) 0)^r) ∧
        moment R (fun j i => (max (energy R j i) 0)^r) ≤ D * occupationPower R (3/4) := by
  obtain ⟨D,hD,h⟩ := grid_thermal_moment_bound hβ (q := 3/4) (by norm_num) hr
  refine ⟨D,hD,?_⟩
  intro L v ρ G R hG hs
  have hh := h (Fin 3 → Fin G) (fun _ => gridWeight G hG) (energy R) (occupationPower R (3/4))
    (fun _ => (gridWeight_pos hG).le) hs (by rw [← Finset.mul_sum]; exact le_rfl)
  exact ⟨hh.1,by simpa only [← Finset.mul_sum,gridWeight,moment] using hh.2⟩

/-- Uniform kinetic, signed mean and all positive moments for each selected
inverse under a fixed-potential form bound. The latter may vary with the grid. -/
theorem uniform_selected_positive (L : Lattice) {β m M K p : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hp : 1 < p) :
    ∃ C ≥ (0 : ℝ), ∃ Q ≥ (0 : ℝ), ∀ r : ℝ, 0 ≤ r → ∃ D ≥ (0 : ℝ),
      ∀ ρ g : Cell → ℝ, ∀ hlap : IsLaplacian L ρ g, ∀ hρ : ∀ x, m ≤ ρ x ∧ ρ x ≤ M,
      eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K → ∀ {G}, ∀ hG : 0 < G,
      ∀ v : Cell → ℝ, ∀ hv : Integrable v μcell, ∀ R : GridFDRep L β 0 v ρ G, ∀ S : ℝ,
      (∀ κ ∈ BZ, ∀ f, FormDom v f → -S * (inner2 f f).re ≤ (form L v κ f f).re) →
      let hV := (target_potential_integrable hv hlap.1 hm.le hρ).1
      (gridKinetic hG (representedGridState R hβ hG hlap.1 hV) ≤ C ∧
        |L.vol*(∫ x, v x*ρ x ∂μcell)| ≤ C ∧ |∫ x, v x ∂μcell| ≤ C) ∧
      ((∀ j, Summable fun i => fd β 0 (energy R j i) ^ (3/4 : ℝ)) ∧ occupationPower R (3/4) ≤ Q) ∧
      (∀ j, Summable fun i => fd β 0 (energy R j i) * (max (energy R j i) 0)^r) ∧
        moment R (fun j i => (max (energy R j i) 0)^r) ≤ D := by
  obtain ⟨C,hC,h⟩ := represented_uniform_kinetic_and_means L (M := M) (K := K) hβ hm hp
  let Q := (L.vol*M+C)^(3/4 : ℝ)*(occupationFreeTail L)^(1/4 : ℝ)
  refine ⟨C,hC,|Q|,abs_nonneg _,?_⟩
  intro r hr
  obtain ⟨D,hD,hpos⟩ := represented_positive_moment β r hβ hr
  refine ⟨D*|Q|,mul_nonneg hD (abs_nonneg _),?_⟩
  intro ρ g hlap hρ hK G hG v hv R S hs
  have ha := h ρ g hlap hρ hK hG v hv R S hs
  have hb := represented_occupation_bound R hβ hG hlap.1
    (target_potential_integrable hv hlap.1 hm.le hρ).1 (fun x => (hρ x).2) ha.1
  have hc := hpos R hG hb.1
  have hq := hb.2.trans (le_abs_self Q)
  exact ⟨ha,⟨hb.1,hq⟩,hc.1,hc.2.trans (mul_le_mul_of_nonneg_left hq hD)⟩

end ThermalCrystals.GridMinimizer
