import ThermalCrystals.GridSelectedKinetic
import ThermalCrystals.PassageDensity
import ThermalCrystals.PassageShift
import ThermalCrystals.Laplacian

/-! Potential testing of feasible finite-grid states on the normalized cell. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- A fixed L² potential is uniformly semibounded in the reduced fibre
parameter. No common norm bound over the target family is used here. -/
theorem fixed_l2_semibounded (L : Lattice) {v : Cell → ℝ} (hv : MemLp v 2 μcell) :
    ∃ C : ℝ, ∀ κ ∈ BZ, ∀ f, FormDom v f →
      -C * (inner2 f f).re ≤ (form L v κ f f).re := by
  obtain ⟨S, _, hs⟩ := Passage.l2_ball_common_shift L (lpNorm_nonneg (f := v) (p := 2) (μ := μcell))
  refine ⟨S, fun κ hκ f hf => ?_⟩
  have hN : 0 ≤ (inner2 f f).re := by
    rw [Uniqueness.inner2_self_re hf.1.1]
    exact integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ Passage.cellEnergy f := tsum_nonneg fun _ => by positivity
  linarith [hs v hv le_rfl κ hκ f hf.1,
    mul_nonneg (half_pos (kinCoercConst_pos L)).le hE]

/-- A bounded aggregate target dominates each positive fibre density at a fixed
grid. This preliminary bound is used solely for integrability. -/
theorem grid_density_pair_integrable {L : Lattice} {G : ℕ} {ρ v : Cell → ℝ}
    {M : ℝ} (hG : 0 < G) (γ : GridStates L G) (hd : HasGridDensity hG γ ρ)
    (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hv : Integrable v μcell) (j : Fin 3 → Fin G) :
    Integrable (fun x => |v x| * (γ j).matrix.density x) μcell ∧
      Integrable (fun x => v x * (γ j).matrix.density x) μcell := by
  have hw := gridWeight_pos hG
  have hmul : MemLp (γ j).matrix.density ∞ μcell := by
    apply memLp_top_of_bound (γ j).matrix.density_integrable.aestronglyMeasurable
      (L.vol * M / gridWeight G hG)
    filter_upwards [hd, hM] with x hx hMx
    have hs := Finset.single_le_sum (f := fun k => (γ k).matrix.density x)
      (fun k _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (γ j).matrix.density x from ENNReal.toReal_nonneg)]
    apply (le_div_iff₀ hw).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hs hw.le).trans
      (hx.symm.le.trans (mul_le_mul_of_nonneg_left hMx (vol_pos L).le))
  exact ⟨(memLp_one_iff_integrable.mpr hv.abs).integrable_mul hmul,
    (memLp_one_iff_integrable.mpr hv).integrable_mul hmul⟩

/-- Summing potential expectations across a feasible state produces the physical
pairing, including the factor vol. -/
theorem grid_potential_integral {L : Lattice} {G : ℕ} {ρ v : Cell → ℝ} (hG : 0 < G)
    (γ : GridStates L G) (hd : HasGridDensity hG γ ρ)
    (hi : ∀ j, Integrable (fun x => v x * (γ j).matrix.density x) μcell) :
    gridWeight G hG * ∑ j, (∫ x, v x * (γ j).matrix.density x ∂μcell) =
      L.vol * ∫ x, v x * ρ x ∂μcell := by
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  rw [← Finset.mul_sum]
  calc
    _ = v x * (gridWeight G hG * ∑ j, (γ j).matrix.density x) := by ring
    _ = _ := by rw [← hx]; ring

/-- Uniformly bounded faithful grid trials for t·(ρ+b), including both
multiplicative and additive perturbations of the actual density. -/
theorem affine_target_grid_trial (L : Lattice) {t b m M K p : ℝ} (ht : 0 < t)
    (hm : 0 < m+b) (hp : 1 < p) :
    ∃ B ≥ (0 : ℝ), ∀ ρ g : Cell → ℝ, IsLaplacian L ρ g →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∀ G, ∀ hG : 0 < G, ∃ ξ : GridStates L G,
        HasGridDensity hG ξ (fun x => t*(ρ x+b)) ∧
        (∀ j, Function.Injective (ξ j).matrix.operator) ∧
        (∀ β, ∀ hβ : 0 < β, gridObjective hG β hβ ξ ≤ B) := by
  obtain ⟨B,hB,htrial⟩ := scaled_target_trial L (M := M+b) (K := K) ht hm hp
  refine ⟨B,hB,?_⟩
  intro ρ g hlap hρ hK G hG
  have hadd : IsLaplacian L (fun x => ρ x+b) g := by
    simpa using isLaplacian_add hlap (isLaplacian_const L b)
  obtain ⟨η,hd,hT,hkin,_,hi⟩ := htrial _ _ hadd (fun x =>
    ⟨add_le_add_left (hρ x).1 b,add_le_add_left (hρ x).2 b⟩) hK
  let ξ : GridStates L G := fun j => ⟨η,hT _ (gridPoint_mem_BZ hG j)⟩
  refine ⟨ξ, ?_, fun _ => hi, fun β hβ => gridObjective_le_kinetic_bound hG β hβ ξ
    (fun j => hkin _ (gridPoint_mem_BZ hG j) _)⟩
  filter_upwards [hd] with x hx
  change L.vol * (t*(ρ x+b)) = gridWeight G hG * ∑ _j : Fin 3 → Fin G, η.density x
  rw [Finset.mul_sum, ← Finset.sum_mul, sum_gridWeight,one_mul,hx]
  ring

end ThermalCrystals.GridMinimizer
