module

public import ThermalCrystals.GibbsNonvacuity.FreeResolvent
public import ThermalCrystals.GibbsKineticHeatTrace

/-!
# Summable heat weights of orthonormal families

For an orthonormal family of H¹ states and any `t > 0`, the weights `exp (-t ⟪ψ_j, T ψ_j⟫)` are
summable. The proof uses Jensen's inequality on the Fourier weights of each state, Bessel's
inequality for each plane wave, and the factorization of the free heat sum over the electrons. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace ThermalCrystals.GibbsNonvacuity

variable {N : ℕ}

/-- The free heat weights on ordered space–spin plane waves are summable. -/
theorem free_heat_summable (S : Lattice) {t : ℝ} (ht : 0 < t) :
    Summable (fun p : SectorIndex N => Real.exp (-(t * sectorSymbol S p.2))) := by
  let w := spinModeWeight S (4 * t) 1
  have hs := (spinModeWeight_summable_tsum S (by positivity : 0 < 4 * t) le_rfl).1
  have hpos (a) : 0 ≤ w a := (Real.exp_pos _).le
  let e : SectorIndex N ≃ (Fin N → (Fin 3 → ℤ) × Fin 2) :=
    { toFun := fun p i => (p.2 i, p.1 i)
      invFun := fun p => (fun i => (p i).2, fun i => (p i).1)
      left_inv := by rintro ⟨s, n⟩; rfl
      right_inv := fun p => rfl }
  have eqn : (fun p : SectorIndex N => Real.exp (-(t * sectorSymbol S p.2))) =
      (fun p => ∏ i, w (p i)) ∘ e := by
    funext p
    change Real.exp (-(t * ∑ i, S.kin 0 (p.2 i))) = ∏ i, w (p.2 i, p.1 i)
    simp only [w, spinModeWeight, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [eqn]
  exact e.summable_iff.mpr (Interacting.ordered_product_bound w hpos hs N).1

/-- Summable kinetic heat weights for every orthonormal H¹ family. -/
theorem summable_exp_kinetic (S : Lattice) (ψ : ℕ → SpaceSpinL2 S N) (hψ : Orthonormal ℂ ψ)
    (h1 : ∀ j, sectorMemH1 S (ψ j)) {t : ℝ} (ht : 0 < t) :
    Summable (fun j => Real.exp (-(t * (sectorKin S (ψ j) (ψ j)).re))) := by
  classical
  let P (j : ℕ) (p : SectorIndex N) := ‖sectorCoeff S (ψ j) p.1 p.2‖ ^ 2
  let w (p : SectorIndex N) := sectorSymbol S p.2
  let f (p : SectorIndex N) := Real.exp (-(t * w p))
  have hf : Summable f := free_heat_summable S ht
  have row (p : SectorIndex N) : Summable (fun j => P j p) := by
    simpa only [P, sectorCoeff, norm_inner_symm (sectorMode S p.1 p.2)] using
      hψ.inner_products_summable (sectorMode S p.1 p.2)
  have rowle (p : SectorIndex N) : (∑' j, P j p) ≤ 1 := by
    have h := hψ.tsum_inner_products_le (sectorMode S p.1 p.2)
    rw [(modes_orthonormal S).norm_eq_one p] at h
    simpa only [P, sectorCoeff, norm_inner_symm (sectorMode S p.1 p.2), one_pow] using h
  have bound (J : Finset ℕ) : (∑ j ∈ J, Real.exp (-(t * (sectorKin S (ψ j) (ψ j)).re))) ≤
      ∑' p, f p := by
    have col (j) : HasSum (P j) 1 := by
      simpa only [hψ.norm_eq_one, one_pow] using hasSum_norm_sectorCoeff_sq S (ψ j)
    have energy (j) := Interacting.diagonal_kinetic S (ψ j) (h1 j)
    have jensen (j) := Uniqueness.exp_neg_weighted_le (P j) w (fun _ => sq_nonneg _) (col j)
      (fun p => sectorSymbol_nonneg S p.2) (energy j).summable ht
    have hj (j) : Real.exp (-(t * (sectorKin S (ψ j) (ψ j)).re)) ≤ ∑' p, P j p * f p := by
      have he : (∑' p, P j p * w p) = (sectorKin S (ψ j) (ψ j)).re := (energy j).tsum_eq
      simpa only [he] using (jensen j).2
    have sums := hasSum_sum fun j (_ : j ∈ J) => (jensen j).1.hasSum
    have lim (p : SectorIndex N) : (∑ j ∈ J, P j p * f p) ≤ f p := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (((row p).sum_le_tsum J (fun _ _ => sq_nonneg _)).trans (rowle p))
    calc
      _ ≤ ∑ j ∈ J, ∑' p, P j p * f p := Finset.sum_le_sum fun j _ => hj j
      _ = ∑' p, ∑ j ∈ J, P j p * f p := sums.tsum_eq.symm
      _ ≤ ∑' p, f p := sums.summable.tsum_le_tsum lim hf
  exact summable_of_sum_le (fun _ => (Real.exp_pos _).le) bound

/-- If the energies are bounded below linearly by levels with summable exponential weights, then
their Boltzmann weights are summable. -/
theorem gibbs_weights_of_summable_comparison {ι : Type*} (E F : ι → ℝ)
    (β a b : ℝ) (hβ : 0 ≤ β) (hEF : ∀ i, a * F i - b ≤ E i)
    (hs : Summable (fun i ↦ Real.exp (-(β * a) * F i))) :
    Summable (fun i ↦ Real.exp (-β * E i)) := by
  have hu : Summable (fun i ↦ Real.exp (β * b) * Real.exp (-(β * a) * F i)) :=
    hs.mul_left _
  apply Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) _ hu
  intro i
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    -β * E i ≤ -β * (a * F i - b) :=
      mul_le_mul_of_nonpos_left (hEF i) (neg_nonpos.mpr hβ)
    _ = β * b + -(β * a) * F i := by ring

end ThermalCrystals.GibbsNonvacuity
