import ThermalCrystals.GibbsNonvacuity.FreeResolvent
import ThermalCrystals.Uniqueness.Heat

/-! # Summable kinetic heat weights of any orthonormal family

For an orthonormal family of physical H¹ states and any heat time `t > 0`, the
weights `exp (-t ⟪ψ_j, T ψ_j⟫)` are summable. Jensen's inequality on the Fourier
weights of each state, Bessel's inequality for each plane wave, and the
factorization of the free heat sum over particles give the bound. No trace class
operator theory and no ordering of eigenvalues is used.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace ThermalCrystals.GibbsNonvacuity

variable {N : ℕ}

theorem modes_mass (S : Lattice) (u : SpaceSpinL2 S N) :
    HasSum (fun p : ModeIdx N => ‖sectorCoeff S u p.1 p.2‖ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) ((modeBasis S N).repr u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  simpa only [modeBasis_repr] using h

theorem modes_kinetic (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) :
    HasSum (fun p : ModeIdx N => ‖sectorCoeff S u p.1 p.2‖ ^ 2 * sectorSymbol S p.2)
      (sectorKin S u u).re := by
  let f (s : SectorSpin N) (n : SectorFreq N) := ‖sectorCoeff S u s n‖ ^ 2 * sectorSymbol S n
  have hs (s) : HasSum (f s) (∑' n, (sectorSymbol S n : ℂ) *
      ((starRingEnd ℂ (sectorCoeff S u s n)) * sectorCoeff S u s n)).re := by
    have h := (sectorKin_summable S hu hu s).hasSum
    apply (Complex.reCLM.hasSum h).congr_fun
    intro n
    change _ = ((sectorSymbol S n : ℂ) *
      ((starRingEnd ℂ (sectorCoeff S u s n)) * sectorCoeff S u s n)).re
    rw [Complex.conj_mul', Complex.re_ofReal_mul]
    simp [f, ← Complex.ofReal_pow, mul_comm]
  have han : Summable (fun p : ModeIdx N => f p.1 p.2) := (summable_prod_of_nonneg
    (fun p => mul_nonneg (sq_nonneg _) (sectorSymbol_nonneg _ _))).mpr
      ⟨fun s => (hs s).summable, (hasSum_fintype _).summable⟩
  apply han.hasSum_iff.mpr
  rw [han.tsum_prod' fun s => (hs s).summable, tsum_fintype]
  simp only [sectorKin, Complex.re_sum, (hs _).tsum_eq]

theorem product_summable {α : Type} (w : α → ℝ) (hp : ∀ i, 0 ≤ w i)
    (hw : Summable w) (N : ℕ) : Summable (fun p : Fin N → α => ∏ i, w (p i)) := by
  classical
  have nn (p : Fin N → α) : 0 ≤ ∏ i, w (p i) := Finset.prod_nonneg fun i _ => hp _
  have bound (F : Finset (Fin N → α)) : (∑ p ∈ F, ∏ i, w (p i)) ≤ (∑' i, w i) ^ N := by
    let T := F.biUnion fun p => Finset.univ.image p
    have sub : F ⊆ Fintype.piFinset (fun _ => T) := fun p h => Fintype.mem_piFinset.mpr
      fun i => Finset.mem_biUnion.mpr ⟨p, h, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    calc
      _ ≤ ∑ p ∈ Fintype.piFinset (fun _ => T), ∏ i, w (p i) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nn p)
      _ = (∑ j ∈ T, w j) ^ N := (Finset.sum_pow' _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hp j)
        (hw.sum_le_tsum T fun j _ => hp j) _
  exact summable_of_sum_le nn bound

/-- The free heat weights on ordered space–spin plane waves are summable. -/
theorem free_heat_summable (S : Lattice) {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ModeIdx N => Real.exp (-(t * sectorSymbol S p.2))) := by
  let w := spinModeWeight S (4 * t) 1
  have hs := (spinModeWeight_summable_tsum S (by positivity : 0 < 4 * t) le_rfl).1
  have hpos (a) : 0 ≤ w a := (Real.exp_pos _).le
  let e : ModeIdx N ≃ (Fin N → (Fin 3 → ℤ) × Fin 2) :=
    { toFun := fun p i => (p.2 i, p.1 i)
      invFun := fun p => (fun i => (p i).2, fun i => (p i).1)
      left_inv := by rintro ⟨s, n⟩; rfl
      right_inv := fun p => rfl }
  have eqn : (fun p : ModeIdx N => Real.exp (-(t * sectorSymbol S p.2))) =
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
  exact e.summable_iff.mpr (product_summable w hpos hs N)

/-- Summable kinetic heat weights for every orthonormal H¹ family. -/
theorem summable_exp_kinetic (S : Lattice) (ψ : ℕ → SpaceSpinL2 S N) (hψ : Orthonormal ℂ ψ)
    (h1 : ∀ j, sectorMemH1 S (ψ j)) {t : ℝ} (ht : 0 < t) :
    Summable (fun j => Real.exp (-(t * (sectorKin S (ψ j) (ψ j)).re))) := by
  classical
  let P (j : ℕ) (p : ModeIdx N) := ‖sectorCoeff S (ψ j) p.1 p.2‖ ^ 2
  let w (p : ModeIdx N) := sectorSymbol S p.2
  let f (p : ModeIdx N) := Real.exp (-(t * w p))
  have hf : Summable f := free_heat_summable S ht
  have row (p : ModeIdx N) : Summable (fun j => P j p) := by
    simpa only [P, sectorCoeff, norm_inner_symm (sectorMode S p.1 p.2)] using
      hψ.inner_products_summable (sectorMode S p.1 p.2)
  have rowle (p : ModeIdx N) : (∑' j, P j p) ≤ 1 := by
    have h := hψ.tsum_inner_products_le (sectorMode S p.1 p.2)
    rw [(modes_orthonormal S).norm_eq_one p] at h
    simpa only [P, sectorCoeff, norm_inner_symm (sectorMode S p.1 p.2), one_pow] using h
  have bound (J : Finset ℕ) : (∑ j ∈ J, Real.exp (-(t * (sectorKin S (ψ j) (ψ j)).re))) ≤
      ∑' p, f p := by
    have col (j) : HasSum (P j) 1 := by
      simpa only [hψ.norm_eq_one, one_pow] using modes_mass S (ψ j)
    have energy (j) := modes_kinetic S (ψ j) (h1 j)
    have jensen (j) := Uniqueness.exp_neg_weighted_le (P j) w (fun _ => sq_nonneg _) (col j)
      (fun p => sectorSymbol_nonneg S p.2) (energy j).summable ht
    have hj (j) : Real.exp (-(t * (sectorKin S (ψ j) (ψ j)).re)) ≤ ∑' p, P j p * f p := by
      have he : (∑' p, P j p * w p) = (sectorKin S (ψ j) (ψ j)).re := (energy j).tsum_eq
      simpa only [he] using (jensen j).2
    have sums := hasSum_sum fun j (_ : j ∈ J) => (jensen j).1.hasSum
    have lim (p : ModeIdx N) : (∑ j ∈ J, P j p * f p) ≤ f p := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (((row p).sum_le_tsum J (fun _ _ => sq_nonneg _)).trans (rowle p))
    calc
      _ ≤ ∑ j ∈ J, ∑' p, P j p * f p := Finset.sum_le_sum fun j _ => hj j
      _ = ∑' p, ∑ j ∈ J, P j p * f p := sums.tsum_eq.symm
      _ ≤ ∑' p, f p := sums.summable.tsum_le_tsum lim hf
  exact summable_of_sum_le (fun _ => (Real.exp_pos _).le) bound

/-- Scalar comparison: a linear lower bound on energies by summable free weights
gives summable Boltzmann weights. -/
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
