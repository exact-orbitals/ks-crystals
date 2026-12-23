module

public import ThermalCrystals.GibbsFieldHeatBound
public import ThermalCrystals.CanonicalHeatCount
public import ThermalCrystals.Uniqueness.Heat

/-! The heat trace of the kinetic energies of the interacting eigenstates. By convexity and
antisymmetry it is at most the trace for free fermions, which grows exponentially in the
volume. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ThermalCrystals.Interacting

/-- The kinetic energy of `u` as a sum over its Fourier coefficients. -/
theorem diagonal_kinetic (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (hu : sectorMemH1 S u) :
    HasSum (fun p : SectorIndex N => ‖sectorCoeff S u p.1 p.2‖^2 * sectorSymbol S p.2)
      (sectorKin S u u).re := by
  let f (s : SectorSpin N) (n : SectorFreq N) := ‖sectorCoeff S u s n‖^2 * sectorSymbol S n
  have hs (s) : HasSum (f s) (∑' n, (sectorSymbol S n : ℂ) *
      ((starRingEnd ℂ (sectorCoeff S u s n)) * sectorCoeff S u s n)).re := by
    have h := (sectorKin_summable S hu hu s).hasSum
    apply (Complex.reCLM.hasSum h).congr_fun
    intro n
    change _ = ((sectorSymbol S n : ℂ) *
      ((starRingEnd ℂ (sectorCoeff S u s n)) * sectorCoeff S u s n)).re
    rw [Complex.conj_mul', Complex.re_ofReal_mul]
    simp [f, ← Complex.ofReal_pow, mul_comm]
  have han : Summable (fun p : SectorIndex N => f p.1 p.2) := (summable_prod_of_nonneg
    (fun p => mul_nonneg (sq_nonneg _) (sectorSymbol_nonneg _ _))).mpr
      ⟨fun s => (hs s).summable, (hasSum_fintype _).summable⟩
  apply han.hasSum_iff.mpr
  rw [han.tsum_prod' fun s => (hs s).summable, tsum_fintype]
  simp only [sectorKin, Complex.re_sum, (hs _).tsum_eq]

/-- For a summable nonnegative weight the products over `N`-tuples are summable, with sum at most
the `N`-th power of the sum. -/
theorem ordered_product_bound {α : Type} (w : α → ℝ) (hp : ∀ i, 0 ≤ w i)
    (hw : Summable w) (N : ℕ) :
    Summable (fun p : Fin N → α => ∏ i, w (p i)) ∧
    (∑' p : Fin N → α, ∏ i, w (p i)) ≤ (∑' i, w i)^N := by
  classical
  have nn (p : Fin N → α) : 0 ≤ ∏ i, w (p i) := Finset.prod_nonneg fun i _ => hp _
  have bound (F : Finset (Fin N → α)) : (∑ p ∈ F, ∏ i, w (p i)) ≤ (∑' i, w i)^N := by
    let T := F.biUnion fun p => Finset.univ.image p
    have sub : F ⊆ Fintype.piFinset (fun _ => T) := fun p h => Fintype.mem_piFinset.mpr
      fun i => Finset.mem_biUnion.mpr ⟨p,h,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    calc
      _ ≤ ∑ p ∈ Fintype.piFinset (fun _ => T), ∏ i, w (p i) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nn p)
      _ = (∑ j ∈ T, w j)^N := (Finset.sum_pow' _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hp j)
        (hw.sum_le_tsum T fun j _ => hp j) _
  exact ⟨summable_of_sum_le nn bound, Real.tsum_le_of_sum_le nn bound⟩

theorem kinetic_scale (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (n : Fin 3 → ℤ) :
    (Λ.supercell l hl).kin 0 n = Λ.kin 0 n / (l : ℝ)^2 := by
  have hn : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  let : Invertible (l : ℝ) := invertibleOfNonzero hn
  have hm : (Λ.supercell l hl).momentum 0 n = (l : ℝ)⁻¹ • Λ.momentum 0 n := by
    unfold Lattice.momentum Lattice.supercell
    rw [Matrix.inv_smul _ _ Λ.det_ne_zero.isUnit, invOf_eq_inv, Matrix.transpose_smul,
      Matrix.smul_mulVec, smul_comm]
  simp only [Lattice.kin, hm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

private theorem free_ordered_heat (Λ : Lattice) {t : ℝ} (ht : 0 < t) :
    ∃ C > (0:ℝ), ∀ l (hl : 1 ≤ l) N,
      let f (p : SectorIndex N) := Real.exp (-(t * sectorSymbol (Λ.supercell l hl) p.2))
      Summable f ∧ (∑' p, f p) * (Nat.factorial N : ℝ)⁻¹ ≤ Real.exp (C*(l:ℝ)^3) := by
  classical
  have pos : 0 < 4*t := by positivity
  obtain ⟨C,hC,bnd⟩ := free_mode_heat_bound Λ pos
  refine ⟨C,hC,fun l hl N => ?_⟩
  intro f
  let w := spinModeWeight Λ (4*t) l
  obtain ⟨hs,hw⟩ := spinModeWeight_summable_tsum Λ pos hl
  have hpos (a) : 0 ≤ w a := (Real.exp_pos _).le
  let e : SectorIndex N ≃ (Fin N → (Fin 3 → ℤ) × Fin 2) :=
    { toFun := fun p i => (p.2 i,p.1 i)
      invFun := fun p => (fun i => (p i).2, fun i => (p i).1)
      left_inv := by rintro ⟨s,n⟩; rfl
      right_inv := fun p => rfl }
  have eqn : f = (fun p => ∏ i, w (p i)) ∘ e := by
    funext p
    change Real.exp (-(t * ∑ i, (Λ.supercell l hl).kin 0 (p.2 i))) = ∏ i, w (p.2 i,p.1 i)
    simp only [w, spinModeWeight, kinetic_scale, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨ha,ha'⟩ := ordered_product_bound w hpos hs N
  rw [eqn]
  refine ⟨e.summable_iff.mpr ha, ?_⟩
  change (∑' p, ∏ i, w (e p i)) * _ ≤ _
  rw [e.tsum_eq (fun p => ∏ i, w (p i))]
  calc
    _ ≤ (∑' i, w i)^N / (Nat.factorial N : ℝ) := by
      rw [div_eq_mul_inv]; gcongr
    _ ≤ Real.exp (∑' i, w i) := Real.pow_div_factorial_le_exp _ (tsum_nonneg hpos) N
    _ ≤ _ := Real.exp_le_exp.mpr (hw ▸ (bnd l hl).2)

/-- For every `t > 0`, `Σⱼ exp(-t ⟨ψⱼ, T ψⱼ⟩) ≤ exp(C ℓ³)`, where `C` depends only on the
primitive lattice and `t`. -/
theorem canonical_diagonal_kinetic_heat (Λ : Lattice) {t : ℝ} (ht : 0 < t) :
    ∃ C > (0:ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl),
      Summable (fun j => Real.exp (-(t*B.levelKineticEnergy j))) ∧
      (∑' j, Real.exp (-(t*B.levelKineticEnergy j))) ≤ Real.exp (C*(l:ℝ)^3) := by
  classical
  obtain ⟨C,hC,free⟩ := free_ordered_heat Λ ht
  refine ⟨C,hC,fun M l hl β B => ?_⟩
  let N := M.q*l^3
  let S := Λ.supercell l hl
  let P (j : ℕ) (p : SectorIndex N) := ‖sectorCoeff S (B.ψ j) p.1 p.2‖^2
  let w (p : SectorIndex N) := sectorSymbol S p.2
  let f (p : SectorIndex N) := Real.exp (-(t*w p))
  let b := (Nat.factorial N : ℝ)⁻¹
  obtain ⟨hf,hfree⟩ := free l hl N
  have row (p : SectorIndex N) : Summable (fun j => P j p) := by
    simpa only [P, sectorCoeff, norm_inner_symm (sectorMode S p.1 p.2)] using
      B.ortho.inner_products_summable (sectorMode S p.1 p.2)
  have bound (J : Finset ℕ) : (∑ j ∈ J, Real.exp (-(t*B.levelKineticEnergy j))) ≤
      Real.exp (C*(l:ℝ)^3) := by
    have col (j) : HasSum (P j) 1 := by
      simpa only [B.ortho.norm_eq_one, one_pow] using hasSum_norm_sectorCoeff_sq S (B.ψ j)
    have energy (j) := diagonal_kinetic S (B.ψ j) (B.graph j).memH1
    have jensen (j) := Uniqueness.exp_neg_weighted_le (P j) w (fun _ => sq_nonneg _) (col j)
      (fun p => sectorSymbol_nonneg S p.2) (energy j).summable ht
    have hj (j) : Real.exp (-(t*B.levelKineticEnergy j)) ≤ ∑' p, P j p * f p := by
      have he : (∑' p, P j p * w p) = B.levelKineticEnergy j := (energy j).tsum_eq
      simpa only [he] using (jensen j).2
    have sums := hasSum_sum fun j (_ : j ∈ J) => (jensen j).1.hasSum
    have lim (p : SectorIndex N) : (∑ j ∈ J, P j p*f p) ≤ b*f p := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (((row p).sum_le_tsum J (fun _ _ => sq_nonneg _)).trans
        (B.ordered_mode_bessel p.1 p.2)) (Real.exp_pos _).le
    calc
      _ ≤ ∑ j ∈ J, ∑' p, P j p * f p := Finset.sum_le_sum fun j _ => hj j
      _ = ∑' p, ∑ j ∈ J, P j p * f p := sums.tsum_eq.symm
      _ ≤ ∑' p, b*f p := sums.summable.tsum_le_tsum lim (hf.mul_left b)
      _ = (∑' p, f p)*b := by rw [tsum_mul_left, mul_comm]
      _ ≤ _ := hfree
  exact ⟨summable_of_sum_le (fun _ => (Real.exp_pos _).le) bound,
    Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) bound⟩

/-- If each eigenvalue is at least `a` times the kinetic energy plus the field energy minus `K₀ l³`,
and the partition function is at least `exp(-β K₁ l³)`, then the expected field energy is at most
`(K₀ + K₁ + C) l³`, where `C` depends only on the lattice, `β` and `a`. -/
theorem canonical_field_of_stability_trial (Λ : Lattice) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ C > (0:ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) (B : GibbsCell M β l hl)
      (η : NeutralSmear) (K₀ K₁ : ℝ),
      (∀ n, a*B.levelKineticEnergy n + B.levelDirichletEnergy η n - K₀*(l:ℝ)^3 ≤ B.levels.energy n) →
      Real.exp (-β*(K₁*(l:ℝ)^3)) ≤ canonicalPartition B.levels →
      (∫ θ, B.toMixture.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (8*Real.pi) ≤
        (K₀+K₁+C)*(l:ℝ)^3 := by
  obtain ⟨C,hC,heat⟩ := canonical_diagonal_kinetic_heat Λ (mul_pos hβ ha)
  refine ⟨C/β, div_pos hC hβ, fun M l hl B η K₀ K₁ hs hz => ?_⟩
  obtain ⟨htr,hle⟩ := heat M l hl β B
  have expEq : β*((C/β)*(l:ℝ)^3) = C*(l:ℝ)^3 := by field_simp
  have h := B.field_bound_of_heat η a (K₀*(l:ℝ)^3) (K₁*(l:ℝ)^3) ((C/β)*(l:ℝ)^3)
    hs hz (by simpa only [neg_mul] using htr) (by simpa only [expEq, neg_mul] using hle)
  rw [B.toMixture.total_expectedFieldSquare_div η]
  exact h.trans_eq (by ring)

end ThermalCrystals.Interacting
