import ThermalCrystals.GibbsFieldHeatBound
import ThermalCrystals.CanonicalHeatCount
import ThermalCrystals.Uniqueness.Heat

/-! # Kinetic heat trace in the interacting canonical eigenbasis -/
noncomputable section
open MeasureTheory Filter Topology
namespace ThermalCrystals.PhysicalBoundary

private abbrev Modes (N : ℕ) := SectorSpin N × SectorFreq N

theorem diagonal_mass (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) :
    HasSum (fun p : Modes N => ‖sectorCoeff S u p.1 p.2‖^2) (‖u‖^2) := by
  classical
  let f (s : SectorSpin N) (n : SectorFreq N) := ‖sectorCoeff S u s n‖^2
  have hf (s) : Summable (f s) := (sectorMode_orthonormal S s).inner_products_summable u
  have all : Summable (fun p : Modes N => f p.1 p.2) := (summable_prod_of_nonneg
    (fun p => sq_nonneg _)).mpr ⟨hf, (hasSum_fintype _).summable⟩
  apply all.hasSum_iff.mpr
  rw [all.tsum_prod' hf, tsum_fintype]
  have ht := tendsto_finsetSum Finset.univ fun s _ => (hf s).hasSum.comp (sectorCutoff_tendsto N)
  have hu := (Complex.continuous_re.comp (innerSL ℂ u).continuous).continuousAt.tendsto.comp
    (sectorTruncate_tendsto_L2 S u)
  have finite (k) : (inner ℂ u (sectorTruncate S k u)).re =
      ∑ s, ∑ n ∈ sectorCutoff N k, f s n := by
    simp only [sectorTruncate, inner_sum, inner_smul_right, Complex.re_sum, f, sectorCoeff]
    congr 1; funext s
    apply Finset.sum_congr rfl
    intro n _
    rw [← inner_conj_symm (𝕜 := ℂ) u (sectorMode S s n), mul_comm, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  change Tendsto (fun k => (inner ℂ u (sectorTruncate S k u)).re) _ (𝓝 (inner ℂ u u).re) at hu
  simp_rw [finite] at hu
  simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using tendsto_nhds_unique ht hu

theorem diagonal_kinetic (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (hu : sectorMemH1 S u) :
    HasSum (fun p : Modes N => ‖sectorCoeff S u p.1 p.2‖^2 * sectorSymbol S p.2)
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
  have han : Summable (fun p : Modes N => f p.1 p.2) := (summable_prod_of_nonneg
    (fun p => mul_nonneg (sq_nonneg _) (sectorSymbol_nonneg _ _))).mpr
      ⟨fun s => (hs s).summable, (hasSum_fintype _).summable⟩
  apply han.hasSum_iff.mpr
  rw [han.tsum_prod' fun s => (hs s).summable, tsum_fintype]
  simp only [sectorKin, Complex.re_sum, (hs _).tsum_eq]

private theorem ordered_product_bound {α : Type} (w : α → ℝ) (hp : ∀ i, 0 ≤ w i)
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
      let f (p : Modes N) := Real.exp (-(t * sectorSymbol (Λ.supercell l hl) p.2))
      Summable f ∧ (∑' p, f p) * (Nat.factorial N : ℝ)⁻¹ ≤ Real.exp (C*(l:ℝ)^3) := by
  classical
  have pos : 0 < 4*t := by positivity
  obtain ⟨C,hC,bnd⟩ := free_mode_heat_bound Λ pos
  refine ⟨C,hC,fun l hl N => ?_⟩
  intro f
  let w := spinModeWeight Λ (4*t) l
  obtain ⟨hs,hw⟩ := spinModeWeight_summable_tsum Λ pos hl
  have hpos (a) : 0 ≤ w a := (Real.exp_pos _).le
  let e : Modes N ≃ (Fin N → (Fin 3 → ℤ) × Fin 2) :=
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

/-- For every fixed positive heat time the actual interacting eigenbasis
has a summable kinetic diagonal heat trace with logarithm of volume order.
The constant only depends on the primitive lattice and the heat time. -/
theorem canonical_diagonal_kinetic_heat (Λ : Lattice) {t : ℝ} (ht : 0 < t) :
    ∃ C > (0:ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl),
      Summable (fun j => Real.exp (-(t*B.levelKineticEnergy j))) ∧
      (∑' j, Real.exp (-(t*B.levelKineticEnergy j))) ≤ Real.exp (C*(l:ℝ)^3) := by
  classical
  obtain ⟨C,hC,free⟩ := free_ordered_heat Λ ht
  refine ⟨C,hC,fun M l hl β B => ?_⟩
  let N := M.q*l^3
  let S := Λ.supercell l hl
  let P (j : ℕ) (p : Modes N) := ‖sectorCoeff S (B.ψ j) p.1 p.2‖^2
  let w (p : Modes N) := sectorSymbol S p.2
  let f (p : Modes N) := Real.exp (-(t*w p))
  let b := (Nat.factorial N : ℝ)⁻¹
  obtain ⟨hf,hfree⟩ := free l hl N
  have row (p : Modes N) : Summable (fun j => P j p) := by
    simpa only [P, sectorCoeff, norm_inner_symm (sectorMode S p.1 p.2)] using
      B.ortho.inner_products_summable (sectorMode S p.1 p.2)
  have bound (J : Finset ℕ) : (∑ j ∈ J, Real.exp (-(t*B.levelKineticEnergy j))) ≤
      Real.exp (C*(l:ℝ)^3) := by
    have col (j) : HasSum (P j) 1 := by
      simpa only [B.ortho.norm_eq_one, one_pow] using diagonal_mass S (B.ψ j)
    have energy (j) := diagonal_kinetic S (B.ψ j) (B.graph j).memH1
    have jensen (j) := Uniqueness.exp_neg_weighted_le (P j) w (fun _ => sq_nonneg _) (col j)
      (fun p => sectorSymbol_nonneg S p.2) (energy j).summable ht
    have hj (j) : Real.exp (-(t*B.levelKineticEnergy j)) ≤ ∑' p, P j p * f p := by
      have he : (∑' p, P j p * w p) = B.levelKineticEnergy j := (energy j).tsum_eq
      simpa only [he] using (jensen j).2
    have sums := hasSum_sum fun j (_ : j ∈ J) => (jensen j).1.hasSum
    have lim (p : Modes N) : (∑ j ∈ J, P j p*f p) ≤ b*f p := by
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

/-- At fixed temperature and kinetic fraction, the actual field per
cell now needs only stability and the trial partition lower bound, in
the same clamped energy convention. -/
theorem canonical_field_of_stability_trial (Λ : Lattice) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ C > (0:ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) (B : GibbsCell M β l hl)
      (η : NeutralSmear) (c K₀ K₁ : ℝ),
      (∀ n, c + a*B.levelKineticEnergy n + B.levelDirichletEnergy η n - K₀*(l:ℝ)^3 ≤
        B.levels.energy n + c) →
      Real.exp (-β*(c + K₁*(l:ℝ)^3)) ≤ canonicalPartition (B.levels.shift c) →
      (∫ θ, B.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (8*Real.pi) ≤
        (K₀+K₁+C)*(l:ℝ)^3 := by
  obtain ⟨C,hC,heat⟩ := canonical_diagonal_kinetic_heat Λ (mul_pos hβ ha)
  refine ⟨C/β, div_pos hC hβ, fun M l hl B η c K₀ K₁ hs hz => ?_⟩
  obtain ⟨htr,hle⟩ := heat M l hl β B
  have expEq : β*((C/β)*(l:ℝ)^3) = C*(l:ℝ)^3 := by field_simp
  have h := B.field_bound_of_heat η a c (K₀*(l:ℝ)^3) (K₁*(l:ℝ)^3) ((C/β)*(l:ℝ)^3)
    hs hz (by simpa only [neg_mul] using htr) (by simpa only [expEq, neg_mul] using hle)
  rw [B.total_expectedFieldSquare_div η]
  linarith

end ThermalCrystals.PhysicalBoundary
