import ThermalCrystals.GibbsLocalKinetic

/-!
# One-electron / rest split of the physical Fourier kinetic operator

The physical many-electron kinetic operator `sectorKinOp` is the Fourier multiplier with
symbol `sectorSymbol S n = ∑ⱼ ½|p(nⱼ)|²`. For a distinguished electron `i` (the tag of the
column) it splits as

`sectorKinOp f = tagKinOp S i f + restKinOp S i f`,

with `tagKinOp` the multiplier `½|p(nᵢ)|²` (`-½Δ` in the coordinate of electron `i`) and
`restKinOp` the multiplier `∑_{j ≠ i} ½|p(nⱼ)|²` (the kinetic operator of the other
electrons). Both are defined on the physical `H²` domain by the same Fourier synthesis as
`sectorKinOp`.

The tag kinetic energy is half the squared Fourier gradient in the tag coordinate:
`Re ⟪f, tagKinOp S i f⟫ = ½ ∑ₐ ‖∂_{i,a} f‖²` (`re_inner_tagKinOp`), with `∂_{i,a}` the trunk's
physical Cartesian gradient `hardySectorGradient`. This is the identity behind
"`∫ T = 2 × tag kinetic energy`".
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {N : ℕ} (S : Lattice)

/-- The kinetic symbol of all electrons other than `i`. -/
def restKinSymbol (i : Fin N) (n : SectorFreq N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, S.kin 0 (n j)

theorem restKinSymbol_nonneg (i : Fin N) (n : SectorFreq N) : 0 ≤ restKinSymbol S i n := by
  unfold restKinSymbol Lattice.kin
  positivity

private theorem kin_nonneg' (m : Fin 3 → ℤ) : 0 ≤ S.kin 0 m := by
  unfold Lattice.kin
  positivity

private theorem symbol_split_at (i : Fin N) (n : SectorFreq N) :
    sectorSymbol S n = S.kin 0 (n i) + restKinSymbol S i n :=
  (Finset.add_sum_erase _ (fun j => S.kin 0 (n j)) (Finset.mem_univ i)).symm

/-- A nonnegative multiplier dominated by the full symbol is synthesizable on `H²`. -/
private theorem multiplier_summable (a : SectorFreq N → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha : ∀ n, a n ≤ sectorSymbol S n) {f : SpaceSpinL2 S N} (hf : sectorMemH2 S f)
    (s : SectorSpin N) :
    Summable fun n : SectorFreq N => ((a n : ℂ) * sectorCoeff S f s n) • sectorMode S s n := by
  apply ((sectorMode_orthonormal S s).orthogonalFamily.summable_iff_norm_sq_summable _).mpr
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hf s)
  intro n
  have h0 := ha0 n
  have h1 := ha n
  change ‖(a n : ℂ) * sectorCoeff S f s n‖ ^ 2 ≤ _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, mul_pow]
  gcongr
  linarith

/-- `-½Δ` in the coordinate of electron `i`, as a Fourier multiplier. -/
def tagKinOp (i : Fin N) (f : SpaceSpinL2 S N) : SpaceSpinL2 S N :=
  ∑ s : SectorSpin N, ∑' n : SectorFreq N,
    ((S.kin 0 (n i) : ℂ) * sectorCoeff S f s n) • sectorMode S s n

/-- The kinetic operator of all electrons other than `i`, as a Fourier multiplier. -/
def restKinOp (i : Fin N) (f : SpaceSpinL2 S N) : SpaceSpinL2 S N :=
  ∑ s : SectorSpin N, ∑' n : SectorFreq N,
    ((restKinSymbol S i n : ℂ) * sectorCoeff S f s n) • sectorMode S s n

theorem tagKinOp_summable (i : Fin N) {f : SpaceSpinL2 S N} (hf : sectorMemH2 S f)
    (s : SectorSpin N) : Summable fun n : SectorFreq N =>
      ((S.kin 0 (n i) : ℂ) * sectorCoeff S f s n) • sectorMode S s n :=
  multiplier_summable S (fun n => S.kin 0 (n i)) (fun n => kin_nonneg' S _)
    (fun n => by rw [symbol_split_at S i n]; linarith [restKinSymbol_nonneg S i n]) hf s

theorem restKinOp_summable (i : Fin N) {f : SpaceSpinL2 S N} (hf : sectorMemH2 S f)
    (s : SectorSpin N) : Summable fun n : SectorFreq N =>
      ((restKinSymbol S i n : ℂ) * sectorCoeff S f s n) • sectorMode S s n :=
  multiplier_summable S (restKinSymbol S i) (restKinSymbol_nonneg S i)
    (fun n => by rw [symbol_split_at S i n]; linarith [kin_nonneg' S (n i)]) hf s

/-- **Kinetic split.** On the physical `H²` domain the many-electron kinetic operator is the
kinetic operator of electron `i` plus that of the other electrons. -/
theorem sectorKinOp_split (i : Fin N) {f : SpaceSpinL2 S N} (hf : sectorMemH2 S f) :
    sectorKinOp S f hf = tagKinOp S i f + restKinOp S i f := by
  unfold sectorKinOp tagKinOp restKinOp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (tagKinOp_summable S i hf s).tsum_add (restKinOp_summable S i hf s)]
  refine tsum_congr fun n => ?_
  rw [← add_smul, symbol_split_at S i n]
  push_cast
  ring_nf

theorem sectorCoeff_tagKinOp (i : Fin N) {f : SpaceSpinL2 S N} (hf : sectorMemH2 S f)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (tagKinOp S i f) s n = (S.kin 0 (n i) : ℂ) * sectorCoeff S f s n := by
  classical
  have hm (t : SectorSpin N) (m : SectorFreq N) :
      inner ℂ (sectorMode S s n) (sectorMode S t m) =
        (if s = t then 1 else 0) * (if n = m then 1 else 0) :=
    sectorCoeff_mode S s t n m
  unfold tagKinOp
  change (innerSL ℂ (sectorMode S s n)) _ = _
  simp only [map_sum]
  simp_rw [ContinuousLinearMap.map_tsum _ (tagKinOp_summable S i hf _)]
  simp [innerSL_apply_apply, hm, mul_ite]

theorem sectorCoeff_restKinOp (i : Fin N) {f : SpaceSpinL2 S N} (hf : sectorMemH2 S f)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (restKinOp S i f) s n = (restKinSymbol S i n : ℂ) * sectorCoeff S f s n := by
  classical
  have hm (t : SectorSpin N) (m : SectorFreq N) :
      inner ℂ (sectorMode S s n) (sectorMode S t m) =
        (if s = t then 1 else 0) * (if n = m then 1 else 0) :=
    sectorCoeff_mode S s t n m
  unfold restKinOp
  change (innerSL ℂ (sectorMode S s n)) _ = _
  simp only [map_sum]
  simp_rw [ContinuousLinearMap.map_tsum _ (restKinOp_summable S i hf _)]
  simp [innerSL_apply_apply, hm, mul_ite]

private theorem norm_sq_hasSum (g : SpaceSpinL2 S N) :
    HasSum (fun a : SectorSpin N × SectorFreq N => ‖sectorCoeff S g a.1 a.2‖ ^ 2) (‖g‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (sector_parseval S g g)
  have e1 (a : SectorSpin N × SectorFreq N) :
      Complex.reCLM (conj (sectorCoeff S g a.1 a.2) * sectorCoeff S g a.1 a.2) =
        ‖sectorCoeff S g a.1 a.2‖ ^ 2 := by
    rw [Complex.conj_mul']; simp [← Complex.ofReal_pow]
  have e2 : Complex.reCLM (inner ℂ g g) = ‖g‖ ^ 2 := by
    simp [← Complex.ofReal_pow]
  simp only [e1, e2] at h
  exact h

private theorem gradFactor_tag_sum (i : Fin N) (n : SectorFreq N) :
    ∑ a : Fin 3, ‖sectorGradFactor S i a n‖ ^ 2 = 2 * S.kin 0 (n i) := by
  simp only [sectorGradFactor, norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
    Real.norm_eq_abs, sq_abs, Lattice.kin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Tag kinetic energy.** The kinetic energy of electron `i` is half its squared Fourier
gradient: `∑ₐ ‖∂_{i,a} f‖² = 2 Re ⟪f, tagKinOp S i f⟫`. -/
theorem tagGradient_normSq (i : Fin N) {f : SpaceSpinL2 S N} (hf : sectorMemH2 S f) :
    ∑ a : Fin 3, ‖hardySectorGradient S f i a‖ ^ 2 = 2 * (inner ℂ f (tagKinOp S i f)).re := by
  have each (a : Fin 3) : HasSum (fun p : SectorSpin N × SectorFreq N =>
      ‖sectorGradFactor S i a p.2‖ ^ 2 * ‖sectorCoeff S f p.1 p.2‖ ^ 2)
      (‖hardySectorGradient S f i a‖ ^ 2) := by
    simpa only [sectorCoeff_hardySectorGradient S f hf.memH1, norm_mul, mul_pow] using
      norm_sq_hasSum S (hardySectorGradient S f i a)
  have all := hasSum_sum (s := Finset.univ) fun a _ => each a
  have hre : HasSum (fun p : SectorSpin N × SectorFreq N =>
      S.kin 0 (p.2 i) * ‖sectorCoeff S f p.1 p.2‖ ^ 2) (inner ℂ f (tagKinOp S i f)).re := by
    have h := Complex.reCLM.hasSum (sector_parseval S f (tagKinOp S i f))
    refine (h.congr_fun ?_)
    intro p
    simp only [sectorCoeff_tagKinOp S i hf]
    rw [mul_left_comm, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  have eq : (fun p : SectorSpin N × SectorFreq N => ∑ a : Fin 3,
      ‖sectorGradFactor S i a p.2‖ ^ 2 * ‖sectorCoeff S f p.1 p.2‖ ^ 2) =
      fun p => 2 * (S.kin 0 (p.2 i) * ‖sectorCoeff S f p.1 p.2‖ ^ 2) := by
    funext p
    rw [← Finset.sum_mul, gradFactor_tag_sum]
    ring
  rw [eq] at all
  exact all.unique (hre.mul_left 2)

end ThermalCrystals.Ground
