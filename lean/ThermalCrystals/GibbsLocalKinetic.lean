import ThermalCrystals.GibbsPrimitiveTranslation
import ThermalCrystals.GibbsPairsHardy
import ThermalCrystals.GibbsMeanKinetic
import ThermalCrystals.PhysicalSpectatorPatchCover

/-! # A supercell-uniform local kinetic budget for the physical Gibbs state

The physical Gibbs state `GibbsCell M β l hl` is invariant under the primitive
translations of the supercell (`GibbsCell.configurationLaw_primitive`). This
file proves the same invariance for its kinetic density: the Gibbs-weighted
squared Cartesian gradients `Σ_j p_j |∂_{i,k} ψ_j|²`, paired with any
particle-indexed weight. The argument is the gradient analogue of the
configuration-law argument: a primitive translation maps each finite energy
block onto itself; the Fourier gradient commutes with the translation and is
linear on the block; and the summed squared values of an orthonormal family in
the span of a block never exceed those of the block itself (Bessel).

Combined with the extensive total kinetic bound `physical_mean_kinetic` and the
uniform primitive patch overlap `primitive_patch_overlap`, it gives the local
kinetic budget `gibbs_local_kinetic_budget`: the Gibbs-weighted
`hardySectorBudget` of any fixed compactly supported cutoff is bounded
uniformly in the supercell size, the chart base point and the spin trace.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ENNReal ContDiff InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
open ClampedCopies

variable {N : ℕ}

/-! ## The Fourier gradient -/

/-- The Fourier multiplier `i p_{i,k}(n)` of the physical Cartesian derivative
`∂_{x_i^k}`. It is the multiplier of `hardySectorGradient`. -/
def sectorGradFactor (S : Lattice) (i : Fin N) (k : Fin 3) (n : SectorFreq N) : ℂ :=
  Complex.I * (S.momentum 0 (n i) k : ℂ)

theorem sectorGradFactor_normSq_sum (S : Lattice) (n : SectorFreq N) :
    ∑ i, ∑ k, ‖sectorGradFactor S i k n‖ ^ 2 = 2 * sectorSymbol S n := by
  simp only [sectorGradFactor, norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
    Real.norm_eq_abs, sq_abs, sectorSymbol, Lattice.kin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem sectorGradFactor_normSq_le (S : Lattice) (i : Fin N) (k : Fin 3) (n : SectorFreq N) :
    ‖sectorGradFactor S i k n‖ ^ 2 ≤ 1 + 2 * sectorSymbol S n := by
  have h := sectorGradFactor_normSq_sum S n
  have single : ‖sectorGradFactor S i k n‖ ^ 2 ≤ ∑ i, ∑ k, ‖sectorGradFactor S i k n‖ ^ 2 :=
    (Finset.single_le_sum (f := fun k => ‖sectorGradFactor S i k n‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, ‖sectorGradFactor S i k n‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  linarith

theorem hardySectorGradient_eq (S : Lattice) (f : SpaceSpinL2 S N) (i : Fin N) (k : Fin 3) :
    hardySectorGradient S f i k = ∑ s : SectorSpin N, ∑' n : SectorFreq N,
      (sectorGradFactor S i k n * sectorCoeff S f s n) • sectorMode S s n := rfl

theorem hardySectorGradient_summable (S : Lattice) (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f)
    (i : Fin N) (k : Fin 3) (s : SectorSpin N) :
    Summable fun n : SectorFreq N => (sectorGradFactor S i k n * sectorCoeff S f s n) • sectorMode S s n := by
  apply ((sectorMode_orthonormal S s).orthogonalFamily.summable_iff_norm_sq_summable _).mpr
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hf s)
  intro n
  change ‖sectorGradFactor S i k n * sectorCoeff S f s n‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (sectorGradFactor_normSq_le S i k n) (sq_nonneg _)

/-- On H¹ the Fourier gradient has the coefficients `i p · f̂`. -/
theorem sectorCoeff_hardySectorGradient (S : Lattice) (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f)
    (i : Fin N) (k : Fin 3) (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (hardySectorGradient S f i k) s n = sectorGradFactor S i k n * sectorCoeff S f s n := by
  classical
  have hm (t : SectorSpin N) (m : SectorFreq N) :
      inner ℂ (sectorMode S s n) (sectorMode S t m) = (if s = t then 1 else 0) * (if n = m then 1 else 0) :=
    sectorCoeff_mode S s t n m
  rw [hardySectorGradient_eq]
  change (innerSL ℂ (sectorMode S s n)) _ = _
  simp only [map_sum]
  simp_rw [ContinuousLinearMap.map_tsum _ (hardySectorGradient_summable S f hf i k _)]
  simp [innerSL_apply_apply, hm, mul_ite]

/-- Two physical sector vectors with the same Fourier coefficients agree. -/
theorem sector_ext_coeff (S : Lattice) {u v : SpaceSpinL2 S N}
    (h : ∀ s n, sectorCoeff S u s n = sectorCoeff S v s n) : u = v := by
  have trunc (m : ℕ) : sectorTruncate S m u = sectorTruncate S m v := by simp only [sectorTruncate, h]
  exact tendsto_nhds_unique (sectorTruncate_tendsto_L2 S u)
    ((sectorTruncate_tendsto_L2 S v).congr (fun m => (trunc m).symm))

theorem sectorCoeff_finsetSum (S : Lattice) (J : Finset ℕ) (a : ℕ → ℂ) (g : ℕ → SpaceSpinL2 S N)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (∑ j ∈ J, a j • g j) s n = ∑ j ∈ J, a j * sectorCoeff S (g j) s n := by
  simp [sectorCoeff, inner_sum, inner_smul_right]

/-- The Fourier gradient is linear on finite combinations of H¹ vectors. -/
theorem hardySectorGradient_finsetSum (S : Lattice) (J : Finset ℕ) (a : ℕ → ℂ)
    (g : ℕ → SpaceSpinL2 S N) (hg : ∀ j ∈ J, sectorMemH1 S (g j))
    (hsum : sectorMemH1 S (∑ j ∈ J, a j • g j)) (i : Fin N) (k : Fin 3) :
    hardySectorGradient S (∑ j ∈ J, a j • g j) i k = ∑ j ∈ J, a j • hardySectorGradient S (g j) i k := by
  apply sector_ext_coeff
  intro s n
  rw [sectorCoeff_hardySectorGradient S _ hsum, sectorCoeff_finsetSum, sectorCoeff_finsetSum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [sectorCoeff_hardySectorGradient S _ (hg j hj)]
  ring

/-! ## Translations of plane waves -/

private def translatePhase (n : SectorFreq N) (t : Cell) : ℂ := ∏ i, UnitAddTorus.mFourier (n i) t

private theorem translatePhase_norm (n : SectorFreq N) (t : Cell) : ‖translatePhase n t‖ = 1 := by
  simp [translatePhase, norm_prod, norm_mFourier_apply]

private theorem mode_translate (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) (t : Cell) :
    spatialTranslate S t (sectorMode S s n) = translatePhase n t • sectorMode S s n := by
  apply Lp.ext
  filter_upwards [spatialTranslate_config_ae S t (sectorMode S s n),
    (translateConfig_preserving S t).quasiMeasurePreserving.ae (sectorMode_apply_ae S s n),
    Lp.coeFn_smul (translatePhase n t) (sectorMode S s n), sectorMode_apply_ae S s n] with x hx hy hz hw
  rw [hx, hy, hz]
  change sectorModeValue S s n (translateConfig t x) = translatePhase n t * (sectorMode S s n x)
  rw [hw]
  change (∏ i, (constantOrbitalValue S * UnitAddTorus.mFourier (n i) ((x i).1 + t)) *
      (if (x i).2 = s i then (1:ℂ) else 0)) = (∏ i, UnitAddTorus.mFourier (n i) t) *
      ∏ i, (constantOrbitalValue S * UnitAddTorus.mFourier (n i) (x i).1) * (if (x i).2 = s i then 1 else 0)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have χ : UnitAddTorus.mFourier (n i) ((x i).1 + t) =
      UnitAddTorus.mFourier (n i) (x i).1 * UnitAddTorus.mFourier (n i) t := by
    simp [UnitAddTorus.mFourier, fourier_apply, AddCircle.toCircle_add, Finset.prod_mul_distrib]
  rw [χ]
  ring

private theorem coeff_translate (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) (t : Cell)
    (f : SpaceSpinL2 S N) :
    sectorCoeff S (spatialTranslate S t f) s n = translatePhase n t * sectorCoeff S f s n := by
  have h := (spatialTranslate S t).inner_map_map (sectorMode S s n) f
  rw [mode_translate, inner_smul_left] at h
  have cancel : translatePhase n t * conj (translatePhase n t) = 1 := by
    rw [Complex.mul_conj']; simp [translatePhase_norm]
  unfold sectorCoeff
  rw [← h, ← mul_assoc, cancel, one_mul]

/-- The Fourier gradient commutes with every spatial translation of the supercell. -/
theorem hardySectorGradient_translate (S : Lattice) (t : Cell) (f : SpaceSpinL2 S N)
    (hf : sectorMemH1 S f) (i : Fin N) (k : Fin 3) :
    hardySectorGradient S (spatialTranslate S t f) i k = spatialTranslate S t (hardySectorGradient S f i k) := by
  have hft : sectorMemH1 S (spatialTranslate S t f) := by
    intro s
    simpa only [coeff_translate, norm_mul, translatePhase_norm, one_mul] using hf s
  apply sector_ext_coeff
  intro s n
  rw [sectorCoeff_hardySectorGradient S _ hft, coeff_translate, coeff_translate,
    sectorCoeff_hardySectorGradient S _ hf]
  ring

/-! ## Bessel's inequality for values of a block -/

/-- An orthonormal family in the span of a finite orthonormal block. The
summed squared values of any coefficient combination do not exceed those of
the block. -/
theorem block_values_bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ v : ℕ → H} (hψ : Orthonormal ℂ ψ) (hv : Orthonormal ℂ v) (J : Finset ℕ) (g : ℕ → ℂ) :
    ∑ r ∈ J, ‖∑ j ∈ J, inner ℂ (ψ j) (v r) * g j‖ ^ 2 ≤ ∑ j ∈ J, ‖g j‖ ^ 2 := by
  classical
  let c (j : ℕ) := conj (g j)
  let z := ∑ j ∈ J, c j • ψ j
  have value (r : ℕ) : inner ℂ z (v r) = ∑ j ∈ J, inner ℂ (ψ j) (v r) * g j := by
    simp only [z, sum_inner, inner_smul_left, c, Complex.conj_conj]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have norm : ‖z‖ ^ 2 = ∑ j ∈ J, ‖g j‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hψ.inner_sum c c J]
    simp only [c, Complex.conj_conj]
    simp
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have le := hv.sum_inner_products_le (s := J) z
  rw [norm] at le
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun r _ => ?_))) le
  rw [← value r, ← inner_conj_symm (𝕜 := ℂ) (v r) z, RCLike.norm_conj]

/-! ## Translation invariance of the Gibbs kinetic density -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The kinetic density of the `j`-th eigenket at particle `i`: `Σ_k |∂_{i,k} ψ_j|²`. -/
def GibbsCell.kineticDensity (B : GibbsCell M β l hl) (j : ℕ) (q : SectorConfig (M.q*l^3))
    (i : Fin (M.q*l^3)) : ℝ≥0∞ :=
  ∑ k, ENNReal.ofReal (‖hardySectorGradient (Λ.supercell l hl) (B.ψ j) i k q‖ ^ 2)

theorem GibbsCell.measurable_kineticDensity (B : GibbsCell M β l hl) (j : ℕ) (i : Fin (M.q*l^3)) :
    Measurable fun q => B.kineticDensity j q i :=
  Finset.measurable_sum _ fun _ _ => ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal

/-- The Gibbs-weighted kinetic density `Σ_j p_j Σ_i ∫ F(q,i) Σ_k |∂_{i,k} ψ_j(q)|²`,
paired with a particle-indexed weight `F`. -/
def GibbsCell.kineticPairing (B : GibbsCell M β l hl)
    (F : SectorConfig (M.q*l^3) → Fin (M.q*l^3) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (canonicalGibbs B.levels j) *
    ∫⁻ q, ∑ i, F q i * B.kineticDensity j q i ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)

/-- One half of the primitive invariance: a primitive translation of the
weight cannot increase the Gibbs kinetic pairing. -/
theorem GibbsCell.kineticPairing_translate_le (B : GibbsCell M β l hl) (t : Cell) (ht : l • t = 0)
    (F : SectorConfig (M.q*l^3) → Fin (M.q*l^3) → ℝ≥0∞) (hF : ∀ i, Measurable fun q => F q i) :
    B.kineticPairing (fun q i => F (translateConfig t q) i) ≤ B.kineticPairing F := by
  classical
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let T := translateConfig (N:=N) t
  let R := translateConfig (N:=N) (-t)
  have hT := translateConfig_preserving (N:=N) S t
  have hR := translateConfig_preserving (N:=N) S (-t)
  have inv (y : SectorConfig N) : T (R y) = y := by funext i; simp [R, T, translateConfig]
  let v (r : ℕ) := spatialTranslate S (-t) (B.ψ r)
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact ((spatialTranslate S (-t)).inner_map_map _ _).trans (orthonormal_iff_ite.mp B.ortho i j)
  have h1 (r : ℕ) : sectorMemH1 S (B.ψ r) := (B.graph r).memH1
  have v1 (r : ℕ) : sectorMemH1 S (v r) := (spatialTranslate_memH2 S (-t) _ (B.graph r)).memH1
  let Dv (r : ℕ) (y : SectorConfig N) (i : Fin N) : ℝ≥0∞ :=
    ∑ k, ENNReal.ofReal (‖hardySectorGradient S (v r) i k y‖ ^ 2)
  have dv (r : ℕ) (i : Fin N) : Measurable fun y => Dv r y i :=
    Finset.measurable_sum _ fun _ _ => ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal
  have shiftAe (r : ℕ) : ∀ᵐ y ∂μ, ∀ i, B.kineticDensity r (R y) i = Dv r y i := by
    have h : ∀ᵐ y ∂μ, ∀ i k, hardySectorGradient S (v r) i k y =
        hardySectorGradient S (B.ψ r) i k (R y) := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
      rw [hardySectorGradient_translate S (-t) _ (h1 r)]
      exact spatialTranslate_config_ae S (-t) _
    filter_upwards [h] with y hy i
    exact Finset.sum_congr rfl fun k _ => by rw [hy i k]
  have block (e : ℝ) : ∀ᵐ y ∂μ, ∀ i,
      (∑ r ∈ B.energyBlock e, Dv r y i) ≤ ∑ r ∈ B.energyBlock e, B.kineticDensity r y i := by
    let J := B.energyBlock e
    let a (r j : ℕ) := inner ℂ (B.ψ j) (v r)
    have expand (r : ℕ) (hr : r ∈ J) : v r = ∑ j ∈ J, a r j • B.ψ j := by
      have he := (B.mem_energyBlock e r).mp hr
      have h := B.translated_block (-t) (by simp [ht]) r
      simpa only [he] using h
    have gexp (r : ℕ) (hr : r ∈ J) (i : Fin N) (k : Fin 3) :
        hardySectorGradient S (v r) i k = ∑ j ∈ J, a r j • hardySectorGradient S (B.ψ j) i k := by
      have hs : sectorMemH1 S (∑ j ∈ J, a r j • B.ψ j) := expand r hr ▸ v1 r
      rw [expand r hr]
      exact hardySectorGradient_finsetSum S J (a r) B.ψ (fun j _ => h1 j) hs i k
    have row (r : ℕ) (hr : r ∈ J) (i : Fin N) (k : Fin 3) : ∀ᵐ y ∂μ,
        hardySectorGradient S (v r) i k y = ∑ j ∈ J, a r j * hardySectorGradient S (B.ψ j) i k y := by
      have sum := Lp.coeFn_fun_finsetSum J (fun j => a r j • hardySectorGradient S (B.ψ j) i k)
      have smul : ∀ᵐ y ∂μ, ∀ j : ℕ, (a r j • hardySectorGradient S (B.ψ j) i k) y =
          a r j * hardySectorGradient S (B.ψ j) i k y :=
        ae_all_iff.mpr fun j => Lp.coeFn_smul _ _
      filter_upwards [sum, smul] with y hs hy
      rw [gexp r hr i k]
      simpa only [hy] using hs
    have rows : ∀ᵐ y ∂μ, ∀ r ∈ J, ∀ i k, hardySectorGradient S (v r) i k y =
        ∑ j ∈ J, a r j * hardySectorGradient S (B.ψ j) i k y :=
      (Finset.eventually_all J).2 fun r hr => ae_all_iff.2 fun i => ae_all_iff.2 fun k => row r hr i k
    filter_upwards [rows] with y hy i
    simp only [Dv, GibbsCell.kineticDensity]
    refine (Finset.sum_comm).trans_le ((Finset.sum_le_sum fun k _ => ?_).trans_eq Finset.sum_comm)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc (∑ r ∈ J, ‖hardySectorGradient S (v r) i k y‖ ^ 2)
        = ∑ r ∈ J, ‖∑ j ∈ J, a r j * hardySectorGradient S (B.ψ j) i k y‖ ^ 2 :=
          Finset.sum_congr rfl fun r hr => by rw [hy r hr i k]
      _ ≤ _ := block_values_bessel B.ortho orth J (fun j => hardySectorGradient S (B.ψ j) i k y)
  let m (j : ℕ) := ∫⁻ y, ∑ i, F y i * B.kineticDensity j y i ∂μ
  let mc (j : ℕ) := ∫⁻ y, ∑ i, F y i * Dv j y i ∂μ
  have move (j : ℕ) : (∫⁻ q, ∑ i, F (T q) i * B.kineticDensity j q i ∂μ) = mc j := by
    have hm : Measurable fun q => ∑ i, F (T q) i * B.kineticDensity j q i :=
      Finset.measurable_sum _ fun i _ => ((hF i).comp hT.measurable).mul (B.measurable_kineticDensity j i)
    refine (hR.lintegral_comp hm).symm.trans (lintegral_congr_ae ?_)
    filter_upwards [shiftAe j] with y hy
    show ∑ i, F (T (R y)) i * B.kineticDensity j (R y) i = ∑ i, F y i * Dv j y i
    rw [inv]
    exact Finset.sum_congr rfl fun i _ => by rw [hy i]
  have blockBound (e : ℝ) : (∑ j ∈ B.energyBlock e, mc j) ≤ ∑ j ∈ B.energyBlock e, m j := by
    have mcm (j : ℕ) : Measurable fun y => ∑ i, F y i * Dv j y i :=
      Finset.measurable_sum _ fun i _ => (hF i).mul (dv j i)
    have mm (j : ℕ) : Measurable fun y => ∑ i, F y i * B.kineticDensity j y i :=
      Finset.measurable_sum _ fun i _ => (hF i).mul (B.measurable_kineticDensity j i)
    calc (∑ j ∈ B.energyBlock e, mc j)
        = ∫⁻ y, ∑ j ∈ B.energyBlock e, ∑ i, F y i * Dv j y i ∂μ :=
          (lintegral_finsetSum _ fun j _ => mcm j).symm
      _ ≤ ∫⁻ y, ∑ j ∈ B.energyBlock e, ∑ i, F y i * B.kineticDensity j y i ∂μ := lintegral_mono_ae ?_
      _ = _ := lintegral_finsetSum _ fun j _ => mm j
    filter_upwards [block e] with y hy
    refine (Finset.sum_comm).trans_le ((Finset.sum_le_sum fun i _ => ?_).trans_eq Finset.sum_comm)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hy i) bot_le
  let w (j : ℕ) := ENNReal.ofReal (canonicalGibbs B.levels j)
  have grp (a : ℕ → ℝ≥0∞) (e : ℝ) :
      (∑' j : B.levels.energy ⁻¹' {e}, w j*a j) =
        ENNReal.ofReal (Real.exp (-B.levels.β*e)/canonicalPartition B.levels) * ∑ j ∈ B.energyBlock e, a j := by
    have setEq : B.levels.energy ⁻¹' {e} = (B.energyBlock e : Set ℕ) :=
      Set.ext fun i => (B.mem_energyBlock e i).symm
    rw [setEq]
    refine (Finset.tsum_subtype (B.energyBlock e) (fun j => w j*a j)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [w, canonicalGibbs, (B.mem_energyBlock e j).mp hj]
  have collect (a : ℕ → ℝ≥0∞) := tsum_fiberwise (fun j => w j*a j) B.levels.energy
  change (∑' j, w j * ∫⁻ q, ∑ i, F (T q) i * B.kineticDensity j q i ∂μ) ≤ ∑' j, w j * m j
  simp_rw [move]
  rw [← collect mc, ← collect m]
  apply tsum_le_tsum
  intro e
  exact (grp mc e).le.trans ((mul_le_mul_of_nonneg_left (blockBound e) bot_le).trans_eq (grp m e).symm)

/-- **Primitive translation invariance of the Gibbs kinetic density.** For
every primitive translation `t` of the supercell (`l • t = 0`) and every
measurable particle-indexed weight `F`, translating the weight does not change
the Gibbs-weighted kinetic pairing. This is the gradient analogue of
`GibbsCell.configurationLaw_primitive`. -/
theorem GibbsCell.kineticPairing_translate (B : GibbsCell M β l hl) (t : Cell) (ht : l • t = 0)
    (F : SectorConfig (M.q*l^3) → Fin (M.q*l^3) → ℝ≥0∞) (hF : ∀ i, Measurable fun q => F q i) :
    B.kineticPairing (fun q i => F (translateConfig t q) i) = B.kineticPairing F := by
  apply le_antisymm (B.kineticPairing_translate_le t ht F hF)
  have h := B.kineticPairing_translate_le (-t) (by simp [ht]) (fun q i => F (translateConfig t q) i)
    (fun i => (hF i).comp (translateConfig_preserving (Λ.supercell l hl) t).measurable)
  have inv (q : SectorConfig (M.q*l^3)) : translateConfig t (translateConfig (-t) q) = q := by
    funext i; simp [translateConfig]
  simpa only [inv] using h

/-! ## The total kinetic density -/

private theorem lintegral_norm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : (∫⁻ q, ENNReal.ofReal (‖f q‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
    (ae_of_all _ fun _ => by positivity)]
  congr 1
  let : InnerProductSpace ℝ ℂ := InnerProductSpace.complexToReal
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem sector_norm_sq_hasSum (S : Lattice) (g : SpaceSpinL2 S N) :
    HasSum (fun a : SectorSpin N × SectorFreq N => ‖sectorCoeff S g a.1 a.2‖ ^ 2) (‖g‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (sector_parseval S g g)
  have e1 (a : SectorSpin N × SectorFreq N) :
      Complex.reCLM (conj (sectorCoeff S g a.1 a.2) * sectorCoeff S g a.1 a.2) = ‖sectorCoeff S g a.1 a.2‖ ^ 2 := by
    rw [Complex.conj_mul']; simp [← Complex.ofReal_pow]
  have e2 : Complex.reCLM (inner ℂ g g) = ‖g‖ ^ 2 := by
    simp [← Complex.ofReal_pow]
  simp only [e1, e2] at h
  exact h

/-- The summed squared Fourier gradients of an H¹ vector are twice its kinetic form. -/
theorem hardySectorGradient_total (S : Lattice) (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f) :
    ∑ i, ∑ k, ‖hardySectorGradient S f i k‖ ^ 2 = 2 * (sectorKin S f f).re := by
  have each (i : Fin N) (k : Fin 3) : HasSum (fun a : SectorSpin N × SectorFreq N =>
      ‖sectorGradFactor S i k a.2‖ ^ 2 * ‖sectorCoeff S f a.1 a.2‖ ^ 2)
      (‖hardySectorGradient S f i k‖ ^ 2) := by
    simpa only [sectorCoeff_hardySectorGradient S f hf, norm_mul, mul_pow] using
      sector_norm_sq_hasSum S (hardySectorGradient S f i k)
  have all := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun k _ => each i k
  have eq : (fun a : SectorSpin N × SectorFreq N => ∑ i, ∑ k,
      ‖sectorGradFactor S i k a.2‖ ^ 2 * ‖sectorCoeff S f a.1 a.2‖ ^ 2) =
      fun a => 2 * (sectorSymbol S a.2 * ‖sectorCoeff S f a.1 a.2‖ ^ 2) := by
    funext a
    simp only [← Finset.sum_mul, sectorGradFactor_normSq_sum]
    ring
  rw [eq] at all
  have hre : (sectorKin S f f).re =
      ∑ s : SectorSpin N, ∑' n : SectorFreq N, sectorSymbol S n * ‖sectorCoeff S f s n‖ ^ 2 := by
    have hterm (s : SectorSpin N) (n : SectorFreq N) :
        (sectorSymbol S n : ℂ) * (conj (sectorCoeff S f s n) * sectorCoeff S f s n) =
          ((sectorSymbol S n * ‖sectorCoeff S f s n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; norm_cast
    simp only [sectorKin, hterm, ← Complex.ofReal_tsum, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hs : Summable (fun a : SectorSpin N × SectorFreq N =>
      sectorSymbol S a.2 * ‖sectorCoeff S f a.1 a.2‖ ^ 2) :=
    (all.summable.mul_left (1/2)).congr fun a => by ring
  rw [← all.tsum_eq, tsum_mul_left, hre, hs.tsum_prod' (fun s => hs.prod_factor s), tsum_fintype]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The kinetic pairing with the unit weight is the Gibbs mean of twice the
kinetic energy. -/
theorem GibbsCell.kineticPairing_one (B : GibbsCell M β l hl) :
    B.kineticPairing (fun _ _ => 1) = ∑' j, ENNReal.ofReal (canonicalGibbs B.levels j) *
      ENNReal.ofReal (2 * B.levelKineticEnergy j) := by
  unfold GibbsCell.kineticPairing
  refine tsum_congr fun j => congrArg _ ?_
  simp only [one_mul, GibbsCell.kineticDensity]
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal]
  simp_rw [lintegral_finsetSum _ fun k _ =>
    ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal, lintegral_norm_sq_Lp]
  rw [show B.levelKineticEnergy j = (sectorKin _ (B.ψ j) (B.ψ j)).re from rfl,
    ← hardySectorGradient_total _ _ (B.graph j).memH1,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm

theorem GibbsCell.kineticPairing_mono (B : GibbsCell M β l hl)
    {F G : SectorConfig (M.q*l^3) → Fin (M.q*l^3) → ℝ≥0∞} (h : ∀ q i, F q i ≤ G q i) :
    B.kineticPairing F ≤ B.kineticPairing G :=
  tsum_le_tsum fun _ => mul_le_mul_of_nonneg_left (lintegral_mono fun q =>
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h q i) bot_le) bot_le

theorem GibbsCell.kineticPairing_const_mul (B : GibbsCell M β l hl) (c : ℝ≥0∞)
    (F : SectorConfig (M.q*l^3) → Fin (M.q*l^3) → ℝ≥0∞) (hF : ∀ i, Measurable fun q => F q i) :
    B.kineticPairing (fun q i => c * F q i) = c * B.kineticPairing F := by
  unfold GibbsCell.kineticPairing
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hm : Measurable fun q => ∑ i, F q i * B.kineticDensity j q i :=
    Finset.measurable_sum _ fun i _ => (hF i).mul (B.measurable_kineticDensity j i)
  rw [lintegral_const_mul c hm]
  ring

theorem GibbsCell.kineticPairing_finsetSum (B : GibbsCell M β l hl) {ι : Type*} (s : Finset ι)
    (F : ι → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → ℝ≥0∞) (hF : ∀ b i, Measurable fun q => F b q i) :
    B.kineticPairing (fun q i => ∑ b ∈ s, F b q i) = ∑ b ∈ s, B.kineticPairing (F b) := by
  unfold GibbsCell.kineticPairing
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun j => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  have hm (b : ι) : Measurable fun q => ∑ i, F b q i * B.kineticDensity j q i :=
    Finset.measurable_sum _ fun i _ => (hF b i).mul (B.measurable_kineticDensity j i)
  refine (lintegral_congr fun q => Finset.sum_comm).trans (lintegral_finsetSum s fun b _ => hm b)

/-! ## The local budget -/

/-- One-body form of the primitive patch overlap. -/
theorem primitive_patch_sum {Λ : Lattice} (M : NeutralMotif Λ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ (0:ℝ), ∀ l (hl : 1 ≤ l) (a : Cell → ℝ) (A : ℝ), 0 < A → (∀ θ, 0 ≤ a θ ∧ a θ ≤ A) →
      (∀ θ, θ ∉ radialCoreBall (Λ.supercell l hl) 0 R → a θ = 0) →
      ∀ θ, ∑ b : Fin 3 → Fin l, a (θ + copyPoint l b) ≤ K * A := by
  obtain ⟨K, hK, cover⟩ := primitive_patch_overlap M hR
  refine ⟨K, hK, fun l hl a A hA ha out θ => ?_⟩
  let g (q : SectorConfig 1) : ℝ := Real.sqrt (a (q 0).1 / A)
  have hg (q : SectorConfig 1) : g q ^ 2 = a (q 0).1 / A := Real.sq_sqrt (div_nonneg (ha _).1 hA.le)
  have h := cover l hl (n := 1) 0 g (fun q => by rw [hg]; exact (div_le_one hA).mpr (ha _).2)
    (fun q hq => by simp [g, out _ hq]) (fun _ => (θ, 0))
  simp only [hg] at h
  rw [← Finset.sum_div, div_le_iff₀ hA] at h
  simpa [translateConfig] using h

theorem hardyChartPosition_project (S : Lattice) (b : Fin 3 → ℝ) (θ : Cell) :
    toCell (toCoord S (hardyChartPosition S b θ)) = θ := by
  let e := UnitAddTorus.measurableEquivPiIoc b
  have h : toCell (toCoord S (hardyChartPosition S b θ)) = e.symm (e θ) := by
    change toCell (toCoord S (fromCoord S (e θ).val)) = toCell (e θ).val
    rw [toCoord_fromCoord]
  exact h.trans (e.symm_apply_apply θ)

theorem mem_radialCoreBall_of_chart (S : Lattice) (b : Fin 3 → ℝ) (θ : Cell) {R : ℝ}
    (h : hardyChartPosition S b θ ∈ closedBall (0:Phys) R) : θ ∈ radialCoreBall S 0 R :=
  ⟨_, h, hardyChartPosition_project S b θ⟩

/-- Primitive counting of the kinetic pairing for a one-body weight: `l³`
copies of the weight sum to at most `c`, so the pairing is at most `c/l³` of
the total. -/
theorem GibbsCell.kineticPairing_local_le (B : GibbsCell M β l hl) (a : Cell → ℝ) (ha : Measurable a)
    (ha0 : ∀ θ, 0 ≤ a θ) {c : ℝ} (hc : ∀ θ, ∑ b : Fin 3 → Fin l, a (θ + copyPoint l b) ≤ c) :
    (l:ℝ≥0∞)^3 * B.kineticPairing (fun q i => ENNReal.ofReal (a (q i).1)) ≤
      ENNReal.ofReal c * B.kineticPairing (fun _ _ => 1) := by
  let F (q : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) := ENNReal.ofReal (a (q i).1)
  have hF (i : Fin (M.q*l^3)) : Measurable fun q => F q i :=
    (ha.comp (measurable_fst.comp (measurable_pi_apply i))).ennreal_ofReal
  have hT (b : Fin 3 → Fin l) (i : Fin (M.q*l^3)) :
      Measurable fun q => F (translateConfig (copyPoint l b) q) i :=
    (hF i).comp (translateConfig_preserving (Λ.supercell l hl) _).measurable
  have same (b : Fin 3 → Fin l) := B.kineticPairing_translate (copyPoint l b) (copy_mem l hl b) F hF
  calc (l:ℝ≥0∞)^3 * B.kineticPairing F
      = ∑ b : Fin 3 → Fin l, B.kineticPairing (fun q i => F (translateConfig (copyPoint l b) q) i) := by
        simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ = B.kineticPairing (fun q i => ∑ b : Fin 3 → Fin l, F (translateConfig (copyPoint l b) q) i) :=
        (B.kineticPairing_finsetSum _ _ fun b i => hT b i).symm
    _ ≤ B.kineticPairing (fun _ _ => ENNReal.ofReal c * 1) := B.kineticPairing_mono fun q i => by
        rw [mul_one, ← ENNReal.ofReal_sum_of_nonneg fun b _ => ha0 _]
        exact ENNReal.ofReal_le_ofReal (hc (q i).1)
    _ = _ := B.kineticPairing_const_mul _ _ fun _ => measurable_const

/-- Primitive counting of a one-body observable in the configuration law. -/
theorem GibbsCell.count_local_le (B : GibbsCell M β l hl) (a : Cell → ℝ) (ha : Measurable a)
    (ha0 : ∀ θ, 0 ≤ a θ) {c : ℝ} (hc : ∀ θ, ∑ b : Fin 3 → Fin l, a (θ + copyPoint l b) ≤ c) :
    (l:ℝ≥0∞)^3 * ∫⁻ q, ∑ i, ENNReal.ofReal (a (q i).1) ∂B.configurationLaw ≤
      ((M.q*l^3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal c := by
  let G (q : SectorConfig (M.q*l^3)) := ∑ i, ENNReal.ofReal (a (q i).1)
  have hG : Measurable G := Finset.measurable_sum _ fun i _ =>
    (ha.comp (measurable_fst.comp (measurable_pi_apply i))).ennreal_ofReal
  have mp (b : Fin 3 → Fin l) :=
    translateConfig_preserving (N := M.q*l^3) (Λ.supercell l hl) (copyPoint l b)
  have same (b : Fin 3 → Fin l) : ∫⁻ q, G (translateConfig (copyPoint l b) q) ∂B.configurationLaw =
      ∫⁻ q, G q ∂B.configurationLaw := by
    rw [← lintegral_map hG (mp b).measurable, B.configurationLaw_primitive _ (copy_mem l hl b)]
  calc (l:ℝ≥0∞)^3 * ∫⁻ q, G q ∂B.configurationLaw
      = ∑ b : Fin 3 → Fin l, ∫⁻ q, G (translateConfig (copyPoint l b) q) ∂B.configurationLaw := by
        simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ = ∫⁻ q, ∑ b : Fin 3 → Fin l, G (translateConfig (copyPoint l b) q) ∂B.configurationLaw :=
        (lintegral_finsetSum _ fun b _ => hG.comp (mp b).measurable).symm
    _ ≤ ∫⁻ _, ((M.q*l^3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal c ∂B.configurationLaw := lintegral_mono fun q => by
        simp only [G]
        rw [Finset.sum_comm]
        calc _ ≤ ∑ _i : Fin (M.q*l^3), ENNReal.ofReal c := Finset.sum_le_sum fun i _ => by
                rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => ha0 _]
                exact ENNReal.ofReal_le_ofReal (hc (q i).1)
          _ = _ := by simp
    _ = _ := by simp

/-- **The supercell-uniform local budget on the cell.** For every measurable
one-body weight `a` on the supercell with `0 ≤ a ≤ A`, supported in the
projection of the closed ball of radius `R`, both the Gibbs kinetic pairing
`Σ_j p_j Σ_i ∫ a(x_i) Σ_k |∂_{i,k} ψ_j|²` and the Gibbs local count
`E Σ_i a(x_i)` are at most `C·A`, with `C` independent of the supercell size
`l ≥ 1`, the Gibbs cell (full or fixed spin trace) and the weight. The inputs
are those of `physical_mean_kinetic`. -/
theorem gibbs_local_cell_budget {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson) (hW : HarmonicWeylLaw)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl) (a : Cell → ℝ) (A : ℝ),
      0 < A → Measurable a → (∀ θ, 0 ≤ a θ ∧ a θ ≤ A) →
      (∀ θ, θ ∉ radialCoreBall (Λ.supercell l hl) 0 R → a θ = 0) →
      B.kineticPairing (fun q i => ENNReal.ofReal (a (q i).1)) ≤ ENNReal.ofReal (C*A) ∧
      (∫⁻ q, ∑ i, ENNReal.ofReal (a (q i).1) ∂B.configurationLaw) ≤ ENNReal.ofReal (C*A) := by
  obtain ⟨Ck, kin⟩ := physical_mean_kinetic M hβ hN hP hW (fun _ _ => 0)
  obtain ⟨K, hK, patch⟩ := primitive_patch_sum M hR
  set Cm := max Ck 0 with hCm
  refine ⟨2*K*Cm + M.q*K, by positivity, fun l hl B a A hA am ab out => ?_⟩
  have sum1 := patch l hl a A hA ab out
  have a0 (θ : Cell) : 0 ≤ a θ := (ab θ).1
  have hl3 : (l:ℝ≥0∞)^3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show l ≠ 0 by omega))
  have hl3' : (l:ℝ≥0∞)^3 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top l)
  have lr : (0:ℝ) ≤ (l:ℝ)^3 := by positivity
  obtain ⟨ksum, kbound⟩ := kin l hl B
  have lk0 (j : ℕ) : 0 ≤ B.levelKineticEnergy j :=
    (sectorKin_self_nonneg _ _ (B.graph j).memH1).2
  have p0 (j : ℕ) : 0 ≤ canonicalGibbs B.levels j := (canonicalGibbs_pos _ j).le
  have total : B.kineticPairing (fun _ _ => 1) ≤ ENNReal.ofReal (2*Cm*(l:ℝ)^3) := by
    rw [B.kineticPairing_one]
    simp_rw [← ENNReal.ofReal_mul (p0 _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (p0 j) (mul_nonneg zero_le_two (lk0 j)))
      ((ksum.mul_left 2).congr fun j => by ring)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (∑' j, canonicalGibbs B.levels j * (2 * B.levelKineticEnergy j)) =
      2 * ∑' j, canonicalGibbs B.levels j * B.levelKineticEnergy j by
        rw [← tsum_mul_left]; exact tsum_congr fun j => by ring]
    nlinarith [le_max_left Ck 0]
  have kinPart : B.kineticPairing (fun q i => ENNReal.ofReal (a (q i).1)) ≤
      ENNReal.ofReal (2*K*Cm*A) := by
    have h := (B.kineticPairing_local_le a am a0 sum1).trans
      (mul_le_mul_of_nonneg_left total bot_le)
    rw [← ENNReal.ofReal_mul (by positivity),
      show K*A*(2*Cm*(l:ℝ)^3) = (l:ℝ)^3 * (2*K*Cm*A) by ring,
      ENNReal.ofReal_mul lr, ENNReal.ofReal_pow (Nat.cast_nonneg l), ENNReal.ofReal_natCast] at h
    exact (ENNReal.mul_le_mul_iff_right hl3 hl3').mp h
  have massPart : (∫⁻ q, ∑ i, ENNReal.ofReal (a (q i).1) ∂B.configurationLaw) ≤
      ENNReal.ofReal (M.q*K*A) := by
    have h := B.count_local_le a am a0 sum1
    rw [show ((M.q*l^3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (K*A) = (l:ℝ≥0∞)^3 * ENNReal.ofReal (M.q*K*A) by
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ M.q*K), ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ M.q),
        ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ K), ENNReal.ofReal_natCast]; push_cast; ring] at h
    exact (ENNReal.mul_le_mul_iff_right hl3 hl3').mp h
  have m1 : 2*K*Cm*A ≤ (2*K*Cm + M.q*K)*A := by nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg M.q) hK) hA.le]
  have m2 : (M.q:ℝ)*K*A ≤ (2*K*Cm + M.q*K)*A := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK) (le_max_right Ck 0)) hA.le]
  exact ⟨kinPart.trans (ENNReal.ofReal_le_ofReal m1), massPart.trans (ENNReal.ofReal_le_ofReal m2)⟩

/-- **The supercell-uniform local kinetic budget of the physical Gibbs state.**
For a fixed smooth cutoff `χ` and window `U`, both inside the ball of radius
`R`, the Gibbs-weighted localized kinetic and mass budget `hardySectorBudget`
of the actual eigenkets is bounded by one constant for every supercell size
`l ≥ 1`, every Gibbs cell (full or fixed spin trace) and every chart base
point `b`. The inputs are those of `physical_mean_kinetic`. -/
theorem gibbs_local_kinetic_budget {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson) (hW : HarmonicWeylLaw)
    {R : ℝ} (hR : 0 ≤ R) {χ : Phys → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχR : tsupport χ ⊆ closedBall 0 R)
    {U : Set Phys} (hUR : U ⊆ closedBall 0 R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl) (b : Fin 3 → ℝ),
      (∑' j, ENNReal.ofReal (canonicalGibbs B.levels j) *
        hardySectorBudget (Λ.supercell l hl) b χ U (B.ψ j)
          (fun i k => hardySectorGradient (Λ.supercell l hl) (B.ψ j) i k)) ≤ ENNReal.ofReal C := by
  obtain ⟨Cc, hCc, cell⟩ := gibbs_local_cell_budget M hβ hN hP hW hR
  have hχc : HasCompactSupport χ := (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport χ) hχR
  have hgrad : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  have hgc : HasCompactSupport (gradient χ) :=
    hχc.fderiv ℝ |>.comp_left (map_zero (InnerProductSpace.toDual ℝ Phys).symm)
  obtain ⟨A1, hA1⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨A2, hA2⟩ := hgc.exists_bound_of_continuous hgrad
  set D1 := max A1 1 ^ 2 with hD1
  set D2 := max A2 1 ^ 2 + 1 with hD2
  have D1pos : 0 < D1 := by positivity
  have D2pos : 0 < D2 := by positivity
  refine ⟨Cc*D1 + Cc*D2, by positivity, fun l hl B b => ?_⟩
  let S := Λ.supercell l hl
  let pos := hardyChartPosition S b
  have hpos : Measurable pos := (measurePreserving_hardyChartPosition S b).measurable
  let ball := closedBall (0:Phys) R
  let a1 (θ : Cell) : ℝ := χ (pos θ) ^ 2
  let a2 (θ : Cell) : ℝ := ‖gradient χ (pos θ)‖ ^ 2 + ball.indicator (fun _ => (1:ℝ)) (pos θ)
  have a1m : Measurable a1 := (hχ.continuous.measurable.comp hpos).pow_const 2
  have a2m : Measurable a2 := ((hgrad.measurable.comp hpos).norm.pow_const 2).add
    ((measurable_const.indicator measurableSet_closedBall).comp hpos)
  have out1 (θ : Cell) (hθ : θ ∉ radialCoreBall S 0 R) : a1 θ = 0 := by
    have : χ (pos θ) = 0 := by
      by_contra h
      exact hθ (mem_radialCoreBall_of_chart S b θ (hχR (subset_tsupport _ h)))
    simp [a1, this]
  have out2 (θ : Cell) (hθ : θ ∉ radialCoreBall S 0 R) : a2 θ = 0 := by
    have hb : pos θ ∉ ball := fun h => hθ (mem_radialCoreBall_of_chart S b θ h)
    have hd : fderiv ℝ χ (pos θ) = 0 := by
      by_contra h
      exact hb (hχR (support_fderiv_subset ℝ h))
    simp [a2, gradient, hd, hb]
  have a1b (θ : Cell) : 0 ≤ a1 θ ∧ a1 θ ≤ D1 := by
    refine ⟨sq_nonneg _, ?_⟩
    have h := (hA1 (pos θ)).trans (le_max_left A1 1)
    simp only [a1, hD1]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using h) 2
  have a2b (θ : Cell) : 0 ≤ a2 θ ∧ a2 θ ≤ D2 := by
    have hi0 : 0 ≤ ball.indicator (fun _ => (1:ℝ)) (pos θ) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hi1 : ball.indicator (fun _ => (1:ℝ)) (pos θ) ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (le_refl _)
    refine ⟨add_nonneg (sq_nonneg _) hi0, add_le_add ?_ hi1⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((hA2 (pos θ)).trans (le_max_left A2 1)) 2
  have kinPart := (cell l hl B a1 D1 D1pos a1m a1b out1).1
  have massPart := (cell l hl B a2 D2 D2pos a2m a2b out2).2
  -- the budget integrand
  let G2 (q : SectorConfig (M.q*l^3)) := ∑ i, ENNReal.ofReal (a2 (q i).1)
  have G2m : Measurable G2 := Finset.measurable_sum _ fun i _ =>
    (a2m.comp (measurable_fst.comp (measurable_pi_apply i))).ennreal_ofReal
  have each (j : ℕ) : hardySectorBudget S b χ U (B.ψ j) (fun i k => hardySectorGradient S (B.ψ j) i k) ≤
      (∫⁻ q, ∑ i, ENNReal.ofReal (a1 (q i).1) * B.kineticDensity j q i ∂fermionConfigMeasure S _) +
      ∫⁻ q, ENNReal.ofReal (‖B.ψ j q‖^2) * G2 q ∂fermionConfigMeasure S _ := by
    have hm : Measurable fun q => ∑ i, ENNReal.ofReal (a1 (q i).1) * B.kineticDensity j q i :=
      Finset.measurable_sum _ fun i _ =>
        (a1m.comp (measurable_fst.comp (measurable_pi_apply i))).ennreal_ofReal.mul
          (B.measurable_kineticDensity j i)
    rw [hardySectorBudget_expansion]
    refine (lintegral_mono fun q => ?_).trans_eq (lintegral_add_left hm _)
    have dist : ENNReal.ofReal (‖B.ψ j q‖^2) * G2 q =
        ∑ i, ENNReal.ofReal (‖B.ψ j q‖^2) * ENNReal.ofReal (a2 (q i).1) := Finset.mul_sum _ _ _
    rw [dist, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hU : U.indicator (fun _ => (1:ℝ)) (pos (q i).1) ≤ ball.indicator (fun _ => (1:ℝ)) (pos (q i).1) :=
      Set.indicator_le_indicator_of_subset hUR (fun _ => zero_le_one) _
    have h0 : 0 ≤ U.indicator (fun _ => (1:ℝ)) (pos (q i).1) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · rw [ENNReal.ofReal_mul (sq_nonneg _), GibbsCell.kineticDensity,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    · rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc _ ≤ a2 (q i).1 * ‖B.ψ j q‖^2 :=
            mul_le_mul_of_nonneg_right (add_le_add le_rfl hU) (sq_nonneg _)
        _ = _ := mul_comm _ _
  calc (∑' j, ENNReal.ofReal (canonicalGibbs B.levels j) *
        hardySectorBudget S b χ U (B.ψ j) (fun i k => hardySectorGradient S (B.ψ j) i k))
      ≤ ∑' j, (ENNReal.ofReal (canonicalGibbs B.levels j) *
          ∫⁻ q, ∑ i, ENNReal.ofReal (a1 (q i).1) * B.kineticDensity j q i ∂fermionConfigMeasure S _ +
        ENNReal.ofReal (canonicalGibbs B.levels j) *
          ∫⁻ q, ENNReal.ofReal (‖B.ψ j q‖^2) * G2 q ∂fermionConfigMeasure S _) :=
        tsum_le_tsum fun j => (mul_le_mul_of_nonneg_left (each j) bot_le).trans_eq (mul_add _ _ _)
    _ = B.kineticPairing (fun q i => ENNReal.ofReal (a1 (q i).1)) +
        ∫⁻ q, G2 q ∂B.configurationLaw := by
      rw [ENNReal.tsum_add, B.lintegral_observable G2 G2m]
      rfl
    _ ≤ ENNReal.ofReal (Cc*D1) + ENNReal.ofReal (Cc*D2) := add_le_add kinPart massPart
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end ThermalCrystals.PhysicalBoundary
