module

public import ThermalCrystals.FermionSector
public import ThermalCrystals.Uniqueness.FourierModesCartesian
public import ThermalCrystals.FourierCoefficients

/-!
# The kinetic energy of `N` electrons in a periodic cell

The states are functions in `L²` of the positions and spins of `N` electrons on the torus `ℝ³/S`,
where `S` is a lattice, later `Λ.supercell L hL`. The kinetic energy and the spaces H¹ and H² are
defined by the Fourier coefficients. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate ENNReal

namespace ThermalCrystals

variable {N : ℕ}

theorem sectorModeValue_eq (S : Lattice) (s : SectorSpin N) (n : SectorFreq N)
    (x : SectorConfig N) : sectorModeValue S s n x =
      ∏ i, (constantOrbitalValue S * UnitAddTorus.mFourier (n i) (x i).1) *
        (if (x i).2 = s i then 1 else 0) := rfl

theorem sectorMode_apply_ae (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    ⇑(sectorMode S s n) =ᵐ[fermionConfigMeasure S N] sectorModeValue S s n :=
  (sectorMode_memLp S s n).coeFn_toLp

theorem sectorSymbol_nonneg (S : Lattice) (n : SectorFreq N) : 0 ≤ sectorSymbol S n := by
  unfold sectorSymbol Lattice.kin
  positivity

/-- The space H¹. -/
def sectorMemH1 (S : Lattice) (f : SpaceSpinL2 S N) : Prop :=
  ∀ s, Summable fun n => (1 + 2 * sectorSymbol S n) * ‖sectorCoeff S f s n‖ ^ 2

/-- The kinetic form on H¹. -/
def sectorKin (S : Lattice) (f g : SpaceSpinL2 S N) : ℂ :=
  ∑ s : SectorSpin N, ∑' n : SectorFreq N,
    (sectorSymbol S n : ℂ) * (conj (sectorCoeff S f s n) * sectorCoeff S g s n)

private lemma spinWave_inner (S : Lattice) (s t : Fin 2) (n m : Fin 3 → ℤ) :
    ∫ q, conj (spinWave S s n q) * spinWave S t m q ∂spaceSpinMeasure S =
      (if s = t then 1 else 0) * (if n = m then 1 else 0) := by
  classical
  let a := constantOrbitalValue S
  have he (q : Cell × Fin 2) :
      conj (spinWave S s n q) * spinWave S t m q =
      (conj a * a * (conj (UnitAddTorus.mFourier n q.1) * UnitAddTorus.mFourier m q.1)) *
      ((if q.2 = s then 1 else 0) * (if q.2 = t then 1 else 0)) := by
    simp only [spinWave, a, map_mul]
    split_ifs <;> simp
    ring
  simp_rw [he]
  rw [integral_prod_mul (fun x : Cell => conj a * a * (conj (UnitAddTorus.mFourier n x) * UnitAddTorus.mFourier m x))
    (fun u : Fin 2 => (if u = s then (1 : ℂ) else 0) * (if u = t then 1 else 0)),
    integral_const_mul, cellMeasure, integral_smul_measure]
  have orth := inner2_mFourier n m
  unfold inner2 at orth
  rw [orth]
  have hnorm : conj a * a * (S.vol : ℂ) = 1 := by
    simp only [a, constantOrbitalValue, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_eq_one]
    rw [← mul_inv, ← sq, Real.sq_sqrt (vol_pos S).le, inv_mul_cancel₀ (vol_pos S).ne']
  rw [integral_count]
  simp [ENNReal.toReal_ofReal (vol_pos S).le, Complex.real_smul,
    eq_comm, mul_assoc] at *
  split_ifs <;> simp_all [mul_assoc, mul_comm, mul_left_comm]

private lemma sectorMode_inner (S : Lattice) (s t : SectorSpin N) (n m : SectorFreq N) :
    inner ℂ (sectorMode S s n) (sectorMode S t m) =
      (if s = t then 1 else 0) * (if n = m then 1 else 0) := by
  classical
  rw [L2.inner_def]
  calc
    _ = ∫ x, ∏ i, conj (spinWave S (s i) (n i) (x i)) * spinWave S (t i) (m i) (x i)
          ∂fermionConfigMeasure S N := by
      apply integral_congr_ae
      filter_upwards [sectorMode_apply_ae S s n, sectorMode_apply_ae S t m] with x hx hy
      simp [RCLike.inner_apply, hx, hy, sectorModeValue, Finset.prod_mul_distrib, mul_comm]
    _ = _ := by
      rw [integral_fintype_prod_eq_prod (fun i x =>
        conj (spinWave S (s i) (n i) x) * spinWave S (t i) (m i) x)]
      simp_rw [spinWave_inner]
      rw [Finset.prod_mul_distrib]
      congr 1 <;> split_ifs with h
      all_goals first | subst_vars; simp | obtain ⟨j,hj⟩ := Function.ne_iff.mp h; exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem sectorCoeff_mode (S : Lattice) (s t : SectorSpin N) (n m : SectorFreq N) :
    sectorCoeff S (sectorMode S t m) s n =
      (if s = t then 1 else 0) * (if n = m then 1 else 0) :=
  sectorMode_inner S s t n m

/-- A permutation acting on tuples labelled by the electrons. -/
def sectorRelabel {α : Type*} (σ : Equiv.Perm (Fin N)) : (Fin N → α) ≃ (Fin N → α) :=
  Equiv.arrowCongr σ (Equiv.refl α)

theorem sectorMode_perm (S : Lattice) (σ : Equiv.Perm (Fin N)) (s : SectorSpin N)
    (n : SectorFreq N) : fermionPerm S σ (sectorMode S s n) =
      sectorMode S (sectorRelabel σ s) (sectorRelabel σ n) := by
  apply Lp.ext
  have hpres : MeasurePreserving (fun x : Fin N → Cell × Fin 2 => x ∘ σ)
      (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  filter_upwards [fermionPerm_apply_ae σ (sectorMode S s n),
    hpres.quasiMeasurePreserving.ae (sectorMode_apply_ae S s n),
    sectorMode_apply_ae S (sectorRelabel σ s) (sectorRelabel σ n)] with x hx hy hz
  rw [hx, hy, hz]
  change (∏ i, spinWave S (s i) (n i) (x (σ i))) =
    ∏ i, spinWave S (s (σ.symm i)) (n (σ.symm i)) (x i)
  exact Fintype.prod_equiv σ _ _ (by simp)

lemma sectorCoeff_perm (S : Lattice) (σ : Equiv.Perm (Fin N)) (f : SpaceSpinL2 S N)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (fermionPerm S σ f) (sectorRelabel σ s) (sectorRelabel σ n) = sectorCoeff S f s n := by
  unfold sectorCoeff
  rw [← sectorMode_perm, fermionPerm_unitary]

lemma symbol_relabel (S : Lattice) (σ : Equiv.Perm (Fin N)) (n : SectorFreq N) :
    sectorSymbol S (sectorRelabel σ n) = sectorSymbol S n :=
  Fintype.sum_equiv σ.symm _ _ (by simp [sectorRelabel])

/-- Permutations of the electrons preserve H¹. -/
theorem sectorMemH1_perm (S : Lattice) (σ : Equiv.Perm (Fin N)) {f : SpaceSpinL2 S N}
    (hf : sectorMemH1 S f) : sectorMemH1 S (fermionPerm S σ f) := by
  intro s
  obtain ⟨s,rfl⟩ := (sectorRelabel σ).surjective s
  let e : SectorFreq N ≃ SectorFreq N := sectorRelabel σ
  let F (m : SectorFreq N) := (1 + 2 * sectorSymbol S m) *
    ‖sectorCoeff S (fermionPerm S σ f) (sectorRelabel σ s) m‖ ^ 2
  change Summable F
  apply (e.summable_iff (f := F)).mp
  change Summable (fun n : SectorFreq N => F (e n))
  simpa only [F, e, symbol_relabel, sectorCoeff_perm] using hf s

/-- The frequencies with all `3N` components in `[-M,M]`. -/
def sectorCutoff (N M : ℕ) : Finset (SectorFreq N) :=
  Finset.Icc (fun _ _ => -(M : ℤ)) (fun _ _ => (M : ℤ))

theorem mem_sectorCutoff {M : ℕ} {n : SectorFreq N} :
    n ∈ sectorCutoff N M ↔ ∀ i j, |n i j| ≤ (M : ℤ) := by
  simp only [sectorCutoff, Finset.mem_Icc, Pi.le_def, abs_le]
  aesop

/-- The part of a state with frequencies in `sectorCutoff N M`. -/
def sectorTruncate (S : Lattice) (M : ℕ) (f : SpaceSpinL2 S N) : SpaceSpinL2 S N :=
  ∑ s : SectorSpin N, ∑ n ∈ sectorCutoff N M, sectorCoeff S f s n • sectorMode S s n

theorem sectorCoeff_truncate (S : Lattice) (M : ℕ) (f : SpaceSpinL2 S N)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (sectorTruncate S M f) s n =
    if n ∈ sectorCutoff N M then sectorCoeff S f s n else 0 := by
  classical
  simp [sectorCoeff, sectorTruncate, inner_sum, inner_smul_right, sectorMode_inner,
    mul_ite, Finset.sum_ite_eq]

/-- A finite Fourier sum has two derivatives in `L²`. -/
theorem sectorTruncate_memH2 (S : Lattice) (M : ℕ) (f : SpaceSpinL2 S N) :
    sectorMemH2 S (sectorTruncate S M f) := by
  intro s
  refine summable_of_ne_finset_zero (s := sectorCutoff N M) fun n hn => ?_
  simp [sectorCoeff_truncate, hn]

lemma modeValue_eq_zero (S : Lattice) (s : SectorSpin N) (n : SectorFreq N)
    (x : Fin N → Cell × Fin 2) (h : (fun i => (x i).2) ≠ s) : sectorModeValue S s n x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [spinWave, hi])

private lemma cutoff_relabel (σ : Equiv.Perm (Fin N)) (M : ℕ) (n : SectorFreq N) :
    sectorRelabel σ n ∈ sectorCutoff N M ↔ n ∈ sectorCutoff N M := by
  rw [mem_sectorCutoff, mem_sectorCutoff]
  constructor
  · intro h i j
    simpa [sectorRelabel] using h (σ i) j
  · intro h i j
    exact h (σ.symm i) j

theorem sectorTruncate_perm (S : Lattice) (M : ℕ) (σ : Equiv.Perm (Fin N)) (f : SpaceSpinL2 S N) :
    fermionPerm S σ (sectorTruncate S M f) = sectorTruncate S M (fermionPerm S σ f) := by
  classical
  simp only [sectorTruncate, map_sum, map_smul, sectorMode_perm]
  apply Fintype.sum_equiv (sectorRelabel σ)
  intro s
  apply Finset.sum_equiv (sectorRelabel σ)
  · exact fun n => (cutoff_relabel σ M n).symm
  · intro n _
    rw [sectorCoeff_perm]

theorem sectorKin_summable (S : Lattice) {f g : SpaceSpinL2 S N}
    (hf : sectorMemH1 S f) (hg : sectorMemH1 S g) (s : SectorSpin N) :
    Summable fun n => (sectorSymbol S n : ℂ) * (conj (sectorCoeff S f s n) * sectorCoeff S g s n) := by
  apply Summable.of_norm_bounded ((hf s).add (hg s))
  intro n
  have hE := sectorSymbol_nonneg S n
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE, Complex.norm_conj]
  have hy := mul_nonneg hE (sq_nonneg (‖sectorCoeff S f s n‖ - ‖sectorCoeff S g s n‖))
  nlinarith [mul_nonneg hE (sq_nonneg ‖sectorCoeff S f s n‖),
    mul_nonneg hE (sq_nonneg ‖sectorCoeff S g s n‖),
    sq_nonneg ‖sectorCoeff S f s n‖, sq_nonneg ‖sectorCoeff S g s n‖]

theorem sectorCutoff_tendsto (N : ℕ) : Tendsto (sectorCutoff N) atTop atTop := by
  classical
  apply tendsto_atTop_finset_of_monotone
  · intro a b hab n hn
    exact mem_sectorCutoff.mpr fun i j => (mem_sectorCutoff.mp hn i j).trans (by exact_mod_cast hab)
  · intro n
    let M := ∑ i, ∑ j, (n i j).natAbs
    refine ⟨M, mem_sectorCutoff.mpr fun i j => ?_⟩
    have h : (n i j).natAbs ≤ M :=
      (Finset.single_le_sum (f := fun j => (n i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, (n i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [← Int.natCast_natAbs]
    exact_mod_cast h

/-- The truncations of an H¹ state converge to it in H¹. -/
theorem sectorTruncate_tendsto (S : Lattice) (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f) :
    Tendsto (fun M => ∑ s : SectorSpin N, ∑' n : SectorFreq N,
      (1 + 2 * sectorSymbol S n) * ‖sectorCoeff S (f - sectorTruncate S M f) s n‖ ^ 2)
      atTop (𝓝 0) := by
  classical
  suffices h : ∀ s : SectorSpin N, Tendsto (fun M => ∑' n : SectorFreq N,
      (1 + 2 * sectorSymbol S n) * ‖sectorCoeff S (f - sectorTruncate S M f) s n‖ ^ 2)
      atTop (𝓝 0) by
    simpa using tendsto_finsetSum Finset.univ (fun s _ => h s)
  intro s
  let b (n : SectorFreq N) : ℝ := (1 + 2 * sectorSymbol S n) * ‖sectorCoeff S f s n‖ ^ 2
  have hs : Summable b := hf s
  have ht := (tendsto_const_nhds (x := ∑' n, b n)).sub (hs.hasSum.comp (sectorCutoff_tendsto N))
  have he (M : ℕ) :
      (∑' n, (1 + 2 * sectorSymbol S n) * ‖sectorCoeff S (f - sectorTruncate S M f) s n‖ ^ 2) =
        (∑' n, b n) - ∑ n ∈ sectorCutoff N M, b n := by
    have hsub (n : SectorFreq N) :
        sectorCoeff S (f - sectorTruncate S M f) s n =
          sectorCoeff S f s n - sectorCoeff S (sectorTruncate S M f) s n := inner_sub_right ..
    have htr (n : SectorFreq N) : (1 + 2 * sectorSymbol S n) *
        ‖sectorCoeff S (f - sectorTruncate S M f) s n‖ ^ 2 =
        b n - (if n ∈ sectorCutoff N M then b n else 0) := by
      rw [hsub, sectorCoeff_truncate]
      split_ifs <;> simp [b]
    simp_rw [htr]
    let a (n : SectorFreq N) := if n ∈ sectorCutoff N M then b n else 0
    have ha (n : SectorFreq N) (hn : n ∉ sectorCutoff N M) : a n = 0 := by simp [a, hn]
    rw [hs.tsum_sub (summable_of_ne_finset_zero ha), tsum_eq_sum ha]
    simp [a]
  simpa only [he, Function.comp_apply, sub_self] using ht

lemma sectorMode_orthonormal (S : Lattice) (s : SectorSpin N) :
    Orthonormal ℂ (sectorMode S s) := by
  classical
  rw [orthonormal_iff_ite]
  simp [sectorMode_inner]

theorem sectorKinOp_summable (S : Lattice) (f : SpaceSpinL2 S N) (hf : sectorMemH2 S f)
    (s : SectorSpin N) : Summable fun n : SectorFreq N =>
      ((sectorSymbol S n : ℂ) * sectorCoeff S f s n) • sectorMode S s n := by
  have h := (sectorMode_orthonormal S s).orthogonalFamily.summable_iff_norm_sq_summable
    (fun n => (sectorSymbol S n : ℂ) * sectorCoeff S f s n)
  apply h.mpr
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hf s)
  intro n
  have hE := sectorSymbol_nonneg S n
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE, mul_pow]
  gcongr
  linarith

/-! ## Completeness of the plane waves -/

/-- The spins and the frequencies that label a mode of `N` electrons. -/
abbrev SectorIndex (N : ℕ) := SectorSpin N × SectorFreq N
/-- The torus of dimension `3N`. -/
private abbrev Flat (N : ℕ) := UnitAddTorus (Fin N × Fin 3)

/-- The spatial coordinates of all electrons as a point of a torus of dimension `3N`. -/
private def flatten (q : SectorConfig N) : Flat N := fun ij => (q ij.1).1 ij.2
/-- The configuration with spins `s` and spatial coordinates `θ`. -/
private def pack (s : SectorSpin N) (θ : Flat N) : SectorConfig N :=
  fun i => (fun j => θ (i,j), s i)

private lemma flat_continuous : Continuous (flatten : SectorConfig N → Flat N) := by
  unfold flatten
  fun_prop
private lemma pack_continuous (s : SectorSpin N) : Continuous (pack s) := by
  unfold pack
  fun_prop

/-- Frequencies of `N` electrons as frequencies on this torus. -/
private abbrev flatFreq : SectorFreq N ≃ ((Fin N × Fin 3) → ℤ) := Equiv.curry _ _ _ |>.symm

/-- A function of the spatial coordinates as a function of the configuration that vanishes unless
the spins are `s`. -/
private def extendSpin (s : SectorSpin N) (u : C(Flat N, ℂ)) : C(SectorConfig N, ℂ) :=
  { toFun := fun q => (if (fun i => (q i).2) = s then 1 else 0) * u (flatten q)
    continuous_toFun := ((continuous_of_discreteTopology (f := fun t : SectorSpin N =>
      if t = s then (1 : ℂ) else 0)).comp (continuous_pi fun i => continuous_snd.comp (continuous_apply i))).mul
        (u.continuous.comp flat_continuous) }

private lemma extendSpin_continuous (s : SectorSpin N) : Continuous (extendSpin s) := by
  let π : C(SectorConfig N, Flat N) := ⟨flatten, flat_continuous⟩
  let b := extendSpin s (1 : C(Flat N, ℂ))
  have h : extendSpin s = fun u : C(Flat N, ℂ) => b * u.comp π := by
    funext u; ext q; simp [b, π, extendSpin]
  rw [h]
  exact continuous_const.mul (ContinuousMap.continuous_precomp π)

/-- The product of plane waves as a continuous function. -/
def sectorModeContinuous (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) : C(SectorConfig N, ℂ) :=
  ⟨sectorModeValue S s n, by
    exact continuous_finsetProd _ fun i _ => (continuous_spinWave _ _ _).comp (continuous_apply i)⟩

private lemma modeC_eq_extend (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    sectorModeContinuous S s n = (constantOrbitalValue S ^ N) • extendSpin s (UnitAddTorus.mFourier (flatFreq n)) := by
  classical
  ext q
  by_cases he : (fun i => (q i).2) = s
  · have hh (i : Fin N) := congrFun he i
    change sectorModeValue S s n q = _
    simp [sectorModeValue, spinWave, hh, extendSpin, UnitAddTorus.mFourier,
      flatFreq, flatten, Finset.prod_mul_distrib, Fintype.prod_prod_type]
  · change sectorModeValue S s n q = _
    rw [modeValue_eq_zero _ _ _ _ he]
    simp [extendSpin, he]

private theorem modeC_dense (S : Lattice) :
    (Submodule.span ℂ (Set.range (fun a : SectorIndex N => sectorModeContinuous S a.1 a.2))).topologicalClosure = ⊤ := by
  classical
  let U := (Submodule.span ℂ (Set.range (fun a : SectorIndex N => sectorModeContinuous S a.1 a.2))).topologicalClosure
  have U_closed : IsClosed (U : Set C(SectorConfig N, ℂ)) := Submodule.isClosed_topologicalClosure _
  have hbase (s : SectorSpin N) (n : SectorFreq N) : sectorModeContinuous S s n ∈ U :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(s,n),rfl⟩)
  have hext (s : SectorSpin N) (m : (Fin N × Fin 3) → ℤ) :
      extendSpin s (UnitAddTorus.mFourier m) ∈ U := by
    have h := hbase s (flatFreq.symm m)
    rw [modeC_eq_extend, Equiv.apply_symm_apply] at h
    have hc : constantOrbitalValue S ^ N ≠ 0 := pow_ne_zero _ (by
      simp [constantOrbitalValue, (Real.sqrt_pos.mpr (vol_pos S)).ne'])
    simpa [smul_smul, hc] using U.smul_mem ((constantOrbitalValue S ^ N)⁻¹) h
  have hall (s : SectorSpin N) (u : C(Flat N, ℂ)) : extendSpin s u ∈ U := by
    let T : C(Flat N,ℂ) →ₗ[ℂ] C(SectorConfig N,ℂ) :=
      { toFun := extendSpin s
        map_add' := fun a b => by ext q; simp [extendSpin, mul_add]
        map_smul' := fun c a => by ext q; simp [extendSpin, mul_left_comm] }
    have hclosed : IsClosed ((U.comap T : Submodule ℂ C(Flat N, ℂ)) : Set C(Flat N, ℂ)) := by
      change IsClosed (extendSpin s ⁻¹' (U : Set C(SectorConfig N, ℂ)))
      exact U_closed.preimage (extendSpin_continuous s)
    have hle : (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin N × Fin 3)))).topologicalClosure ≤
        U.comap T := Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr
          (by rintro _ ⟨m,rfl⟩; exact hext s m)) hclosed
    rw [UnitAddTorus.span_mFourier_closure_eq_top] at hle
    exact hle (Submodule.mem_top : u ∈ ⊤)
  apply top_unique
  intro u _
  have hsum : u = ∑ s : SectorSpin N, extendSpin s (u.comp ⟨pack s, pack_continuous s⟩) := by
    ext q
    simp [extendSpin, ite_mul, ContinuousMap.sum_apply]
    rfl
  rw [hsum]
  exact U.sum_mem fun s _ => hall s _

instance : BorelSpace (SectorConfig N) := by
  change BorelSpace (Fin N → Cell × Fin 2)
  let : BorelSpace (Fin 2) := ⟨by rw [borel_eq_top_of_discrete]; rfl⟩
  let : BorelSpace Cell := by unfold Cell UnitAddTorus; infer_instance
  let : BorelSpace (Cell × Fin 2) := by infer_instance
  exact Pi.borelSpace

/-- The products of plane waves as a Hilbert basis. -/
private def sectorBasis (S : Lattice) (N : ℕ) :
    HilbertBasis (SectorIndex N) ℂ (SpaceSpinL2 S N) := by
  classical
  apply HilbertBasis.mk (v := fun a : SectorIndex N => sectorMode S a.1 a.2)
  · rw [orthonormal_iff_ite]
    intro a b
    rcases a with ⟨s,n⟩
    rcases b with ⟨t,m⟩
    rw [sectorMode_inner]
    by_cases hs : s = t <;> by_cases hn : n = m <;> simp [hs, hn]
  · have hl (a : SectorIndex N) :
        ContinuousMap.toLp (E := ℂ) 2 (fermionConfigMeasure S N) ℂ (sectorModeContinuous S a.1 a.2) =
          sectorMode S a.1 a.2 := by
      apply Lp.ext
      exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N) (sectorModeContinuous S a.1 a.2)).trans (sectorMode_apply_ae S a.1 a.2).symm
    have h := (ContinuousMap.toLp_denseRange ℂ (fermionConfigMeasure S N) ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule (modeC_dense (N := N) S)
    simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
      Function.comp_def, hl] using h.ge

private theorem sectorBasis_apply (S : Lattice) (a : SectorIndex N) :
    sectorBasis S N a = sectorMode S a.1 a.2 := by
  unfold sectorBasis
  rw [HilbertBasis.coe_mk]

theorem sector_parseval (S : Lattice) (f g : SpaceSpinL2 S N) :
    HasSum (fun a : SectorIndex N => conj (sectorCoeff S f a.1 a.2) * sectorCoeff S g a.1 a.2)
      (inner ℂ f g) := by
  simpa only [sectorCoeff, inner_conj_symm, sectorBasis_apply] using
    (sectorBasis S N).hasSum_inner_mul_inner f g

/-- The Fourier coefficients of the kinetic operator applied to a state. -/
theorem sectorCoeff_kinOp (S : Lattice) (f : SpaceSpinL2 S N) (hf : sectorMemH2 S f)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (sectorKinOp S f hf) s n = (sectorSymbol S n : ℂ) * sectorCoeff S f s n := by
  classical
  unfold sectorKinOp
  change (innerSL ℂ (sectorMode S s n)) _ = _
  simp only [map_sum]
  simp_rw [ContinuousLinearMap.map_tsum _ (sectorKinOp_summable S f hf _)]
  simp [innerSL_apply_apply, sectorMode_inner, mul_ite]

/-- The space H² is contained in H¹. -/
theorem sectorMemH2.memH1 {S : Lattice} {f : SpaceSpinL2 S N} (hf : sectorMemH2 S f) :
    sectorMemH1 S f := by
  intro s
  apply Summable.of_nonneg_of_le _ _ (hf s)
  · intro n; have := sectorSymbol_nonneg S n; positivity
  · intro n
    have := sectorSymbol_nonneg S n
    gcongr
    nlinarith [sq_nonneg (sectorSymbol S n)]

/-- The kinetic form is the inner product with the kinetic operator. -/
theorem sectorKin_eq_inner_kinOp (S : Lattice) (f g : SpaceSpinL2 S N)
    (hf : sectorMemH1 S f) (hg : sectorMemH2 S g) :
    sectorKin S f g = inner ℂ f (sectorKinOp S g hg) := by
  have h := (sector_parseval S f (sectorKinOp S g hg))
  simp_rw [sectorCoeff_kinOp, ← mul_left_comm] at h
  rw [← h.tsum_eq, h.summable.tsum_prod' (sectorKin_summable S hf hg.memH1), tsum_fintype]
  rfl

/-! ## Derivatives under translations

The weak derivatives are the derivatives in `L²` of translations of the position of one electron.
-/

open scoped ContDiff

/-- The translation of the positions of the electrons by the vectors `h i`. The spins do not
change. -/
def sectorDisplace (S : Lattice) (h : Fin N → Phys) (q : SectorConfig N) : SectorConfig N :=
  fun i => (toCell (toCoord S (h i)) + (q i).1, (q i).2)

lemma sectorDisplace_preserving (S : Lattice) (h : Fin N → Phys) :
    MeasurePreserving (sectorDisplace S h) (fermionConfigMeasure S N) (fermionConfigMeasure S N) := by
  apply measurePreserving_pi (f := fun i q => (toCell (toCoord S (h i)) + q.1, q.2))
    (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
  intro i
  have hm : MeasurePreserving (toCell (toCoord S (h i)) + ·) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_left _ _
  exact (hm.smul_measure _).prod (MeasurePreserving.id (Measure.count : Measure (Fin 2)))

/-- The action of these translations on states. -/
def sectorTranslate (S : Lattice) (h : Fin N → Phys) : SpaceSpinL2 S N →ₗᵢ[ℂ] SpaceSpinL2 S N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (sectorDisplace_preserving S h)

/-- The factor by which a translation multiplies a product of plane waves. -/
def sectorPhase (S : Lattice) (n : SectorFreq N) (h : Fin N → Phys) : ℂ :=
  ∏ i, S.lift (UnitAddTorus.mFourier (n i)) (h i)

lemma sectorModeValue_displace (S : Lattice) (h : Fin N → Phys) (s : SectorSpin N)
    (n : SectorFreq N) (q : SectorConfig N) :
    sectorModeValue S s n (sectorDisplace S h q) = sectorPhase S n h * sectorModeValue S s n q := by
  simp only [sectorModeValue, spinWave, sectorDisplace, mFourier_add, sectorPhase, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (constantOrbitalValue S * (_ * _) * _) = _ * (constantOrbitalValue S * _ * _)
  unfold Lattice.lift toCell toCoord
  ring_nf
  rfl

private lemma sectorTranslate_mode (S : Lattice) (h : Fin N → Phys) (s : SectorSpin N) (n : SectorFreq N) :
    sectorTranslate S h (sectorMode S s n) = sectorPhase S n h • sectorMode S s n := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (sectorMode S s n) (sectorDisplace_preserving S h),
    (sectorDisplace_preserving S h).quasiMeasurePreserving.ae (sectorMode_apply_ae S s n),
    Lp.coeFn_smul (sectorPhase S n h) (sectorMode S s n), sectorMode_apply_ae S s n] with q h₁ h₂ h₃ h₄
  change (Lp.compMeasurePreserving _ _ _ : SpaceSpinL2 S N) q = _
  rw [h₁, Function.comp_apply, h₂, h₃]
  change _ = sectorPhase S n h * (sectorMode S s n) q
  rw [h₄]
  exact sectorModeValue_displace S h s n q

theorem sectorCoeff_translate (S : Lattice) (h : Fin N → Phys) (f : SpaceSpinL2 S N)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (sectorTranslate S h f) s n = sectorPhase S n h * sectorCoeff S f s n := by
  have ht := (sectorTranslate S h).inner_map_map (sectorMode S s n) f
  rw [sectorTranslate_mode, inner_smul_left] at ht
  have hp : ‖sectorPhase S n h‖ = 1 := by
    simp [sectorPhase, Lattice.lift, norm_prod, norm_mFourier_apply]
  have hc : sectorPhase S n h * conj (sectorPhase S n h) = 1 := by rw [mul_conj']; simp [hp]
  unfold sectorCoeff
  rw [← ht, ← mul_assoc, hc, one_mul]

/-- The displacement of electron `i` by `t` along the axis `j`. -/
def sectorAxis (i : Fin N) (j : Fin 3) (t : ℝ) : Fin N → Phys :=
  Pi.single i (t • EuclideanSpace.single j 1)

lemma sectorPhase_axis (S : Lattice) (n : SectorFreq N) (i : Fin N) (j : Fin 3) (t : ℝ) :
    sectorPhase S n (sectorAxis i j t) =
      S.lift (UnitAddTorus.mFourier (n i)) (t • EuclideanSpace.single j 1) := by
  classical
  rw [sectorPhase, Finset.prod_eq_single i]
  · simp [sectorAxis]
  · intro k _ hk
    simp [sectorAxis, Pi.single_eq_of_ne hk, Uniqueness.lift_mFourier_exp]
  · simp

/-- The derivative of a state in the coordinate `j` of electron `i`. -/
def sectorGradient (S : Lattice) (f : SpaceSpinL2 S N) (i : Fin N) (j : Fin 3) : SpaceSpinL2 S N :=
  deriv (fun t => sectorTranslate S (sectorAxis i j t) f) 0

/-- The state is smooth under translations of the electrons. -/
def SectorSmooth (S : Lattice) (f : SpaceSpinL2 S N) : Prop :=
  ContDiff ℝ ∞ (fun h : Fin N → Phys => sectorTranslate S h f)

private lemma sectorAxis_contDiff (i : Fin N) (j : Fin 3) : ContDiff ℝ ∞ (sectorAxis i j) := by
  classical
  apply contDiff_pi.mpr
  intro k
  by_cases hk : k = i
  · subst k
    simp only [sectorAxis, Pi.single_eq_same]
    fun_prop
  · simp [sectorAxis, Pi.single_eq_of_ne hk, contDiff_const]

lemma sectorPhase_axis_deriv (S : Lattice) (n : SectorFreq N) (i : Fin N) (j : Fin 3) :
    HasDerivAt (fun t => sectorPhase S n (sectorAxis i j t)) (I * (S.momentum 0 (n i) j : ℂ)) 0 := by
  simp_rw [sectorPhase_axis]
  let v := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  have hmode := ((Uniqueness.contDiff_lift_mFourier S (n i)).differentiable (by simp) ((0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline
  change HasDerivAt (fun t : ℝ => S.lift _ (t • v)) _ 0 at hmode
  simpa only [v, zero_smul, Uniqueness.fderiv_lift_mFourier,
      Uniqueness.lift_mFourier_exp S (n i) 0, PiLp.zero_apply, Complex.ofReal_zero, mul_zero,
      Finset.sum_const_zero, Complex.exp_zero, mul_one] using hmode

theorem sectorCoeff_gradient (S : Lattice) (f : SpaceSpinL2 S N) (hf : SectorSmooth S f)
    (i : Fin N) (j : Fin 3) (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (sectorGradient S f i j) s n =
      (Complex.I * (S.momentum 0 (n i) j : ℂ)) * sectorCoeff S f s n := by
  let F := fun t => sectorTranslate S (sectorAxis i j t) f
  have hd : DifferentiableAt ℝ F 0 := (hf.comp (sectorAxis_contDiff i j)).differentiable (by simp) 0
  let l := (innerSL ℂ (sectorMode S s n)).restrictScalars ℝ
  have hcoef := l.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
  change HasDerivAt (fun t => sectorCoeff S (sectorTranslate S (sectorAxis i j t) f) s n)
    (sectorCoeff S (sectorGradient S f i j) s n) 0 at hcoef
  simp_rw [sectorCoeff_translate] at hcoef
  exact hcoef.unique ((sectorPhase_axis_deriv S n i j).mul_const _)

theorem SectorSmooth.memH1 {S : Lattice} {f : SpaceSpinL2 S N} (hf : SectorSmooth S f) :
    sectorMemH1 S f := by
  intro s
  have hmass (g : SpaceSpinL2 S N) : Summable fun n => ‖sectorCoeff S g s n‖ ^ 2 :=
    (sectorMode_orthonormal S s).inner_products_summable g
  have h := (hmass f).add ((hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      (hmass (sectorGradient S f i j)).hasSum).summable)
  refine h.congr fun n => ?_
  simp only [sectorCoeff_gradient S f hf, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp [sectorSymbol, Lattice.kin, ← Finset.sum_mul, ← Finset.mul_sum, add_mul]

theorem kin_of_gradient_coeff (S : Lattice) (f g : SpaceSpinL2 S N)
    (df dg : Fin N → Fin 3 → SpaceSpinL2 S N)
    (hdf : ∀ i j s n, sectorCoeff S (df i j) s n = (I * (S.momentum 0 (n i) j : ℂ)) * sectorCoeff S f s n)
    (hdg : ∀ i j s n, sectorCoeff S (dg i j) s n = (I * (S.momentum 0 (n i) j : ℂ)) * sectorCoeff S g s n) :
    sectorKin S f g = (1 / 2 : ℂ) * ∑ i, ∑ j, inner ℂ (df i j) (dg i j) := by
  have hh := (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      sector_parseval S (df i j) (dg i j)).mul_left (1/2 : ℂ)
  have h : HasSum (fun a : SectorIndex N => (sectorSymbol S a.2 : ℂ) *
      (conj (sectorCoeff S f a.1 a.2) * sectorCoeff S g a.1 a.2))
      ((1 / 2 : ℂ) * ∑ i, ∑ j, inner ℂ (df i j) (dg i j)) := by
    apply hh.congr_fun
    rintro ⟨s,n⟩
    simp only [hdf, hdg, map_mul, Complex.conj_I,
      Complex.conj_ofReal, sectorSymbol, Lattice.kin, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
    simp_rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring_nf
    simp
    ring
  rw [← h.tsum_eq, h.summable.tsum_prod, tsum_fintype]
  rfl

/-- The kinetic form of smooth states is half the sum of the inner products of their partial
derivatives. -/
theorem sectorKin_eq_gradPairing (S : Lattice) (f g : SpaceSpinL2 S N)
    (hf : SectorSmooth S f) (hg : SectorSmooth S g) :
    sectorKin S f g = (1 / 2 : ℂ) * ∑ i, ∑ j,
      inner ℂ (sectorGradient S f i j) (sectorGradient S g i j) := by
  exact kin_of_gradient_coeff S f g _ _ (sectorCoeff_gradient S f hf) (sectorCoeff_gradient S g hg)

theorem sectorMode_smooth (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    SectorSmooth S (sectorMode S s n) := by
  unfold SectorSmooth
  simp_rw [sectorTranslate_mode]
  have h : ContDiff ℝ ∞ (sectorPhase S n) := by
    unfold sectorPhase
    have hh (i : Fin N) : ContDiff ℝ ∞ (fun h : Fin N → Phys => S.lift (UnitAddTorus.mFourier (n i)) (h i)) :=
      (Uniqueness.contDiff_lift_mFourier S (n i)).comp (contDiff_apply ℝ _ i)
    fun_prop
  fun_prop

/-- The truncation of every state is smooth. -/
theorem sectorTruncate_smooth (S : Lattice) (M : ℕ) (f : SpaceSpinL2 S N) :
    SectorSmooth S (sectorTruncate S M f) := by
  unfold SectorSmooth sectorTruncate
  simp only [map_sum, map_smul]
  apply ContDiff.sum
  intro s _
  apply ContDiff.sum
  intro n _
  have h := sectorMode_smooth S s n
  unfold SectorSmooth at h
  fun_prop

/-- The truncations of every state converge to it in `L²`. -/
theorem sectorTruncate_tendsto_L2 (S : Lattice) (f : SpaceSpinL2 S N) :
    Tendsto (fun M => sectorTruncate S M f) atTop (𝓝 f) := by
  classical
  let B (M : ℕ) := (Finset.univ : Finset (SectorSpin N)) ×ˢ (sectorCutoff N M)
  have hB : Tendsto B atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro a b hab p hp
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _, mem_sectorCutoff.mpr fun i j => ?_⟩
      exact (mem_sectorCutoff.mp (Finset.mem_product.mp hp).2 i j).trans (by exact_mod_cast hab)
    · rintro ⟨s,n⟩
      obtain ⟨M,hM⟩ := ((tendsto_atTop.1 (sectorCutoff_tendsto N) {n}).exists)
      exact ⟨M, Finset.mem_product.mpr ⟨Finset.mem_univ _, hM (by simp)⟩⟩
  have h := ((sectorBasis S N).hasSum_repr f).comp hB
  change Tendsto (fun M => ∑ x ∈ B M, (sectorBasis S N).repr f x • sectorBasis S N x) _ _ at h
  simpa only [B, Finset.sum_product, HilbertBasis.repr_apply_apply,
    sectorBasis_apply, sectorCoeff, sectorTruncate] using h

/-- Two states with the same coefficients are equal. -/
theorem sector_ext_coeff (S : Lattice) {u v : SpaceSpinL2 S N}
    (h : ∀ s n, sectorCoeff S u s n = sectorCoeff S v s n) : u = v :=
  tendsto_nhds_unique (sectorTruncate_tendsto_L2 S u)
    ((sectorTruncate_tendsto_L2 S v).congr fun m => by simp only [sectorTruncate, h])

/-- A product of plane waves is in H². -/
theorem sectorMode_memH2 (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    sectorMemH2 S (sectorMode S s n) := by
  classical
  intro t
  exact summable_of_ne_finset_zero (s := {n}) (by
    intro m hm
    have hmn : m ≠ n := by simpa using hm
    simp [sectorCoeff_mode, hmn])

theorem sectorKinOp_mode (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    sectorKinOp S (sectorMode S s n) (sectorMode_memH2 S s n) =
      (sectorSymbol S n : ℂ) • sectorMode S s n := by
  classical
  simp [sectorKinOp, sectorCoeff_mode, mul_ite, ite_smul]

/-! ## Sesquilinearity and positivity -/

theorem sectorKin_conj (S : Lattice) (f g : SpaceSpinL2 S N) :
    conj (sectorKin S f g) = sectorKin S g f := by
  classical
  simp [sectorKin, map_sum, RCLike.conj_tsum, mul_comm, mul_left_comm, mul_assoc]

theorem sectorKinOp_symm (S : Lattice) (u v : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (hv : sectorMemH2 S v) :
    inner ℂ u (sectorKinOp S v hv) = inner ℂ (sectorKinOp S u hu) v := by
  rw [← sectorKin_eq_inner_kinOp S u v hu.memH1 hv, ← inner_conj_symm,
    ← sectorKin_eq_inner_kinOp S v u hv.memH1 hu, sectorKin_conj]

theorem sectorKin_smul_right (S : Lattice) (f g : SpaceSpinL2 S N) (c : ℂ) :
    sectorKin S f (c • g) = c * sectorKin S f g := by
  classical
  simp only [sectorKin, sectorCoeff, inner_smul_right, Finset.mul_sum, ← tsum_mul_left]
  apply Finset.sum_congr rfl
  intro s _
  apply tsum_congr
  intro n
  ring

theorem sectorKin_add_right (S : Lattice) (f g h : SpaceSpinL2 S N)
    (hf : sectorMemH1 S f) (hg : sectorMemH1 S g) (hh : sectorMemH1 S h) :
    sectorKin S f (g+h) = sectorKin S f g + sectorKin S f h := by
  classical
  simp only [sectorKin, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← (sectorKin_summable S hf hg s).tsum_add (sectorKin_summable S hf hh s)]
  simp [sectorCoeff, inner_add_right, mul_add]

theorem sectorKin_self_nonneg (S : Lattice) (f : SpaceSpinL2 S N) :
    (sectorKin S f f).im = 0 ∧ 0 ≤ (sectorKin S f f).re := by
  have hterm (s : SectorSpin N) (n : SectorFreq N) :
      (sectorSymbol S n : ℂ) * (conj (sectorCoeff S f s n) * sectorCoeff S f s n) =
        ((sectorSymbol S n * ‖sectorCoeff S f s n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; norm_cast
  have hreal : sectorKin S f f = ((∑ s : SectorSpin N, ∑' n : SectorFreq N,
      sectorSymbol S n * ‖sectorCoeff S f s n‖ ^ 2 : ℝ) : ℂ) := by
    simp [sectorKin, hterm, Complex.ofReal_tsum]
  rw [hreal]
  exact ⟨rfl, Finset.sum_nonneg fun s _ => tsum_nonneg fun n => mul_nonneg (sectorSymbol_nonneg S n) (sq_nonneg _)⟩

/-! ## Continuous representatives -/

/-- The continuous functions `d i j` are the partial derivatives of `u` in the coordinates `j` of
the electrons `i`, at every point. The coordinates are those of `ℝ³`, not the reduced ones. -/
def HasSectorGradient (S : Lattice) (u : C(SectorConfig N, ℂ)) (d : Fin N → Fin 3 → C(SectorConfig N, ℂ)) : Prop :=
  ∀ i j q t, HasDerivAt (fun τ => u (sectorDisplace S (sectorAxis i j τ) q))
    (d i j (sectorDisplace S (sectorAxis i j t) q)) t

/-- A continuous function of the configuration as a state. -/
abbrev continuousSectorLp (S : Lattice) (u : C(SectorConfig N, ℂ)) : SpaceSpinL2 S N :=
  ContinuousMap.toLp (E := ℂ) 2 (fermionConfigMeasure S N) ℂ u

lemma sectorDisplace_axis_zero (S : Lattice) (i : Fin N) (j : Fin 3) (q : SectorConfig N) :
    sectorDisplace S (sectorAxis i j 0) q = q := by
  funext k
  simp only [sectorDisplace, sectorAxis, zero_smul, Pi.single_zero, Pi.zero_apply]
  have hz : toCell (toCoord S (0 : Phys)) = 0 := by ext j; simp [toCell, toCoord, Matrix.mulVec, dotProduct]
  simp [hz]

/-- The partial derivatives of a product of plane waves are `i p` times it. -/
theorem sectorMode_classicalGradient (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    HasSectorGradient S (sectorModeContinuous S s n) (fun i j =>
      (I * (S.momentum 0 (n i) j : ℂ)) • sectorModeContinuous S s n) := by
  intro i j q t
  let v := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun τ : ℝ => τ • v) v t := by simpa using (hasDerivAt_id t).smul_const v
  have hmode := ((Uniqueness.contDiff_lift_mFourier S (n i)).differentiable (by simp) (t • v)).hasFDerivAt.comp_hasDerivAt t hline
  change HasDerivAt (fun τ : ℝ => S.lift _ (τ • v)) _ t at hmode
  have hphase : HasDerivAt (fun τ => sectorPhase S n (sectorAxis i j τ))
      ((I * (S.momentum 0 (n i) j : ℂ)) * sectorPhase S n (sectorAxis i j t)) t := by
    simpa only [sectorPhase_axis, v, Uniqueness.fderiv_lift_mFourier] using hmode
  change HasDerivAt (fun τ => sectorModeValue S s n (sectorDisplace S (sectorAxis i j τ) q))
    ((I * (S.momentum 0 (n i) j : ℂ)) * sectorModeValue S s n (sectorDisplace S (sectorAxis i j t) q)) t
  simp_rw [sectorModeValue_displace]
  simpa only [mul_assoc] using hphase.mul_const (sectorModeValue S s n q)

/-- The continuous representative of a Fourier mode is the mode. -/
theorem continuousSectorLp_sectorMode (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    continuousSectorLp S (sectorModeContinuous S s n) = sectorMode S s n := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N)
    (sectorModeContinuous S s n)).trans (sectorMode_apply_ae S s n).symm

/-- The factor `i pⱼ` by which the derivative in the coordinate `j` of electron `i` acts on the
mode `n`. -/
def sectorGradFactor (S : Lattice) (i : Fin N) (j : Fin 3) (n : SectorFreq N) : ℂ :=
  I * (S.momentum 0 (n i) j : ℂ)

theorem momentum_sq_le (S : Lattice) (n : SectorFreq N) (i : Fin N) (j : Fin 3) :
    S.momentum 0 (n i) j ^ 2 ≤ 2 * sectorSymbol S n := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun k => S.kin 0 (n k))
    (fun k _ => by unfold Lattice.kin; positivity) (Finset.mem_univ i)
  have hh := Finset.single_le_sum (s := Finset.univ) (f := fun a => S.momentum 0 (n i) a ^ 2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ j)
  change _ ≤ sectorSymbol S n at h
  unfold Lattice.kin at h
  linarith

theorem sectorGradFactor_normSq_le (S : Lattice) (i : Fin N) (j : Fin 3) (n : SectorFreq N) :
    ‖sectorGradFactor S i j n‖ ^ 2 ≤ 1 + 2 * sectorSymbol S n := by
  simp only [sectorGradFactor, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  linarith [momentum_sq_le S n i j]

/-- The symbols of one and of two derivatives are bounded by `1 + 2k`, where `k` is the kinetic
energy of the mode. -/
theorem sectorGradFactor_bounds (S : Lattice) (i : Fin N) (j : Fin 3) (n : SectorFreq N) :
    ‖sectorGradFactor S i j n‖ ≤ 1 + 2 * sectorSymbol S n ∧
    ‖sectorGradFactor S i j n * sectorGradFactor S i j n‖ ≤ 1 + 2 * sectorSymbol S n := by
  have h := sectorGradFactor_normSq_le S i j n
  refine ⟨?_, by rwa [norm_mul, ← sq]⟩
  nlinarith [sq_nonneg (‖sectorGradFactor S i j n‖ - 1), sectorSymbol_nonneg S n]

/-- Parseval's identity for the Fourier coefficients of an `N`-electron vector. -/
theorem hasSum_norm_sectorCoeff_sq (S : Lattice) (u : SpaceSpinL2 S N) :
    HasSum (fun a : SectorIndex N => ‖sectorCoeff S u a.1 a.2‖ ^ 2) (‖u‖ ^ 2) := by
  have eq (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have ip : (inner ℂ u u).re = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖u‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [eq, ip] using Complex.hasSum_re (sector_parseval S u u)

private theorem continuous_sectorDisplace (S : Lattice) (h : Fin N → Phys) :
    Continuous (sectorDisplace S h) := by
  unfold sectorDisplace
  fun_prop

private theorem translatedMode_integral (S : Lattice) (u : C(SectorConfig N, ℂ))
    (h : Fin N → Phys) (s : SectorSpin N) (m : SectorFreq N) :
    (∫ q, conj (sectorModeContinuous S s m q) * u (sectorDisplace S h q)
        ∂fermionConfigMeasure S N) =
      sectorCoeff S (sectorTranslate S h (continuousSectorLp S u)) s m := by
  rw [sectorCoeff, L2.inner_def]
  apply integral_congr_ae
  have ht := Lp.coeFn_compMeasurePreserving (continuousSectorLp S u)
    (sectorDisplace_preserving S h)
  filter_upwards [sectorMode_apply_ae S s m, ht,
    (sectorDisplace_preserving S h).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N) u)] with q h₁ h₂ h₃
  change _ = inner ℂ (sectorMode S s m q) ((Lp.compMeasurePreserving _ _ _) q)
  simp only [RCLike.inner_apply, h₁, h₂, Function.comp_apply, h₃]
  exact mul_comm _ _

/-- **Fourier coefficients of a classical gradient.** If the continuous function `u` has the
continuous Cartesian derivatives `d`, the coefficients of `d i j` are `i p_{i,j}` times
those of `u`. -/
theorem sectorCoeff_of_gradient (S : Lattice) (u : C(SectorConfig N, ℂ))
    (d : Fin N → Fin 3 → C(SectorConfig N, ℂ)) (hd : HasSectorGradient S u d)
    (i : Fin N) (j : Fin 3) (s : SectorSpin N) (m : SectorFreq N) :
    sectorCoeff S (continuousSectorLp S (d i j)) s m =
      sectorGradFactor S i j m * sectorCoeff S (continuousSectorLp S u) s m := by
  let χ := sectorModeContinuous S s m
  let shift := fun t => sectorDisplace S (sectorAxis i j t)
  let F (t : ℝ) (q : SectorConfig N) := conj (χ q) * u (shift t q)
  let D (t : ℝ) (q : SectorConfig N) := conj (χ q) * d i j (shift t q)
  have hc (w : C(SectorConfig N, ℂ)) (t : ℝ) : Continuous (fun q => conj (χ q) * w (shift t q)) :=
    (Complex.continuous_conj.comp χ.continuous).mul
      (w.continuous.comp (continuous_sectorDisplace S _))
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := fermionConfigMeasure S N)
    (F := F) (F' := D) (bound := fun _ => ‖χ‖ * ‖d i j‖) (x₀ := (0 : ℝ)) (s := Set.univ)
    Filter.univ_mem
    (Eventually.of_forall fun t => (hc u t).aestronglyMeasurable)
    ((hc u 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc (d i j) 0).aestronglyMeasurable)
    (ae_of_all _ fun q t _ => by
      dsimp only [D]; rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (χ.norm_coe_le_norm q) ((d i j).norm_coe_le_norm _) (norm_nonneg _)
        (norm_nonneg _))
    (integrable_const _) (ae_of_all _ fun q t _ => (hd i j q t).const_mul _)
  have hv (t : ℝ) : (∫ q, F t q ∂fermionConfigMeasure S N) =
      sectorPhase S m (sectorAxis i j t) * sectorCoeff S (continuousSectorLp S u) s m :=
    (translatedMode_integral S u _ s m).trans (sectorCoeff_translate ..)
  have hh := hi.2
  rw [show (fun t => ∫ q, F t q ∂fermionConfigMeasure S N) = _ from funext hv] at hh
  have hD : (∫ q, D 0 q ∂fermionConfigMeasure S N) =
      sectorCoeff S (continuousSectorLp S (d i j)) s m := by
    rw [sectorCoeff, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sectorMode_apply_ae S s m, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (fermionConfigMeasure S N) (d i j)] with q hx hy
    change conj (sectorModeValue S s m q) * d i j (sectorDisplace S (sectorAxis i j 0) q) =
      (continuousSectorLp S (d i j)) q * conj ((sectorMode S s m) q)
    rw [sectorDisplace_axis_zero, hx, hy, mul_comm]
  rw [hD] at hh
  exact hh.unique ((sectorPhase_axis_deriv S m i j).mul_const _)

end ThermalCrystals
