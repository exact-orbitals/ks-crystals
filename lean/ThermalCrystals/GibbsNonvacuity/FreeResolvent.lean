import ThermalCrystals.PhysicalBoundary
import ThermalCrystals.ProbeFree
import ThermalCrystals.CanonicalHeatCount
import ThermalCrystals.GibbsNonvacuity.DiagonalOperator

/-! # The free shifted resolvent of the physical many-electron torus

For `s > 0`, `(T + s)⁻¹` of the physical Fourier kinetic operator `T = sectorKinOp`
is the diagonal operator with multiplier `(sectorSymbol n + s)⁻¹` in the space–spin
plane-wave basis. It is bounded, symmetric and compact, its range lies in the
physical H² domain, it inverts `T + s` there, and it preserves both kinds of
fermionic spin sector used by `GibbsCell`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace ThermalCrystals.GibbsNonvacuity

open PhysicalBoundary

variable {N : ℕ}

/-- Index of the ordered space–spin plane waves. -/
abbrev ModeIdx (N : ℕ) := SectorSpin N × SectorFreq N

theorem modes_orthonormal (S : Lattice) :
    Orthonormal ℂ (fun p : ModeIdx N => sectorMode S p.1 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨s, n⟩ ⟨t, m⟩
  have h := sectorCoeff_mode S s t n m
  simp only [sectorCoeff] at h
  rw [h]
  by_cases hs : s = t <;> by_cases hn : n = m <;> simp [hs, hn]

theorem modes_complete (S : Lattice) :
    (Submodule.span ℂ (Set.range fun p : ModeIdx N => sectorMode S p.1 p.2))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hz (p : ModeIdx N) : sectorCoeff S f p.1 p.2 = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self p)) hf
  have h := sector_parseval S f f
  simp only [hz, map_zero, mul_zero] at h
  exact inner_self_eq_zero.mp (h.unique hasSum_zero)

/-- The space–spin plane waves as a Hilbert basis of physical configuration L². -/
def modeBasis (S : Lattice) (N : ℕ) : HilbertBasis (ModeIdx N) ℂ (SpaceSpinL2 S N) :=
  HilbertBasis.mkOfOrthogonalEqBot (modes_orthonormal S) (modes_complete S)

theorem modeBasis_apply (S : Lattice) (p : ModeIdx N) :
    modeBasis S N p = sectorMode S p.1 p.2 :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p

theorem modeBasis_repr (S : Lattice) (f : SpaceSpinL2 S N) (p : ModeIdx N) :
    (modeBasis S N).repr f p = sectorCoeff S f p.1 p.2 := by
  rw [HilbertBasis.repr_apply_apply, modeBasis_apply]; rfl

/-- Two vectors with the same physical Fourier coefficients coincide. -/
theorem eq_of_sectorCoeff (S : Lattice) {f g : SpaceSpinL2 S N}
    (h : ∀ s n, sectorCoeff S f s n = sectorCoeff S g s n) : f = g := by
  apply (modeBasis S N).repr.injective
  ext p
  rw [modeBasis_repr, modeBasis_repr, h]

theorem sectorCoeff_smul (S : Lattice) (c : ℂ) (f : SpaceSpinL2 S N) (s : SectorSpin N)
    (n : SectorFreq N) : sectorCoeff S (c • f) s n = c * sectorCoeff S f s n :=
  inner_smul_right ..

theorem sectorCoeff_add (S : Lattice) (f g : SpaceSpinL2 S N) (s : SectorSpin N)
    (n : SectorFreq N) : sectorCoeff S (f + g) s n = sectorCoeff S f s n + sectorCoeff S g s n :=
  inner_add_right ..

/-! ## Finite symbol levels -/

theorem kin_nonneg (S : Lattice) (m : Fin 3 → ℤ) : 0 ≤ S.kin 0 m := by
  unfold Lattice.kin; positivity

/-- Every bounded set of kinetic symbols lies in a finite Fourier box. -/
theorem symbol_box (S : Lattice) (R : ℝ) :
    ∃ M : ℕ, ∀ n : SectorFreq N, sectorSymbol S n ≤ R → n ∈ sectorCutoff N M := by
  set c := kinCoercConst S
  have hc : 0 < c := kinCoercConst_pos S
  refine ⟨⌈(R + 6 * c) / c⌉₊, fun n hn => mem_sectorCutoff.mpr fun i j => ?_⟩
  have hki : S.kin 0 (n i) ≤ R :=
    (Finset.single_le_sum (f := fun i => S.kin 0 (n i)) (fun i _ => kin_nonneg S (n i))
      (Finset.mem_univ i)).trans hn
  have hlow := kin_ge_of_mem_BZ S zero_mem_BZ (n i)
  have hsq : ((n i j : ℝ)) ^ 2 ≤ ∑ k : Fin 3, ((n i k : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun k => ((n i k : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hbound : ((n i j : ℝ)) ^ 2 ≤ (R + 6 * c) / c := by
    rw [le_div_iff₀ hc]; nlinarith
  have habs : ((|n i j| : ℤ) : ℝ) ≤ ((n i j : ℝ)) ^ 2 := by
    have h := Int.natAbs_le_self_sq (n i j)
    have h' : ((|n i j| : ℤ) : ℝ) = (((n i j).natAbs : ℤ) : ℝ) := by
      rw [Int.natCast_natAbs]
    rw [h']
    exact_mod_cast h
  have hceil : (R + 6 * c) / c ≤ (⌈(R + 6 * c) / c⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : ((|n i j| : ℤ) : ℝ) ≤ ((⌈(R + 6 * c) / c⌉₊ : ℕ) : ℝ) := by linarith
  have h2 : (|n i j| : ℤ) ≤ ((⌈(R + 6 * c) / c⌉₊ : ℕ) : ℤ) := by exact_mod_cast h1
  exact h2

/-! ## The free resolvent -/

/-- The free resolvent multiplier `(sectorSymbol n + s)⁻¹`. -/
def freeMult (S : Lattice) (s : ℝ) (p : ModeIdx N) : ℂ := ((sectorSymbol S p.2 + s)⁻¹ : ℝ)

theorem freeMult_norm (S : Lattice) {s : ℝ} (hs : 0 < s) (p : ModeIdx N) :
    ‖freeMult S s p‖ ≤ s⁻¹ := by
  have h0 := sectorSymbol_nonneg S p.2
  rw [freeMult, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_anti₀ hs (by linarith)

/-- `(T + s)⁻¹` for the physical free kinetic operator `T`. -/
def freeRes (S : Lattice) {s : ℝ} (hs : 0 < s) : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  diagOp (modeBasis S N) (freeMult S s) s⁻¹ (inv_nonneg.mpr hs.le) (freeMult_norm S hs)

theorem coeff_freeRes (S : Lattice) {s : ℝ} (hs : 0 < s) (f : SpaceSpinL2 S N)
    (t : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (freeRes S hs f) t n = ((sectorSymbol S n + s)⁻¹ : ℝ) * sectorCoeff S f t n := by
  have h := inner_diagOp (modeBasis S N) (freeMult S s) s⁻¹ (inv_nonneg.mpr hs.le)
    (freeMult_norm S hs) f (t, n)
  rw [modeBasis_apply] at h
  exact h

theorem norm_freeRes_le (S : Lattice) {s : ℝ} (hs : 0 < s) (f : SpaceSpinL2 S N) :
    ‖freeRes S hs f‖ ≤ s⁻¹ * ‖f‖ :=
  norm_diagOp_le _ _ _ _ _ f

theorem freeRes_compact (S : Lattice) {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (freeRes (N := N) S hs) := by
  apply diagOp_compact
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := symbol_box (N := N) S ε⁻¹
  rw [Filter.eventually_cofinite]
  apply (Set.toFinite ((Finset.univ : Finset (SectorSpin N)) ×ˢ sectorCutoff N M :
    Set (ModeIdx N))).subset
  rintro ⟨t, n⟩ hp
  simp only [Set.mem_setOf_eq, dist_zero_right, not_lt] at hp
  simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and,
    Finset.mem_coe]
  apply hM
  have h0 := sectorSymbol_nonneg S n
  rw [freeMult, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hp
  rw [le_inv_comm₀ hε (by positivity)] at hp
  linarith

theorem freeRes_memH2 (S : Lattice) {s : ℝ} (hs : 0 < s) (f : SpaceSpinL2 S N) :
    sectorMemH2 S (freeRes S hs f) := by
  intro t
  set K := (2 + s⁻¹) ^ 2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((sectorMode_orthonormal S t).inner_products_summable f).mul_left K)
  have h0 := sectorSymbol_nonneg S n
  rw [coeff_freeRes, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (sectorSymbol S n + s)⁻¹)]
  change _ ≤ K * ‖sectorCoeff S f t n‖ ^ 2
  have hq : (1 + 2 * sectorSymbol S n) * (sectorSymbol S n + s)⁻¹ ≤ 2 + s⁻¹ := by
    rw [mul_inv_le_iff₀ (by positivity)]
    have : 1 ≤ s⁻¹ * s := by rw [inv_mul_cancel₀ hs.ne']
    nlinarith [inv_pos.mpr hs]
  calc (1 + 2 * sectorSymbol S n) ^ 2 * ((sectorSymbol S n + s)⁻¹ * ‖sectorCoeff S f t n‖) ^ 2
      = ((1 + 2 * sectorSymbol S n) * (sectorSymbol S n + s)⁻¹) ^ 2 *
          ‖sectorCoeff S f t n‖ ^ 2 := by ring
    _ ≤ K * ‖sectorCoeff S f t n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (by linarith)
        (inv_nonneg.mpr (by linarith))) hq 2) (sq_nonneg _)

theorem coeff_kinOp_freeRes (S : Lattice) {s : ℝ} (hs : 0 < s) (f : SpaceSpinL2 S N)
    (t : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (sectorKinOp S (freeRes S hs f) (freeRes_memH2 S hs f)) t n =
      ((sectorSymbol S n * (sectorSymbol S n + s)⁻¹ : ℝ) : ℂ) * sectorCoeff S f t n := by
  rw [sectorCoeff_kinOp, coeff_freeRes]
  push_cast
  ring

/-- `(T + s) (T + s)⁻¹ = 1`. -/
theorem kinOp_freeRes (S : Lattice) {s : ℝ} (hs : 0 < s) (f : SpaceSpinL2 S N) :
    sectorKinOp S (freeRes S hs f) (freeRes_memH2 S hs f) + (s : ℂ) • freeRes S hs f = f := by
  apply eq_of_sectorCoeff S
  intro t n
  rw [sectorCoeff_add, coeff_kinOp_freeRes, sectorCoeff_smul, coeff_freeRes]
  have h0 := sectorSymbol_nonneg S n
  have hne : sectorSymbol S n + s ≠ 0 := by positivity
  have hne' : (sectorSymbol S n : ℂ) + s ≠ 0 := by exact_mod_cast hne
  push_cast
  field_simp

/-- `T (T + s)⁻¹` has norm at most one. -/
theorem norm_kinOp_freeRes_le (S : Lattice) {s : ℝ} (hs : 0 < s) (f : SpaceSpinL2 S N) :
    ‖sectorKinOp S (freeRes S hs f) (freeRes_memH2 S hs f)‖ ≤ ‖f‖ := by
  let m (p : ModeIdx N) : ℂ := ((sectorSymbol S p.2 * (sectorSymbol S p.2 + s)⁻¹ : ℝ) : ℂ)
  have hm (p : ModeIdx N) : ‖m p‖ ≤ 1 := by
    have h0 := sectorSymbol_nonneg S p.2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      mul_inv_le_iff₀ (by positivity)]
    linarith
  have heq : diagOp (modeBasis S N) m 1 zero_le_one hm f =
      sectorKinOp S (freeRes S hs f) (freeRes_memH2 S hs f) := by
    apply (diagOp_eq_iff _ _ _ _ _ _ _).mpr
    intro p
    rw [modeBasis_repr, modeBasis_repr, coeff_kinOp_freeRes]
  rw [← heq]
  simpa using norm_diagOp_le (modeBasis S N) m 1 zero_le_one hm f

/-- On the H² domain, `(T + s)⁻¹ (T + s) = 1`. -/
theorem freeRes_kinOp (S : Lattice) {s : ℝ} (hs : 0 < s) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) : freeRes S hs (sectorKinOp S u hu + (s : ℂ) • u) = u := by
  apply eq_of_sectorCoeff S
  intro t n
  rw [coeff_freeRes, sectorCoeff_add, sectorCoeff_kinOp, sectorCoeff_smul]
  have h0 := sectorSymbol_nonneg S n
  have hne : sectorSymbol S n + s ≠ 0 := by positivity
  have hne' : (sectorSymbol S n : ℂ) + s ≠ 0 := by exact_mod_cast hne
  push_cast
  field_simp

/-! ## Fermionic sectors -/

theorem freeRes_perm (S : Lattice) {s : ℝ} (hs : 0 < s) (σ : Equiv.Perm (Fin N))
    (f : SpaceSpinL2 S N) :
    fermionPerm S σ (freeRes S hs f) = freeRes S hs (fermionPerm S σ f) := by
  apply eq_of_sectorCoeff S
  intro t m
  obtain ⟨t, rfl⟩ := (sectorRelabel σ).surjective t
  obtain ⟨m, rfl⟩ := (sectorRelabel σ).surjective m
  rw [coeff_relabel, coeff_freeRes, coeff_freeRes, coeff_relabel, symbol_relabel]

theorem sectorModeValue_eq (S : Lattice) (s : SectorSpin N) (n : SectorFreq N)
    (x : Fin N → Cell × Fin 2) : sectorModeValue S s n x =
      ∏ i, (constantOrbitalValue S * UnitAddTorus.mFourier (n i) (x i).1) *
        (if (x i).2 = s i then 1 else 0) := rfl

theorem modeValue_eq_zero' (S : Lattice) (s : SectorSpin N) (n : SectorFreq N)
    (x : Fin N → Cell × Fin 2) (h : (fun i => (x i).2) ≠ s) : sectorModeValue S s n x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [sectorModeValue_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem coeff_wrong_count' (S : Lattice) {k : ℕ} {f : SpaceSpinL2 S N}
    (hf : f ∈ SpinSector S N k) {s : SectorSpin N}
    (hs : (Finset.univ.filter fun i => s i = 0).card ≠ k) (n : SectorFreq N) :
    sectorCoeff S f s n = 0 := by
  rw [sectorCoeff, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [sectorMode_apply_ae S s n, (mem_spinSector f k).mp hf |>.2] with x hx hfx
  by_cases he : (fun i => (x i).2) = s
  · have hu : upSpinCount x ≠ k := by simpa only [upSpinCount, ← he] using hs
    simp [hfx hu]
  · simp [hx, modeValue_eq_zero' S s n x he]

theorem truncate_mem_of_coeff' (S : Lattice) (M : ℕ) {k : ℕ} (f : SpaceSpinL2 S N)
    (ha : f ∈ FermionSpace S N)
    (hs : ∀ s : SectorSpin N, (Finset.univ.filter fun i => s i = 0).card ≠ k →
      ∀ n, sectorCoeff S f s n = 0) : sectorTruncate S M f ∈ SpinSector S N k := by
  classical
  refine (mem_spinSector _ _).mpr ⟨(mem_fermionSpace _).mpr ?_, ?_⟩
  · intro σ
    rw [sectorTruncate_perm, (mem_fermionSpace _).mp ha σ]
    simp [sectorTruncate, sectorCoeff, inner_smul_right, Finset.smul_sum, smul_smul]
  · let U : Submodule ℂ (SpaceSpinL2 S N) := {
      carrier := {g | ∀ᵐ x ∂fermionConfigMeasure S N, upSpinCount x ≠ k → g x = 0}
      zero_mem' := (Lp.coeFn_zero ..).mono fun _ h _ => h
      add_mem' := by
        intro g h hg hh
        filter_upwards [hg, hh, Lp.coeFn_add g h] with x h₁ h₂ hx
        intro h
        exact hx.trans (by simp [h₁ h, h₂ h])
      smul_mem' := by
        intro c g hg
        filter_upwards [hg, Lp.coeFn_smul c g] with x h hx
        intro h'
        simp [hx, h h'] }
    change sectorTruncate S M f ∈ U
    apply Submodule.sum_mem
    intro s _
    apply Submodule.sum_mem
    intro n _
    by_cases hc : (Finset.univ.filter fun i => s i = 0).card = k
    · apply U.smul_mem
      filter_upwards [sectorMode_apply_ae S s n] with x hx
      intro h
      rw [hx]
      apply modeValue_eq_zero'
      intro he
      exact h (by simpa only [upSpinCount, ← he] using hc)
    · simp [hs s hc]

/-- Coefficient criterion for a fixed-spin sector. -/
theorem mem_spinSector_of_coeff (S : Lattice) {k : ℕ} (f : SpaceSpinL2 S N)
    (ha : f ∈ FermionSpace S N)
    (hs : ∀ s : SectorSpin N, (Finset.univ.filter fun i => s i = 0).card ≠ k →
      ∀ n, sectorCoeff S f s n = 0) : f ∈ SpinSector S N k :=
  (spinSector_isClosed S N k).mem_of_tendsto (sectorTruncate_tendsto_L2 S f)
    (Eventually.of_forall fun M => truncate_mem_of_coeff' S M f ha hs)

theorem spinTrace_isClosed (S : Lattice) (t : SpinTrace N) :
    IsClosed (t.space S : Set (SpaceSpinL2 S N)) := by
  cases t with
  | full => exact fermionSpace_isClosed S N
  | fixed k => exact spinSector_isClosed S N k

theorem freeRes_mem_fermion (S : Lattice) {s : ℝ} (hs : 0 < s) {f : SpaceSpinL2 S N}
    (hf : f ∈ FermionSpace S N) : freeRes S hs f ∈ FermionSpace S N := by
  apply (mem_fermionSpace _).mpr
  intro σ
  rw [freeRes_perm, (mem_fermionSpace _).mp hf σ, map_smul]

/-- The free resolvent preserves every spin trace sector. -/
theorem freeRes_mem_trace (S : Lattice) {s : ℝ} (hs : 0 < s) (t : SpinTrace N)
    {f : SpaceSpinL2 S N} (hf : f ∈ t.space S) : freeRes S hs f ∈ t.space S := by
  cases t with
  | full => exact freeRes_mem_fermion S hs hf
  | fixed k =>
    apply mem_spinSector_of_coeff S _ (freeRes_mem_fermion S hs ((mem_spinSector _ _).mp hf).1)
    intro σ hσ n
    rw [coeff_freeRes, coeff_wrong_count' S hf hσ n, mul_zero]

end ThermalCrystals.GibbsNonvacuity
