import ThermalCrystals.Ground.ColumnGraph
import ThermalCrystals.Ground.SectorKineticSplit
import ThermalCrystals.SmoothGateKinetic

/-!
# Tagged slices and the Fourier slicing theorem

For an `N`-electron vector `φ` with `N = n + 1`, the slice at the tag `p = (x, σ)` is the
spectator-sector function `q ↦ φ (tagJoin hN (p, q))`. This file defines it as a vector of
`SpaceSpinL2 S n` (`tagSlice`) and proves the Fourier slicing theorem
(`ae_tagSlice_restKinOp`): for almost every tag position, the slice of a vector of the physical
`H²` graph domain is again in the `H²` graph domain of the spectator sector, and the slice of the
rest kinetic operator `restKinOp S (tagSlot hN) φ` is the spectator kinetic operator
`sectorKinOp` of the slice.

* `sectorCoeff_tagJoinTuple`: an `N`-electron Fourier coefficient at a joined label is the
  Fourier coefficient, in the tag position, of the spectator coefficient of the slice.
* `ae_sectorCoeff_tagSlice`: a Fourier multiplier that reads the spectator frequencies only acts
  on almost every slice. The proof compares torus Fourier coefficients in the tag position and
  uses `Uniqueness.ae_zero_of_coeff_zero`.
* `ae_tagSlice_restKinOp`: the slicing theorem, the case of the spectator kinetic symbol.
* `ae_tagSlice_mem_fermionSpace`: slices of an antisymmetric vector are antisymmetric in the
  spectators.

Nothing here refers to a `GroundCell`; the lattice `S` and the split `N = n + 1` are arbitrary.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {N n : ℕ}

/-- The slice of an `N`-electron vector at the tag `p = (x, σ)`: the spectator-sector vector
`q ↦ φ (tagJoin hN (p, q))`, and `0` when that slice is not square integrable. -/
def tagSlice (S : Lattice) (hN : N = n + 1) (φ : SpaceSpinL2 S N) (p : Cell × Fin 2) :
    SpaceSpinL2 S n :=
  curryL2 (fermionConfigMeasure S n) (fun p q => φ (tagJoin hN (p, q))) p

/-! ## Measurability and square integrability of the slices -/

private theorem sliceFun_stronglyMeasurable (S : Lattice) (hN : N = n + 1) (φ : SpaceSpinL2 S N) :
    StronglyMeasurable (uncurry fun (p : Cell × Fin 2) (q : Fin n → Cell × Fin 2) =>
      φ (tagJoin hN (p, q))) :=
  (Lp.stronglyMeasurable φ).comp_measurable (tagJoin hN).measurable

private theorem sliceFun_lintegral_lt_top (S : Lattice) (hN : N = n + 1) (φ : SpaceSpinL2 S N) :
    ∫⁻ w, ‖uncurry (fun (p : Cell × Fin 2) (q : Fin n → Cell × Fin 2) =>
      φ (tagJoin hN (p, q))) w‖ₑ ^ 2 ∂((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) <
        ∞ := by
  have hm : Measurable fun c : Fin N → Cell × Fin 2 => ‖φ c‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable φ).measurable.eNorm.pow_const 2
  have h := (measurePreserving_tagJoin S hN).lintegral_comp hm
  have h2 : ∫⁻ c, ‖φ c‖ₑ ^ 2 ∂fermionConfigMeasure S N < ∞ :=
    (memLp_two_iff_lintegral (Lp.aestronglyMeasurable φ)).1 (Lp.memLp φ)
  rw [← h] at h2
  exact h2

theorem ae_count_iff {α : Type*} [MeasurableSpace α] {P : α → Prop} :
    (∀ᵐ a ∂(Measure.count : Measure α), P a) ↔ ∀ a, P a := by
  rw [ae_iff, Measure.count_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  simp

/-- An a.e. statement on tags holds for a.e. tag position and both tag spins. -/
private theorem ae_spaceSpin (S : Lattice) {P : Cell × Fin 2 → Prop}
    (h : ∀ᵐ p ∂spaceSpinMeasure S, P p) : ∀ᵐ x ∂cellMeasure S, ∀ σ : Fin 2, P (x, σ) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact ae_count_iff.1 hx

private theorem ae_memLp_sliceFun (S : Lattice) (hN : N = n + 1) (φ : SpaceSpinL2 S N) :
    ∀ᵐ p ∂spaceSpinMeasure S,
      MemLp (fun q : Fin n → Cell × Fin 2 => φ (tagJoin hN (p, q))) 2 (fermionConfigMeasure S n) :=
  ae_memLp_slice (sliceFun_stronglyMeasurable S hN φ) (sliceFun_lintegral_lt_top S hN φ)

/-- For almost every tag position and both tag spins, the slice is square integrable. -/
theorem ae_memLp_tagSlice (S : Lattice) (hN : N = n + 1) (φ : SpaceSpinL2 S N) :
    ∀ᵐ x ∂cellMeasure S, ∀ σ : Fin 2,
      MemLp (fun q : Fin n → Cell × Fin 2 => φ (tagJoin hN ((x, σ), q))) 2
        (fermionConfigMeasure S n) :=
  ae_spaceSpin S (P := fun p => MemLp (fun q : Fin n → Cell × Fin 2 => φ (tagJoin hN (p, q))) 2
    (fermionConfigMeasure S n)) (ae_memLp_sliceFun S hN φ)

/-- For almost every tag position and both tag spins, `tagSlice` is the pointwise slice. -/
theorem ae_tagSlice_coeFn (S : Lattice) (hN : N = n + 1) (φ : SpaceSpinL2 S N) :
    ∀ᵐ x ∂cellMeasure S, ∀ σ : Fin 2,
      ⇑(tagSlice S hN φ (x, σ)) =ᵐ[fermionConfigMeasure S n]
        fun q => φ (tagJoin hN ((x, σ), q)) := by
  filter_upwards [ae_memLp_tagSlice S hN φ] with x hx σ
  exact coeFn_curryL2 (hx σ)

/-! ## The Fourier coefficients of a slice -/

private theorem sectorModeValue_eq_prod (S : Lattice) {N : ℕ} (s : SectorSpin N) (m : SectorFreq N)
    (x : Fin N → Cell × Fin 2) : sectorModeValue S s m x =
      ∏ i, (constantOrbitalValue S * UnitAddTorus.mFourier (m i) (x i).1) *
        (if (x i).2 = s i then 1 else 0) := rfl

/-- A joined plane wave factorizes into the tag wave and the spectator plane wave. -/
private theorem sectorModeValue_tagJoin (S : Lattice) (hN : N = n + 1) (σ : Fin 2)
    (k : Fin 3 → ℤ) (s : SectorSpin n) (m : SectorFreq n) (p : Cell × Fin 2)
    (q : Fin n → Cell × Fin 2) :
    sectorModeValue S (tagJoinTuple hN σ s) (tagJoinTuple hN k m) (tagJoin hN (p, q)) =
      (constantOrbitalValue S * UnitAddTorus.mFourier k p.1 * (if p.2 = σ then 1 else 0)) *
        sectorModeValue S s m q := by
  subst hN
  rw [sectorModeValue_eq_prod, sectorModeValue_eq_prod, Fin.prod_univ_succ]
  simp [tagJoin_apply, tagJoinTuple]

private theorem sectorCoeff_eq_integral (S : Lattice) {N : ℕ} (f : SpaceSpinL2 S N)
    (s : SectorSpin N) (m : SectorFreq N) :
    sectorCoeff S f s m = ∫ c, conj (sectorModeValue S s m c) * f c ∂fermionConfigMeasure S N := by
  rw [sectorCoeff, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sectorMode_apply_ae S s m] with c hc
  simp [hc, RCLike.inner_apply, mul_comm]

private theorem norm_sectorModeValue_le (S : Lattice) {N : ℕ} (s : SectorSpin N)
    (m : SectorFreq N) (x : Fin N → Cell × Fin 2) :
    ‖sectorModeValue S s m x‖ ≤ ‖sectorModeContinuous S s m‖ :=
  (sectorModeContinuous S s m).norm_coe_le_norm x

private theorem measurable_sectorModeValue (S : Lattice) {N : ℕ} (s : SectorSpin N)
    (m : SectorFreq N) : Measurable (sectorModeValue S s m) :=
  (sectorModeContinuous S s m).continuous.measurable

private theorem constantOrbitalValue_ne_zero (S : Lattice) : constantOrbitalValue S ≠ 0 := by
  simp [constantOrbitalValue, (Real.sqrt_pos.mpr (vol_pos S)).ne']

private theorem conj_constantOrbitalValue (S : Lattice) :
    conj (constantOrbitalValue S) = constantOrbitalValue S := by
  simp [constantOrbitalValue]

/-- Fubini for a joined coefficient: integrability of the tag-position integrand and the
identity. -/
private theorem tagCoeff_fubini (S : Lattice) (hN : N = n + 1) (φ : SpaceSpinL2 S N)
    (σ : Fin 2) (k : Fin 3 → ℤ) (s : SectorSpin n) (m : SectorFreq n) :
    Integrable (fun x : Cell => UnitAddTorus.mFourier (-k) x *
      sectorCoeff S (tagSlice S hN φ (x, σ)) s m) (cellMeasure S) ∧
    sectorCoeff S φ (tagJoinTuple hN σ s) (tagJoinTuple hN k m) =
      constantOrbitalValue S * ∫ x, UnitAddTorus.mFourier (-k) x *
        sectorCoeff S (tagSlice S hN φ (x, σ)) s m ∂cellMeasure S := by
  classical
  set ν := fermionConfigMeasure S n with hν
  set μ := spaceSpinMeasure S with hμ
  set a := constantOrbitalValue S with ha
  have ha0 : a ≠ 0 := constantOrbitalValue_ne_zero S
  -- the tag wave
  let g : Cell × Fin 2 → ℂ := fun p =>
    a * UnitAddTorus.mFourier k p.1 * (if p.2 = σ then 1 else 0)
  have hgm : Measurable g :=
    (measurable_const.mul ((UnitAddTorus.mFourier k).continuous.measurable.comp
      measurable_fst)).mul ((measurable_of_finite fun t : Fin 2 =>
        (if t = σ then (1 : ℂ) else 0)).comp measurable_snd)
  have hgb : ∀ p, ‖g p‖ ≤ ‖a‖ := by
    intro p
    have h1 : ‖UnitAddTorus.mFourier k p.1‖ ≤ 1 :=
      ((UnitAddTorus.mFourier k).norm_coe_le_norm _).trans (le_of_eq UnitAddTorus.mFourier_norm)
    have h2 : ‖(if p.2 = σ then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    calc ‖g p‖ = ‖a‖ * ‖UnitAddTorus.mFourier k p.1‖ * ‖(if p.2 = σ then (1 : ℂ) else 0)‖ := by
          simp only [g, norm_mul]
      _ ≤ ‖a‖ * 1 * 1 := by gcongr
      _ = ‖a‖ := by ring
  -- the integrand on tag × spectators
  let F : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℂ := fun w =>
    conj (g w.1) * (conj (sectorModeValue S s m w.2) * φ (tagJoin hN (w.1, w.2)))
  have hφ2 : MemLp (fun w : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => φ (tagJoin hN w)) 2
      (μ.prod ν) := (Lp.memLp φ).comp_measurePreserving (measurePreserving_tagJoin S hN)
  have hφ1 : Integrable (fun w : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => φ (tagJoin hN w))
      (μ.prod ν) := hφ2.integrable one_le_two
  have hF : Integrable F (μ.prod ν) := by
    have h1 : Integrable (fun w : (Cell × Fin 2) × (Fin n → Cell × Fin 2) =>
        conj (sectorModeValue S s m w.2) * φ (tagJoin hN (w.1, w.2))) (μ.prod ν) :=
      hφ1.bdd_mul (c := ‖sectorModeContinuous S s m‖)
        ((Complex.continuous_conj.measurable.comp ((measurable_sectorModeValue S s m).comp
          measurable_snd)).aestronglyMeasurable)
        (ae_of_all _ fun w => by
          rw [RCLike.norm_conj]; exact norm_sectorModeValue_le S s m w.2)
    exact h1.bdd_mul (c := ‖a‖)
      ((Complex.continuous_conj.measurable.comp (hgm.comp measurable_fst)).aestronglyMeasurable)
      (ae_of_all _ fun w => by rw [RCLike.norm_conj]; exact hgb w.1)
  -- step 1: the joined coefficient as an integral over tag × spectators
  have h1 : sectorCoeff S φ (tagJoinTuple hN σ s) (tagJoinTuple hN k m) = ∫ w, F w ∂(μ.prod ν) := by
    rw [sectorCoeff_eq_integral, ← (measurePreserving_tagJoin S hN).integral_comp'
      (fun c => conj (sectorModeValue S (tagJoinTuple hN σ s) (tagJoinTuple hN k m) c) * φ c)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [F]
    rw [show w = (w.1, w.2) from rfl, sectorModeValue_tagJoin, map_mul]
    ring
  -- step 2: the inner integral is the spectator coefficient of the slice
  have h2 : ∀ᵐ p ∂μ, ∫ q, F (p, q) ∂ν =
      conj (g p) * sectorCoeff S (tagSlice S hN φ p) s m := by
    filter_upwards [ae_memLp_sliceFun S hN φ] with p hp
    simp only [F]
    rw [integral_const_mul, sectorCoeff, tagSlice, inner_curryL2 _ hp]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [sectorMode_apply_ae S s m] with q hq
    rw [hq]
  have hG : Integrable (fun p : Cell × Fin 2 =>
      conj (g p) * sectorCoeff S (tagSlice S hN φ p) s m) μ :=
    hF.integral_prod_left.congr h2
  -- step 3: integrate out the tag spin
  have h3 : ∀ x : Cell, ∫ t : Fin 2, conj (g (x, t)) * sectorCoeff S (tagSlice S hN φ (x, t)) s m
      ∂Measure.count = a * (UnitAddTorus.mFourier (-k) x *
        sectorCoeff S (tagSlice S hN φ (x, σ)) s m) := by
    intro x
    rw [integral_count]
    simp only [g, map_mul, apply_ite conj, map_zero, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ha, conj_constantOrbitalValue, UnitAddTorus.mFourier_neg]
    ring
  have hI : Integrable (fun x : Cell => a * (UnitAddTorus.mFourier (-k) x *
      sectorCoeff S (tagSlice S hN φ (x, σ)) s m)) (cellMeasure S) :=
    hG.integral_prod_left.congr (ae_of_all _ h3)
  refine ⟨?_, ?_⟩
  · have := hI.const_mul a⁻¹
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  · rw [h1, integral_prod _ hF, integral_congr_ae h2, hμ, integral_prod _ hG,
      integral_congr_ae (ae_of_all _ h3), integral_const_mul]

/-- **Fourier slicing identity.** The `N`-electron coefficient of `φ` at the joined label
`(σ, s)`, `(k, m)` is the `k`-th Fourier coefficient, in the tag position, of the spectator
coefficient `(s, m)` of the slice with tag spin `σ`. -/
theorem sectorCoeff_tagJoinTuple (S : Lattice) (hN : N = n + 1) (φ : SpaceSpinL2 S N)
    (σ : Fin 2) (k : Fin 3 → ℤ) (s : SectorSpin n) (m : SectorFreq n) :
    sectorCoeff S φ (tagJoinTuple hN σ s) (tagJoinTuple hN k m) =
      constantOrbitalValue S * ∫ x, UnitAddTorus.mFourier (-k) x *
        sectorCoeff S (tagSlice S hN φ (x, σ)) s m ∂cellMeasure S :=
  (tagCoeff_fubini S hN φ σ k s m).2

/-- The spectator coefficient of the slice is an integrable function of the tag position. -/
theorem integrable_sectorCoeff_tagSlice (S : Lattice) (hN : N = n + 1) (φ : SpaceSpinL2 S N)
    (σ : Fin 2) (s : SectorSpin n) (m : SectorFreq n) :
    Integrable (fun x : Cell => sectorCoeff S (tagSlice S hN φ (x, σ)) s m) (cellMeasure S) := by
  have h := (tagCoeff_fubini S hN φ σ 0 s m).1
  simpa [UnitAddTorus.mFourier_zero] using h

/-! ## Slicing a spectator Fourier multiplier -/

private theorem integrable_μcell_of_cellMeasure (S : Lattice) {f : Cell → ℂ}
    (hf : Integrable f (cellMeasure S)) : Integrable f μcell := by
  rw [cellMeasure, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.2 (vol_pos S))
    ENNReal.ofReal_ne_top] at hf
  exact hf

private theorem integral_cellMeasure_eq (S : Lattice) (f : Cell → ℂ) :
    ∫ x, f x ∂cellMeasure S = (S.vol : ℂ) * ∫ x, f x ∂μcell := by
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le,
    Complex.real_smul]

/-- **Slicing of a spectator multiplier.** If the `N`-electron coefficients of `ψ` are those of
`φ` times a symbol `A` of the spectator frequencies, then for almost every tag position and
both tag spins the spectator coefficients of the slice of `ψ` are those of the slice of `φ`
times `A`. -/
theorem ae_sectorCoeff_tagSlice (S : Lattice) (hN : N = n + 1) (A : SectorFreq n → ℂ)
    {φ ψ : SpaceSpinL2 S N}
    (h : ∀ (σ : Fin 2) (k : Fin 3 → ℤ) (s : SectorSpin n) (m : SectorFreq n),
      sectorCoeff S ψ (tagJoinTuple hN σ s) (tagJoinTuple hN k m) =
        A m * sectorCoeff S φ (tagJoinTuple hN σ s) (tagJoinTuple hN k m)) :
    ∀ᵐ x ∂cellMeasure S, ∀ (σ : Fin 2) (s : SectorSpin n) (m : SectorFreq n),
      sectorCoeff S (tagSlice S hN ψ (x, σ)) s m =
        A m * sectorCoeff S (tagSlice S hN φ (x, σ)) s m := by
  rw [ae_all_iff]
  intro σ
  rw [ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro m
  set cψ : Cell → ℂ := fun x => sectorCoeff S (tagSlice S hN ψ (x, σ)) s m with hcψ
  set cφ : Cell → ℂ := fun x => sectorCoeff S (tagSlice S hN φ (x, σ)) s m with hcφ
  have hv : (S.vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (vol_pos S).ne'
  have ha0 := constantOrbitalValue_ne_zero S
  have hiψ := integrable_μcell_of_cellMeasure S (integrable_sectorCoeff_tagSlice S hN ψ σ s m)
  have hiφ := integrable_μcell_of_cellMeasure S (integrable_sectorCoeff_tagSlice S hN φ σ s m)
  have hd : Integrable (fun x => cψ x - A m * cφ x) μcell := hiψ.sub (hiφ.const_mul (A m))
  have hmode (k : Fin 3 → ℤ) (c : Cell → ℂ) (hc : Integrable c μcell) :
      Integrable (fun x => UnitAddTorus.mFourier (-k) x * c x) μcell :=
    hc.bdd_mul (c := 1) (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => ((UnitAddTorus.mFourier (-k)).norm_coe_le_norm x).trans
        (le_of_eq UnitAddTorus.mFourier_norm))
  have hcoeff : ∀ k, coeff (fun x => cψ x - A m * cφ x) k = 0 := by
    intro k
    have e1 := sectorCoeff_tagJoinTuple S hN ψ σ k s m
    have e2 := sectorCoeff_tagJoinTuple S hN φ σ k s m
    rw [integral_cellMeasure_eq] at e1 e2
    have e3 := h σ k s m
    rw [e1, e2] at e3
    have e4 : ∫ x, UnitAddTorus.mFourier (-k) x * cψ x ∂μcell =
        A m * ∫ x, UnitAddTorus.mFourier (-k) x * cφ x ∂μcell := by
      have : constantOrbitalValue S * (S.vol : ℂ) ≠ 0 := mul_ne_zero ha0 hv
      apply mul_left_cancel₀ this
      linear_combination e3
    simp only [coeff]
    have e5 : (fun x => UnitAddTorus.mFourier (-k) x * (cψ x - A m * cφ x)) =
        fun x => UnitAddTorus.mFourier (-k) x * cψ x -
          A m * (UnitAddTorus.mFourier (-k) x * cφ x) := by
      funext x; ring
    rw [e5, integral_sub (hmode k cψ hiψ) ((hmode k cφ hiφ).const_mul _), integral_const_mul, e4,
      sub_self]
  have hz := Uniqueness.ae_zero_of_coeff_zero hd hcoeff
  have hz' : ∀ᵐ x ∂cellMeasure S, cψ x - A m * cφ x = 0 := by
    rw [cellMeasure]
    exact Measure.ae_smul_measure hz _
  filter_upwards [hz'] with x hx
  exact sub_eq_zero.1 hx

/-! ## The slicing theorem -/

private theorem restKinSymbol_tagJoinTuple (S : Lattice) (hN : N = n + 1) (k : Fin 3 → ℤ)
    (m : SectorFreq n) :
    restKinSymbol S (tagSlot hN) (tagJoinTuple hN k m) = sectorSymbol S m := by
  have h1 := sectorSymbol_split_tagSlot S hN (tagJoinTuple hN k m)
  have h2 := sectorSymbol_tagJoinTuple S hN k m
  rw [tagJoinTuple_tagSlot] at h1
  unfold restKinSymbol
  linarith

/-- **Fourier slicing theorem.** For a vector `φ` of the physical `H²` graph domain and almost
every tag position `x`, each slice `φ((x, σ), ·)` is in the `H²` graph domain of the spectator
sector, and the slice of the rest kinetic operator is the spectator kinetic operator of the
slice. -/
theorem ae_tagSlice_restKinOp (S : Lattice) (hN : N = n + 1) {φ : SpaceSpinL2 S N}
    (hφ : sectorMemH2 S φ) :
    ∀ᵐ x ∂cellMeasure S, ∀ σ : Fin 2, ∃ h : sectorMemH2 S (tagSlice S hN φ (x, σ)),
      sectorKinOp S (tagSlice S hN φ (x, σ)) h =
        tagSlice S hN (restKinOp S (tagSlot hN) φ) (x, σ) := by
  have hmul : ∀ (σ : Fin 2) (k : Fin 3 → ℤ) (s : SectorSpin n) (m : SectorFreq n),
      sectorCoeff S (restKinOp S (tagSlot hN) φ) (tagJoinTuple hN σ s) (tagJoinTuple hN k m) =
        (sectorSymbol S m : ℂ) *
          sectorCoeff S φ (tagJoinTuple hN σ s) (tagJoinTuple hN k m) := by
    intro σ k s m
    rw [sectorCoeff_restKinOp S (tagSlot hN) hφ, restKinSymbol_tagJoinTuple]
  filter_upwards [ae_sectorCoeff_tagSlice S hN (fun m => (sectorSymbol S m : ℂ)) hmul] with x hx σ
  exact GateKinetic.graph_of_coeff S _ _ fun s m => hx σ s m

/-! ## Antisymmetry of the slices -/

/-- Reinserting the tag commutes with a spectator permutation, extended by fixing the tag. -/
private theorem tagJoin_comp_perm (τ : Equiv.Perm (Fin n)) (p : Cell × Fin 2)
    (q : Fin n → Cell × Fin 2) :
    tagJoin (rfl : n + 1 = n + 1) (p, q ∘ τ) =
      tagJoin (rfl : n + 1 = n + 1) (p, q) ∘
        Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), τ) := by
  funext i
  rw [Function.comp_apply, tagJoin_apply, tagJoin_apply]
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

/-- **Slices of an antisymmetric vector are antisymmetric in the spectators**, for almost every
tag position and both tag spins. -/
theorem ae_tagSlice_mem_fermionSpace (S : Lattice) (hN : N = n + 1) {φ : SpaceSpinL2 S N}
    (hφ : φ ∈ FermionSpace S N) :
    ∀ᵐ x ∂cellMeasure S, ∀ σ : Fin 2, tagSlice S hN φ (x, σ) ∈ FermionSpace S n := by
  subst hN
  set ν := fermionConfigMeasure S n with hν
  have hall : ∀ᵐ p ∂spaceSpinMeasure S, ∀ τ : Equiv.Perm (Fin n),
      ∀ᵐ q ∂ν, φ (tagJoin rfl (p, q ∘ τ)) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * φ (tagJoin rfl (p, q)) := by
    rw [ae_all_iff]
    intro τ
    set τ' : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), τ)
      with hτ'
    have hsign : Equiv.Perm.sign τ' = Equiv.Perm.sign τ := by
      rw [hτ', Equiv.Perm.decomposeFin.symm_sign]; simp
    have hperm : ∀ᵐ c ∂fermionConfigMeasure S (n + 1),
        φ (c ∘ τ') = ((Equiv.Perm.sign τ' : ℤ) : ℂ) * φ c := by
      have hσ := (mem_fermionSpace φ).1 hφ τ'
      filter_upwards [fermionPerm_apply_ae τ' φ, Lp.coeFn_smul ((Equiv.Perm.sign τ' : ℤ) : ℂ) φ]
        with c e1 e2
      rw [← e1, hσ, e2]; rfl
    have h1 := (measurePreserving_tagJoin S (rfl : n + 1 = n + 1)).quasiMeasurePreserving.ae hperm
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with p hp
    filter_upwards [hp] with q hq
    rw [tagJoin_comp_perm, hq, hsign]
  refine ae_spaceSpin S (P := fun p => tagSlice S rfl φ p ∈ FermionSpace S n) ?_
  filter_upwards [hall, ae_memLp_sliceFun S rfl φ] with p hp hmem
  rw [mem_fermionSpace]
  intro τ
  have hmp : MeasurePreserving (fun q : Fin n → Cell × Fin 2 => q ∘ τ) ν ν :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      τ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have hc : ⇑(tagSlice S rfl φ p) =ᵐ[ν] fun q => φ (tagJoin rfl (p, q)) := coeFn_curryL2 hmem
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae τ (tagSlice S rfl φ p),
    Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) (tagSlice S rfl φ p), hc,
    hmp.quasiMeasurePreserving.ae_eq_comp hc, hp τ] with q e1 e2 e3 e4 e5
  have e4' : (tagSlice S rfl φ p) (q ∘ τ) = φ (tagJoin rfl (p, q ∘ τ)) := e4
  rw [e1, e2, Pi.smul_apply, smul_eq_mul, e3, e4', e5]

end ThermalCrystals.Ground
