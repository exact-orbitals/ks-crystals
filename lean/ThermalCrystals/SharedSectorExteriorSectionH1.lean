import ThermalCrystals.SharedSectorTranslateKinetic
import ThermalCrystals.SharedCountCalibratedTrace
import ThermalCrystals.SharedCountCalibratedPoleCore
import ThermalCrystals.SectorGradientH1

/-!
# Partial Fourier H¹ regularity of exterior chamber sections

For any splitting `e : Fin n ⊕ Fin m ≃ Fin N` of the `N` labelled electrons into
`n` interior and `m` exterior slots, `exteriorSection S e u y` is the `L²`
exterior slice `b ↦ u (chamberJoin e (y, b))` at the old interior configuration
`y`. Because `sectorModeValue` is a product over particles and `sectorSymbol` is
additive across `e`, taking the exterior `(s₂, k₂)` Fourier coefficient of
`exteriorSection S e u y` produces an `L²` function of `y` whose interior
`(s₁, k₁)` Fourier coefficient is the full `N`-body coefficient at the joined
spin-frequency `(joinSpin e s₁ s₂, joinFreq e k₁ k₂)`.

Parseval on the interior configuration space and Tonelli over the exterior
frequencies then show that whenever `u` lies in `sectorMemH1 S`, for almost
every old list `y`:

1. `exteriorSection S e u y` belongs to `sectorMemH1 S` on the `m`-electron
   space;
2. for every exterior slot `i : Fin m` and Cartesian axis `j : Fin 3`, its
   Fourier gradient `hardySectorGradient` (and strong translation derivative
   `sectorGradient`) equals the exterior section of
   `hardySectorGradient S u (e (Sum.inr i)) j`, and the axis translation curve
   `t ↦ sectorTranslate S (sectorAxis i j t) (exteriorSection S e u y)` is
   differentiable at `t = 0` with that section as derivative;
3. the squared `L²` norms of the section gradients integrate over `y` to
   `‖hardySectorGradient S u (e (Sum.inr i)) j‖ ^ 2`.

Specializing to the smooth-gated Gibbs eigenstates `B.radialGatedKet` and
`CalibratedWindow` levels `w.D.level k` supplies the exterior-section `H¹` and
collar-vanishing inputs for the cut-and-wedge kinetic calculation.
-/

noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.PhysicalBoundary

open private spinWave from ThermalCrystals.SectorKinetic

section PartialFourier

variable {N n m : ℕ}

/-- Join interior and exterior spin tuples along `e : Fin n ⊕ Fin m ≃ Fin N`. -/
def joinSpin (e : Fin n ⊕ Fin m ≃ Fin N) (s₁ : SectorSpin n) (s₂ : SectorSpin m) :
    SectorSpin N :=
  fun k => Sum.elim s₁ s₂ (e.symm k)

/-- Join interior and exterior frequency tuples along `e : Fin n ⊕ Fin m ≃ Fin N`. -/
def joinFreq (e : Fin n ⊕ Fin m ≃ Fin N) (k₁ : SectorFreq n) (k₂ : SectorFreq m) :
    SectorFreq N :=
  fun k => Sum.elim k₁ k₂ (e.symm k)

/-- Equivalence between pairs of interior/exterior frequency tuples and full `N`-body frequencies. -/
def joinFreqEquiv (e : Fin n ⊕ Fin m ≃ Fin N) :
    SectorFreq n × SectorFreq m ≃ SectorFreq N where
  toFun p := joinFreq e p.1 p.2
  invFun k := (fun i => k (e (Sum.inl i)), fun i => k (e (Sum.inr i)))
  left_inv p := by
    ext i j <;> simp [joinFreq]
  right_inv k := by
    funext l j
    obtain ⟨r, rfl⟩ := e.surjective l
    cases r <;> simp [joinFreq]

@[simp]
theorem joinSpin_apply_inl (e : Fin n ⊕ Fin m ≃ Fin N)
    (s₁ : SectorSpin n) (s₂ : SectorSpin m) (i : Fin n) :
    joinSpin e s₁ s₂ (e (Sum.inl i)) = s₁ i := by
  simp [joinSpin]

@[simp]
theorem joinSpin_apply_inr (e : Fin n ⊕ Fin m ≃ Fin N)
    (s₁ : SectorSpin n) (s₂ : SectorSpin m) (i : Fin m) :
    joinSpin e s₁ s₂ (e (Sum.inr i)) = s₂ i := by
  simp [joinSpin]

@[simp]
theorem joinFreq_apply_inl (e : Fin n ⊕ Fin m ≃ Fin N)
    (k₁ : SectorFreq n) (k₂ : SectorFreq m) (i : Fin n) :
    joinFreq e k₁ k₂ (e (Sum.inl i)) = k₁ i := by
  simp [joinFreq]

@[simp]
theorem joinFreq_apply_inr (e : Fin n ⊕ Fin m ≃ Fin N)
    (k₁ : SectorFreq n) (k₂ : SectorFreq m) (i : Fin m) :
    joinFreq e k₁ k₂ (e (Sum.inr i)) = k₂ i := by
  simp [joinFreq]

private lemma prod_equiv_sum {M : Type*} [CommMonoid M] (e : Fin n ⊕ Fin m ≃ Fin N)
    (F : Fin N → M) :
    (∏ l : Fin N, F l) =
      (∏ i : Fin n, F (e (Sum.inl i))) * (∏ i : Fin m, F (e (Sum.inr i))) := by
  rw [← e.prod_comp F, Fintype.prod_sum_type]

/-- Plane-wave modes factor into interior and exterior modes across `chamberJoin`. -/
theorem sectorModeValue_chamberJoin (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (s₁ : SectorSpin n) (s₂ : SectorSpin m) (k₁ : SectorFreq n) (k₂ : SectorFreq m)
    (y : SectorConfig n) (b : SectorConfig m) :
    sectorModeValue S (joinSpin e s₁ s₂) (joinFreq e k₁ k₂) (chamberJoin e (y, b)) =
      sectorModeValue S s₁ k₁ y * sectorModeValue S s₂ k₂ b := by
  refine (prod_equiv_sum e (fun l =>
    spinWave S (joinSpin e s₁ s₂ l) (joinFreq e k₁ k₂ l) (chamberJoin e (y, b) l))).trans ?_
  refine congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)
  · rw [joinSpin_apply_inl, joinFreq_apply_inl, PhysicalBoundary.chart_at]
    rfl
  · rw [joinSpin_apply_inr, joinFreq_apply_inr, PhysicalBoundary.chart_at]
    rfl

/-- The free kinetic Fourier symbol splits additively across `joinFreq`. -/
theorem sectorSymbol_joinFreq (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (k₁ : SectorFreq n) (k₂ : SectorFreq m) :
    sectorSymbol S (joinFreq e k₁ k₂) = sectorSymbol S k₁ + sectorSymbol S k₂ := by
  unfold sectorSymbol
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp

theorem one_add_two_sectorSymbol_le_joinFreq (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (k₁ : SectorFreq n) (k₂ : SectorFreq m) :
    1 + 2 * sectorSymbol S k₂ ≤ 1 + 2 * sectorSymbol S (joinFreq e k₁ k₂) := by
  rw [sectorSymbol_joinFreq]
  linarith [sectorSymbol_nonneg S k₁]

@[simp]
theorem sectorGradFactor_joinFreq_inl (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (k₁ : SectorFreq n) (k₂ : SectorFreq m) (i : Fin n) (j : Fin 3) :
    sectorGradFactor S (e (Sum.inl i)) j (joinFreq e k₁ k₂) = sectorGradFactor S i j k₁ := by
  simp [sectorGradFactor]

@[simp]
theorem sectorGradFactor_joinFreq_inr (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (k₁ : SectorFreq n) (k₂ : SectorFreq m) (i : Fin m) (j : Fin 3) :
    sectorGradFactor S (e (Sum.inr i)) j (joinFreq e k₁ k₂) = sectorGradFactor S i j k₂ := by
  simp [sectorGradFactor]

/-- The exterior `L²` section `b ↦ u (chamberJoin e (y, b))` at an old interior
configuration `y` (equal to `0` on the null set where the slice is not in `L²`). -/
def exteriorSection (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) (y : SectorConfig n) : SpaceSpinL2 S m :=
  preparedKet S (fun b => u (chamberJoin e (y, b)))

lemma squared_norm_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (w : Lp ℂ 2 μ) :
    (∫ x, ‖w x‖ ^ 2 ∂μ) = ‖w‖ ^ 2 := by
  calc
    _ = ∫ x, (inner ℂ (w x) (w x)).re ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (w x)).symm)
    _ = (inner ℂ w w).re := integral_re (L2.integrable_inner (𝕜 := ℂ) w w)
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) w

private lemma measurable_join_eval (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) :
    Measurable (fun q : SectorConfig n × SectorConfig m => u (chamberJoin e q)) :=
  (Lp.stronglyMeasurable u).measurable.comp (chamberJoin e).measurable

/-- Almost every old interior list yields a square-integrable exterior slice whose
`exteriorSection` agrees a.e. with `b ↦ u (chamberJoin e (y, b))`. -/
theorem exteriorSection_memLp_ae (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) :
    let μ := fermionConfigMeasure S n
    let ν := fermionConfigMeasure S m
    ∀ᵐ y ∂μ, MemLp (fun b => u (chamberJoin e (y, b))) 2 ν ∧
      (⇑(exteriorSection S e u y) =ᵐ[ν] fun b => u (chamberJoin e (y, b))) ∧
      ‖exteriorSection S e u y‖ ^ 2 = ∫ b, ‖u (chamberJoin e (y, b))‖ ^ 2 ∂ν := by
  intro μ ν
  have hm := measurable_join_eval S e u
  have hmem : MemLp (fun q : SectorConfig n × SectorConfig m => u (chamberJoin e q)) 2 (μ.prod ν) :=
    (Lp.memLp u).comp_measurePreserving (chamberJoin_preserving S e)
  have hsq : Integrable (fun q : SectorConfig n × SectorConfig m => ‖u (chamberJoin e q)‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hmem
  filter_upwards [hsq.prod_right_ae] with y hy
  have hmy : Measurable (fun b => u (chamberJoin e (y, b))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hLp : MemLp (fun b => u (chamberJoin e (y, b))) 2 ν :=
    (memLp_two_iff_integrable_sq_norm hmy.aestronglyMeasurable).2 hy
  have hket : exteriorSection S e u y = hLp.toLp (fun b => u (chamberJoin e (y, b))) :=
    preparedKet_eq_of_ae S hLp.coeFn_toLp
  have hrep : ⇑(exteriorSection S e u y) =ᵐ[ν] fun b => u (chamberJoin e (y, b)) := by
    rw [hket]
    exact hLp.coeFn_toLp
  refine ⟨hLp, hrep, ?_⟩
  rw [← squared_norm_L2 (exteriorSection S e u y)]
  exact integral_congr_ae (hrep.mono fun b hb => by dsimp only; rw [hb])

theorem exteriorSection_measurable (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) :
    AEStronglyMeasurable (exteriorSection S e u) (fermionConfigMeasure S n) :=
  preparedKet_measurable (fermionConfigMeasure S n) S
    (fun y b => u (chamberJoin e (y, b)))
    (measurable_join_eval S e u)
    ((exteriorSection_memLp_ae S e u).mono fun _ hy => hy.1)

theorem exteriorSection_norm_sq_integrable (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) :
    Integrable (fun y => ‖exteriorSection S e u y‖ ^ 2) (fermionConfigMeasure S n) := by
  let μ := fermionConfigMeasure S n
  let ν := fermionConfigMeasure S m
  have hm := measurable_join_eval S e u
  have hmem : MemLp (fun q : SectorConfig n × SectorConfig m => u (chamberJoin e q)) 2 (μ.prod ν) :=
    (Lp.memLp u).comp_measurePreserving (chamberJoin_preserving S e)
  have hsq : Integrable (fun q : SectorConfig n × SectorConfig m => ‖u (chamberJoin e q)‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hmem
  exact hsq.integral_prod_left.congr ((exteriorSection_memLp_ae S e u).mono fun _ hy => hy.2.2.symm)

open Classical in
/-- Bridge between `chamberColumn` and `exteriorSection`: on `y ∈ chamberPositions U`,
the exterior chamber column is `exteriorSection` multiplied by the indicator of
`chamberPositions Uᶜ`, while outside `chamberPositions U` it is `0`. -/
theorem preparedKet_chamberColumn_eq (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (hU : MeasurableSet U) (u : SpaceSpinL2 S N) :
    let ind : SectorConfig m → ℝ := (chamberPositions Uᶜ).indicator (fun _ => (1 : ℝ))
    let mind : Measurable ind := measurable_const.indicator (measurableSet_chamberPositions Uᶜ hU.compl)
    let bind : ∀ b, |ind b| ≤ 1 := fun b => by
      by_cases hb : b ∈ chamberPositions Uᶜ <;> simp [ind, hb]
    ∀ᵐ y ∂fermionConfigMeasure S n,
      preparedKet S (chamberColumn S e U u y) =
        if y ∈ chamberPositions U then
          weightMul S ind mind 1 bind (exteriorSection S e u y)
        else 0 := by
  intro ind mind bind
  filter_upwards [exteriorSection_memLp_ae S e u] with y ⟨_, hrep, _⟩
  by_cases hy : y ∈ chamberPositions U
  · simp only [hy, ↓reduceIte]
    apply preparedKet_eq_of_ae
    filter_upwards [weightMul_ae S ind mind 1 bind (exteriorSection S e u y), hrep] with b hw hb
    rw [hw, hb]
    by_cases hbc : b ∈ chamberPositions Uᶜ
    · have hmem : (y, b) ∈ (chamberPositions U) ×ˢ (chamberPositions Uᶜ) := ⟨hy, hbc⟩
      simp [ind, chamberColumn, hbc, hmem]
    · have hmem : (y, b) ∉ (chamberPositions U) ×ˢ (chamberPositions Uᶜ) := fun h => hbc h.2
      simp [ind, chamberColumn, hbc, hmem]
  · simp only [hy, ↓reduceIte]
    apply preparedKet_eq_of_ae
    filter_upwards [Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S m)] with b hb
    have hmem : (y, b) ∉ (chamberPositions U) ×ˢ (chamberPositions Uᶜ) := fun h => hy h.1
    simpa [chamberColumn, hmem] using hb

/-! ### Partial Fourier coefficients as interior `L²` vectors -/

private lemma partialCoeff_memLp (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) (s₂ : SectorSpin m) (k₂ : SectorFreq m) :
    MemLp (fun y => sectorCoeff S (exteriorSection S e u y) s₂ k₂) 2 (fermionConfigMeasure S n) := by
  let μ := fermionConfigMeasure S n
  let L : SpaceSpinL2 S m →L[ℂ] ℂ := innerSL ℂ (sectorMode S s₂ k₂)
  have haesm : AEStronglyMeasurable (fun y => L (exteriorSection S e u y)) μ :=
    L.continuous.comp_aestronglyMeasurable (exteriorSection_measurable S e u)
  refine (memLp_two_iff_integrable_sq_norm haesm).2 ?_
  refine (exteriorSection_norm_sq_integrable S e u).mono' (haesm.norm.pow 2) ?_
  refine ae_of_all _ fun y => ?_
  change ‖‖sectorCoeff S (exteriorSection S e u y) s₂ k₂‖ ^ 2‖ ≤ ‖exteriorSection S e u y‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs : ‖sectorCoeff S (exteriorSection S e u y) s₂ k₂‖ ≤
      ‖sectorMode S s₂ k₂‖ * ‖exteriorSection S e u y‖ :=
    norm_inner_le_norm (sectorMode S s₂ k₂) (exteriorSection S e u y)
  have hmode : ‖sectorMode S s₂ k₂‖ = 1 := (sectorMode_orthonormal S s₂).norm_eq_one k₂
  rw [hmode, one_mul] at hcs
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- The `(s₂, k₂)` exterior Fourier coefficient of `exteriorSection S e u y`,
regarded as an `L²` vector in the interior configuration variable `y`. -/
def partialCoeffKet (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) (s₂ : SectorSpin m) (k₂ : SectorFreq m) : SpaceSpinL2 S n :=
  (partialCoeff_memLp S e u s₂ k₂).toLp (fun y => sectorCoeff S (exteriorSection S e u y) s₂ k₂)

theorem partialCoeffKet_ae (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) (s₂ : SectorSpin m) (k₂ : SectorFreq m) :
    ⇑(partialCoeffKet S e u s₂ k₂) =ᵐ[fermionConfigMeasure S n]
      fun y => sectorCoeff S (exteriorSection S e u y) s₂ k₂ :=
  (partialCoeff_memLp S e u s₂ k₂).coeFn_toLp

/-- **Partial Fourier coefficient identity.** The `(s₁, k₁)` interior Fourier
coefficient of the `(s₂, k₂)` exterior Fourier coefficient of `u` is the full
`N`-electron Fourier coefficient of `u` at `(joinSpin e s₁ s₂, joinFreq e k₁ k₂)`. -/
theorem sectorCoeff_partialCoeffKet (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) (s₁ : SectorSpin n) (s₂ : SectorSpin m)
    (k₁ : SectorFreq n) (k₂ : SectorFreq m) :
    sectorCoeff S (partialCoeffKet S e u s₂ k₂) s₁ k₁ =
      sectorCoeff S u (joinSpin e s₁ s₂) (joinFreq e k₁ k₂) := by
  let μ := fermionConfigMeasure S n
  let ν := fermionConfigMeasure S m
  let ρ := fermionConfigMeasure S N
  let s := joinSpin e s₁ s₂
  let k := joinFreq e k₁ k₂
  have mp := chamberJoin_preserving S e
  have hint_full : Integrable (fun x => inner ℂ (sectorMode S s k x) (u x)) ρ :=
    L2.integrable_inner (𝕜 := ℂ) (sectorMode S s k) u
  have hmode_ae : (fun x => inner ℂ (sectorMode S s k x) (u x)) =ᵐ[ρ]
      fun x => conj (sectorModeValue S s k x) * u x := by
    filter_upwards [sectorMode_apply_ae S s k] with x hx
    simp [hx]
    ring
  have hint_val : Integrable (fun x => conj (sectorModeValue S s k x) * u x) ρ :=
    hint_full.congr hmode_ae
  have hint_prod : Integrable
      (fun q : SectorConfig n × SectorConfig m =>
        conj (sectorModeValue S s₁ k₁ q.1) * (conj (sectorModeValue S s₂ k₂ q.2) * u (chamberJoin e q)))
      (μ.prod ν) := by
    have hcomp := mp.integrable_comp_of_integrable hint_val
    refine hcomp.congr (ae_of_all _ fun q => ?_)
    rcases q with ⟨y, b⟩
    change conj (sectorModeValue S s k (chamberJoin e (y, b))) * u (chamberJoin e (y, b)) = _
    rw [sectorModeValue_chamberJoin S e s₁ s₂ k₁ k₂ y b, map_mul, mul_assoc]
  have hslice_eq : ∀ᵐ y ∂μ,
      conj (sectorModeValue S s₁ k₁ y) * sectorCoeff S (exteriorSection S e u y) s₂ k₂ =
        ∫ b, conj (sectorModeValue S s₁ k₁ y) *
          (conj (sectorModeValue S s₂ k₂ b) * u (chamberJoin e (y, b))) ∂ν := by
    filter_upwards [exteriorSection_memLp_ae S e u] with y ⟨_, hrep, _⟩
    rw [integral_const_mul]
    congr 1
    rw [sectorCoeff, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [sectorMode_apply_ae S s₂ k₂, hrep] with b hm₂ hb
    simp [hm₂, hb]
    ring
  calc
    sectorCoeff S (partialCoeffKet S e u s₂ k₂) s₁ k₁
        = ∫ y, inner ℂ (sectorMode S s₁ k₁ y) (partialCoeffKet S e u s₂ k₂ y) ∂μ := by
          rw [sectorCoeff, L2.inner_def]
    _ = ∫ y, conj (sectorModeValue S s₁ k₁ y) * sectorCoeff S (exteriorSection S e u y) s₂ k₂ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [sectorMode_apply_ae S s₁ k₁, partialCoeffKet_ae S e u s₂ k₂] with y hm₁ hp
          simp [hm₁, hp]
          ring
    _ = ∫ y, ∫ b, conj (sectorModeValue S s₁ k₁ y) *
          (conj (sectorModeValue S s₂ k₂ b) * u (chamberJoin e (y, b))) ∂ν ∂μ :=
          integral_congr_ae hslice_eq
    _ = ∫ q, conj (sectorModeValue S s₁ k₁ q.1) *
          (conj (sectorModeValue S s₂ k₂ q.2) * u (chamberJoin e q)) ∂(μ.prod ν) :=
          (integral_prod _ hint_prod).symm
    _ = ∫ q, conj (sectorModeValue S s k (chamberJoin e q)) * u (chamberJoin e q) ∂(μ.prod ν) := by
          refine integral_congr_ae (ae_of_all _ fun q => ?_)
          rcases q with ⟨y, b⟩
          dsimp only [s, k]
          rw [sectorModeValue_chamberJoin S e s₁ s₂ k₁ k₂ y b, map_mul, mul_assoc]
    _ = ∫ x, conj (sectorModeValue S s k x) * u x ∂ρ :=
          mp.integral_comp' (fun x => conj (sectorModeValue S s k x) * u x)
    _ = ∫ x, inner ℂ (sectorMode S s k x) (u x) ∂ρ :=
          integral_congr_ae hmode_ae.symm
    _ = sectorCoeff S u s k := by
          rw [sectorCoeff, L2.inner_def]

private theorem norm_sq_hasSum_local (S : Lattice) {M : ℕ} (g : SpaceSpinL2 S M) :
    HasSum (fun a : SectorSpin M × SectorFreq M => ‖sectorCoeff S g a.1 a.2‖ ^ 2) (‖g‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (sector_parseval S g g)
  have e1 (a : SectorSpin M × SectorFreq M) :
      Complex.reCLM (conj (sectorCoeff S g a.1 a.2) * sectorCoeff S g a.1 a.2) =
        ‖sectorCoeff S g a.1 a.2‖ ^ 2 := by
    rw [Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  have e2 : Complex.reCLM (inner ℂ g g) = ‖g‖ ^ 2 := by
    simp [← Complex.ofReal_pow]
  simp only [e1, e2] at h
  exact h

/-! ### `H¹` regularity and Fourier gradients of almost every exterior section -/

/-- **Partial Fourier `H¹` regularity.** If `u` is in `sectorMemH1 S`, then for
almost every old interior list `y`, the exterior section
`exteriorSection S e u y` lies in `sectorMemH1 S` on the `m`-electron space. -/
theorem exteriorSection_memH1_ae (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) :
    ∀ᵐ y ∂fermionConfigMeasure S n, sectorMemH1 S (exteriorSection S e u y) := by
  classical
  let μ := fermionConfigMeasure S n
  rw [show (∀ᵐ y ∂μ, sectorMemH1 S (exteriorSection S e u y)) ↔
      ∀ s₂ : SectorSpin m, ∀ᵐ y ∂μ,
        Summable (fun k₂ => (1 + 2 * sectorSymbol S k₂) *
          ‖sectorCoeff S (exteriorSection S e u y) s₂ k₂‖ ^ 2) from ae_all_iff]
  intro s₂
  -- Replace the slice Fourier coefficients a.e. by measurable representatives `partialCoeffKet`
  have hae_all : ∀ᵐ y ∂μ, ∀ k₂ : SectorFreq m,
      partialCoeffKet S e u s₂ k₂ y = sectorCoeff S (exteriorSection S e u y) s₂ k₂ :=
    ae_all_iff.2 (fun k₂ => partialCoeffKet_ae S e u s₂ k₂)
  let F : SectorFreq m → SectorConfig n → ℝ≥0∞ := fun k₂ y =>
    ENNReal.ofReal ((1 + 2 * sectorSymbol S k₂) * ‖partialCoeffKet S e u s₂ k₂ y‖ ^ 2)
  have hFm (k₂ : SectorFreq m) : Measurable (F k₂) :=
    ((((Lp.stronglyMeasurable (partialCoeffKet S e u s₂ k₂)).measurable.norm.pow_const 2).const_mul
      (1 + 2 * sectorSymbol S k₂)).ennreal_ofReal)
  -- Bound the lintegral of the series over `y` by the full `H¹` norm sum over interior spins `s₁`
  have hterm (k₂ : SectorFreq m) :
      ∫⁻ y, F k₂ y ∂μ =
        ∑ s₁ : SectorSpin n, ∑' k₁ : SectorFreq n,
          ENNReal.ofReal ((1 + 2 * sectorSymbol S k₂) *
            ‖sectorCoeff S u (joinSpin e s₁ s₂) (joinFreq e k₁ k₂)‖ ^ 2) := by
    have hw : 0 ≤ 1 + 2 * sectorSymbol S k₂ := by linarith [sectorSymbol_nonneg S k₂]
    have hint_k : Integrable (fun y => (1 + 2 * sectorSymbol S k₂) *
        ‖partialCoeffKet S e u s₂ k₂ y‖ ^ 2) μ :=
      ((Lp.memLp (partialCoeffKet S e u s₂ k₂)).integrable_norm_pow (by norm_num)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => by positivity),
      integral_const_mul, squared_norm_L2 (partialCoeffKet S e u s₂ k₂)]
    have hp := norm_sq_hasSum_local S (partialCoeffKet S e u s₂ k₂)
    have hmul := hp.mul_left (1 + 2 * sectorSymbol S k₂)
    have hs := hmul.summable
    rw [← hmul.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hw (sq_nonneg _)) hs,
      tsum_prod (f := fun s₁ k₁ => ENNReal.ofReal ((1 + 2 * sectorSymbol S k₂) *
        ‖sectorCoeff S (partialCoeffKet S e u s₂ k₂) s₁ k₁‖ ^ 2)),
      tsum_fintype]
    refine Finset.sum_congr rfl fun s₁ _ => tsum_congr fun k₁ => ?_
    rw [sectorCoeff_partialCoeffKet]
  have hlt : (∫⁻ y, ∑' k₂, F k₂ y ∂μ) < ∞ := by
    rw [lintegral_tsum (fun k₂ => (hFm k₂).aemeasurable)]
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine ENNReal.sum_lt_top.2 fun s₁ _ => ?_
    let eFreq : SectorFreq m × SectorFreq n ≃ SectorFreq N :=
      (Equiv.prodComm (SectorFreq m) (SectorFreq n)).trans (joinFreqEquiv e)
    have hle : (∑' k₂ : SectorFreq m, ∑' k₁ : SectorFreq n,
        ENNReal.ofReal ((1 + 2 * sectorSymbol S k₂) *
          ‖sectorCoeff S u (joinSpin e s₁ s₂) (joinFreq e k₁ k₂)‖ ^ 2)) ≤
        ∑' k : SectorFreq N,
          ENNReal.ofReal ((1 + 2 * sectorSymbol S k) *
            ‖sectorCoeff S u (joinSpin e s₁ s₂) k‖ ^ 2) := by
      rw [← tsum_prod (f := fun k₂ k₁ => ENNReal.ofReal ((1 + 2 * sectorSymbol S k₂) *
        ‖sectorCoeff S u (joinSpin e s₁ s₂) (joinFreq e k₁ k₂)‖ ^ 2)),
        ← eFreq.tsum_eq]
      refine tsum_le_tsum (fun p => ENNReal.ofReal_le_ofReal ?_)
      change (1 + 2 * sectorSymbol S p.1) *
          ‖sectorCoeff S u (joinSpin e s₁ s₂) (joinFreq e p.2 p.1)‖ ^ 2 ≤
        (1 + 2 * sectorSymbol S (joinFreq e p.2 p.1)) *
          ‖sectorCoeff S u (joinSpin e s₁ s₂) (joinFreq e p.2 p.1)‖ ^ 2
      exact mul_le_mul_of_nonneg_right
        (one_add_two_sectorSymbol_le_joinFreq S e p.2 p.1) (sq_nonneg _)
    refine hle.trans_lt ?_
    have hs₁ := hu (joinSpin e s₁ s₂)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (by linarith [sectorSymbol_nonneg S k]) (sq_nonneg _)) hs₁]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hFm) hlt.ne, hae_all] with y hy hcoeff
  have hnn (k₂ : SectorFreq m) :
      0 ≤ (1 + 2 * sectorSymbol S k₂) * ‖partialCoeffKet S e u s₂ k₂ y‖ ^ 2 :=
    mul_nonneg (by linarith [sectorSymbol_nonneg S k₂]) (sq_nonneg _)
  have hsum := ENNReal.summable_toReal hy.ne
  refine hsum.congr fun k₂ => ?_
  dsimp only [F]
  rw [ENNReal.toReal_ofReal (hnn k₂), hcoeff k₂]

/-- For an `H¹` vector `u`, the exterior Fourier gradient of the exterior section
`exteriorSection S e u y` agrees in `SpaceSpinL2 S m` with the exterior section of
`hardySectorGradient S u (e (Sum.inr i)) j` for almost every old list `y`. -/
theorem hardySectorGradient_exteriorSection_ae (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) (i : Fin m) (j : Fin 3) :
    ∀ᵐ y ∂fermionConfigMeasure S n,
      hardySectorGradient S (exteriorSection S e u y) i j =
        exteriorSection S e (hardySectorGradient S u (e (Sum.inr i)) j) y := by
  let μ := fermionConfigMeasure S n
  let D := hardySectorGradient S u (e (Sum.inr i)) j
  -- Match `partialCoeffKet` of `D` with `sectorGradFactor • partialCoeffKet` of `u` in `SpaceSpinL2 S n`
  have hket_eq (s₂ : SectorSpin m) (k₂ : SectorFreq m) :
      partialCoeffKet S e D s₂ k₂ =
        sectorGradFactor S i j k₂ • partialCoeffKet S e u s₂ k₂ := by
    apply sector_ext_coeff
    intro s₁ k₁
    have hsmul : sectorCoeff S (sectorGradFactor S i j k₂ • partialCoeffKet S e u s₂ k₂) s₁ k₁ =
        sectorGradFactor S i j k₂ * sectorCoeff S (partialCoeffKet S e u s₂ k₂) s₁ k₁ :=
      inner_smul_right _ _ _
    rw [sectorCoeff_partialCoeffKet, sectorCoeff_hardySectorGradient S u hu (e (Sum.inr i)) j,
      sectorGradFactor_joinFreq_inr, hsmul, sectorCoeff_partialCoeffKet]
  have hcoeff_each (s₂ : SectorSpin m) (k₂ : SectorFreq m) :
      ∀ᵐ y ∂μ, sectorCoeff S (exteriorSection S e D y) s₂ k₂ =
        sectorGradFactor S i j k₂ * sectorCoeff S (exteriorSection S e u y) s₂ k₂ := by
    filter_upwards [partialCoeffKet_ae S e D s₂ k₂,
      Lp.coeFn_smul (sectorGradFactor S i j k₂) (partialCoeffKet S e u s₂ k₂),
      partialCoeffKet_ae S e u s₂ k₂] with y hD hsm hu_y
    rw [← hD, hket_eq s₂ k₂, hsm, Pi.smul_apply, smul_eq_mul, hu_y]
  have hcoeff_all : ∀ᵐ y ∂μ, ∀ s₂ k₂,
      sectorCoeff S (exteriorSection S e D y) s₂ k₂ =
        sectorGradFactor S i j k₂ * sectorCoeff S (exteriorSection S e u y) s₂ k₂ :=
    ae_all_iff.2 fun s₂ => ae_all_iff.2 fun k₂ => hcoeff_each s₂ k₂
  filter_upwards [exteriorSection_memH1_ae S e u hu, hcoeff_all] with y huy hcy
  apply sector_ext_coeff
  intro s₂ k₂
  rw [sectorCoeff_hardySectorGradient S (exteriorSection S e u y) huy i j s₂ k₂, hcy s₂ k₂]

/-- **Complete partial-Fourier `H¹` package for exterior sections.** For an `H¹`
vector `u` and almost every old interior list `y`:
1. the exterior section `u_y = exteriorSection S e u y` belongs to `sectorMemH1 S`;
2. for every `i : Fin m` and `j : Fin 3`, `hardySectorGradient S u_y i j` equals
   `exteriorSection S e (hardySectorGradient S u (e (Sum.inr i)) j) y` in `L²`
   and pointwise a.e. in the exterior configuration `b`;
3. `sectorGradient S u_y i j` equals that same exterior section;
4. the axis translation `t ↦ sectorTranslate S (sectorAxis i j t) u_y` has
   `L²` derivative `exteriorSection S e (hardySectorGradient S u (e (Sum.inr i)) j) y`
   at `t = 0`. -/
theorem exteriorSection_H1_data (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) :
    let μ := fermionConfigMeasure S n
    let ν := fermionConfigMeasure S m
    ∀ᵐ y ∂μ,
      sectorMemH1 S (exteriorSection S e u y) ∧
      ∀ (i : Fin m) (j : Fin 3),
        let D := hardySectorGradient S u (e (Sum.inr i)) j
        hardySectorGradient S (exteriorSection S e u y) i j = exteriorSection S e D y ∧
        sectorGradient S (exteriorSection S e u y) i j = exteriorSection S e D y ∧
        (⇑(hardySectorGradient S (exteriorSection S e u y) i j) =ᵐ[ν]
          fun b => D (chamberJoin e (y, b))) ∧
        HasDerivAt (fun t => sectorTranslate S (sectorAxis i j t) (exteriorSection S e u y))
          (exteriorSection S e D y) 0 := by
  intro μ ν
  have hgrad : ∀ᵐ y ∂μ, ∀ (i : Fin m) (j : Fin 3),
      hardySectorGradient S (exteriorSection S e u y) i j =
        exteriorSection S e (hardySectorGradient S u (e (Sum.inr i)) j) y :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => hardySectorGradient_exteriorSection_ae S e u hu i j
  have hrep : ∀ᵐ y ∂μ, ∀ (i : Fin m) (j : Fin 3),
      ⇑(exteriorSection S e (hardySectorGradient S u (e (Sum.inr i)) j) y) =ᵐ[ν]
        fun b => hardySectorGradient S u (e (Sum.inr i)) j (chamberJoin e (y, b)) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      (exteriorSection_memLp_ae S e (hardySectorGradient S u (e (Sum.inr i)) j)).mono fun _ h => h.2.1
  filter_upwards [exteriorSection_memH1_ae S e u hu, hgrad, hrep] with y huy hgy hry
  refine ⟨huy, fun i j => ?_⟩
  have hEq := hgy i j
  have hStrong : sectorGradient S (exteriorSection S e u y) i j =
      exteriorSection S e (hardySectorGradient S u (e (Sum.inr i)) j) y :=
    (sectorGradient_eq_hardySectorGradient S (exteriorSection S e u y) huy i j).trans hEq
  have hAe : ⇑(hardySectorGradient S (exteriorSection S e u y) i j) =ᵐ[ν]
      fun b => hardySectorGradient S u (e (Sum.inr i)) j (chamberJoin e (y, b)) := by
    rw [hEq]
    exact hry i j
  have hDeriv : HasDerivAt
      (fun t => sectorTranslate S (sectorAxis i j t) (exteriorSection S e u y))
      (exteriorSection S e (hardySectorGradient S u (e (Sum.inr i)) j) y) 0 := by
    rw [← hEq]
    exact hasDerivAt_sectorTranslate S (exteriorSection S e u y) huy i j
  exact ⟨hEq, hStrong, hAe, hDeriv⟩

end PartialFourier

/-! ### Specialization to smooth-gated Gibbs eigenstates and calibrated windows -/

section GatedLevels

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

namespace CalibratedWindow

variable {W : ℝ} {d : CalibratedData W} (w : CalibratedWindow d M β)

/-- **Exterior section regularity for `CalibratedWindow`:** for every Gibbs level `k` and every
interior/exterior label splitting `e : Fin n_in ⊕ Fin m_ext ≃ Fin w.D.N`,
almost every old interior list `y` gives an `H¹` exterior section of the gated
level `w.D.level k`, with Fourier gradient and axis translation derivative at
`0` equal to the exterior section of the full Fourier gradient. -/
theorem level_exteriorSection_H1 {n_in m_ext : ℕ}
    (e : Fin n_in ⊕ Fin m_ext ≃ Fin w.D.N) (k : ℕ) :
    ∀ᵐ y ∂fermionConfigMeasure w.D.S n_in,
      sectorMemH1 w.D.S (exteriorSection w.D.S e (w.D.level k) y) ∧
      ∀ (i : Fin m_ext) (j : Fin 3),
        let D := hardySectorGradient w.D.S (w.D.level k) (e (Sum.inr i)) j
        hardySectorGradient w.D.S (exteriorSection w.D.S e (w.D.level k) y) i j =
          exteriorSection w.D.S e D y ∧
        sectorGradient w.D.S (exteriorSection w.D.S e (w.D.level k) y) i j =
          exteriorSection w.D.S e D y ∧
        (⇑(hardySectorGradient w.D.S (exteriorSection w.D.S e (w.D.level k) y) i j)
          =ᵐ[fermionConfigMeasure w.D.S m_ext] fun b => D (chamberJoin e (y, b))) ∧
        HasDerivAt
          (fun t => sectorTranslate w.D.S (sectorAxis i j t) (exteriorSection w.D.S e (w.D.level k) y))
          (exteriorSection w.D.S e D y) 0 :=
  exteriorSection_H1_data w.D.S e (w.D.level k) (w.gatedKet_memH1 k)

end CalibratedWindow

end GatedLevels

end ThermalCrystals.PhysicalBoundary
