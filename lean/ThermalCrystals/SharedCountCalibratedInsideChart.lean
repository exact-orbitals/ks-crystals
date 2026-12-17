import ThermalCrystals.CompressionBessel
import ThermalCrystals.CompressionEigenbasis
import ThermalCrystals.CompressionTrace
import ThermalCrystals.CubeGaussianSum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import ThermalCrystals.SharedCountCalibratedExteriorMarginal
import ThermalCrystals.SharedCountCalibratedPoleCore

/-!
# The inside chart of the calibrated entropy chart

The inside basis of a region block is the eigenbasis of a compressed cube
resolvent.

## Abstract layer (namespace `ThermalCrystals.Compression`)

`K` is any Hilbert space (in the application: the antisymmetric inside space
of the representative block with `n` inside electrons), `V : K → H` an
isometry into an `n`-particle cube space `H` with a plane-wave Hilbert basis
`E` indexed by `CubeIndex n = (Fin n → Fin 2) × (Fin n → Fin 3 → ℤ)`, and the
cube resolvent weights `a p = 1 + 2 c |m|²` with `c = 2π²/Lc²`.

* `InsideBasis`: a countable Hilbert basis `ψ` of `K` with levels
  `level = (μ⁻¹ - 1)/2 ≥ 0`, its partition bound
  `Σ_k exp(-(β/2) level_k) ≤ z₁ⁿ`, `z₁ = 2(1 + 2Lc²/(βπ²))³`,
  and the compression inequality
  `Σ_k |⟪ψ_k, f⟫|² level_k ≤ Σ_p c|m_p|² |⟪E_p, V f⟫|²`.
* `InsideBasis.exists`: such a basis exists for every isometry.

## Chart layer (namespaces `PhysicalBoundary.InsideChart`, `PhysicalBoundary.CalibratedWindow`)

The chart basis is the antisymmetrized region basis `BlockAPI.chartBasis ψ η c'` of
`SharedCountCalibratedExteriorMarginal`, with `chartExt`, `chartLevel`, `chartCount`.

* `chart_partition`: the `partition` field, from the inside partition bounds.
* `GradientTransport`: the physical input of `kinetic` (cube transport of the gradients of
  the gated kets, and the count symmetry of the block maps). Open.
* `cubeLattice`, `cubeBasis`, `cube_momentum`, `cubeConst_sq`, `insideZ_cube`: the cube of
  side `2(2W+5) r` and the constant `Z A r = 2 (1 + 8 (2W+5)² r²/(β π²))³` (`calibratedZ`).
-/

noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Compression

/-- Spin and frequency labels of `n` particles in the cube. -/
abbrev CubeIndex (n : ℕ) := (Fin n → Fin 2) × (Fin n → Fin 3 → ℤ)

/-- Squared lattice norm of the frequency label. -/
def cubeSq {n : ℕ} (p : CubeIndex n) : ℝ := ∑ i, ∑ j, ((p.2 i j : ℤ) : ℝ)^2

theorem cubeSq_nonneg {n : ℕ} (p : CubeIndex n) : 0 ≤ cubeSq p := by
  unfold cubeSq; positivity

/-- The cube resolvent weight `1 + 2·(kinetic symbol)`, kinetic symbol `c |m|²`. -/
def cubeWeight (c : ℝ) {n : ℕ} (p : CubeIndex n) : ℝ := 1 + 2 * c * cubeSq p

/-- The one-particle partition constant of the inside chart: `2 (1 + 4/(β c))³`. -/
def insideZ (β c : ℝ) : ℝ := 2 * (1 + 2 / (β * c / 2))^3

/-- The level of a compression eigenvalue. -/
def compLevel (μ : ℝ) : ℝ := (μ⁻¹ - 1) / 2

section Abstract
variable {K H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **An inside compression basis.** A countable Hilbert basis of `K` with nonnegative
levels, the Gaussian partition bound and the compression (kinetic) inequality. -/
structure InsideBasis (n : ℕ) (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis (CubeIndex n) ℂ H)
    (β c : ℝ) where
  κ : Type
  countable : Countable κ
  ψ : HilbertBasis κ ℂ K
  level : κ → ℝ
  level_nonneg : ∀ k, 0 ≤ level k
  partition : (∑' k, ENNReal.ofReal (Real.exp (-(β/2) * level k))) ≤
    ENNReal.ofReal ((insideZ β c)^n)
  bessel : ∀ f : K, (∑' k, ENNReal.ofReal (‖inner ℂ (ψ k) f‖^2 * level k)) ≤
    ∑' p, ENNReal.ofReal (c * cubeSq p * ‖inner ℂ (E p) (V f)‖^2)

variable {n : ℕ}

theorem cubeWeight_one_le {c : ℝ} (hc : 0 ≤ c) (p : CubeIndex n) : 1 ≤ cubeWeight c p := by
  have := cubeSq_nonneg p
  unfold cubeWeight; nlinarith

theorem cubeWeight_fin {c : ℝ} (hc : 0 < c) (C : ℝ) : {p : CubeIndex n | cubeWeight c p ≤ C}.Finite := by
  refine (config_sublevel_finite n ((C - 1) / (2 * c))).subset fun p hp => ?_
  simp only [mem_ofPred_eq, cubeWeight] at hp ⊢
  rw [le_div_iff₀ (by positivity)]
  change cubeSq p * (2 * c) ≤ C - 1
  nlinarith

/-- The partition profile `F μ = exp(-(β/4)(μ⁻¹ - 1))` for `μ > 0`, `0` otherwise. -/
def partProfile (β : ℝ) (μ : ℝ) : ℝ := Real.exp (β/4) * expNegInvGlue (4 * μ / β)

theorem partProfile_monotone {β : ℝ} (hβ : 0 < β) : Monotone (partProfile β) := by
  intro x y hxy
  unfold partProfile
  gcongr
  exact expNegInvGlue.monotone (by gcongr)

theorem partProfile_continuous (β : ℝ) : Continuous (partProfile β) := by
  unfold partProfile
  exact continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop))

theorem partProfile_nonpos {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : x ≤ 0) : partProfile β x = 0 := by
  unfold partProfile
  rw [expNegInvGlue.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le

theorem partProfile_pos {β : ℝ} (hβ : 0 < β) {μ : ℝ} (hμ : 0 < μ) :
    partProfile β μ = Real.exp (-(β/2) * compLevel μ) := by
  unfold partProfile expNegInvGlue compLevel
  rw [if_neg (not_le.mpr (by positivity)), ← Real.exp_add]
  congr 1
  field_simp
  ring

theorem partProfile_weight {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (p : CubeIndex n) :
    partProfile β (cubeWeight c p)⁻¹ = Real.exp (-(β * c / 2) * cubeSq p) := by
  have h1 := cubeWeight_one_le hc p
  rw [partProfile_pos hβ (inv_pos.mpr (by linarith))]
  unfold compLevel cubeWeight
  rw [inv_inv]
  congr 1
  ring

/-- A set all of whose finite subsets have bounded cardinality is finite. -/
theorem finite_of_card_le {α : Type*} {s : Set α} (m : ℕ)
    (h : ∀ T : Finset α, (↑T ⊆ s) → T.card ≤ m) : s.Finite := by
  by_contra hs
  obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hs (m+1)
  have := h T hT
  omega

/-- **Existence of the inside compression basis.** -/
theorem InsideBasis.exists (V : K →ₗᵢ[ℂ] H) (E : HilbertBasis (CubeIndex n) ℂ H)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) : Nonempty (InsideBasis n V E β c) := by
  obtain ⟨κ, φ, μ, hμ, hBd, hBo⟩ := compression_eigenbasis V E (cubeWeight c)
    (cubeWeight_one_le hc.le) (cubeWeight_fin hc)
  -- countability from the counting comparison
  have finS (m : ℕ) : {k | (1:ℝ)/(m+1) < μ k}.Finite := by
    set s : ℝ := 1/(m+1)
    have hs : 0 < s := by positivity
    have hfin : {p : CubeIndex n | s < (cubeWeight c p)⁻¹}.Finite := by
      refine (cubeWeight_fin hc s⁻¹).subset fun p hp => ?_
      simp only [mem_ofPred_eq] at hp ⊢
      have h1 := cubeWeight_one_le hc.le p
      rw [lt_inv_comm₀ hs (by linarith)] at hp
      exact hp.le
    refine finite_of_card_le hfin.toFinset.card fun T hT => ?_
    have h := compression_count_le V E (cubeWeight c) (fun p => by linarith [cubeWeight_one_le hc.le p])
      φ μ hBd hBo s hs.le T (fun k hk => hT hk)
    rw [Set.Finite.encard_eq_coe_toFinset_card hfin] at h
    exact_mod_cast h
  have cnt : Countable κ := by
    have hU : (Set.univ : Set κ) = ⋃ m : ℕ, {k | (1:ℝ)/(m+1) < μ k} := by
      ext k
      simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hμ k).1
      exact ⟨m, hm⟩
    have : (Set.univ : Set κ).Countable := by
      rw [hU]; exact Set.countable_iUnion fun m => (finS m).countable
    exact Set.countable_univ_iff.mp this
  refine ⟨⟨κ, cnt, φ, fun k => compLevel (μ k), ?_, ?_, ?_⟩⟩
  · intro k
    unfold compLevel
    have h1 : 1 ≤ (μ k)⁻¹ := one_le_inv₀ (hμ k).1 |>.mpr (hμ k).2
    linarith
  · have tr := compression_trace_le V E (cubeWeight c) (cubeWeight_one_le hc.le)
      φ μ (fun k => (hμ k).1) hBd hBo (partProfile β) (partProfile_monotone hβ)
      (partProfile_continuous β) (fun x hx => partProfile_nonpos hβ hx)
    simp only [partProfile_pos hβ (hμ _).1, partProfile_weight hβ hc.le] at tr
    refine tr.trans ?_
    have g := gauss_config_tsum_le (c := β * c / 2) (by positivity) n
    refine le_of_eq_of_le ?_ g
    · rfl
  · intro f
    have b := compression_bessel_sub V E (cubeWeight c) (cubeWeight_one_le hc.le) φ μ hμ hBd hBo f
    have e1 : ∀ k, ENNReal.ofReal (‖inner ℂ (φ k) f‖ ^ 2 * ((μ k)⁻¹ - 1)) =
        2 * ENNReal.ofReal (‖inner ℂ (φ k) f‖^2 * compLevel (μ k)) := by
      intro k
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; unfold compLevel; ring
    have e2 : ∀ p, ENNReal.ofReal ((cubeWeight c p - 1) * ‖inner ℂ (E p) (V f)‖ ^ 2) =
        2 * ENNReal.ofReal (c * cubeSq p * ‖inner ℂ (E p) (V f)‖^2) := by
      intro p
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; unfold cubeWeight; ring
    simp only [e1, e2, ENNReal.tsum_mul_left] at b
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp b

end Abstract

/-! ### Parseval in `ℝ≥0∞` -/

theorem hilbertBasis_parseval {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (x : E) : HasSum (fun i => ‖inner ℂ (b i) x‖^2) (‖x‖^2) := by
  have h := b.hasSum_inner_mul_inner x x
  rw [← Complex.hasSum_ofReal]
  convert h using 1
  · funext i
    rw [← inner_conj_symm x (b i), Complex.conj_mul']
    push_cast; ring_nf
  · rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

theorem hilbertBasis_parseval_ennreal {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (x : E) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) x‖^2)) = ENNReal.ofReal (‖x‖^2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hilbertBasis_parseval b x).summable,
    (hilbertBasis_parseval b x).tsum_eq]

theorem orthonormal_bessel_ennreal {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (x : E) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (v i) x‖^2)) ≤ ENNReal.ofReal (‖x‖^2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hv.inner_products_summable x)]
  exact ENNReal.ofReal_le_ofReal (hv.tsum_inner_products_le x)

theorem tsum_sum_sum_comm {α : Type*} {n : ℕ} (f : α → Fin n → Fin 3 → ℝ≥0∞) :
    (∑' a, ∑ i, ∑ j, f a i j) = ∑ i, ∑ j, ∑' a, f a i j := by
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

/-! ### The tensor layer: partial coefficients and the block compression inequality -/

section Tensor
variable {K Y P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
variable (tens : K →ₗ[ℂ] Y →ₗ[ℂ] P)
  (inner_tens : ∀ a b a' b', inner ℂ (tens a b) (tens a' b') = inner ℂ a a' * inner ℂ b b')

include inner_tens in
theorem norm_tens (a : K) (b : Y) : ‖tens a b‖ = ‖a‖ * ‖b‖ := by
  have h := inner_tens a b a b
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖tens a b‖^2 = (‖a‖ * ‖b‖)^2 := by
    rw [mul_pow]; exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h'

/-- The partial coefficient `G_y ∈ K` of `G` against the exterior vector `y`:
`⟪ψ, G_y⟫ = ⟪ψ ⊗ y, G⟫` for all `ψ ∈ K` (Riesz). -/
def partialCoeff (G : P) (y : Y) : K :=
  (InnerProductSpace.toDual ℂ K).symm
    (LinearMap.mkContinuous ((innerₛₗ ℂ G).comp (tens.flip y)) (‖G‖ * ‖y‖) (fun ψ => by
      change ‖inner ℂ G (tens ψ y)‖ ≤ _
      refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [norm_tens tens inner_tens]; ring))

theorem inner_partialCoeff (G : P) (y : Y) (ψ : K) :
    inner ℂ ψ (partialCoeff tens inner_tens G y) = inner ℂ (tens ψ y) G := by
  rw [← inner_conj_symm, partialCoeff, InnerProductSpace.toDual_symm_apply]
  change conj (inner ℂ G (tens ψ y)) = _
  rw [inner_conj_symm]

include inner_tens in
theorem orthonormal_tens {κ ε : Type*} {ψ : κ → K} (hψ : Orthonormal ℂ ψ) {η : ε → Y}
    (hη : Orthonormal ℂ η) : Orthonormal ℂ (fun q : κ × ε => tens (ψ q.1) (η q.2)) := by
  classical
  rw [orthonormal_iff_ite] at hψ hη ⊢
  rintro ⟨k, e⟩ ⟨k', e'⟩
  simp only [inner_tens, hψ, hη, Prod.mk.injEq]
  by_cases hk : k = k' <;> by_cases he : e = e' <;> simp [hk, he]

/-- **Partial Bessel inequality.** -/
theorem tsum_partialCoeff_le {κ ε : Type*} (ψ : HilbertBasis κ ℂ K) {η : ε → Y}
    (hη : Orthonormal ℂ η) (G : P) :
    (∑' e, ENNReal.ofReal (‖partialCoeff tens inner_tens G (η e)‖^2)) ≤ ENNReal.ofReal (‖G‖^2) := by
  simp_rw [← hilbertBasis_parseval_ennreal ψ, inner_partialCoeff]
  have h := orthonormal_bessel_ennreal (orthonormal_tens tens inner_tens ψ.orthonormal hη) G
  rw [ENNReal.tsum_prod'] at h
  rw [ENNReal.tsum_comm]
  exact h

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n : ℕ} {V : K →ₗᵢ[ℂ] H} {E : HilbertBasis (CubeIndex n) ℂ H} {β c : ℝ}

/-- **Block compression inequality.** In the product basis `ψ ⊗ η` of a block, the
level-weighted coefficients of `G` are bounded by the cube kinetic form of the partial
coefficients. -/
theorem InsideBasis.block_bessel (ib : InsideBasis n V E β c) {ε : Type*} (η : ε → Y) (G : P) :
    (∑' q : ib.κ × ε, ENNReal.ofReal (‖inner ℂ (tens (ib.ψ q.1) (η q.2)) G‖^2 * ib.level q.1)) ≤
      ∑' e, ∑' p, ENNReal.ofReal (c * cubeSq p *
        ‖inner ℂ (E p) (V (partialCoeff tens inner_tens G (η e)))‖^2) := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun e => ?_
  simp_rw [← inner_partialCoeff tens inner_tens]
  exact ib.bessel _

end Tensor

end ThermalCrystals.Compression

/-! ## The chart layer: the `partition` and `kinetic` fields -/

namespace ThermalCrystals.PhysicalBoundary
namespace InsideChart
open ExteriorMarginal Compression

section Fields
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Inside levels of the chart index: `level_{n,k}` on `(n,k,e)`, `0` on the complement. -/
def chartLevel {κ ε : ι → Type} {ρ : Type} (level : ∀ n, κ n → ℝ) :
    (Σ n, κ n × ε n) ⊕ ρ → ℝ :=
  Sum.elim (fun q => level q.1 q.2.1) 0

/-- Inside counts of the chart index: `cnt n` on `(n,k,e)`, `0` on the complement. -/
def chartCount {κ ε : ι → Type} {ρ : Type} (cnt : ι → ℕ) : (Σ n, κ n × ε n) ⊕ ρ → ℕ :=
  Sum.elim (fun q => cnt q.1) 0

theorem chartLevel_nonneg {κ ε : ι → Type} {ρ : Type} {level : ∀ n, κ n → ℝ}
    (h : ∀ n k, 0 ≤ level n k) (q : (Σ n, κ n × ε n) ⊕ ρ) : 0 ≤ chartLevel level q := by
  rcases q with q | j
  · exact h _ _
  · exact le_rfl

/-- **The `partition` field.** Over the fibre `(n, e)` the sum is the inside partition sum of
count `n` divided by `zⁿ`; over a complement index it is the single term `1`. -/
theorem chart_partition {κ ε : ι → Type} {ρ : Type} (cnt : ι → ℕ) (level : ∀ n, κ n → ℝ)
    {β z z₁ : ℝ} (hz₁ : 0 < z₁) (hz : z₁ ≤ z)
    (hpart : ∀ n, (∑' k, ENNReal.ofReal (Real.exp (-(β/2) * level n k))) ≤
      ENNReal.ofReal (z₁^(cnt n))) :
    ∀ x : (Σ n, ε n) ⊕ ρ, (∑' k : {k : (Σ n, κ n × ε n) ⊕ ρ // chartExt k = x},
      ENNReal.ofReal (Real.exp (-(β/2) * chartLevel level k.1) / z^(chartCount cnt k.1))) ≤ 1 := by
  have hz0 : 0 < z := hz₁.trans_le hz
  rintro (⟨n, e⟩ | j)
  · rw [← (fibreEquiv (κ := κ) (ρ := ρ) n e).tsum_eq]
    simp only [fibreEquiv_apply, chartLevel, chartCount, Sum.elim_inl]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [ENNReal.tsum_mul_right]
    calc (∑' k, ENNReal.ofReal (Real.exp (-(β/2) * level n k))) * ENNReal.ofReal ((z^(cnt n))⁻¹)
        ≤ ENNReal.ofReal (z₁^(cnt n)) * ENNReal.ofReal ((z^(cnt n))⁻¹) := by gcongr; exact hpart n
      _ = ENNReal.ofReal (z₁^(cnt n) * (z^(cnt n))⁻¹) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal 1 := by
          apply ENNReal.ofReal_le_ofReal
          rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ (pow_le_pow_left₀ hz₁.le hz _) (by positivity)
      _ = 1 := ENNReal.ofReal_one
  · rw [tsum_eq_single ⟨Sum.inr j, rfl⟩]
    · simp [chartLevel, chartCount]
    · intro k hk
      exact absurd (Subtype.ext (fibre_inr j k)) hk

theorem ofReal_tsum_le {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∑' a, f a) ≤ ∑' a, ENNReal.ofReal (f a) := by
  by_cases h : Summable f
  · rw [ENNReal.ofReal_tsum_of_nonneg hf h]
  · rw [tsum_eq_zero_of_not_summable h, ENNReal.ofReal_zero]; exact zero_le

end Fields

end InsideChart

namespace CalibratedWindow
open ExteriorMarginal Compression InsideChart
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

/-- The localized kinetic energy of the gated ket of level `m` (its term in
`CountWindow.insideKinetic`). -/
def ketKinetic (m : ℕ) : ℝ :=
  (1/2:ℝ) * ∑ i : Fin w.D.N, ∑ j : Fin 3,
    ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
      ‖(sectorGradient w.D.S (w.gatedKet m) i j : SectorConfig w.D.N → ℂ) x‖^2
        ∂fermionConfigMeasure w.D.S w.D.N

section Transport
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Hin Hout P : ι → Type}
  [∀ n, NormedAddCommGroup (Hin n)] [∀ n, InnerProductSpace ℂ (Hin n)] [∀ n, CompleteSpace (Hin n)]
  [∀ n, NormedAddCommGroup (Hout n)] [∀ n, InnerProductSpace ℂ (Hout n)] [∀ n, CompleteSpace (Hout n)]
  [∀ n, NormedAddCommGroup (P n)] [∀ n, InnerProductSpace ℂ (P n)]
  {Hc : ι → Type} [∀ n, NormedAddCommGroup (Hc n)] [∀ n, InnerProductSpace ℂ (Hc n)]
  [∀ n, CompleteSpace (Hc n)]

/-- **Gradient transport into the cube (the physical input of `kinetic`).** For every inside
count `n` the inside labels of the representative block are `lab n : Fin (cnt n) → Fin N`,
and
* `coeff`: against the compressed cube plane waves `V† E_p` (tensored with any exterior
  vector), the block image of the gradient of a gated ket in an inside label is `i k_p`
  times the block image of the ket (the gated kets vanish on the collar
  shell, translations commute with the transport, differentiate the cube phase);
* `count`: the block images of the inside gradients carry at most the localized gradient
  mass (with `R n = √C(N,n) · blockRestrict_{J_n}`, the permutation symmetry of the
  antisymmetric gated kets turns `C(N,n) ∫_{block J_n}` into `∫_{n labels inside}`). -/
structure GradientTransport (api : BlockAPI (FermionSpace w.D.S w.D.N) Hin Hout P) (cnt : ι → ℕ)
    (V : ∀ n, Hin n →ₗᵢ[ℂ] Hc n) (E : ∀ n, HilbertBasis (CubeIndex (cnt n)) ℂ (Hc n))
    (k : ∀ n, CubeIndex (cnt n) → Fin (cnt n) → Fin 3 → ℝ) where
  lab : ∀ n, Fin (cnt n) → Fin w.D.N
  coeff : ∀ n (m : ℕ) i j p (y : Hout n),
    inner ℂ (api.tens n (((V n).toContinuousLinearMap).adjoint (E n p)) y)
      (api.R n (sectorGradient w.D.S (w.gatedKet m) (lab n i) j)) =
      (Complex.I * (k n p i j : ℂ)) *
        inner ℂ (api.tens n (((V n).toContinuousLinearMap).adjoint (E n p)) y) (api.R n (w.gatedKet m))
  count : ∀ m : ℕ, ∑ n, ∑ i, ∑ j, ‖api.R n (sectorGradient w.D.S (w.gatedKet m) (lab n i) j)‖^2 ≤
    ∑ i : Fin w.D.N, ∑ j : Fin 3,
      ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
        ‖(sectorGradient w.D.S (w.gatedKet m) i j : SectorConfig w.D.N → ℂ) x‖^2
          ∂fermionConfigMeasure w.D.S w.D.N

theorem gatedKet_mem_fermion (m : ℕ) : w.gatedKet m ∈ FermionSpace w.D.S w.D.N :=
  SpinTrace.space_le_fermion _ _ (w.D.B.radialGatedKet_member w.D.gate
    w.D.gate.continuous.measurable w.D.gate_le w.gate_perm m)

end Transport

end CalibratedWindow

/-! ### The cube: lattice, plane-wave basis, momenta and the partition constant -/

namespace InsideChart
open Compression

/-- The cubic lattice of side `Lc`. -/
def cubeLattice (Lc : ℝ) (hL : 0 < Lc) : Lattice :=
  ⟨Lc • 1, by rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hL.ne'⟩

/-- The cube side of the calibrated chart, `Lc = 2(2W+5) r`. -/
def cubeSide (W r : ℝ) : ℝ := 2 * (2*W+5) * r

/-- The partition constant per inside particle of the calibrated chart. It depends only on
`β`, `W` and `r`. -/
def calibratedZ (W β : ℝ) (_A r : ℝ) : ℝ := 2 * (1 + 8 * (2*W+5)^2 * r^2 / (β * Real.pi^2))^3

/-- The cube kinetic constant `c = 2π²/Lc²`. -/
def cubeConst (Lc : ℝ) : ℝ := 2 * Real.pi^2 / Lc^2

theorem insideZ_cube {W β r : ℝ} (hβ : 0 < β) (A : ℝ) :
    insideZ β (cubeConst (cubeSide W r)) = calibratedZ W β A r := by
  unfold insideZ cubeConst cubeSide calibratedZ
  congr 2
  have : 0 < Real.pi := Real.pi_pos
  field_simp
  ring

/-- The plane-wave Hilbert basis of `n`-particle space–spin `L²` of a lattice (the private
`sectorBasis` of `SectorKinetic`, rebuilt from `sectorCoeff_mode` and `sector_parseval`). -/
def cubeBasis (S : Lattice) (n : ℕ) : HilbertBasis (CubeIndex n) ℂ (SpaceSpinL2 S n) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun p : CubeIndex n => sectorMode S p.1 p.2) (by
      classical
      rw [orthonormal_iff_ite]
      rintro ⟨s, m⟩ ⟨t, m'⟩
      have h := sectorCoeff_mode S s t m m'
      unfold sectorCoeff at h
      rw [h]
      by_cases hs : s = t <;> by_cases hm : m = m' <;> simp [hs, hm])
    (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_orthogonal'] at hx
      have h0 : ∀ s m, sectorCoeff S x s m = 0 := fun s m => by
        have := hx (sectorMode S s m) (Submodule.subset_span ⟨(s, m), rfl⟩)
        rw [sectorCoeff, ← inner_conj_symm, this, map_zero]
      have hp := sector_parseval S x x
      simp only [h0, map_zero, mul_zero] at hp
      exact inner_self_eq_zero.mp (hasSum_zero.unique hp).symm)

theorem cubeBasis_apply (S : Lattice) (n : ℕ) (p : CubeIndex n) :
    cubeBasis S n p = sectorMode S p.1 p.2 := by
  unfold cubeBasis; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem cube_inv {Lc : ℝ} (hL : 0 < Lc) :
    (Lc • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = Lc⁻¹ • 1 :=
  Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ hL.ne', one_smul])

/-- The cube momenta are `2π m / Lc`. -/
theorem cube_momentum {Lc : ℝ} (hL : 0 < Lc) (m : Fin 3 → ℤ) (j : Fin 3) :
    (cubeLattice Lc hL).momentum 0 m j = 2 * Real.pi * (m j : ℝ) / Lc := by
  simp only [Lattice.momentum, cubeLattice, cube_inv hL, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul]
  ring

/-- The cube momentum of label `i`, axis `j` of a cube index. -/
def cubeMomentum {Lc : ℝ} (hL : 0 < Lc) {n : ℕ} (p : CubeIndex n) (i : Fin n) (j : Fin 3) : ℝ :=
  (cubeLattice Lc hL).momentum 0 (p.2 i) j

theorem cubeConst_sq {Lc : ℝ} (hL : 0 < Lc) {n : ℕ} (p : CubeIndex n) :
    cubeConst Lc * cubeSq p = (1/2) * ∑ i, ∑ j, (cubeMomentum hL p i j)^2 := by
  simp only [cubeMomentum, cube_momentum hL, cubeConst, cubeSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem insideZ_pos {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) : 0 < insideZ β c := by
  unfold insideZ; positivity

end InsideChart

namespace CalibratedWindow
open ExteriorMarginal Compression InsideChart
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

theorem cubeSide_pos : 0 < cubeSide W w.D.r := by
  have := d.hW; have := w.D.hr; unfold cubeSide; positivity

section Inside
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Hin Hout P : ι → Type}
  [∀ n, NormedAddCommGroup (Hin n)] [∀ n, InnerProductSpace ℂ (Hin n)] [∀ n, CompleteSpace (Hin n)]
  [∀ n, NormedAddCommGroup (Hout n)] [∀ n, InnerProductSpace ℂ (Hout n)] [∀ n, CompleteSpace (Hout n)]
  [∀ n, NormedAddCommGroup (P n)] [∀ n, InnerProductSpace ℂ (P n)]

/-- The cube of the calibrated chart: side `2(2W+5) r`. -/
abbrev cube : Lattice := cubeLattice (cubeSide W w.D.r) w.cubeSide_pos

end Inside
end CalibratedWindow
end ThermalCrystals.PhysicalBoundary
