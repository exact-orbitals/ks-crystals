module

public import ThermalCrystals.Ground.ModeSlice
public import ThermalCrystals.Ground.RetainedFirstTagSource
public import ThermalCrystals.Ground.ChartColumnSphereIntegrable

/-! # The source of the first tag as a finite sum of modes

On almost every sphere of the first tag the source of the mode `(d, a)`, paired with a test, is a
finite sum of modes of degree at most `q + 2` with powers of `r = ‖X‖`, up to an error `O(r ^ 5)`
that is uniform in all large cells (`firstTag_expansion`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ComplexConjugate
namespace ThermalCrystals.Ground
open Interacting Transport GroundCell LiftRegularity AxisBootstrap

attribute [local instance] InnerProductSpace.complexToReal

section Sphere

/-- A function with bounded coefficients below the degree `m` and a small part of degree at least
`m` is bounded on the sphere. -/
theorem exists_sphere_bound (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {G : Phys → K} {r A B : ℝ}, 0 < r → r ≤ 1 → 0 ≤ A → 0 ≤ B →
    (∀ e < m, ∀ i : Fin (2 * e + 1), ‖(r⁻¹ ^ e : ℝ) • angCoeff ⟨e, i⟩ G r‖ ≤ A) →
    (∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      ‖G (r • (ω : Phys)) - ∑ e ∈ Finset.range m, partialWave e G (r • (ω : Phys))‖ ≤ B * r ^ m) →
    ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, ‖G (r • (ω : Phys))‖ ≤ B + D * A := by
  choose Y hY using exists_bound_Yk
  refine ⟨∑ e ∈ Finset.range m, ∑ i : Fin (2 * e + 1), |Y ⟨e, i⟩|, Finset.sum_nonneg fun e _ =>
    Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  intro K _ _ G r A B hr hr1 hA hB coeff tail
  filter_upwards [tail] with ω hω
  have wave : ‖∑ e ∈ Finset.range m, partialWave e G (r • (ω : Phys))‖ ≤
      (∑ e ∈ Finset.range m, ∑ i : Fin (2 * e + 1), |Y ⟨e, i⟩|) * A := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun e he => ?_
    rw [partialWave_smul_sphere e G hr, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    have small := coeff e (Finset.mem_range.mp he) i
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_pow] at small
    have low : ‖angCoeff ⟨e, i⟩ G r‖ ≤ r ^ e * A := by
      rwa [inv_mul_le_iff₀ (by positivity)] at small
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((hY _ ω).trans (le_abs_self _))
      (low.trans (mul_le_of_le_one_left hA (pow_le_one₀ hr.le hr1)))
      (norm_nonneg _) (abs_nonneg _)
  calc ‖G (r • (ω : Phys))‖
      = ‖(G (r • (ω : Phys)) - ∑ e ∈ Finset.range m, partialWave e G (r • (ω : Phys))) +
          ∑ e ∈ Finset.range m, partialWave e G (r • (ω : Phys))‖ := by rw [sub_add_cancel]
    _ ≤ B + _ := (norm_add_le _ _).trans
      (add_le_add (hω.trans (mul_le_of_le_one_right hB (pow_le_one₀ hr.le hr1))) wave)

/-- A real linear map commutes with the partial waves. -/
theorem partialWave_map {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (A : H →L[ℝ] V) {u : Phys → H} {r : ℝ} (hr : 0 < r)
    (hu : Integrable (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) sphMeasure) (e : ℕ)
    (ω : sphere (0 : Phys) 1) :
    partialWave e (fun x => A (u x)) (r • (ω : Phys)) = A (partialWave e u (r • (ω : Phys))) := by
  rw [partialWave_smul_sphere e _ hr, partialWave_smul_sphere e _ hr, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [angCoeff_map A hu, map_smul]

/-- The pairing of a projected product with a vector. -/
theorem inner_angCoeff_apply {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {B : Phys → K →L[ℂ] K} {u : Phys → K} {r : ℝ}
    (hB : Continuous fun ω : sphere (0 : Phys) 1 => B (r • (ω : Phys)))
    (hu : Integrable (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) sphMeasure)
    (k : SphIdx) (θ : K) :
    inner ℂ θ (angCoeff k (fun x => B x (u x)) r) =
      ∫ ω : sphere (0 : Phys) 1, (Yk k ω : ℂ) *
        inner ℂ θ (B (r • (ω : Phys)) (u (r • (ω : Phys)))) ∂sphMeasure := by
  have int := integrable_Yk_smul k (integrable_sphere_apply hB hu)
  rw [angCoeff, ← integral_inner int θ]
  exact integral_congr_ae (ae_of_all _ fun ω => inner_ofReal_smul_right θ _ _)

end Sphere

/-- A bounded symbol does not see the mask against a vector that the mask fixes. -/
theorem inner_symbol_mask {Λ : Lattice} {l : ℕ} {hl : 1 ≤ l} {n : ℕ} {f : TwoColumnIndex n → ℝ}
    (hf : BddSymbol f) (g : SmoothMultiplier.Rep n) {θ : ColumnSpace' (Λ.supercell l hl) n}
    (hθ : symbolMult (Λ.supercell l hl) g θ = θ) (v : ColumnSpace' (Λ.supercell l hl) n) :
    let S := Λ.supercell l hl
    inner ℂ θ (spectatorMul' S n f v) =
      inner ℂ θ (spectatorMul' S n f (symbolMult S g v)) := by
  intro S
  have comm : symbolMult S g (spectatorMul' S n f v) = spectatorMul' S n f (symbolMult S g v) := by
    refine Lp.ext ?_
    filter_upwards [symbolMult_ae g (spectatorMul' S n f v), hf.coe (S := S) v,
      hf.coe (S := S) (symbolMult S g v), symbolMult_ae g v] with p h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    ring
  rw [← comm, ← symbolMult_symm, hθ]

namespace RetainedSequence.RetainedChart

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

theorem gauge_nonneg (e : ℕ) (r : ℝ) (y : Phys) : 0 ≤ P.gauge e r y := Real.exp_nonneg _

theorem gauge_le_one (e : ℕ) {r : ℝ} (hr : 0 ≤ r) (y : Phys) : P.gauge e r y ≤ 1 := by
  refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (mul_nonneg ?_ hr)
    (mul_nonneg (centreCharge_nonneg _ _) (norm_nonneg _))))
  exact div_nonneg (centreCharge_nonneg _ _) (by positivity)

/-- The masked column on almost every sphere of the first tag. -/
theorem maskedColumn_sphere : ∃ ρ > (0 : ℝ), ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ d,
    ∀ᵐ z ∂(volume : Measure (Chart d)), ‖z.1‖ < ρ → ‖z.2‖ < ρ → 0 < ‖z.1‖ ∧
      Integrable (fun ω : sphere (0 : Phys) 1 => (U.seq.ensemble (P.index n)).twoHoleChartColumn
        (U.two (P.index n)) c U.nucleus (‖z.1‖ • (ω : Phys), z.2)) sphMeasure ∧
      Integrable (fun ω : sphere (0 : Phys) 1 => P.maskedColumn n (‖z.1‖ • (ω : Phys), z.2))
        sphMeasure ∧
      (∀ e < U.q + 3, ∀ i : Fin (2 * e + 1),
        (‖z.1‖⁻¹ ^ e : ℝ) • angCoeff ⟨e, i⟩ (fun x => P.maskedColumn n (x, z.2)) ‖z.1‖ =
          P.gauge e ‖z.1‖ z.2 •
            P.toModeChart.modeValue n e i (EuclideanSpace.single 0 ‖z.1‖, z.2)) ∧
      (∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, ‖P.maskedColumn n (‖z.1‖ • (ω : Phys), z.2) -
        ∑ e ∈ Finset.range (U.q + 3), partialWave e (fun x => P.maskedColumn n (x, z.2))
          (‖z.1‖ • (ω : Phys))‖ ≤ B * ‖z.1‖ ^ (U.q + 3)) ∧
      ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
        ‖P.maskedColumn n (‖z.1‖ • (ω : Phys), z.2)‖ ≤ A := by
  obtain ⟨L, hL, N, geo⟩ := twoHole_lift_geometry Λ U.ne_centre P.r_pos P.width_pos
  obtain ⟨A, hA, modes⟩ := P.modeValue_bound
  obtain ⟨B, hB, tail⟩ := P.masked_tail
  obtain ⟨D, hD, sup⟩ := exists_sphere_bound (U.q + 3)
  have size := U.seq.size_tendsto.comp P.index_mono.tendsto_atTop
  refine ⟨min (min L 1) (P.r / 2), lt_min (lt_min hL one_pos) (half_pos P.r_pos), B + D * A, B,
    add_nonneg hB (mul_nonneg hD hA), hB, ?_⟩
  filter_upwards [size.eventually (eventually_ge_atTop N)] with n hn d
  have fit := (geo (U.seq.size (P.index n)) (U.seq.size_pos _) hn L le_rfl).1
  have coeff : ∀ᵐ z ∂(volume : Measure (Chart d)), ∀ e : Fin (U.q + 3), ∀ i : Fin (2 * e.1 + 1),
      ‖z.1‖ < P.r → ‖z.2‖ < P.r → symbolMult _ (P.mask n)
        ((U.seq.ensemble (P.index n)).twoHoleHarmonicCoeff (U.two (P.index n)) c U.nucleus e.1 i
          ‖z.1‖ z.2) = P.gauge e.1 ‖z.1‖ z.2 •
          P.toModeChart.modeValue n e.1 i (EuclideanSpace.single 0 ‖z.1‖, z.2) :=
    ae_all_iff.mpr fun e => ae_all_iff.mpr fun i =>
      P.masked_coefficient n (Nat.le_of_lt_succ e.2) i d
  filter_upwards [(U.seq.ensemble (P.index n)).ae_integrable_sphere_chartColumn (U.two (P.index n))
    c U.nucleus d fit, coeff, tail n d] with z hz hc ht h₁ h₂
  obtain ⟨⟨h₁L, h₁o⟩, h₁r⟩ := (lt_min_iff.mp h₁).imp_left lt_min_iff.mp
  obtain ⟨⟨h₂L, h₂o⟩, h₂r⟩ := (lt_min_iff.mp h₂).imp_left lt_min_iff.mp
  have half := half_le_self P.r_pos.le
  obtain ⟨pos, int⟩ := hz h₁L h₂L
  let T := symbolMult (U.cell (P.index n)) (P.mask n)
  have modes_eq (e : ℕ) (he : e < U.q + 3) (i : Fin (2 * e + 1)) :
      (‖z.1‖⁻¹ ^ e : ℝ) • angCoeff ⟨e, i⟩ (fun x => P.maskedColumn n (x, z.2)) ‖z.1‖ =
        P.gauge e ‖z.1‖ z.2 •
          P.toModeChart.modeValue n e i (EuclideanSpace.single 0 ‖z.1‖, z.2) := by
    rw [← hc ⟨e, he⟩ i (h₁r.trans_le half) (h₂r.trans_le half)]
    refine Eq.trans ?_ (map_smul T _ _).symm
    exact congrArg _ (angCoeff_map T int)
  have small : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      ‖P.maskedColumn n (‖z.1‖ • (ω : Phys), z.2) -
        ∑ e ∈ Finset.range (U.q + 3), partialWave e (fun x => P.maskedColumn n (x, z.2))
          (‖z.1‖ • (ω : Phys))‖ ≤ B * ‖z.1‖ ^ (U.q + 3) := by
    filter_upwards [ht pos (h₁r.trans_le half) h₂r] with ω hω
    refine le_of_eq_of_le (congrArg norm ?_) hω
    refine Eq.trans ?_ (map_sub T _ _).symm
    rw [map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun e _ => partialWave_map T pos int e ω)
  refine ⟨pos, int, T.integrable_comp int, modes_eq, small, ?_⟩
  refine sup (G := fun x => P.maskedColumn n (x, z.2)) pos h₁o.le hA hB (fun e he i => ?_) small
  refine (congrArg norm (modes_eq e he i)).le.trans ?_
  rw [norm_smul, Real.norm_of_nonneg (P.gauge_nonneg _ _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (P.gauge_le_one _ (norm_nonneg _) _)).trans
    (modes n e (Nat.le_of_lt_succ he) i _)

/-- The multiplier of the first tag on the spheres of the chart. -/
theorem multiplier_sphere : ∃ ρ > (0 : ℝ), ∀ᶠ n in atTop, ∀ (r : ℝ) (y : Phys), 0 < r → r < ρ →
    ‖y‖ < ρ → (∀ ω : sphere (0 : Phys) 1, BddSymbol ((U.seq.ensemble (P.index n)).firstTagSymbol
      (U.two (P.index n)) (P.green n) c U.nucleus P.width (r • (ω : Phys)) y)) ∧
    Continuous fun ω : sphere (0 : Phys) 1 => (U.seq.ensemble (P.index n)).twoHoleBMultiplier
      (U.two (P.index n)) (P.green n) c U.nucleus P.width (r • (ω : Phys)) y := by
  obtain ⟨a, ha, sep⟩ := exists_chartSeparated M c
  obtain ⟨L, hL, N, geo⟩ := twoHole_lift_geometry Λ U.ne_centre ha P.width_pos
  have size := U.seq.size_tendsto.comp P.index_mono.tendsto_atTop
  refine ⟨L, hL, ?_⟩
  filter_upwards [size.eventually (eventually_ge_atTop N)] with n hn r y hr hrL hy
  have info := geo (U.seq.size (P.index n)) (U.seq.size_pos _) hn L le_rfl
  obtain ⟨q₀, far⟩ := exists_far_config (reducePosition (U.cell (P.index n)) c)
    (U.spectatorCount (P.index n))
  refine (U.seq.ensemble (P.index n)).firstTagSymbol_sphere (U.two (P.index n)) (P.green n) c
    U.nucleus sep P.width_pos hr y (fun x hx => ?_) q₀ fun i => info.2.2.trans_eq (far i).symm
  have norm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
  exact info.2.1 x y (norm_pos_iff.mp (norm ▸ hr)) (norm.trans_lt hrL) hy

/-- The source of the first tag is a projection of the masked column under the multiplier. -/
theorem firstTagSource_eq (n d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) {z : Chart d}
    (int : Integrable (fun ω : sphere (0 : Phys) 1 =>
      (U.seq.ensemble (P.index n)).twoHoleChartColumn (U.two (P.index n)) c U.nucleus
        (‖z.1‖ • (ω : Phys), z.2)) sphMeasure)
    (symbol : ∀ ω : sphere (0 : Phys) 1, BddSymbol ((U.seq.ensemble (P.index n)).firstTagSymbol
      (U.two (P.index n)) (P.green n) c U.nucleus P.width (‖z.1‖ • (ω : Phys)) z.2))
    (cont : Continuous fun ω : sphere (0 : Phys) 1 =>
      (U.seq.ensemble (P.index n)).twoHoleBMultiplier (U.two (P.index n)) (P.green n) c U.nucleus
        P.width (‖z.1‖ • (ω : Phys)) z.2) :
    P.firstTagSource n d a τ z = -(((‖z.1‖⁻¹ ^ d : ℝ) : ℂ) * ∫ ω : sphere (0 : Phys) 1,
      (Yk ⟨d, a⟩ ω : ℂ) * inner ℂ (P.testColumn n τ)
        ((U.seq.ensemble (P.index n)).twoHoleBMultiplier (U.two (P.index n)) (P.green n) c U.nucleus
          P.width (‖z.1‖ • (ω : Phys)) z.2 (P.maskedColumn n (‖z.1‖ • (ω : Phys), z.2)))
        ∂sphMeasure) := by
  let E := U.seq.ensemble (P.index n)
  let F := E.twoHoleChartColumn (U.two (P.index n)) c U.nucleus
  let B := fun x => E.twoHoleBMultiplier (U.two (P.index n)) (P.green n) c U.nucleus P.width x z.2
  let θ := P.testColumn n τ
  let κ := twoHoleKappa (centreCharge M c) d
  let ζ := centreCharge M U.nucleus
  have gauged : angCoeff ⟨d, a⟩ (fun x => B x
      (E.twoHoleGaugedColumn (U.two (P.index n)) c U.nucleus ζ (x, z.2))) ‖z.1‖ =
      Real.exp (ζ * ‖z.2‖) • angCoeff ⟨d, a⟩ (fun x => B x (F (x, z.2))) ‖z.1‖ := by
    unfold angCoeff
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    refine (congrArg (Yk ⟨d, a⟩ ω • ·) (map_smul ((B _).restrictScalars ℝ) _ _)).trans ?_
    exact smul_comm _ _ _
  have pull (t : ℝ) (v : U.Column (P.index n)) : inner ℂ θ (t • v) = (t : ℂ) * inner ℂ θ v :=
    inner_ofReal_smul_right θ v t
  have source : E.twoHoleLiftedSource (U.two (P.index n)) (P.green n) c U.nucleus
      (centreCharge M c) ζ P.width d a z =
      (-(Real.exp (κ * ‖z.1‖) * (‖z.1‖⁻¹ ^ d)) * Real.exp (ζ * ‖z.2‖)) •
        angCoeff ⟨d, a⟩ (fun x => B x (F (x, z.2))) ‖z.1‖ :=
    (congrArg (-(Real.exp (κ * ‖z.1‖) * (‖z.1‖⁻¹ ^ d)) • ·) gauged).trans (smul_smul _ _ _)
  have mask : ∫ ω : sphere (0 : Phys) 1, (Yk ⟨d, a⟩ ω : ℂ) *
        inner ℂ θ (B (‖z.1‖ • (ω : Phys)) (F (‖z.1‖ • (ω : Phys), z.2))) ∂sphMeasure =
      ∫ ω : sphere (0 : Phys) 1, (Yk ⟨d, a⟩ ω : ℂ) *
        inner ℂ θ (B (‖z.1‖ • (ω : Phys)) (P.maskedColumn n (‖z.1‖ • (ω : Phys), z.2)))
          ∂sphMeasure :=
    integral_congr_ae (ae_of_all _ fun ω => congrArg ((Yk ⟨d, a⟩ ω : ℂ) * ·)
      (inner_symbol_mask (symbol ω) (P.mask n) (P.test_mask n τ) _))
  change P.gauge d ‖z.1‖ z.2 • inner ℂ θ _ = _
  rw [source, pull, inner_angCoeff_apply (u := fun x => F (x, z.2)) cont int, mask,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  have cancel : P.gauge d ‖z.1‖ z.2 * (Real.exp (κ * ‖z.1‖) * Real.exp (ζ * ‖z.2‖)) = 1 := by
    rw [gauge, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have factor : P.gauge d ‖z.1‖ z.2 *
      (-(Real.exp (κ * ‖z.1‖) * ‖z.1‖⁻¹ ^ d) * Real.exp (ζ * ‖z.2‖)) = -(‖z.1‖⁻¹ ^ d) := by
    linear_combination (-(‖z.1‖⁻¹ ^ d)) * cancel
  refine (congrArg (fun t : ℝ => (t : ℂ) * _) factor).trans ?_
  exact (congrArg (· * _) (Complex.ofReal_neg _)).trans (neg_mul _ _)

/-- A term of the expansion of the first-tag source: the mode of degree `e` and component `i` with
the term `w` of the multiplier. -/
def expansionTerm (n d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (w : U.Word) (e : ℕ)
    (i : Fin (2 * e + 1)) (z : Chart d) : ℂ :=
  (((Nat.factorial w.order : ℝ)⁻¹ * P.wordCoeff n w z.2 * harmonicMonomialCoupling d a w.directions e i *
    ‖z.1‖ ^ (w.order + e - d) : ℝ) : ℂ) * inner ℂ (P.testColumn n (w.test τ))
      (P.gauge e ‖z.1‖ z.2 • P.toModeChart.modeValue n e i (EuclideanSpace.single 0 ‖z.1‖, z.2))

/-- The source of the first tag is a finite sum of modes up to `O(‖X‖ ^ 5)`. -/
theorem firstTag_expansion : ∃ L > (0 : ℝ), L ≤ 1 ∧ ∀ d ≤ U.q, ∀ (a : Fin (2 * d + 1))
    (τ : TestIndex), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ᵐ z ∂(volume : Measure (Chart d)),
      ‖z.1‖ < L → ‖z.2‖ < L → ‖P.firstTagSource n d a τ z +
        ∑ w : U.Word, ∑ e ∈ Finset.range (U.q + 3), ∑ i : Fin (2 * e + 1),
          P.expansionTerm n d a τ w e i z‖ ≤ C * ‖z.1‖ ^ 5 := by
  obtain ⟨ρ, hρ, A, B, hA, hB, sphere⟩ := P.maskedColumn_sphere
  obtain ⟨σ, hσ, symbol⟩ := P.multiplier_sphere
  obtain ⟨L, hL, C, hC, expand⟩ := P.multiplier_expansion
  obtain ⟨D, hD, coeff⟩ := P.wordCoeff_bounded
  have sep : 0 < ‖U.separation‖ / 2 := half_pos (norm_pos_iff.mpr U.separation_ne_zero)
  refine ⟨min (min ρ σ) (min (min L 1) (‖U.separation‖ / 2)), lt_min (lt_min hρ hσ)
    (lt_min (lt_min hL one_pos) sep), ((min_le_right _ _).trans (min_le_left _ _)).trans
      (min_le_right _ _), fun d hd a τ => ?_⟩
  choose T hT test using P.testColumn_bound
  refine ⟨harmonicMass d a * (C * T τ * A) +
    ∑ w : U.Word, D * (monomialMass d a w.directions (U.q + 3) * B * T (w.test τ)), ?_, ?_⟩
  · refine add_nonneg (mul_nonneg (harmonicMass_nonneg _ _)
      (mul_nonneg (mul_nonneg hC (hT τ)) hA)) (Finset.sum_nonneg fun w _ => mul_nonneg hD
        (mul_nonneg (mul_nonneg (monomialMass_nonneg _ _ _ _) hB) (hT _)))
  filter_upwards [sphere, symbol, expand, coeff] with n hs hsym hex hco
  filter_upwards [hs d] with z hz h₁ h₂
  obtain ⟨h₁a, h₁b⟩ := lt_min_iff.mp h₁
  obtain ⟨h₂a, h₂b⟩ := lt_min_iff.mp h₂
  obtain ⟨⟨h₁L, h₁o⟩, _⟩ := (lt_min_iff.mp h₁b).imp_left lt_min_iff.mp
  obtain ⟨⟨h₂L, _⟩, h₂s⟩ := (lt_min_iff.mp h₂b).imp_left lt_min_iff.mp
  obtain ⟨pos, int, mint, modes, tail, bound⟩ :=
    hz (h₁a.trans_le (min_le_left _ _)) (h₂a.trans_le (min_le_left _ _))
  obtain ⟨bdd, cont⟩ := hsym ‖z.1‖ z.2 pos (h₁a.trans_le (min_le_right _ _))
    (h₂a.trans_le (min_le_right _ _))
  let θ := P.testColumn n τ
  have low (k : ℕ) (hk : 5 + k ≤ U.q + 5) :
      ‖z.1‖⁻¹ ^ k * ‖z.1‖ ^ (U.q + 5) ≤ ‖z.1‖ ^ 5 := by
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one pos.le h₁o.le (by omega)
  have projected := projected_multiplier (G := fun x => P.maskedColumn n (x, z.2)) pos h₁o.le hB
    (E := C * ‖z.1‖ ^ (U.q + 5) * ‖θ‖) (by positivity) mint (m := U.q + 3) (d := d) (p := 5)
    (by omega) tail bound a (fun ω => (U.seq.ensemble (P.index n)).twoHoleBMultiplier
      (U.two (P.index n)) (P.green n) c U.nucleus P.width (‖z.1‖ • (ω : Phys)) z.2) cont θ
    (fun w : U.Word => w.order) (fun w => w.directions)
    (fun w => (Nat.factorial w.order : ℝ)⁻¹ * P.wordCoeff n w z.2)
    (fun w => P.testColumn n (w.test τ)) (fun ω v => by
      have norm : ‖‖z.1‖ • (ω : Phys)‖ = ‖z.1‖ := by
        rw [norm_smul, norm_norm, norm_eq_of_mem_sphere ω, mul_one]
      have near := hex τ (‖z.1‖ • (ω : Phys)) z.2 (norm_pos_iff.mp (pos.trans_eq norm.symm))
        (norm.trans_lt h₁L) h₂L v
      rw [norm, ← mul_assoc] at near
      refine le_of_eq_of_le (congrArg (fun s => ‖_ - s‖) (Finset.sum_congr rfl fun w _ => ?_)) near
      rw [mul_right_comm])
  rw [P.firstTagSource_eq n d a τ int bdd cont, neg_add_eq_sub, norm_sub_rev]
  have terms : ∑ w : U.Word, ∑ e ∈ Finset.range (U.q + 3), ∑ i : Fin (2 * e + 1),
      P.expansionTerm n d a τ w e i z = ∑ w : U.Word, ∑ e ∈ Finset.range (U.q + 3),
        ∑ i : Fin (2 * e + 1), (((Nat.factorial w.order : ℝ)⁻¹ * P.wordCoeff n w z.2 *
          harmonicMonomialCoupling d a w.directions e i * ‖z.1‖ ^ (w.order + e - d) : ℝ) : ℂ) *
            inner ℂ (P.testColumn n (w.test τ)) ((‖z.1‖⁻¹ ^ e : ℝ) •
              angCoeff ⟨e, i⟩ (fun x => P.maskedColumn n (x, z.2)) ‖z.1‖) :=
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun e he => Finset.sum_congr rfl
      fun i _ => congrArg (fun v => _ * inner ℂ (P.testColumn n (w.test τ)) v)
        (modes e (Finset.mem_range.mp he) i).symm
  rw [terms]
  refine projected.trans ?_
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ (Finset.sum_le_sum fun w _ => ?_)
  · have mass := harmonicMass_nonneg d a
    calc ‖z.1‖⁻¹ ^ d * (harmonicMass d a * (C * ‖z.1‖ ^ (U.q + 5) * ‖θ‖ * A))
        = (‖z.1‖⁻¹ ^ d * ‖z.1‖ ^ (U.q + 5)) * (harmonicMass d a * (C * ‖θ‖ * A)) := by ring
      _ ≤ ‖z.1‖ ^ 5 * (harmonicMass d a * (C * T τ * A)) := by
        refine mul_le_mul (low d (by omega)) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (test τ n) hC) hA) mass
      _ = _ := mul_comm _ _
  · have mass := monomialMass_nonneg d a w.directions (U.q + 3)
    have weight : |(Nat.factorial w.order : ℝ)⁻¹ * P.wordCoeff n w z.2| ≤ D := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans (hco w _ h₂s)
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    rw [mul_assoc D]
    refine mul_le_mul weight ?_ (by positivity) hD
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (test _ n) (mul_nonneg mass hB)) (by positivity)

end RetainedSequence.RetainedChart
end ThermalCrystals.Ground
