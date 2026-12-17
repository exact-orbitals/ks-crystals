import ThermalCrystals.Ground.SlotChartEquation
import ThermalCrystals.Ground.SlotHarmonicInterface
import ThermalCrystals.Ground.SlotBallMass
import ThermalCrystals.Ground.SlotFormPair
import ThermalCrystals.Ground.SlotSupermean

/-!
# the pairing bound for the Laplacian slot

For a ground cell `E`, a chart-separated centre `c`, the chart column `F(x) = F_E(c + x)` and
smooth tests `φ, h` supported in `B_ρ(0)`:

* `scaled_pairing_bound` (B8): the same bound for the scaled column `F*` at radius `r`, tests
  supported in `B_B(0)`, both slots.

Both are also stated with the positive form Cauchy–Schwarz bound (B3) and the off-diagonal
bound (B5) as hypotheses (`pairing_laplacian_bound_of_inputs`,
`scaled_pairing_bound_of_inputs`); the unconditional versions instantiate them with
`form_pair_bound` and `offDiagonal_form`.

Route of B7. The weak tagged equation (`chart_weak_equation`) gives `∫ Δφ F = 2 ∫ φ 𝒱F`. Split
`𝒱F = (𝒱 + Z/|x|) F - (Z/|x|) F`. For the first part, the pairing with `∫ h F` is computed slot by
slot, `⟪∫ h F, ∫ φ T⟫ = ∫_z conj h(z) ∫_x φ(x) ⟪F(z), T(x)⟫`, with no product measure. B3 at the
receiver `c + x` with `v = F(z)` (in the form domain at every receiver) bounds the inner pairing
by `√W_{c+x}[F(z)] √W(c+x) + K √C(c+z) √C(c+x)`; `√a √b ≤ (a + b)/2` and B5 bound the
double integral of the first term by `(C₀ + |B_1|) ρ³ ∫ W / 2`, and Cauchy–Schwarz on the ball
bounds the count term by `K |B_ρ| ∫ C`. The integrability of `x ↦ W_{c+x}[F(z)]` on the ball,
for almost every `z`, comes from Prop SH (`supermean_greenSmear`) with a smooth smear bounded
below on `B_{2ρ}(0)`. The pole part is bounded by `‖∫ h F‖ ‖∫ φ (Z/|x|) F‖` and Cauchy–Schwarz on
the ball twice; `n/|x|²` is integrable by `column_chart_hardy` with pole `c` and a cutoff equal
to `1` on `B_ρ(c)`, inside the chart `B_{ρc}(c)` of `supercell_chart_radius` (`ρ₀ = ρc/4`).

Route of B8. `scaledColumn_pairForm` and `laplacian_comp_smul` reduce `Λ_{F*}(Δφ, h)` to
`(r³ m)⁻¹ r² Λ_F(Δ(φ(·/r)), h(·/r))`; B7 at `ρ = B r`; the second slot by `pairForm_swap`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

variable {Λ : Lattice}

/-! ## Real inequalities and Cauchy–Schwarz on a set -/

/-- If `X ≤ (t I + t⁻¹ m)/2` for every `t > 0`, then `X ≤ √(m I)`. -/
private theorem slotPairing_le_sqrt_of_forall {X I m : ℝ} (hI : 0 ≤ I) (hm : 0 ≤ m)
    (h : ∀ t > (0 : ℝ), X ≤ (t * I + t⁻¹ * m) / 2) : X ≤ Real.sqrt (m * I) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.sqrt_nonneg _)
  rw [Real.le_sqrt hX.le (mul_nonneg hm hI)]
  rcases hI.eq_or_lt with hI0 | hIpos
  · exfalso
    have h1 := h ((m + 1) / X) (div_pos (by linarith) hX)
    rw [← hI0, mul_zero, zero_add, inv_div] at h1
    have h2 : X / (m + 1) * m ≤ X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · have h1 := h (X / I) (div_pos hX hIpos)
    have e1 : X / I * I = X := div_mul_cancel₀ X hIpos.ne'
    have e2 : (X / I)⁻¹ * m = m * I / X := by
      rw [inv_div]
      field_simp
    rw [e1, e2] at h1
    have h3 : X ≤ m * I / X := by linarith
    have h4 := (le_div_iff₀ hX).1 h3
    nlinarith

/-- `√u ≤ (t u + t⁻¹)/2` for `u ≥ 0` and `t > 0`. -/
private theorem slotPairing_sqrt_le_amgm {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    Real.sqrt u ≤ (t * u + t⁻¹) / 2 := by
  have hs := Real.sq_sqrt hu
  have h0 : 0 ≤ t⁻¹ * (t * Real.sqrt u - 1) ^ 2 :=
    mul_nonneg (inv_nonneg.2 ht.le) (sq_nonneg _)
  have e : t⁻¹ * (t * Real.sqrt u - 1) ^ 2 = t * Real.sqrt u ^ 2 - 2 * Real.sqrt u + t⁻¹ := by
    field_simp
    ring
  rw [e, hs] at h0
  linarith

/-- `√a √b ≤ (a + b)/2` for `a, b ≥ 0`. -/
private theorem slotPairing_sqrt_mul_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ (a + b) / 2 := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

/-- **Cauchy–Schwarz on a set of finite measure**: for `f ≥ 0` integrable on `s`,
`√f` is integrable on `s` and `∫_s √f ≤ √(|s| ∫_s f)`. -/
theorem slotPairing_integral_sqrt_le {f : Phys → ℝ} {s : Set Phys} (hs : MeasurableSet s)
    (hfin : volume s < ⊤) (hf : IntegrableOn f s) (hf0 : ∀ x ∈ s, 0 ≤ f x) :
    IntegrableOn (fun x => Real.sqrt (f x)) s ∧
      ∫ x in s, Real.sqrt (f x) ≤ Real.sqrt (volume.real s * ∫ x in s, f x) := by
  have hint : IntegrableOn (fun x => Real.sqrt (f x)) s := by
    refine Integrable.mono' (g := fun x => 1 + |f x|)
      ((integrableOn_const (C := (1 : ℝ)) hfin.ne).add hf.abs)
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.1) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (f x), le_abs_self (f x)]
  refine ⟨hint, slotPairing_le_sqrt_of_forall (setIntegral_nonneg hs hf0) measureReal_nonneg
    fun t ht => ?_⟩
  have hg : IntegrableOn (fun x => (t * f x + t⁻¹) / 2) s :=
    ((hf.const_mul t).add (integrableOn_const hfin.ne)).div_const 2
  calc ∫ x in s, Real.sqrt (f x) ≤ ∫ x in s, (t * f x + t⁻¹) / 2 :=
        setIntegral_mono_on hint hg hs fun x hx => slotPairing_sqrt_le_amgm (hf0 x hx) ht
    _ = (t * (∫ x in s, f x) + t⁻¹ * volume.real s) / 2 := by
        rw [integral_div, integral_add (hf.const_mul t) (integrableOn_const hfin.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real s)]

/-- The volume of a ball about the origin of `ℝ³`: `|B_ρ| = |B_1| ρ³`. -/
private theorem slotPairing_volume_ball {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball (0 : Phys) ρ) = volume.real (ball (0 : Phys) 1) * ρ ^ 3 := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume (0 : Phys) hρ,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    mul_comm]

/-- A function dominated by the indicator of `s` times an integrable function is integrable,
and the norm of its integral is at most the set integral of the dominating function. -/
private theorem slotPairing_norm_integral_le {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : Phys → E'} {g : Phys → ℝ} {s : Set Phys} (hs : MeasurableSet s)
    (hf : AEStronglyMeasurable f volume) (hg : IntegrableOn g s)
    (hfg : ∀ᵐ x, ‖f x‖ ≤ s.indicator g x) :
    Integrable f ∧ ‖∫ x, f x‖ ≤ ∫ x in s, g x := by
  have hgi : Integrable (s.indicator g) := hg.integrable_indicator hs
  refine ⟨hgi.mono' hf hfg, ?_⟩
  calc ‖∫ x, f x‖ ≤ ∫ x, ‖f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, s.indicator g x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) hgi hfg
    _ = ∫ x in s, g x := integral_indicator hs

/-- The inner product of a Bochner integral with a fixed vector, in the left slot. -/
private theorem slotPairing_inner_integral_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : Phys → H} (hf : Integrable f) (w : H) :
    ⟪∫ x, f x, w⟫_ℂ = ∫ x, ⟪f x, w⟫_ℂ := by
  rw [← inner_conj_symm, ← integral_inner hf w, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun x => inner_conj_symm _ _)

/-! ## A smooth radial smear bounded below on a ball -/

/-- For `R > 0` there is a smooth radial probability density supported in `B_{2R}(0)` that is
at least a positive constant `δ` on the closed ball of radius `R`. -/
private theorem slotPairing_exists_smear {R : ℝ} (hR : 0 < R) :
    ∃ η : Phys → ℝ, ∃ δ > (0 : ℝ), GreenSmear (2 * R) η ∧ ∀ t : Phys, ‖t‖ ≤ R → δ ≤ η t := by
  let f : ContDiffBump (0 : ℝ) := ⟨R ^ 2, (2 * R) ^ 2, by positivity, by nlinarith⟩
  let ψ : Phys → ℝ := fun y => f (‖y‖ ^ 2)
  have hψs : ContDiff ℝ ∞ ψ := f.contDiff.comp (contDiff_norm_sq ℝ)
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => f.nonneg
  have hψsupp : Function.support ψ ⊆ ball 0 (2 * R) := by
    intro y hy
    have hmem : ‖y‖ ^ 2 ∈ Function.support f := hy
    rw [f.support_eq, mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hmem
  have hψone : ∀ y : Phys, ‖y‖ ≤ R → ψ y = 1 := by
    intro y hy
    apply f.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg y) hy 2
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      (hψsupp.trans ball_subset_closedBall)
  have hψi : Integrable ψ := hψs.continuous.integrable_of_hasCompactSupport hψc
  have hI : 0 < ∫ y, ψ y := by
    rw [integral_pos_iff_support_of_nonneg (fun y => hψ0 y) hψi]
    refine (measure_ball_pos volume (0 : Phys) hR).trans_le (measure_mono fun y hy => ?_)
    rw [mem_ball_zero_iff] at hy
    rw [Function.mem_support, hψone y hy.le]
    exact one_ne_zero
  refine ⟨fun y => ψ y / ∫ y, ψ y, (∫ y, ψ y)⁻¹, inv_pos.2 hI, ?_, fun t ht => ?_⟩
  · refine ⟨by positivity, hψs.div_const _, fun x y hxy => ?_, fun x => div_nonneg (hψ0 x) hI.le,
      fun y hy => hψsupp fun h0 => hy ?_, hψi.div_const _, ?_⟩
    · simp only [ψ, hxy]
    · simp only [h0, zero_div]
    · rw [integral_div, div_self hI.ne']
  · simp only
    rw [hψone t ht, one_div]

/-! ## The abstract pairing bound -/

/-- **The pairing bound in an abstract Hilbert space.** Let `F, S : ℝ³ → H`, tests `φ, h`
vanishing off `B = B_ρ(0)` with `‖φ‖ ≤ Cφ`, `‖h‖ ≤ Ch`, and suppose that for almost every
`z ∈ B` and almost every `x ∈ B` the pairing of `F(z)` with `S(x) + (Z/|x|) F(x)` is bounded by
`√(Wv z x) √(W x) + K √(C z) √(C x)` (with `Wv z x ≥ 0`, `Wv z` integrable on `B`), where
`W ≥ 0` a.e. on `B`. Then `|⟪∫ h F, ∫ φ S⟫|` is bounded by
`Ch Cφ [(Q + |B| ∫_B W)/2 + K |B| ∫_B C] + Ch Cφ Z |B| (∫_B ‖F‖²)^{1/2} (∫_B ‖F‖²/|x|²)^{1/2}`
for any upper bound `Q` of `∫_B ∫_B Wv`. -/
private theorem slotPairing_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ℝ} (F S : Phys → H) (hF : AEStronglyMeasurable F volume)
    (φ h : Phys → ℂ) (hφ : Continuous φ) (hh : Continuous h)
    (hφB : ∀ x ∉ ball (0 : Phys) ρ, φ x = 0) (hhB : ∀ x ∉ ball (0 : Phys) ρ, h x = 0)
    {Cφ Ch : ℝ} (hCφ : ∀ x, ‖φ x‖ ≤ Cφ) (hCh : ∀ x, ‖h x‖ ≤ Ch)
    {Z K Q : ℝ} (hZ : 0 ≤ Z) (hK : 0 ≤ K) (W C : Phys → ℝ) (Wv : Phys → Phys → ℝ)
    (hS : Integrable (fun x => φ x • S x))
    (hn : IntegrableOn (fun x => ‖F x‖ ^ 2) (ball (0 : Phys) ρ))
    (hn2 : IntegrableOn (fun x => ‖F x‖ ^ 2 / ‖x‖ ^ 2) (ball (0 : Phys) ρ))
    (hW : IntegrableOn W (ball (0 : Phys) ρ)) (hW0 : ∀ᵐ x, x ∈ ball (0 : Phys) ρ → 0 ≤ W x)
    (hC : IntegrableOn C (ball (0 : Phys) ρ)) (hC0 : ∀ x, 0 ≤ C x)
    (hWv : IntegrableOn (fun z => ∫ x in ball (0 : Phys) ρ, Wv z x) (ball (0 : Phys) ρ))
    (hQ : ∫ z in ball (0 : Phys) ρ, ∫ x in ball (0 : Phys) ρ, Wv z x ≤ Q)
    (hgood : ∀ᵐ z, z ∈ ball (0 : Phys) ρ → IntegrableOn (Wv z) (ball (0 : Phys) ρ) ∧
      ∀ᵐ x, x ∈ ball (0 : Phys) ρ → 0 ≤ Wv z x ∧
        ‖⟪F z, S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x⟫_ℂ‖ ≤
          Real.sqrt (Wv z x) * Real.sqrt (W x) + K * Real.sqrt (C z) * Real.sqrt (C x)) :
    ‖⟪∫ x, h x • F x, ∫ x, φ x • S x⟫_ℂ‖ ≤
      Ch * Cφ * ((Q + volume.real (ball (0 : Phys) ρ) * ∫ x in ball (0 : Phys) ρ, W x) / 2 +
        K * (volume.real (ball (0 : Phys) ρ) * ∫ x in ball (0 : Phys) ρ, C x)) +
      Ch * Cφ * Z * (volume.real (ball (0 : Phys) ρ) *
        (Real.sqrt (∫ x in ball (0 : Phys) ρ, ‖F x‖ ^ 2) *
          Real.sqrt (∫ x in ball (0 : Phys) ρ, ‖F x‖ ^ 2 / ‖x‖ ^ 2))) := by
  set B := ball (0 : Phys) ρ with hBdef
  set V := volume.real B with hVdef
  have hBm : MeasurableSet B := measurableSet_ball
  have hBf : volume B < ⊤ := measure_ball_lt_top
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hCh0 : 0 ≤ Ch := (norm_nonneg _).trans (hCh 0)
  obtain ⟨hsn, hsnle⟩ := slotPairing_integral_sqrt_le hBm hBf hn (fun x _ => sq_nonneg _)
  obtain ⟨hsn2, hsn2le⟩ := slotPairing_integral_sqrt_le hBm hBf hn2 (fun x _ => by positivity)
  obtain ⟨hsC, hsCle⟩ := slotPairing_integral_sqrt_le hBm hBf hC (fun x _ => hC0 x)
  have esn : ∀ x, Real.sqrt (‖F x‖ ^ 2) = ‖F x‖ := fun x => Real.sqrt_sq (norm_nonneg _)
  have esn2 : ∀ x, Real.sqrt (‖F x‖ ^ 2 / ‖x‖ ^ 2) = ‖F x‖ / ‖x‖ := fun x => by
    rw [← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  -- the integral of `h F`
  have pA : ∀ x, ‖h x • F x‖ ≤ B.indicator (fun x => Ch * Real.sqrt (‖F x‖ ^ 2)) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, esn, norm_smul]
      exact mul_le_mul_of_nonneg_right (hCh x) (norm_nonneg _)
    · rw [indicator_of_notMem hx, hhB x hx, zero_smul, norm_zero]
  obtain ⟨ihF, hA⟩ := slotPairing_norm_integral_le (f := fun x => h x • F x) hBm
    (hh.aestronglyMeasurable.smul hF)
    (hsn.const_mul Ch) (ae_of_all _ pA)
  rw [integral_const_mul] at hA
  have hA' : ‖∫ x, h x • F x‖ ≤ Ch * Real.sqrt (V * ∫ x in B, ‖F x‖ ^ 2) :=
    hA.trans (mul_le_mul_of_nonneg_left hsnle hCh0)
  -- the pole part
  have hPm : AEStronglyMeasurable (fun x => φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x)) volume :=
    hφ.aestronglyMeasurable.smul
      ((Complex.measurable_ofReal.comp
        (measurable_const.div measurable_norm)).aestronglyMeasurable.smul hF)
  have pP : ∀ x, ‖φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x)‖ ≤
      B.indicator (fun x => Cφ * Z * Real.sqrt (‖F x‖ ^ 2 / ‖x‖ ^ 2)) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, esn2, norm_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hZ (norm_nonneg _))]
      calc ‖φ x‖ * (Z / ‖x‖ * ‖F x‖) ≤ Cφ * (Z / ‖x‖ * ‖F x‖) :=
            mul_le_mul_of_nonneg_right (hCφ x) (by positivity)
        _ = Cφ * Z * (‖F x‖ / ‖x‖) := by ring
    · rw [indicator_of_notMem hx, hφB x hx, zero_smul, norm_zero]
  obtain ⟨iP, hP⟩ := slotPairing_norm_integral_le hBm hPm (hsn2.const_mul (Cφ * Z))
    (ae_of_all _ pP)
  rw [integral_const_mul] at hP
  have hP' : ‖∫ x, φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x)‖ ≤
      Cφ * Z * Real.sqrt (V * ∫ x in B, ‖F x‖ ^ 2 / ‖x‖ ^ 2) :=
    hP.trans (mul_le_mul_of_nonneg_left hsn2le (by positivity))
  -- the main part
  have iT : Integrable (fun x => φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x)) := by
    simp_rw [smul_add]
    exact hS.add iP
  have eV : ∫ x, φ x • S x = (∫ x, φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x)) -
      ∫ x, φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x) := by
    rw [← integral_sub iT iP]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_add, add_sub_cancel_right]
  set VT := ∫ x, φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x) with hVT
  set VP := ∫ x, φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x) with hVP
  set IsC := ∫ x in B, Real.sqrt (C x) with hIsC
  set IW := ∫ x in B, W x with hIW
  let G : Phys → ℝ := fun z =>
    Cφ * ((∫ x in B, Wv z x) / 2 + IW / 2 + K * Real.sqrt (C z) * IsC)
  have pz : ∀ᵐ z, z ∈ B → ‖⟪F z, VT⟫_ℂ‖ ≤ G z := by
    filter_upwards [hgood] with z hz hzB
    obtain ⟨hWvz, hx⟩ := hz hzB
    rw [hVT, ← integral_inner iT (F z)]
    have hg : IntegrableOn (fun x => Cφ * (Wv z x / 2 + W x / 2 +
        K * Real.sqrt (C z) * Real.sqrt (C x))) B :=
      (((hWvz.div_const 2).add (hW.div_const 2)).add
        (hsC.const_mul (K * Real.sqrt (C z)))).const_mul Cφ
    have pt : ∀ᵐ x, ‖⟪F z, φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x)⟫_ℂ‖ ≤
        B.indicator (fun x => Cφ * (Wv z x / 2 + W x / 2 +
          K * Real.sqrt (C z) * Real.sqrt (C x))) x := by
      filter_upwards [hx, hW0] with x hx1 hx2
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB, inner_smul_right, norm_mul]
        obtain ⟨h0, h1⟩ := hx1 hxB
        have h2 := slotPairing_sqrt_mul_sqrt_le h0 (hx2 hxB)
        calc ‖φ x‖ * ‖⟪F z, S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x⟫_ℂ‖
            ≤ Cφ * (Real.sqrt (Wv z x) * Real.sqrt (W x) +
                K * Real.sqrt (C z) * Real.sqrt (C x)) :=
              mul_le_mul (hCφ x) h1 (norm_nonneg _) hCφ0
          _ ≤ Cφ * (Wv z x / 2 + W x / 2 + K * Real.sqrt (C z) * Real.sqrt (C x)) := by
              apply mul_le_mul_of_nonneg_left _ hCφ0
              linarith
      · rw [indicator_of_notMem hxB, hφB x hxB, zero_smul, inner_zero_right, norm_zero]
    have hm : AEStronglyMeasurable
        (fun x => ⟪F z, φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x)⟫_ℂ) volume :=
      aestronglyMeasurable_const.inner iT.aestronglyMeasurable
    obtain ⟨-, hb⟩ := slotPairing_norm_integral_le hBm hm hg pt
    refine hb.trans (le_of_eq ?_)
    have i1 : IntegrableOn (fun x => Wv z x / 2) B := hWvz.div_const 2
    have i2 : IntegrableOn (fun x => W x / 2) B := hW.div_const 2
    have i12 : IntegrableOn (fun x => Wv z x / 2 + W x / 2) B := i1.add i2
    have i3 : IntegrableOn (fun x => K * Real.sqrt (C z) * Real.sqrt (C x)) B := hsC.const_mul _
    simp only [G]
    rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2, integral_div, integral_div,
      integral_const_mul]
  have pt2 : ∀ᵐ z, ‖⟪h z • F z, VT⟫_ℂ‖ ≤ B.indicator (fun z => Ch * G z) z := by
    filter_upwards [pz] with z hz
    by_cases hzB : z ∈ B
    · rw [indicator_of_mem hzB, inner_smul_left, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hCh z) (hz hzB) (norm_nonneg _) hCh0
    · rw [indicator_of_notMem hzB, hhB z hzB, zero_smul, inner_zero_left, norm_zero]
  have j1 : IntegrableOn (fun z => (∫ x in B, Wv z x) / 2) B := hWv.div_const 2
  have j2 : IntegrableOn (fun _ : Phys => IW / 2) B := integrableOn_const hBf.ne
  have j12 : IntegrableOn (fun z => (∫ x in B, Wv z x) / 2 + IW / 2) B := j1.add j2
  have j3 : IntegrableOn (fun z => K * Real.sqrt (C z) * IsC) B := (hsC.const_mul K).mul_const IsC
  have iG : IntegrableOn G B := (j12.add j3).const_mul Cφ
  have hm2 : AEStronglyMeasurable (fun z => ⟪h z • F z, VT⟫_ℂ) volume :=
    ihF.aestronglyMeasurable.inner aestronglyMeasurable_const
  obtain ⟨-, hb2⟩ := slotPairing_norm_integral_le hBm hm2 (iG.const_mul Ch) pt2
  have eG : ∫ z in B, Ch * G z =
      Ch * (Cφ * ((∫ z in B, ∫ x in B, Wv z x) / 2 + V * (IW / 2) + K * IsC * IsC)) := by
    simp only [G]
    rw [integral_const_mul, integral_const_mul, integral_add j12 j3, integral_add j1 j2,
      integral_div, setIntegral_const, smul_eq_mul, integral_mul_const, integral_const_mul]
  have hIC0 : 0 ≤ ∫ x in B, C x := setIntegral_nonneg hBm fun x _ => hC0 x
  have hsC2 : IsC * IsC ≤ V * ∫ x in B, C x := by
    have h0 : 0 ≤ IsC := setIntegral_nonneg hBm fun x _ => Real.sqrt_nonneg _
    have h1 := mul_self_le_mul_self h0 hsCle
    rwa [Real.mul_self_sqrt (mul_nonneg hV0 hIC0)] at h1
  have hT : ‖⟪∫ x, h x • F x, VT⟫_ℂ‖ ≤
      Ch * Cφ * ((Q + V * IW) / 2 + K * (V * ∫ x in B, C x)) := by
    rw [slotPairing_inner_integral_left ihF VT]
    refine hb2.trans ?_
    rw [eG, mul_assoc Ch Cφ]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCφ0) hCh0
    have := mul_le_mul_of_nonneg_left hsC2 hK
    nlinarith
  calc ‖⟪∫ x, h x • F x, ∫ x, φ x • S x⟫_ℂ‖
      = ‖⟪∫ x, h x • F x, VT⟫_ℂ - ⟪∫ x, h x • F x, VP⟫_ℂ‖ := by rw [eV, inner_sub_right]
    _ ≤ ‖⟪∫ x, h x • F x, VT⟫_ℂ‖ + ‖⟪∫ x, h x • F x, VP⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ Ch * Cφ * ((Q + V * IW) / 2 + K * (V * ∫ x in B, C x)) +
        (Ch * Real.sqrt (V * ∫ x in B, ‖F x‖ ^ 2)) *
          (Cφ * Z * Real.sqrt (V * ∫ x in B, ‖F x‖ ^ 2 / ‖x‖ ^ 2)) :=
        add_le_add hT ((norm_inner_le_norm _ _).trans
          (mul_le_mul hA' hP' (norm_nonneg _) (by positivity)))
    _ = _ := by
        rw [Real.sqrt_mul hV0, Real.sqrt_mul hV0]
        have e : Ch * (Real.sqrt V * Real.sqrt (∫ x in B, ‖F x‖ ^ 2)) *
            (Cφ * Z * (Real.sqrt V * Real.sqrt (∫ x in B, ‖F x‖ ^ 2 / ‖x‖ ^ 2))) =
            Ch * Cφ * Z * ((Real.sqrt V * Real.sqrt V) * (Real.sqrt (∫ x in B, ‖F x‖ ^ 2) *
              Real.sqrt (∫ x in B, ‖F x‖ ^ 2 / ‖x‖ ^ 2))) := by ring
        rw [e, Real.mul_self_sqrt hV0]

/-- **The pair form through a weak equation.** If `ψ F` and `φ S` are integrable and
`∫ ⟪u, ψ F⟫ = 2 ∫ ⟪u, φ S⟫` for every `u`, then `|Λ_F(ψ, h)| = 2 |⟪∫ h F, ∫ φ S⟫|`. -/
private theorem slotPairing_pairForm_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F S : Phys → H) (ψ φ h : Phys → ℂ)
    (hψF : Integrable (fun x => ψ x • F x)) (hS : Integrable (fun x => φ x • S x))
    (hΔ : ∀ u : H, ∫ x, ⟪u, ψ x • F x⟫_ℂ = 2 * ∫ x, ⟪u, φ x • S x⟫_ℂ) :
    ‖pairForm F ψ h‖ = 2 * ‖⟪∫ x, h x • F x, ∫ x, φ x • S x⟫_ℂ‖ := by
  have e : ∫ x, ψ x • F x = (2 : ℂ) • ∫ x, φ x • S x := ext_inner_left ℂ fun u => by
    rw [← integral_inner hψF u, hΔ u, integral_inner hS u, inner_smul_right]
  unfold pairForm
  rw [e, inner_smul_right, norm_mul]
  norm_num

/-! ## Integrability on balls for the tagged column -/

section Column

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- Translation of an almost-everywhere statement: `∀ᵐ y, P y` gives `∀ᵐ x, P (c + x)`. -/
private theorem slotPairing_ae_translate (c : Phys) {P : Phys → Prop} (h : ∀ᵐ y : Phys, P y) :
    ∀ᵐ x : Phys, P (c + x) :=
  (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae h

/-- **The shifted form is integrable in the receiver.** For almost every `z`, for every vector
`v` in the form domain at the receiver `c + z`, the map `x ↦ W^K_{c+x}[v]` is integrable on
`B_ρ(0)` whenever `‖z‖ < ρ` and `5ρ ≤ a`. Prop SH (`supermean_greenSmear`) at `y = c + z` with a
smear bounded below by `δ > 0` on `B_{2ρ}(0)` gives the integrability of `η(x - z) W_{c+x}[v]`;
dividing by `η(x - z) ≥ δ` on `B_ρ(0)` keeps it. -/
private theorem slotPairing_shiftedForm_integrableOn (E : GroundCell M l hl) (c : Phys) :
    ∀ᵐ z : Phys, ∀ (a K ρ : ℝ), ChartSeparated M c a → 0 < ρ → 5 * ρ ≤ a → ‖z‖ < ρ →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) (c + z)) v →
        IntegrableOn (fun x => E.shiftedForm c a K (c + x) v) (ball (0 : Phys) ρ) := by
  filter_upwards [slotPairing_ae_translate c (supermean_greenSmear E)] with z hz
  intro a K ρ hsep hρ h5 hzρ v hv
  obtain ⟨η, δ, hδ, hη, hηδ⟩ := slotPairing_exists_smear (R := 2 * ρ) (by positivity)
  have hya : ‖c + z - c‖ + 2 * (2 * ρ) ≤ a := by
    rw [add_sub_cancel_left]
    linarith
  obtain ⟨hint, -⟩ := hz c a hsep _ η hη hya v hv
  have hint' : Integrable (fun t => η t *
      (E.spectatorForm (greenProjection (Λ.supercell l hl) (c + z + t)) v +
        centreCharge M c / ‖c + z + t - c‖ * ‖v‖ ^ 2)) := hint
  have h1 : Integrable (fun x => η (x - z) *
      (E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
        centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2)) := by
    refine (hint'.comp_sub_right z).congr (ae_of_all _ fun x => ?_)
    have e : c + z + (x - z) = c + x := by abel
    simp only [e]
  have hηm : Measurable fun x => η (x - z) :=
    hη.smooth.continuous.measurable.comp (measurable_sub_const z)
  have hb : ∀ x ∈ ball (0 : Phys) ρ, δ ≤ η (x - z) := fun x hx => by
    apply hηδ
    rw [mem_ball_zero_iff] at hx
    calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 * ρ := by linarith
  have h2 : IntegrableOn (fun x => (η (x - z))⁻¹ * (η (x - z) *
      (E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
        centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2))) (ball (0 : Phys) ρ) := by
    refine Integrable.bdd_mul (c := δ⁻¹) h1.integrableOn hηm.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_inv, Real.norm_of_nonneg (hη.nonneg _)]
    exact inv_anti₀ hδ (hb x hx)
  have h3 : IntegrableOn (fun x =>
      E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
        centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2) (ball (0 : Phys) ρ) := by
    refine h2.congr_fun (fun x hx => ?_) measurableSet_ball
    have hne : η (x - z) ≠ 0 := (hδ.trans_le (hb x hx)).ne'
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact h3.add (integrableOn_const
    (C := K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v)
    measure_ball_lt_top.ne)

/-- **Hardy integrability of the pole.** If `B_{4ρ}(c)` lies in one chart of the supercell,
then `‖F(c + x)‖²/|x|²` is integrable on `B_ρ(0)` (`column_chart_hardy` with pole `c` and a
smooth cutoff equal to `1` on `B_ρ(c)`). -/
private theorem slotPairing_hardy_integrableOn (E : GroundCell M l hl) (c : Phys) {ρ : ℝ}
    (hρ : 0 < ρ) (b : Fin 3 → ℝ) (hball : ball c (4 * ρ) ⊆ hardyChartRegion (Λ.supercell l hl) b) :
    IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2) (ball (0 : Phys) ρ) := by
  let χ : ContDiffBump c := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have hin : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (show χ.rOut < 4 * ρ by simp only [χ]; linarith)).trans hball
  have hH := E.column_chart_hardy c b χ χ.contDiff χ.hasCompactSupport hin
  have hgrad : ∀ a : Fin 3, ∫⁻ y, ‖gradient χ y a • (Λ.supercell l hl).lift E.column y +
      χ y • (Λ.supercell l hl).lift (E.columnGrad a) y‖ₑ ^ 2 < ⊤ := by
    intro a
    have hm := E.column_chartGradient_memLp b χ χ.contDiff χ.hasCompactSupport hin a
    have hi := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm).lintegral_lt_top
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) hi
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum : ∫⁻ y, ∑ a, ‖gradient χ y a • (Λ.supercell l hl).lift E.column y +
      χ y • (Λ.supercell l hl).lift (E.columnGrad a) y‖ₑ ^ 2 < ⊤ := by
    rw [lintegral_finsetSum' _ fun a _ => ((E.column_chartGradient_memLp b χ χ.contDiff
      χ.hasCompactSupport hin a).aestronglyMeasurable.eNorm).pow_const 2]
    exact ENNReal.sum_lt_top.2 fun a _ => hgrad a
  have hlt := hH.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hsum)
  have hmeas : Measurable fun x => ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2 :=
    ((E.chartColumn_stronglyMeasurable c).norm.measurable.pow_const 2).div
      (measurable_norm.pow_const 2)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  show ∫⁻ x in ball (0 : Phys) ρ, ‖‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2‖ₑ < ⊤
  calc ∫⁻ x in ball (0 : Phys) ρ, ‖‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2‖ₑ
      = ∫⁻ x in ball (0 : Phys) ρ, ENNReal.ofReal
          (‖χ (c + x) • (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 / ‖c + x - c‖ ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
        have h1 : χ (c + x) = 1 := by
          apply χ.one_of_mem_closedBall
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          exact (mem_ball_zero_iff.1 hx).le
        rw [h1, one_smul, add_sub_cancel_left, ← ofReal_norm,
          Real.norm_of_nonneg (by positivity)]
        rfl
    _ ≤ ∫⁻ x, ENNReal.ofReal
          (‖χ (c + x) • (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 / ‖c + x - c‖ ^ 2) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ENNReal.ofReal
          (‖χ y • (Λ.supercell l hl).lift E.column y‖ ^ 2 / ‖y - c‖ ^ 2) :=
        lintegral_add_left_eq_self (fun y => ENNReal.ofReal
          (‖χ y • (Λ.supercell l hl).lift E.column y‖ ^ 2 / ‖y - c‖ ^ 2)) c
    _ < ⊤ := hlt

/-- A continuous compactly supported function against the chart column is integrable. -/
theorem slotPairing_integrable_test_smul (E : GroundCell M l hl) (c : Phys)
    {ψ : Phys → ℂ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => ψ x • E.chartColumn c x) := by
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_ball (0 : Phys)
  obtain ⟨Cψ, hCψ⟩ := hψ.bounded_above_of_compact_support hψc
  have ht : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn : IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (ball (0 : Phys) (max R 1)) := by
    have h1 := (ball_mass_le_gauss E c 1 (max R 1) ht).1
    rw [one_mul] at h1
    exact h1
  obtain ⟨hsn, -⟩ := slotPairing_integral_sqrt_le measurableSet_ball measure_ball_lt_top hn
    (fun x _ => sq_nonneg _)
  refine (slotPairing_norm_integral_le (f := fun x => ψ x • E.chartColumn c x)
    measurableSet_ball (hψ.aestronglyMeasurable.smul
      (E.chartColumn_stronglyMeasurable c).aestronglyMeasurable)
    (hsn.const_mul Cψ) (ae_of_all _ fun x => ?_)).1
  by_cases hx : x ∈ ball (0 : Phys) (max R 1)
  · rw [indicator_of_mem hx, Real.sqrt_sq (norm_nonneg _), norm_smul]
    exact mul_le_mul_of_nonneg_right (hCψ x) (norm_nonneg _)
  · have hx' : x ∉ tsupport ψ := fun h' => hx (ball_subset_ball (le_max_left _ _) (hR h'))
    rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx', zero_smul, norm_zero]

/-- The count density `C(c + x)` is integrable on every ball `B_ρ(0)`:
`C ≤ (1 + spectators)² n`. -/
private theorem slotPairing_chartCount_integrableOn (E : GroundCell M l hl) (c : Phys) (a : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun x => E.chartCount c a (c + x)) (ball (0 : Phys) ρ) := by
  have hn := (ball_mass_le_gauss E c 1 ρ hρ).1
  rw [one_mul] at hn
  have hm : AEMeasurable (fun x => E.chartCount c a (c + x)) :=
    (E.aemeasurable_chartCount c a).comp_quasiMeasurePreserving
      (measurePreserving_add_left volume c).quasiMeasurePreserving
  refine (hn.const_mul ((1 + (spectators M l : ℝ)) ^ 2)).mono'
    hm.aestronglyMeasurable.restrict (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ E.chartCount c a (c + x) from countForm_nonneg _ _)]
  exact countForm_le (measurableSet_radialCoreBall _ _ _) _

end Column

/-! ## B7: the finite-volume pairing bound -/

/-- **The finite-volume pairing bound** (B7, before scaling), from the
positive form Cauchy–Schwarz inequality (`hB3`, the body of `form_pair_bound_statement`) and
the off-diagonal bound (`hB5`, the body of `offDiagonal_form_statement`). For tests `φ, h`
supported in `B_ρ(0)` with `4ρ ≤ a/24` and `ρ ≤ ρ₀` (so that `B_{4ρ}(c)` lies in one chart),
`|Λ_F(Δφ, h)| ≤ C₁ ‖φ‖_∞ ‖h‖_∞ ρ³ [∫_{B_ρ} W + K ∫_{B_ρ} C + Z (∫_{B_ρ} n)^{1/2}
(∫_{B_ρ} n/|x|²)^{1/2}]`, with `W`, `C` and `n/|x|²` integrable on `B_ρ(0)`. The constant is
`C₁ = C₀ + 2|B_1|` with `C₀` from `hB5`. Route: the weak tagged equation
(`chart_weak_equation`) turns `∫ Δφ F` into `2 ∫ φ 𝒱F`; `𝒱 = (𝒱 + Z/|x|) - Z/|x|`; the first
part is paired with `∫ h F` slot by slot (Bochner integral and inner product commute), bounded by
`hB3` with `v = F(z)` at the receiver `c + x` and `√a √b ≤ (a + b)/2`, then by `hB5`; the count
part by `(∫ √C)² ≤ |B_ρ| ∫ C`; the pole part by Cauchy–Schwarz on `B_ρ` twice. -/
theorem pairing_laplacian_bound_of_inputs
    (hB3 : ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
      ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
        let S := Λ.supercell l hl
        let z := greenProjection S y
        ∀ K ≥ D / a ^ 2, ∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E z v →
          0 ≤ E.shiftedForm c a K y v ∧
          ‖⟪v, E.stressColumn z + ((centreCharge M c / ‖y - c‖ : ℝ) : ℂ) • E.column z⟫_ℂ‖ ≤
            Real.sqrt (E.shiftedForm c a K y v) * Real.sqrt (E.shiftedStress c a K y) +
              K * Real.sqrt (countForm (radialCoreBall S c (2 * a)) v) *
                Real.sqrt (E.chartCount c a y))
    (hB5 : ∃ D ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ ρ > (0 : ℝ), 4 * ρ ≤ a / 24 → ∀ K ≥ D / a ^ 2,
        IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) ∧
        IntegrableOn (fun z => ∫ x in ball (0 : Phys) ρ,
            E.shiftedForm c a K (c + x) (E.chartColumn c z)) (ball (0 : Phys) ρ) ∧
        ∫ z in ball (0 : Phys) ρ, ∫ x in ball (0 : Phys) ρ,
            E.shiftedForm c a K (c + x) (E.chartColumn c z) ≤
          C₀ * ρ ^ 3 * ∫ z in ball (0 : Phys) ρ, E.shiftedStress c a K (c + z)) :
    ∃ D ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ, ∃ ρ₀ > (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ K ≥ D / a ^ 2, ∀ ρ > (0 : ℝ), 4 * ρ ≤ a / 24 → ρ ≤ ρ₀ →
      ∀ φ h : Space → ℂ, IsTest φ → IsTest h →
        tsupport φ ⊆ ball 0 ρ → tsupport h ⊆ ball 0 ρ →
      ∀ Cφ Ch : ℝ, (∀ x, ‖φ x‖ ≤ Cφ) → (∀ x, ‖h x‖ ≤ Ch) →
        let n : Phys → ℝ := fun x => E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))
        IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) ∧
        IntegrableOn (fun x => E.chartCount c a (c + x)) (ball (0 : Phys) ρ) ∧
        IntegrableOn (fun x => n x / ‖x‖ ^ 2) (ball (0 : Phys) ρ) ∧
        ‖pairForm (E.chartColumn c) (Δ φ) h‖ ≤
          C₁ * Cφ * Ch * ρ ^ 3 *
            ((∫ x in ball (0 : Phys) ρ, E.shiftedStress c a K (c + x)) +
              K * (∫ x in ball (0 : Phys) ρ, E.chartCount c a (c + x)) +
              centreCharge M c * Real.sqrt (∫ x in ball (0 : Phys) ρ, n x) *
                Real.sqrt (∫ x in ball (0 : Phys) ρ, n x / ‖x‖ ^ 2)) := by
  obtain ⟨D₃, hD₃, h3⟩ := hB3
  obtain ⟨D₅, hD₅, C₀, hC₀, h5⟩ := hB5
  set κ := volume.real (ball (0 : Phys) 1) with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  refine ⟨max D₃ D₅, le_max_of_le_left hD₃, C₀ + 2 * κ,
    add_nonneg hC₀ (mul_nonneg zero_le_two hκ0), fun {Λ a} ha => ?_⟩
  obtain ⟨L₃, hL₃⟩ := h3 ha
  obtain ⟨L₅, hL₅⟩ := h5 ha
  obtain ⟨ρc, hρc, hchart⟩ := supercell_chart_radius Λ
  refine ⟨max L₃ L₅, ρc / 4, by positivity, fun l hl hle M E c hsep K hK ρ hρ h4ρ hρ0 φ h hφ hh
    hsφ hsh Cφ Ch hCφ hCh => ?_⟩
  intro n
  have ha2 : 0 < a ^ 2 := by positivity
  have hK3 : K ≥ D₃ / a ^ 2 :=
    le_trans (div_le_div_of_nonneg_right (le_max_left _ _) ha2.le) hK
  have hK5 : K ≥ D₅ / a ^ 2 :=
    le_trans (div_le_div_of_nonneg_right (le_max_right _ _) ha2.le) hK
  have hK0 : 0 ≤ K := le_trans (div_nonneg hD₃ ha2.le) hK3
  obtain ⟨b, hb⟩ := hchart l hl c
  have hball4 : ball c (4 * ρ) ⊆ hardyChartRegion (Λ.supercell l hl) b :=
    (ball_subset_ball (by linarith)).trans hb
  have hball1 : ball c ρ ⊆ hardyChartRegion (Λ.supercell l hl) b :=
    (ball_subset_ball (by linarith)).trans hball4
  -- inputs
  obtain ⟨hφS, hΔ⟩ := chart_weak_equation E c ρ b hball1 φ hφ hsφ
  obtain ⟨hW, hWv, hQ⟩ := hL₅ l hl (le_of_max_le_right hle) E c hsep ρ hρ h4ρ K hK5
  have t3 := slotPairing_ae_translate c (hL₃ l hl (le_of_max_le_left hle) E)
  have trec : ∀ᵐ x : Phys, ∀ z' : Cell,
      SpectatorFormDomain E z' (E.column (greenProjection (Λ.supercell l hl) (c + x))) :=
    slotPairing_ae_translate c (ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl)
      E.column_mem_formDomain_receiver)
  have tB1 := slotPairing_ae_translate c (shiftedForm_column E)
  have tsm := slotPairing_shiftedForm_integrableOn E c
  have hlt : ∀ x ∈ ball (0 : Phys) ρ, ‖c + x - c‖ < a / 24 := fun x hx => by
    rw [add_sub_cancel_left]
    rw [mem_ball_zero_iff] at hx
    linarith
  have hn : IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (ball (0 : Phys) ρ) := by
    have h1 := (ball_mass_le_gauss E c 1 ρ hρ).1
    rw [one_mul] at h1
    exact h1
  have hn2 := slotPairing_hardy_integrableOn E c hρ b hball4
  have hC := slotPairing_chartCount_integrableOn E c a (ρ := ρ) hρ
  have hW0 : ∀ᵐ x, x ∈ ball (0 : Phys) ρ → 0 ≤ E.shiftedStress c a K (c + x) := by
    filter_upwards [t3, trec, tB1] with x h3x hrx hB1x hxB
    obtain ⟨h0, -⟩ := h3x c hsep (hlt x hxB) K hK3 _ (hrx _)
    rwa [hB1x] at h0
  have hgood : ∀ᵐ z, z ∈ ball (0 : Phys) ρ →
      IntegrableOn (fun x => E.shiftedForm c a K (c + x) (E.chartColumn c z))
        (ball (0 : Phys) ρ) ∧
      ∀ᵐ x, x ∈ ball (0 : Phys) ρ → 0 ≤ E.shiftedForm c a K (c + x) (E.chartColumn c z) ∧
        ‖⟪E.chartColumn c z, (Λ.supercell l hl).lift E.stressColumn (c + x) +
            ((centreCharge M c / ‖x‖ : ℝ) : ℂ) • E.chartColumn c x⟫_ℂ‖ ≤
          Real.sqrt (E.shiftedForm c a K (c + x) (E.chartColumn c z)) *
              Real.sqrt (E.shiftedStress c a K (c + x)) +
            K * Real.sqrt (E.chartCount c a (c + z)) * Real.sqrt (E.chartCount c a (c + x)) := by
    filter_upwards [trec, tsm] with z hrz hsz hzB
    refine ⟨hsz a K ρ hsep hρ (by linarith) (mem_ball_zero_iff.1 hzB) _ (hrz _), ?_⟩
    filter_upwards [t3] with x h3x hxB
    obtain ⟨h0, h1⟩ := h3x c hsep (hlt x hxB) K hK3 (E.chartColumn c z) (hrz _)
    rw [add_sub_cancel_left] at h1
    exact ⟨h0, h1⟩
  have hφB : ∀ x ∉ ball (0 : Phys) ρ, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hsφ h')
  have hhB : ∀ x ∉ ball (0 : Phys) ρ, h x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hsh h')
  have key := slotPairing_core (E.chartColumn c)
    (fun x => (Λ.supercell l hl).lift E.stressColumn (c + x))
    (E.chartColumn_stronglyMeasurable c).aestronglyMeasurable φ h hφ.1.continuous
    hh.1.continuous hφB hhB hCφ hCh (centreCharge_nonneg M c) hK0
    (fun x => E.shiftedStress c a K (c + x)) (fun x => E.chartCount c a (c + x))
    (fun z x => E.shiftedForm c a K (c + x) (E.chartColumn c z)) hφS hn hn2 hW hW0 hC
    (fun x => countForm_nonneg _ _) hWv hQ hgood
  refine ⟨hW, hC, hn2, ?_⟩
  -- the final inequality
  have hV := slotPairing_volume_ball hρ.le
  rw [← hκ] at hV
  rw [hV] at key
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hCh0 : 0 ≤ Ch := (norm_nonneg _).trans (hCh 0)
  set IW := ∫ x in ball (0 : Phys) ρ, E.shiftedStress c a K (c + x) with hIW
  set IC := ∫ x in ball (0 : Phys) ρ, E.chartCount c a (c + x) with hIC
  set X := centreCharge M c * Real.sqrt (∫ x in ball (0 : Phys) ρ, n x) *
    Real.sqrt (∫ x in ball (0 : Phys) ρ, n x / ‖x‖ ^ 2) with hX
  have hIW0 : 0 ≤ IW :=
    integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_ball).2 hW0)
  have hIC0 : 0 ≤ IC := setIntegral_nonneg measurableSet_ball fun x _ => countForm_nonneg _ _
  have hX0 : 0 ≤ X := by
    have := centreCharge_nonneg M c
    positivity
  have hΔF : Integrable (fun x => (Δ φ) x • E.chartColumn c x) :=
    slotPairing_integrable_test_smul E c (laplacian_isTest φ hφ).1.continuous
      (laplacian_isTest φ hφ).2
  have hΔs : ∀ u : ColumnSpace (Λ.supercell l hl) (spectators M l),
      ∫ x, ⟪u, (Δ φ) x • E.chartColumn c x⟫_ℂ =
        2 * ∫ x, ⟪u, φ x • (Λ.supercell l hl).lift E.stressColumn (c + x)⟫_ℂ := fun u => by
    rw [integral_inner hΔF u, integral_inner hφS u, hΔ, inner_smul_right]
  have hkey : ‖pairForm (E.chartColumn c) (Δ φ) h‖ ≤
      2 * (Ch * Cφ * ((C₀ * ρ ^ 3 * IW + κ * ρ ^ 3 * IW) / 2 + K * (κ * ρ ^ 3 * IC)) +
        Ch * Cφ * (κ * ρ ^ 3) * X) := by
    rw [slotPairing_pairForm_eq (E.chartColumn c)
      (fun x => (Λ.supercell l hl).lift E.stressColumn (c + x)) (Δ φ) φ h hΔF hφS hΔs]
    refine mul_le_mul_of_nonneg_left (key.trans (le_of_eq ?_)) zero_le_two
    have en : (∫ x in ball (0 : Phys) ρ, n x) = ∫ x in ball (0 : Phys) ρ, ‖E.chartColumn c x‖ ^ 2 :=
      rfl
    have en2 : (∫ x in ball (0 : Phys) ρ, n x / ‖x‖ ^ 2) =
        ∫ x in ball (0 : Phys) ρ, ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2 := rfl
    rw [hX, en, en2]
    ring
  refine hkey.trans ?_
  have hP : 0 ≤ Ch * Cφ * ρ ^ 3 := by positivity
  have e1 : 2 * (Ch * Cφ * ((C₀ * ρ ^ 3 * IW + κ * ρ ^ 3 * IW) / 2 + K * (κ * ρ ^ 3 * IC)) +
      Ch * Cφ * (κ * ρ ^ 3) * X) =
      Ch * Cφ * ρ ^ 3 * ((C₀ + κ) * IW + 2 * κ * (K * IC) + 2 * κ * X) := by ring
  have e2 : (C₀ + 2 * κ) * Cφ * Ch * ρ ^ 3 * (IW + K * IC + X) =
      Ch * Cφ * ρ ^ 3 * ((C₀ + 2 * κ) * (IW + K * IC + X)) := by ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hP
  have hKIC : 0 ≤ K * IC := mul_nonneg hK0 hIC0
  nlinarith [mul_nonneg hκ0 hIW0, mul_nonneg hC₀ hKIC, mul_nonneg hC₀ hX0]

/-! ## B8: the scaled pairing bound -/

/-- The pair form is linear in the Laplacian slot for a real factor. -/
private theorem slotPairing_pairForm_mul_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : Space → H) (s : ℝ) (ψ h : Space → ℂ) :
    pairForm F (fun x => (s : ℂ) * ψ x) h = (s : ℂ) * pairForm F ψ h := by
  unfold pairForm
  have e : ∫ x, ((s : ℂ) * ψ x) • F x = (s : ℂ) • ∫ x, ψ x • F x := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [mul_smul]
  rw [e, inner_smul_right]

/-- Rescaling a test: `φ(·/r)` is a test supported in `B_{Br}(0)` if `φ` is one supported in
`B_B(0)`. -/
private theorem slotPairing_isTest_comp_smul {φ : Space → ℂ} (hφ : IsTest φ) {r B : ℝ}
    (hr : 0 < r) (hs : tsupport φ ⊆ ball 0 B) :
    IsTest (fun x => φ (r⁻¹ • x)) ∧ tsupport (fun x => φ (r⁻¹ • x)) ⊆ ball 0 (B * r) := by
  have h1 : tsupport (fun x => φ (r⁻¹ • x)) ⊆ (fun x : Space => r⁻¹ • x) ⁻¹' tsupport φ :=
    closure_minimal (fun y hy => subset_tsupport φ hy)
      ((isClosed_tsupport φ).preimage (continuous_const_smul _))
  have hsub : tsupport (fun x => φ (r⁻¹ • x)) ⊆ ball 0 (B * r) := by
    intro x hx
    have h2 : r⁻¹ • x ∈ ball (0 : Space) B := hs (h1 hx)
    rw [mem_ball_zero_iff] at h2 ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr, mul_comm] at h2
    exact h2
  exact ⟨⟨hφ.1.comp (contDiff_const_smul r⁻¹),
    (isCompact_closedBall 0 (B * r)).of_isClosed_subset (isClosed_tsupport _)
      (hsub.trans ball_subset_closedBall)⟩, hsub⟩

/-- **The scaled pairing bound** (B8), both slots, from `pairing_laplacian_bound_of_inputs` at
`ρ = B r`, the scaling identity `scaledColumn_pairForm` and `laplacian_comp_smul`
(`(Δφ)(x/r) = r² Δ(φ(·/r))(x)`); the second slot by `pairForm_swap`. With `m = M_E(r)`,
`|Λ_{F*}(Δφ, h)| ≤ C₁ B³ ‖φ‖_∞ ‖h‖_∞ [r²/m ∫_{B_{Br}} W + K r²/m ∫_{B_{Br}} C
+ Z r (∫_{B_{Br}} n / m)^{1/2} (r² ∫_{B_{Br}} n/|x|² / m)^{1/2}]`, and the same for
`|Λ_{F*}(φ, Δh)|`. -/
theorem scaled_pairing_bound_of_inputs
    (hB3 : ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
      ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
        let S := Λ.supercell l hl
        let z := greenProjection S y
        ∀ K ≥ D / a ^ 2, ∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E z v →
          0 ≤ E.shiftedForm c a K y v ∧
          ‖⟪v, E.stressColumn z + ((centreCharge M c / ‖y - c‖ : ℝ) : ℂ) • E.column z⟫_ℂ‖ ≤
            Real.sqrt (E.shiftedForm c a K y v) * Real.sqrt (E.shiftedStress c a K y) +
              K * Real.sqrt (countForm (radialCoreBall S c (2 * a)) v) *
                Real.sqrt (E.chartCount c a y))
    (hB5 : ∃ D ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ ρ > (0 : ℝ), 4 * ρ ≤ a / 24 → ∀ K ≥ D / a ^ 2,
        IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) ∧
        IntegrableOn (fun z => ∫ x in ball (0 : Phys) ρ,
            E.shiftedForm c a K (c + x) (E.chartColumn c z)) (ball (0 : Phys) ρ) ∧
        ∫ z in ball (0 : Phys) ρ, ∫ x in ball (0 : Phys) ρ,
            E.shiftedForm c a K (c + x) (E.chartColumn c z) ≤
          C₀ * ρ ^ 3 * ∫ z in ball (0 : Phys) ρ, E.shiftedStress c a K (c + z)) :
    ∃ D ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ, ∃ ρ₀ > (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ K ≥ D / a ^ 2, ∀ B > (0 : ℝ), ∀ r > (0 : ℝ),
        4 * (B * r) ≤ a / 24 → B * r ≤ ρ₀ →
      ∀ φ h : Space → ℂ, IsTest φ → IsTest h →
        tsupport φ ⊆ ball 0 B → tsupport h ⊆ ball 0 B →
      ∀ Cφ Ch : ℝ, (∀ x, ‖φ x‖ ≤ Cφ) → (∀ x, ‖h x‖ ≤ Ch) →
        let m := (E.gaussMass c r).toReal
        let n : Phys → ℝ := fun x => E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))
        let bound := C₁ * B ^ 3 * Cφ * Ch *
          (r ^ 2 / m * (∫ x in ball (0 : Phys) (B * r), E.shiftedStress c a K (c + x)) +
            K * (r ^ 2 / m * ∫ x in ball (0 : Phys) (B * r), E.chartCount c a (c + x)) +
            centreCharge M c * r * Real.sqrt ((∫ x in ball (0 : Phys) (B * r), n x) / m) *
              Real.sqrt (r ^ 2 * (∫ x in ball (0 : Phys) (B * r), n x / ‖x‖ ^ 2) / m))
        ‖pairForm (E.scaledColumn c r) (Δ φ) h‖ ≤ bound ∧
          ‖pairForm (E.scaledColumn c r) φ (Δ h)‖ ≤ bound := by
  obtain ⟨D, hD, C₁, hC₁, h7⟩ := pairing_laplacian_bound_of_inputs hB3 hB5
  refine ⟨D, hD, C₁, hC₁, fun {Λ a} ha => ?_⟩
  obtain ⟨L₀, ρ₀, hρ₀, hL⟩ := h7 ha
  refine ⟨L₀, ρ₀, hρ₀, fun l hl hle M E c hsep K hK B hB r hr h4 hBr φ h hφ hh hsφ hsh Cφ Ch
    hCφ hCh => ?_⟩
  intro m n bound
  have hm : 0 < m :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  set IW := ∫ x in ball (0 : Phys) (B * r), E.shiftedStress c a K (c + x) with hIW
  set IC := ∫ x in ball (0 : Phys) (B * r), E.chartCount c a (c + x) with hIC
  set In := ∫ x in ball (0 : Phys) (B * r), n x with hIn
  set In2 := ∫ x in ball (0 : Phys) (B * r), n x / ‖x‖ ^ 2 with hIn2
  set Z := centreCharge M c with hZ
  set Y := r ^ 2 / m * IW + K * (r ^ 2 / m * IC) +
    Z * r * Real.sqrt (In / m) * Real.sqrt (r ^ 2 * In2 / m) with hY
  have hbound : bound = C₁ * B ^ 3 * Cφ * Ch * Y := rfl
  have eX : Z * r * Real.sqrt (In / m) * Real.sqrt (r ^ 2 * In2 / m) =
      r ^ 2 / m * (Z * Real.sqrt In * Real.sqrt In2) := by
    have h1 : Real.sqrt (In / m) = Real.sqrt In / Real.sqrt m := Real.sqrt_div' In hm.le
    have h2 : Real.sqrt (r ^ 2 * In2 / m) = r * Real.sqrt In2 / Real.sqrt m := by
      rw [Real.sqrt_div' _ hm.le, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    have hsm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
    calc Z * r * Real.sqrt (In / m) * Real.sqrt (r ^ 2 * In2 / m)
        = Z * r * (Real.sqrt In / Real.sqrt m) * (r * Real.sqrt In2 / Real.sqrt m) := by
          rw [h1, h2]
      _ = Z * r ^ 2 * Real.sqrt In * Real.sqrt In2 / (Real.sqrt m * Real.sqrt m) := by ring
      _ = r ^ 2 / m * (Z * Real.sqrt In * Real.sqrt In2) := by
          rw [hsm]
          ring
  have one : ∀ (φ h : Space → ℂ), IsTest φ → IsTest h → tsupport φ ⊆ ball 0 B →
      tsupport h ⊆ ball 0 B → ∀ Cφ Ch : ℝ, (∀ x, ‖φ x‖ ≤ Cφ) → (∀ x, ‖h x‖ ≤ Ch) →
      ‖pairForm (E.scaledColumn c r) (Δ φ) h‖ ≤ C₁ * B ^ 3 * Cφ * Ch * Y := by
    intro φ h hφ hh hsφ hsh Cφ Ch hCφ hCh
    obtain ⟨hφr, hsφr⟩ := slotPairing_isTest_comp_smul hφ hr hsφ
    obtain ⟨hhr, hshr⟩ := slotPairing_isTest_comp_smul hh hr hsh
    have hb := (hL l hl hle E c hsep K hK (B * r) (mul_pos hB hr) h4 hBr _ _ hφr hhr hsφr hshr
      Cφ Ch (fun x => hCφ _) (fun x => hCh _)).2.2.2
    have hΔr : (fun x => (Δ φ) (r⁻¹ • x)) =
        fun x => ((r ^ 2 : ℝ) : ℂ) * (Δ (fun y => φ (r⁻¹ • y))) x := by
      rw [laplacian_comp_smul φ (hφ.1.of_le (by simp)) r⁻¹]
      funext x
      show (Δ φ) (r⁻¹ • x) = ((r ^ 2 : ℝ) : ℂ) * ((r⁻¹ ^ 2 : ℝ) • (Δ φ) (r⁻¹ • x))
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        show r ^ 2 * r⁻¹ ^ 2 = 1 by field_simp, Complex.ofReal_one, one_mul]
    rw [scaledColumn_pairForm E c r hr, hΔr, slotPairing_pairForm_mul_left, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    calc (r ^ 3 * m)⁻¹ * (r ^ 2 *
          ‖pairForm (E.chartColumn c) (Δ fun y => φ (r⁻¹ • y)) fun x => h (r⁻¹ • x)‖)
        ≤ (r ^ 3 * m)⁻¹ * (r ^ 2 * (C₁ * Cφ * Ch * (B * r) ^ 3 *
            (IW + K * IC + Z * Real.sqrt In * Real.sqrt In2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
            (by positivity)
      _ = C₁ * B ^ 3 * Cφ * Ch * Y := by
          rw [hY, eX]
          field_simp
  refine ⟨one φ h hφ hh hsφ hsh Cφ Ch hCφ hCh, ?_⟩
  rw [pairForm_swap (E.scaledColumn c r) (Δ h) φ, RCLike.norm_conj, hbound]
  calc ‖pairForm (E.scaledColumn c r) (Δ h) φ‖ ≤ C₁ * B ^ 3 * Ch * Cφ * Y :=
        one h φ hh hφ hsh hsφ Ch Cφ hCh hCφ
    _ = C₁ * B ^ 3 * Cφ * Ch * Y := by ring

/-! ## B7 and B8 without inputs -/

/-- **The scaled pairing bound** (B8), both slots: `scaled_pairing_bound_of_inputs` with
`form_pair_bound` (B3) and `offDiagonal_form` (B5). -/
theorem scaled_pairing_bound :
    ∃ D ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ, ∃ ρ₀ > (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ K ≥ D / a ^ 2, ∀ B > (0 : ℝ), ∀ r > (0 : ℝ),
        4 * (B * r) ≤ a / 24 → B * r ≤ ρ₀ →
      ∀ φ h : Space → ℂ, IsTest φ → IsTest h →
        tsupport φ ⊆ ball 0 B → tsupport h ⊆ ball 0 B →
      ∀ Cφ Ch : ℝ, (∀ x, ‖φ x‖ ≤ Cφ) → (∀ x, ‖h x‖ ≤ Ch) →
        let m := (E.gaussMass c r).toReal
        let n : Phys → ℝ := fun x => E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))
        let bound := C₁ * B ^ 3 * Cφ * Ch *
          (r ^ 2 / m * (∫ x in ball (0 : Phys) (B * r), E.shiftedStress c a K (c + x)) +
            K * (r ^ 2 / m * ∫ x in ball (0 : Phys) (B * r), E.chartCount c a (c + x)) +
            centreCharge M c * r * Real.sqrt ((∫ x in ball (0 : Phys) (B * r), n x) / m) *
              Real.sqrt (r ^ 2 * (∫ x in ball (0 : Phys) (B * r), n x / ‖x‖ ^ 2) / m))
        ‖pairForm (E.scaledColumn c r) (Δ φ) h‖ ≤ bound ∧
          ‖pairForm (E.scaledColumn c r) φ (Δ h)‖ ≤ bound :=
  scaled_pairing_bound_of_inputs form_pair_bound offDiagonal_form

end ThermalCrystals.Ground
