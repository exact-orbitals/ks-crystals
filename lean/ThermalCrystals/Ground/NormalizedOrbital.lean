module

public import ThermalCrystals.WeakDerivative
public import ThermalCrystals.CompactRangeChainRule
public import ThermalCrystals.QuotientDensityGradient
public import ThermalCrystals.InteriorQuotientH2
public import ThermalCrystals.Ground.BlochCoefficientsSummable
public import ThermalCrystals.GridTargetEnergy
public import ThermalCrystals.FourierCoefficients
public import ThermalCrystals.L2Norm
public import ThermalCrystals.MeasurableEigen

/-!
# An orbital divided by the square root of a density

For a bounded eigenfunction `φ` of `h_v(κ)` with `v ∈ L²` and a density `d ≥ m > 0` with
`Δd ∈ L²`, the function `u = φ / √d` has two weak derivatives in `L²`. Its Laplacian is
`Δ_D u = 2 (v + |ρ|²/2 - Δd/(4d) - ε) u - 2 ρ · Du`, where `ρ = ∇d / (2d)`.
-/

open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open ThermalCrystals.Quotient

/-- The gradient of a bounded eigenfunction is in `H¹`, and its divergence is `2 (v - ε) φ`. -/
theorem orbital_hessian {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ} {ε : ℝ}
    (hv : MemLp v 2 μcell) (he : IsWeakEigen L v κ φ ε) (hb : MemLp φ ∞ μcell) :
    ∃ hP : ∀ i, MemH1 (covGrad L κ he.1.1 i), ∀ᵐ x ∂μcell,
      ∑ i, covGrad L κ (hP i) i x = (2 * (v x - ε) : ℝ) * φ x := by
  let p (x : Cell) : ℂ := ((2 * (ε : ℂ)) * φ x) + (-2) * (φ x * (v x : ℂ))
  have h1 : MemLp (fun x => φ x * (v x : ℂ)) 2 μcell := hb.fun_mul (r := 2) hv.ofReal
  have hp : MemLp p 2 μcell := (he.1.1.1.const_mul _).add (h1.const_mul _)
  have hc (n) : coeff p n = ((2 * L.kin κ n : ℝ) : ℂ) * coeff φ n := by
    have hm (c : ℂ) (u : Cell → ℂ) : coeff (fun x => c * u x) n = c * coeff u n := by
      simp only [coeff, mul_left_comm _ c, integral_const_mul]
    rw [coeff_add_of_integrable ((he.1.1.1.const_mul _).integrable one_le_two)
      ((h1.const_mul _).integrable one_le_two), hm, hm]
    push_cast
    linear_combination (-2) * eigen_coeff (hv.integrable one_le_two) he n
  have hF := hessian_of_symbol L κ he.1.1 (hp.toLp p) fun n => by
    rw [coeff_congr_ae hp.coeFn_toLp, hc]
  refine ⟨hF, ?_⟩
  have hi (i) : Integrable (covGrad L κ (hF i) i) μcell := (Lp.memLp _).integrable one_le_two
  have hs := integrable_finsetSum Finset.univ fun i _ => hi i
  have hz := Uniqueness.ae_zero_of_coeff_zero (hs.add (hp.integrable one_le_two)) fun n => by
    rw [show coeff (_ + p) n = _ from coeff_add_of_integrable hs (hp.integrable one_le_two) n, hc,
      coeff_finsetSum _ fun i _ => hi i]
    simp only [coeff_covGrad, Lattice.kin, Fin.sum_univ_three]
    push_cast
    linear_combination ((L.momentum κ n 0 : ℂ) ^ 2 + (L.momentum κ n 1 : ℂ) ^ 2 +
      (L.momentum κ n 2 : ℂ) ^ 2) * coeff φ n * Complex.I_sq
  filter_upwards [hz] with x hx
  simp only [Pi.add_apply, Pi.zero_apply, p] at hx
  push_cast
  linear_combination hx

/-- Real powers of a function with values in `[m, M]`, `m > 0`. -/
theorem weakDeriv_rpow {L : Lattice} {d : Cell → ℝ} {D : Fin 3 → Cell → ℝ}
    (h : ∀ i, WeakDeriv L 0 i (fun x => (d x : ℂ)) fun x => (D i x : ℂ)) (hd : MemLp d 2 μcell)
    (hD : ∀ i, MemLp (D i) 2 μcell) {m M : ℝ} (hm : 0 < m) (hr : ∀ᵐ x ∂μcell, d x ∈ Icc m M)
    (s : ℝ) (i : Fin 3) :
    WeakDeriv L 0 i (fun x => ((d x ^ s : ℝ) : ℂ))
      fun x => ((s * d x ^ (s - 1) * D i x : ℝ) : ℂ) := by
  obtain ⟨hd1, hg⟩ := WeakDeriv.memH1 h hd.ofReal fun i => (hD i).ofReal
  have hmM : m ≤ M := by
    obtain ⟨x, hx⟩ := hr.exists
    exact hx.1.trans hx.2
  have h0 (t) (ht : t ∈ Icc m M) : t ≠ 0 := (hm.trans_le ht.1).ne'
  obtain ⟨hF, hG⟩ := BottomLower.covGrad_compact_chain L hmM hd1 hr (fun t => t ^ s)
    (fun t => s * t ^ (s - 1)) (by fun_prop) (by fun_prop)
    (fun t ht => (Real.hasDerivAt_rpow_const (.inl (h0 t ht))).hasDerivWithinAt)
    (fun t ht => (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (.inl (h0 t ht)))).continuousWithinAt)
  refine (WeakDeriv.of_covGrad hF i).congr .rfl ?_
  filter_upwards [hG i, hg i] with x hx hy
  rw [hx, hy]
  push_cast
  ring

/-- The divergence of the gradient is the Laplacian. -/
theorem divergence_eq_laplacian {L : Lattice} {d l : Cell → ℝ} (h : IsLaplacian L d l)
    (hl : MemLp l 2 μcell) (hd1 : MemH1 fun x => (d x : ℂ))
    (hG1 : ∀ i, MemH1 (covGrad L 0 hd1 i)) :
    ∀ᵐ x ∂μcell, ∑ i, (covGrad L 0 (hG1 i) i x).re = l x := by
  have hi (i) : Integrable (covGrad L 0 (hG1 i) i) μcell := (Lp.memLp _).integrable one_le_two
  have hs := integrable_finsetSum Finset.univ fun i _ => hi i
  have hl' : Integrable (fun x => (-1 : ℂ) * (l x : ℂ)) μcell :=
    (hl.integrable one_le_two).ofReal.const_mul _
  have hz := Uniqueness.ae_zero_of_coeff_zero (hs.add hl') fun n => by
    rw [show coeff (_ + fun x => (-1 : ℂ) * (l x : ℂ)) n = _ from coeff_add_of_integrable hs hl' n,
      coeff_finsetSum _ fun i _ => hi i,
      show coeff (fun x => (-1 : ℂ) * (l x : ℂ)) n = -1 * coeff (fun x => (l x : ℂ)) n by
        simp only [coeff, mul_left_comm _ (-1 : ℂ), integral_const_mul], h.2.2]
    simp only [coeff_covGrad, Lattice.lapSymbol, Lattice.kin, Fin.sum_univ_three]
    push_cast
    linear_combination ((L.momentum 0 n 0 : ℂ) ^ 2 + (L.momentum 0 n 1 : ℂ) ^ 2 +
      (L.momentum 0 n 2 : ℂ) ^ 2) * coeff (fun x => (d x : ℂ)) n * Complex.I_sq
  filter_upwards [hz] with x hx
  have := congrArg Complex.re hx
  simp only [Pi.add_apply, Pi.zero_apply, Complex.add_re, Complex.re_sum, Complex.zero_re,
    neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re] at this
  linarith

/-- First and second derivatives of a real function with square integrable Laplacian. -/
theorem density_hessian (L : Lattice) : ∃ C > (0 : ℝ), ∀ {d l : Cell → ℝ}, IsLaplacian L d l →
    MemLp d 2 μcell → MemLp l 2 μcell → ∃ (D : Fin 3 → Cell → ℝ) (Q : Fin 3 → Fin 3 → Cell → ℝ),
      (∀ i, MemLp (D i) 6 μcell ∧
        lpNorm (D i) 6 μcell ≤ C * (lpNorm d 2 μcell + lpNorm l 2 μcell)) ∧
      (∀ i j, MemLp (Q i j) 2 μcell) ∧
      (∀ i, WeakDeriv L 0 i (fun x => (d x : ℂ)) fun x => (D i x : ℂ)) ∧
      (∀ i j, WeakDeriv L 0 j (fun x => (D i x : ℂ)) fun x => (Q i j x : ℂ)) ∧
      ∀ᵐ x ∂μcell, ∑ i, Q i i x = l x := by
  obtain ⟨C, hC, hb⟩ := density_gradient_L6
  have hf : 0 < densityGradFactor L := by
    have := kinCoercConst_pos L
    unfold densityGradFactor
    positivity
  refine ⟨C * √(densityGradFactor L), by positivity, fun {d l} h hd hl => ?_⟩
  have hd1 : MemH1 fun x => (d x : ℂ) := memH1_of_isLaplacian_L2 L h hd hl
  have hG1 (i) : MemH1 (covGrad L 0 hd1 i) := (hb L d l h hd hl i).1
  have h6 (i) : MemLp (covGrad L 0 hd1 i) 6 μcell := (hb L d l h hd hl i).2.1
  have hn (i) : lpNorm (covGrad L 0 hd1 i) 6 μcell ≤
      C * √(densityGradFactor L) * (lpNorm d 2 μcell + lpNorm l 2 μcell) := (hb L d l h hd hl i).2.2
  let D (i : Fin 3) (x : Cell) : ℝ := (covGrad L 0 hd1 i x).re
  let Q (i j : Fin 3) (x : Cell) : ℝ := (covGrad L 0 (hG1 i) j x).re
  have hD (i) : lpNorm (D i) 6 μcell ≤ lpNorm (covGrad L 0 hd1 i) 6 μcell :=
    (lpNorm_mono_real (h6 i).norm fun x => Complex.abs_re_le_norm _).trans_eq
      (lpNorm_norm (h6 i).aestronglyMeasurable _)
  have hDL (i) : MemLp (D i) 6 μcell := (h6 i).re
  have hQL (i j) : MemLp (Q i j) 2 μcell := (Lp.memLp (covGrad L 0 (hG1 i) j)).re
  have w1 (i) : WeakDeriv L 0 i (fun x => (d x : ℂ)) fun x => (D i x : ℂ) :=
    (WeakDeriv.of_covGrad hd1 i).re
  have w2 (i j) : WeakDeriv L 0 j (fun x => (D i x : ℂ)) fun x => (Q i j x : ℂ) :=
    (WeakDeriv.of_covGrad (hG1 i) j).re
  exact ⟨D, Q, fun i => ⟨hDL i, (hD i).trans (hn i)⟩, hQL, w1, w2,
    divergence_eq_laplacian h hl hd1 hG1⟩

/-- The product of a bounded function with two weak derivatives in the fibre `κ` and a bounded
periodic function with two weak derivatives. -/
theorem mul_hessian {L : Lattice} {κ : Fin 3 → ℝ} {φ t : Cell → ℂ} (hφ : MemH1 φ)
    (hb : MemLp φ ∞ μcell) (hP : ∀ i, MemH1 (covGrad L κ hφ i)) (ht : MemLp t ∞ μcell)
    {t₁ : Fin 3 → Cell → ℂ} {t₂ : Fin 3 → Fin 3 → Cell → ℂ} (m₁ : ∀ i, MemLp (t₁ i) 4 μcell)
    (m₂ : ∀ i j, MemLp (t₂ i j) 2 μcell) (W₁ : ∀ i, WeakDeriv L 0 i t (t₁ i))
    (W₂ : ∀ i j, WeakDeriv L 0 j (t₁ i) (t₂ i j)) :
    ∃ (hu : MemH1 fun x => φ x * t x) (hΨ : ∀ i, MemH1 (covGrad L κ hu i)),
      (∀ i, (covGrad L κ hu i : Cell → ℂ) =ᵐ[μcell]
        fun x => covGrad L κ hφ i x * t x + φ x * t₁ i x) ∧
      ∀ i j, (covGrad L κ (hΨ i) j : Cell → ℂ) =ᵐ[μcell] fun x =>
        (covGrad L κ (hP i) j x * t x + covGrad L κ hφ i x * t₁ j x) +
          (covGrad L κ hφ j x * t₁ i x + φ x * t₂ i j x) := by
  have ht2 : MemLp t 2 μcell := ht.mono_exponent le_top
  have m₁' (i) : MemLp (t₁ i) 2 μcell := (m₁ i).mono_exponent (by norm_num)
  have p₂ (i) : MemLp (covGrad L κ hφ i) 2 μcell := Lp.memLp _
  have p₄ (i) : MemLp (covGrad L κ hφ i) 4 μcell := memLp_four_of_memH1 (hP i)
  have q (i j) : MemLp (covGrad L κ (hP i) j) 2 μcell := Lp.memLp _
  have V₁ (i) := (WeakDeriv.of_covGrad (L := L) (κ := κ) hφ i).mul (W₁ i) hφ.1 ht2 (p₂ i) (m₁' i)
  have V₂ (i j) := ((WeakDeriv.of_covGrad (L := L) (κ := κ) (hP i) j).mul (W₁ j) (p₂ i) ht2
    (q i j) (m₁' j)).add ((WeakDeriv.of_covGrad (L := L) (κ := κ) hφ j).mul (W₂ i j) hφ.1 (m₁' i)
      (p₂ j) (m₂ i j))
  simp only [add_zero] at V₁ V₂
  have n₁ (i) : MemLp (fun x => covGrad L κ hφ i x * t x + φ x * t₁ i x) 2 μcell :=
    ((p₂ i).fun_mul (r := 2) ht).add (hb.fun_mul (r := 2) (m₁' i))
  obtain ⟨hu, hu₁⟩ := WeakDeriv.memH1 V₁ (hb.fun_mul (r := 2) ht2) n₁
  have hΨ' (i) := WeakDeriv.memH1 (V₂ i) (n₁ i) fun j =>
    (((q i j).fun_mul (r := 2) ht).add ((p₄ i).fun_mul (r := 2) (m₁ j))).add
      (((p₄ j).fun_mul (r := 2) (m₁ i)).add (hb.fun_mul (r := 2) (m₂ i j)))
  have hΨ (i) : MemH1 (covGrad L κ hu i) := MeasurableEigen.memH1_congr_ae (hu₁ i).symm (hΨ' i).choose
  exact ⟨hu, hΨ, hu₁, fun i j =>
    ((WeakDeriv.of_covGrad (L := L) (κ := κ) (hΨ i) j).congr (hu₁ i) .rfl).unique (V₂ i j)⟩

/-- Two weak derivatives of a real power of a density with values in `[m, M]`, `m > 0`. -/
theorem rpow_hessian {L : Lattice} {d : Cell → ℝ} {D : Fin 3 → Cell → ℝ}
    {Q : Fin 3 → Fin 3 → Cell → ℝ} (hd : MemLp d 2 μcell) (hD : ∀ i, MemLp (D i) 6 μcell)
    (hQ : ∀ i j, MemLp (Q i j) 2 μcell)
    (w₁ : ∀ i, WeakDeriv L 0 i (fun x => (d x : ℂ)) fun x => (D i x : ℂ))
    (w₂ : ∀ i j, WeakDeriv L 0 j (fun x => (D i x : ℂ)) fun x => (Q i j x : ℂ)) {m M : ℝ}
    (hm : 0 < m) (hr : ∀ᵐ x ∂μcell, d x ∈ Icc m M) (a : ℝ) :
    MemLp (fun x => ((d x ^ a : ℝ) : ℂ)) ∞ μcell ∧
    (∀ i, MemLp (fun x => ((a * d x ^ (a - 1) * D i x : ℝ) : ℂ)) 4 μcell) ∧
    (∀ i j, MemLp (fun x => ((a * ((a - 1) * d x ^ (a - 1 - 1) * D j x * D i x +
      d x ^ (a - 1) * Q i j x) : ℝ) : ℂ)) 2 μcell) ∧
    (∀ i, WeakDeriv L 0 i (fun x => ((d x ^ a : ℝ) : ℂ))
      fun x => ((a * d x ^ (a - 1) * D i x : ℝ) : ℂ)) ∧
    ∀ i j, WeakDeriv L 0 j (fun x => ((a * d x ^ (a - 1) * D i x : ℝ) : ℂ)) fun x =>
      ((a * ((a - 1) * d x ^ (a - 1 - 1) * D j x * D i x + d x ^ (a - 1) * Q i j x) : ℝ) : ℂ) := by
  have hD4 (i) : MemLp (D i) 4 μcell := (hD i).mono_exponent (by norm_num)
  have hD2 (i) : MemLp (D i) 2 μcell := (hD i).mono_exponent (by norm_num)
  have hdm : AEMeasurable d μcell := hd.aestronglyMeasurable.aemeasurable
  have hp (s : ℝ) : MemLp (fun x => d x ^ s) ∞ μcell := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc m M)
      (f := fun t : ℝ => t ^ s) fun t ht =>
        (Real.continuousAt_rpow_const _ _ (.inl (hm.trans_le ht.1).ne')).continuousWithinAt
    refine MemLp.of_bound (hdm.pow_const s).aestronglyMeasurable B ?_
    filter_upwards [hr] with x hx using hB _ hx
  have hp2 (s : ℝ) : MemLp (fun x => d x ^ s) 2 μcell := (hp s).mono_exponent le_top
  have b₁ (c s : ℝ) {q : ℝ≥0∞} {f : Cell → ℝ} (hf : MemLp f q μcell) :
      MemLp (fun x => c * d x ^ s * f x) q μcell := ((hp s).const_mul c).fun_mul (r := q) hf
  have T (s i) := weakDeriv_rpow w₁ hd hD2 hm hr s i
  refine ⟨(hp a).ofReal, fun i => (b₁ _ _ (hD4 i)).ofReal, fun i j => ?_, T a, fun i j => ?_⟩
  · exact ((((b₁ _ _ (hD4 j)).fun_mul (r := 2) (hD4 i)).add
      ((hp _).fun_mul (r := 2) (hQ i j))).const_mul a).ofReal
  · have h := ((T (a - 1) j).mul (w₂ i j) (hp2 _).ofReal (hD2 i).ofReal (b₁ _ _ (hD2 j)).ofReal
      (hQ i j).ofReal).const_mul (a : ℂ)
    rw [add_zero] at h
    refine h.congr (.of_forall fun x => ?_) (.of_forall fun x => ?_)
    · push_cast
      ring
    · push_cast
      ring

/-- **An orbital divided by the square root of the density.** Here `D` and `Q` are the first and
second derivatives of the density `d`, and `l` is its Laplacian. -/
theorem normalized_orbital {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ} {ε : ℝ}
    (hv : MemLp v 2 μcell) (he : IsWeakEigen L v κ φ ε) (hb : MemLp φ ∞ μcell)
    {d l : Cell → ℝ} {D : Fin 3 → Cell → ℝ} {Q : Fin 3 → Fin 3 → Cell → ℝ}
    (hd : MemLp d 2 μcell) (hD : ∀ i, MemLp (D i) 6 μcell) (hQ : ∀ i j, MemLp (Q i j) 2 μcell)
    (w₁ : ∀ i, WeakDeriv L 0 i (fun x => (d x : ℂ)) fun x => (D i x : ℂ))
    (w₂ : ∀ i j, WeakDeriv L 0 j (fun x => (D i x : ℂ)) fun x => (Q i j x : ℂ))
    (tr : ∀ᵐ x ∂μcell, ∑ i, Q i i x = l x) {m M : ℝ} (hm : 0 < m)
    (hr : ∀ᵐ x ∂μcell, d x ∈ Icc m M) :
    ∃ (hu : MemH1 fun x => φ x * ((d x ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
      (hΨ : ∀ i, MemH1 (covGrad L κ hu i)), ∀ᵐ x ∂μcell,
      ∑ i, covGrad L κ (hΨ i) i x =
        (2 * (v x + (∑ i, (D i x / (2 * d x)) ^ 2) / 2 - l x / (4 * d x)) : ℝ) *
          (φ x * ((d x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) -
        2 * ((ε : ℂ) * (φ x * ((d x ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) -
        2 * ∑ i, ((D i x / (2 * d x) : ℝ) : ℂ) * covGrad L κ hu i x := by
  obtain ⟨hP, hH⟩ := orbital_hessian hv he hb
  obtain ⟨ht, m₁, m₂, W₁, W₂⟩ := rpow_hessian hd hD hQ w₁ w₂ hm hr (-1 / 2)
  obtain ⟨hu, hΨ, h₁, h₂⟩ := mul_hessian he.1.1 hb hP ht m₁ m₂ W₁ W₂
  refine ⟨hu, hΨ, ?_⟩
  filter_upwards [hH, tr, hr, ae_all_iff.mpr h₁, ae_all_iff.mpr fun i => h₂ i i]
    with x hH tr hr h₁ h₂
  have hd0 : 0 < d x := hm.trans_le hr.1
  set t : ℝ := d x ^ (-1 / 2 : ℝ) with ht
  have h3 : d x ^ (-1 / 2 - 1 : ℝ) = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  have h5 : d x ^ (-1 / 2 - 1 - 1 : ℝ) = t ^ 5 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  have hi : (d x)⁻¹ = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le, ← Real.rpow_neg_one]; norm_num
  have hρ (i) : D i x / (2 * d x) = D i x * t ^ 2 / 2 := by rw [← hi]; field_simp
  have hl : l x / (4 * d x) = l x * t ^ 2 / 4 := by rw [← hi]; field_simp
  simp only [h₂, h₁, hρ, hl, h3, h5, Fin.sum_univ_three] at hH tr ⊢
  rw [← tr]
  push_cast at hH ⊢
  linear_combination (t : ℂ) * hH

end ThermalCrystals.Ground
