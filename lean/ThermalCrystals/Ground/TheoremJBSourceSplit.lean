import ThermalCrystals.Ground.TheoremJBSourceColumn
import ThermalCrystals.Ground.TheoremJTaylorRemainder

/-!
# Theorem J (R-inst-B): Taylor split of a tested multiplier source on one sphere

Abstract form of the per-volume split of `⟨Θ, [M[f] F]_k(r)⟩`. On one sphere of radius `r > 0`:
the symbols `f(x)` are bounded and depend continuously (in operator norm) on `x`, the column `F` is
integrable, and `Θ` vanishes off a measurable set `G`. For any bounded coefficient symbols
`a j ι` (`j ≤ N`, `ι : Fin j → Fin 3`), with `rem(x) = f(x) − Σ_{j, ι} x^ι a_{j,ι}/j!`,

`⟨Θ, [M[f] F]_k(r)⟩ = Σ_{j, ι} ⟨M[a_{j,ι}] Θ, [x^ι F]_k(r)⟩ / j! + ∫ Y_k(ω) ⟨Θ, M[1_G rem(rω)] F(rω)⟩ dσ`

(`tested_angCoeff_split`). The monomials are `monoPoly ι = ∏ₜ X_{ι t}`, homogeneous of degree `j`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat InnerProductSpace
namespace ThermalCrystals.Ground

/-- The monomial `∏ₜ X_{ι t}`. -/
def monoPoly {j : ℕ} (ι : Fin j → Fin 3) : Poly3 := ∏ t, MvPolynomial.X (ι t)

theorem peval_monoPoly {j : ℕ} (ι : Fin j → Fin 3) (x : Phys) :
    peval (monoPoly ι) x = ∏ t, x (ι t) := by
  simp [monoPoly, peval]

theorem monoPoly_isHomogeneous {j : ℕ} (ι : Fin j → Fin 3) : (monoPoly ι).IsHomogeneous j := by
  have h := MvPolynomial.IsHomogeneous.prod (R := ℝ) Finset.univ (fun t => MvPolynomial.X (ι t))
    (fun _ => 1) (fun t _ => MvPolynomial.isHomogeneous_X ℝ (ι t))
  simpa [monoPoly] using h

theorem inner_real_smul_right {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Θ v : K) (t : ℝ) : inner ℂ Θ (t • v) = (t : ℂ) * inner ℂ Θ v := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]; rfl

section
variable {S : Lattice} {n : ℕ}

/-- Linearity of `g ↦ ⟨Θ, M[g] u⟩` over a finite sum. -/
theorem inner_spectatorMul'_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {g : ι → ColumnIndex' n → ℝ} (hg : ∀ i, BddSymbol (g i)) (Θ u : ColumnSpace' S n) :
    inner ℂ Θ (spectatorMul' S n (fun p => ∑ i ∈ s, c i * g i p) u) =
      ∑ i ∈ s, (c i : ℂ) * inner ℂ Θ (spectatorMul' S n (g i) u) := by
  rw [spectatorMul'_sum s fun i _ => (hg i).const_mul (c i)]
  rw [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spectatorMul'_smul (hg i) (c i), smul_apply, inner_smul_right]

end

/-- A continuous real weight on the sphere times an integrable function is integrable. -/
theorem integrable_sphere_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {w : sphere (0 : Phys) 1 → ℝ} (hw : Continuous w) {u : sphere (0 : Phys) 1 → H}
    (hu : Integrable u sphMeasure) : Integrable (fun ω => w ω • u ω) sphMeasure := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine Integrable.mono' (hu.norm.const_mul B) (hw.aestronglyMeasurable.smul hu.1)
    (ae_of_all _ fun ω => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB ω (mem_univ _)) (norm_nonneg _)

section
variable {S : Lattice} {n : ℕ}

/-- **Taylor split of a tested multiplier source on one sphere.** -/
theorem tested_angCoeff_split (k : SphIdx) {r : ℝ} (F : Phys → ColumnSpace' S n)
    (hF : Integrable (fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys))) sphMeasure)
    (f : Phys → ColumnIndex' n → ℝ) (hf : ∀ ω : sphere (0 : Phys) 1, BddSymbol (f (r • (ω : Phys))))
    (hfc : Continuous fun ω : sphere (0 : Phys) 1 => spectatorMul' S n (f (r • (ω : Phys))))
    {G : Set (ColumnIndex' n)} (hG : MeasurableSet G) {Θ : ColumnSpace' S n}
    (hΘ : ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → p ∈ G)
    (N : ℕ) (a : (j : ℕ) → (Fin j → Fin 3) → ColumnIndex' n → ℝ)
    (ha : ∀ j ι, BddSymbol (a j ι)) :
    let rem : Phys → ColumnIndex' n → ℝ := fun x p => f x p -
      ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3, ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * a j ι p
    inner ℂ Θ (angCoeff k (fun x => spectatorMul' S n (f x) (F x)) r) =
      (∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3, ((j ! : ℝ)⁻¹ : ℂ) *
        inner ℂ (spectatorMul' S n (a j ι) Θ) (angCoeff k (fun x => peval (monoPoly ι) x • F x) r)) +
      ∫ ω, (Yk k ω : ℂ) * inner ℂ Θ
        (spectatorMul' S n (G.indicator (rem (r • (ω : Phys)))) (F (r • (ω : Phys)))) ∂sphMeasure := by
  intro rem
  let σ := sphMeasure
  let u : sphere (0 : Phys) 1 → ColumnSpace' S n := fun ω => F (r • (ω : Phys))
  let T : sphere (0 : Phys) 1 → ColumnSpace' S n →L[ℂ] ColumnSpace' S n := fun ω =>
    spectatorMul' S n (f (r • (ω : Phys)))
  let c : (j : ℕ) → (Fin j → Fin 3) → sphere (0 : Phys) 1 → ℝ := fun j ι ω =>
    (j ! : ℝ)⁻¹ * ∏ t, (r • (ω : Phys)) (ι t)
  have hYc : Continuous fun ω : sphere (0 : Phys) 1 => Yk k ω :=
    (continuous_Yk k).comp continuous_subtype_val
  have hcc : ∀ j ι, Continuous (c j ι) := by
    intro j ι
    have h : Continuous fun ω : sphere (0 : Phys) 1 => ∏ t, (r • (ω : Phys)) (ι t) :=
      continuous_finsetProd _ fun t _ =>
        ((continuous_apply (ι t)).comp (PiLp.continuous_ofLp 2 _)).comp
          (continuous_subtype_val.const_smul r)
    exact continuous_const.mul h
  -- integrability of the full integrand
  obtain ⟨BT, hBT⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  have hTu : Integrable (fun ω => T ω (u ω)) σ := by
    refine Integrable.mono' (hF.norm.const_mul BT) ?_ (ae_of_all _ fun (ω : sphere (0 : Phys) 1) => ?_)
    · exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hfc.aestronglyMeasurable.prodMk hF.1))
    · exact ((T ω).le_opNorm (u ω)).trans (mul_le_mul_of_nonneg_right (hBT ω (mem_univ _)) (norm_nonneg _))
  have hV : Integrable (fun ω : sphere (0 : Phys) 1 => Yk k ω • T ω (u ω)) σ := integrable_sphere_smul hYc hTu
  -- Step B: the tested coefficient as a scalar integral
  have hB : inner ℂ Θ (angCoeff k (fun x => spectatorMul' S n (f x) (F x)) r) =
      ∫ ω : sphere (0 : Phys) 1, (Yk k ω : ℂ) * inner ℂ Θ (T ω (u ω)) ∂σ := by
    change inner ℂ Θ (∫ ω : sphere (0 : Phys) 1, Yk k ω • T ω (u ω) ∂σ) = _
    rw [← integral_inner hV Θ]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact inner_real_smul_right _ _ _
  -- Step C: pointwise split
  have hrem : ∀ ω : sphere (0 : Phys) 1, BddSymbol (G.indicator (rem (r • (ω : Phys)))) := by
    intro ω
    refine BddSymbol.indicator ?_ hG
    have hs := BddSymbol.sum (Finset.range (N + 1)) (F := fun j p => ∑ ι : Fin j → Fin 3,
      ((j ! : ℝ)⁻¹ * ∏ t, (r • (ω : Phys)) (ι t)) * a j ι p) fun j _ =>
        BddSymbol.sum Finset.univ fun ι _ => (ha j ι).const_mul _
    have := (hf ω).add (hs.const_mul (-1))
    convert this using 1
    funext p
    simp only [rem, Pi.add_apply]
    ring
  have hC : ∀ ω : sphere (0 : Phys) 1, (Yk k ω : ℂ) * inner ℂ Θ (T ω (u ω)) =
      (∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
        ((Yk k ω * c j ι ω : ℝ) : ℂ) * inner ℂ (spectatorMul' S n (a j ι) Θ) (u ω)) +
      (Yk k ω : ℂ) * inner ℂ Θ (spectatorMul' S n (G.indicator (rem (r • (ω : Phys)))) (u ω)) := by
    intro ω
    have hcut := inner_spectatorMul'_indicator (hf ω) hG hΘ (u ω)
    have hsplit : G.indicator (f (r • (ω : Phys))) = fun p =>
        (∑ j ∈ Finset.range (N + 1), (1 : ℝ) * (fun p => ∑ ι : Fin j → Fin 3,
          c j ι ω * G.indicator (a j ι) p) p) +
        G.indicator (rem (r • (ω : Phys))) p := by
      funext p
      by_cases hp : p ∈ G
      · simp only [indicator_of_mem hp, rem, one_mul, c]
        ring
      · simp only [indicator_of_notMem hp, mul_zero, Finset.sum_const_zero, add_zero]
    have hbj : ∀ j, BddSymbol fun p => ∑ ι : Fin j → Fin 3, c j ι ω * G.indicator (a j ι) p :=
      fun j => BddSymbol.sum Finset.univ fun ι _ => ((ha j ι).indicator hG).const_mul _
    have hb1 : BddSymbol fun p => ∑ j ∈ Finset.range (N + 1), (1 : ℝ) *
        (fun p => ∑ ι : Fin j → Fin 3, c j ι ω * G.indicator (a j ι) p) p :=
      BddSymbol.sum _ fun j _ => (hbj j).const_mul 1
    change (Yk k ω : ℂ) * inner ℂ Θ (spectatorMul' S n (f (r • (ω : Phys))) (u ω)) = _
    rw [hcut, hsplit, show (fun p => (∑ j ∈ Finset.range (N + 1), (1 : ℝ) * (fun p =>
        ∑ ι : Fin j → Fin 3, c j ι ω * G.indicator (a j ι) p) p) +
        G.indicator (rem (r • (ω : Phys))) p) = (fun p => ∑ j ∈ Finset.range (N + 1), (1 : ℝ) *
        (fun p => ∑ ι : Fin j → Fin 3, c j ι ω * G.indicator (a j ι) p) p) +
        G.indicator (rem (r • (ω : Phys))) from rfl,
      spectatorMul'_add hb1 (hrem ω), add_apply, inner_add_right,
      inner_spectatorMul'_sum _ _ hbj, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_spectatorMul'_sum _ _ (fun ι => (ha j ι).indicator hG), Finset.mul_sum]
    simp only [Complex.ofReal_one, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [← inner_spectatorMul'_indicator (ha j ι) hG hΘ, inner_spectatorMul'_left (ha j ι)]
    push_cast
    ring
  -- Step D/E: integrate
  have hq : ∀ j (ι : Fin j → Fin 3), Integrable (fun ω : sphere (0 : Phys) 1 =>
      ((Yk k ω * c j ι ω : ℝ) : ℂ) * inner ℂ (spectatorMul' S n (a j ι) Θ) (u ω)) σ := by
    intro j ι
    have h1 : Integrable (fun ω : sphere (0 : Phys) 1 =>
        inner ℂ (spectatorMul' S n (a j ι) Θ) (u ω)) σ := hF.const_inner _
    have h2 : Continuous (fun ω : sphere (0 : Phys) 1 => Yk k ω * c j ι ω) := hYc.mul (hcc j ι)
    have := integrable_sphere_smul h2 h1
    refine this.congr (ae_of_all _ fun ω => ?_)
    exact Complex.real_smul
  have hE : ∀ j (ι : Fin j → Fin 3), ∫ ω, ((Yk k ω * c j ι ω : ℝ) : ℂ) *
      inner ℂ (spectatorMul' S n (a j ι) Θ) (u ω) ∂σ = ((j ! : ℝ)⁻¹ : ℂ) *
        inner ℂ (spectatorMul' S n (a j ι) Θ) (angCoeff k (fun x => peval (monoPoly ι) x • F x) r) := by
    intro j ι
    have hP : Continuous fun ω : sphere (0 : Phys) 1 => Yk k ω * peval (monoPoly ι) (r • (ω : Phys)) := by
      refine hYc.mul ?_
      simp only [peval_monoPoly]
      exact continuous_finsetProd _ fun t _ =>
        ((continuous_apply (ι t)).comp (PiLp.continuous_ofLp 2 _)).comp
          (continuous_subtype_val.const_smul r)
    have hW := integrable_sphere_smul hP hF
    have e : angCoeff k (fun x => peval (monoPoly ι) x • F x) r = ∫ ω : sphere (0 : Phys) 1,
        (Yk k ω * peval (monoPoly ι) (r • (ω : Phys))) • u ω ∂σ := by
      unfold angCoeff
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [mul_smul, u]; rfl
    rw [e, ← integral_inner hW, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    erw [inner_real_smul_right]
    rw [peval_monoPoly]
    simp only [c]
    push_cast
    ring
  rw [hB]
  have hsum : Integrable (fun ω : sphere (0 : Phys) 1 => ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
      ((Yk k ω * c j ι ω : ℝ) : ℂ) * inner ℂ (spectatorMul' S n (a j ι) Θ) (u ω)) σ :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun ι _ => hq j ι
  have htot : Integrable (fun ω : sphere (0 : Phys) 1 => (Yk k ω : ℂ) * inner ℂ Θ (T ω (u ω))) σ := by
    have := hV.const_inner (𝕜 := ℂ) Θ
    exact this.congr (ae_of_all _ fun ω => inner_real_smul_right _ _ _)
  have hR : Integrable (fun ω : sphere (0 : Phys) 1 => (Yk k ω : ℂ) * inner ℂ Θ
      (spectatorMul' S n (G.indicator (rem (r • (ω : Phys)))) (u ω))) σ := by
    refine (htot.sub hsum).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    rw [hC ω]
    ring
  rw [integral_congr_ae (ae_of_all _ hC), integral_add hsum hR, integral_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun ι _ => hq j ι]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun ι _ => hq j ι]
  exact Finset.sum_congr rfl fun ι _ => hE j ι


end

end ThermalCrystals.Ground
