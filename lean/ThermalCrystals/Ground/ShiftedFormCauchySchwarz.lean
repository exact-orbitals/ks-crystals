module

public import ThermalCrystals.Ground.ColumnChartCoordinates

/-!
# Positive form Cauchy–Schwarz for the shifted spectator form

Throughout `S = Λ.supercell l hl`, `n = spectators M l`, `z = greenProjection S y`,
`Z = centreCharge M c`, `U = torusBall S c (2a)` and `F = E.column z`.

* `norm_le_of_quadratic_nonneg`: Cauchy–Schwarz from a nonnegative quadratic polynomial
  `a - 2 Re(t P) + |t|² b` in a complex parameter `t`.
* `weightPair W v w = ∫ W conj(v) w` for a real weight `W`. If `W |v|²` and `W |w|²`
  are integrable, it is absolutely convergent and
  `∫ W |v - t w|² = ∫ W |v|² - 2 Re(t ∫ W conj(v) w) + |t|² ∫ W |w|²`
  (`weightedMass_sub_smul`). The count pair is bounded by the count forms
  (`countPair_le`).
* `sectorKin_sub_smul`: the same expansion for the slice kinetic form on `H¹`.
* `spectatorPair E z v w R = ⟪v, R⟫ + ∫ V_z conj(v) w - E₀ ⟪v, w⟫`, the sesquilinear
  spectator form `𝔴_z(v, w)` when `R = K_spec w` slice by slice. If `v`, `w` are in the form
  domain at `z` and the slices of `w` lie in `H²` with kinetic images the
  slices of `R`, then `v - t w` is in the form domain and
  `𝔳_z[v - t w] = 𝔳_z[v] - 2 Re(t 𝔴_z(v, w)) + |t|² 𝔳_z[w]`
  (`spectatorForm_sub_smul`); the kinetic cross terms are `sectorKin u w = ⟪u, K w⟫`
  (`sectorKin_eq_inner_kinOp`). The same holds for the shifted form `W^K_y`
  (`shiftedForm_sub_smul`), and a nonnegative shifted form gives Cauchy–Schwarz for the
  shifted pair (`shiftedPair_le`).
* `spectatorPair_column`: for almost every tag position `z`,
  `𝔴_z(v, F) = ⟪v, stressColumn z⟫` with `R` the kinetic column of the spectators.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Spectator SmoothMultiplier

/-! ## Cauchy–Schwarz from a nonnegative quadratic polynomial -/

/-- **Cauchy–Schwarz from positivity.** If `0 ≤ a - 2 Re(t P) + |t|² b` for every `t : ℂ` and
`0 ≤ b`, then `‖P‖ ≤ √a √b`. -/
theorem norm_le_of_quadratic_nonneg {a b : ℝ} {P : ℂ} (hb : 0 ≤ b)
    (h : ∀ t : ℂ, 0 ≤ a - 2 * (t * P).re + ‖t‖ ^ 2 * b) : ‖P‖ ≤ √a * √b := by
  have ha : 0 ≤ a := by simpa using h 0
  have key : ∀ s : ℝ, 0 ≤ a - 2 * s * ‖P‖ ^ 2 + s ^ 2 * ‖P‖ ^ 2 * b := by
    intro s
    have hs := h ((s : ℂ) * conj P)
    have e1 : ((s : ℂ) * conj P * P).re = s * ‖P‖ ^ 2 := by
      rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have e2 : ‖(s : ℂ) * conj P‖ ^ 2 = s ^ 2 * ‖P‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_conj, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e1, e2] at hs
    linarith
  rw [← Real.sqrt_mul ha]
  apply Real.le_sqrt_of_sq_le
  rcases hb.lt_or_eq with hb | hb
  · have hk := key (1 / b)
    have e : a - 2 * (1 / b) * ‖P‖ ^ 2 + (1 / b) ^ 2 * ‖P‖ ^ 2 * b = a - ‖P‖ ^ 2 / b := by
      field_simp
      ring
    rw [e] at hk
    have : ‖P‖ ^ 2 / b ≤ a := by linarith
    rwa [div_le_iff₀ hb] at this
  · rw [← hb, mul_zero]
    by_contra hle
    have hlt := not_le.1 hle
    have hk := key ((a + 1) / (2 * ‖P‖ ^ 2))
    rw [← hb, mul_zero, add_zero] at hk
    have h2 : (2 * ‖P‖ ^ 2) ≠ 0 := by positivity
    have e : 2 * ((a + 1) / (2 * ‖P‖ ^ 2)) * ‖P‖ ^ 2 = a + 1 := by
      calc 2 * ((a + 1) / (2 * ‖P‖ ^ 2)) * ‖P‖ ^ 2
          = (a + 1) * ((2 * ‖P‖ ^ 2) / (2 * ‖P‖ ^ 2)) := by ring
        _ = a + 1 := by rw [div_self h2, mul_one]
    linarith

/-- `|α - t β|² = |α|² - 2 Re(t conj(α) β) + |t|² |β|²` in `ℂ`. -/
theorem norm_sub_mul_sq_eq (α β t : ℂ) :
    ‖α - t * β‖ ^ 2 = ‖α‖ ^ 2 - 2 * (t * (conj α * β)).re + ‖t‖ ^ 2 * ‖β‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-! ## Weighted pairs on the column space -/

section Weight

variable {S : Lattice} {n : ℕ}

/-- The pair `∫ W conj(v) w` of two column vectors for a real weight `W` on the column index. -/
def weightPair (W : ColumnIndex n → ℝ) (v w : ColumnSpace S n) : ℂ :=
  ∫ p, (W p : ℂ) * (conj (v p) * w p) ∂columnMeasure S n

/-- The weighted pair is absolutely convergent when `W |v|²` and `W |w|²` are integrable
(`|W conj(v) w| ≤ (|W| |v|² + |W| |w|²)/2`). No measurability of `W` is needed: off the zeros of
`w`, `W conj(v) w = (W |w|²) conj(v) / conj(w)`. -/
theorem weightPair_integrable {W : ColumnIndex n → ℝ} {v w : ColumnSpace S n}
    (hv : Integrable (fun p => W p * ‖v p‖ ^ 2) (columnMeasure S n))
    (hw : Integrable (fun p => W p * ‖w p‖ ^ 2) (columnMeasure S n)) :
    Integrable (fun p => (W p : ℂ) * (conj (v p) * w p)) (columnMeasure S n) := by
  have e : (fun p => (W p : ℂ) * (conj (v p) * w p)) =
      fun p => ((W p * ‖w p‖ ^ 2 : ℝ) : ℂ) * conj (v p) / conj (w p) := by
    funext p
    by_cases h0 : w p = 0
    · simp [h0]
    · have h1 : conj (w p) ≠ 0 := (map_ne_zero _).2 h0
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
      field_simp
  have hmeas : AEStronglyMeasurable (fun p => (W p : ℂ) * (conj (v p) * w p))
      (columnMeasure S n) := by
    have h1 := Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable
    have h2 := Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
    have h3 := Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
    rw [e]
    exact ((h1.aemeasurable.mul h2.aemeasurable).div h3.aemeasurable).aestronglyMeasurable
  refine ((hv.norm.add hw.norm).div_const 2).mono' hmeas (ae_of_all _ fun p => ?_)
  simp only [Pi.add_apply, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs,
    abs_pow, abs_norm]
  nlinarith [mul_nonneg (abs_nonneg (W p)) (sq_nonneg (‖v p‖ - ‖w p‖))]

/-- **Weighted expansion.** If `W |v|²` and `W |w|²` are integrable, so is `W |v - t w|²`, and
`∫ W |v - t w|² = ∫ W |v|² - 2 Re(t ∫ W conj(v) w) + |t|² ∫ W |w|²`. -/
theorem weightedMass_sub_smul {W : ColumnIndex n → ℝ} {v w : ColumnSpace S n}
    (hv : Integrable (fun p => W p * ‖v p‖ ^ 2) (columnMeasure S n))
    (hw : Integrable (fun p => W p * ‖w p‖ ^ 2) (columnMeasure S n)) (t : ℂ) :
    Integrable (fun p => W p * ‖(v - t • w) p‖ ^ 2) (columnMeasure S n) ∧
      ∫ p, W p * ‖(v - t • w) p‖ ^ 2 ∂columnMeasure S n =
        (∫ p, W p * ‖v p‖ ^ 2 ∂columnMeasure S n) - 2 * (t * weightPair W v w).re +
          ‖t‖ ^ 2 * ∫ p, W p * ‖w p‖ ^ 2 ∂columnMeasure S n := by
  have hpair := weightPair_integrable hv hw
  have hae : (fun p => W p * ‖(v - t • w) p‖ ^ 2) =ᵐ[columnMeasure S n] fun p =>
      W p * ‖v p‖ ^ 2 - 2 * (t * ((W p : ℂ) * (conj (v p) * w p))).re +
        ‖t‖ ^ 2 * (W p * ‖w p‖ ^ 2) := by
    filter_upwards [Lp.coeFn_sub v (t • w), Lp.coeFn_smul t w] with p h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, norm_sub_mul_sq_eq]
    have e : (t * ((W p : ℂ) * (conj (v p) * w p))).re = W p * (t * (conj (v p) * w p)).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    rw [e]
    ring
  have hre : Integrable (fun p => (t * ((W p : ℂ) * (conj (v p) * w p))).re)
      (columnMeasure S n) := (hpair.const_mul t).re
  have hB : Integrable (fun p => 2 * (t * ((W p : ℂ) * (conj (v p) * w p))).re)
      (columnMeasure S n) := hre.const_mul 2
  have hA : Integrable (fun p => W p * ‖v p‖ ^ 2 - 2 * (t * ((W p : ℂ) * (conj (v p) * w p))).re)
      (columnMeasure S n) := hv.sub hB
  have hC : Integrable (fun p => ‖t‖ ^ 2 * (W p * ‖w p‖ ^ 2)) (columnMeasure S n) :=
    hw.const_mul _
  refine ⟨(hA.add hC).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hA hC, integral_sub hv hB,
    integral_const_mul, integral_const_mul]
  have e : ∫ p, (t * ((W p : ℂ) * (conj (v p) * w p))).re ∂columnMeasure S n =
      (t * weightPair W v w).re := by
    rw [weightPair, ← integral_const_mul]
    exact integral_re (hpair.const_mul t)
  rw [e]

/-- **Cauchy–Schwarz for the count pair**: `|∫ (1 + N_U)² conj(v) w| ≤ √C[v] √C[w]`. -/
theorem countPair_le {U : Set Cell} (hU : MeasurableSet U) (v w : ColumnSpace S n) :
    ‖weightPair (fun p : ColumnIndex n => (1 + electronCount U p.2.2) ^ 2) v w‖ ≤
      √(countForm U v) * √(countForm U w) := by
  refine norm_le_of_quadratic_nonneg (countForm_nonneg U w) fun t => ?_
  obtain ⟨-, h⟩ := weightedMass_sub_smul (integrable_countForm hU v)
    (integrable_countForm hU w) t
  have h0 := countForm_nonneg U (v - t • w)
  have e : countForm U (v - t • w) = countForm U v -
      2 * (t * weightPair (fun p : ColumnIndex n => (1 + electronCount U p.2.2) ^ 2)
        v w).re + ‖t‖ ^ 2 * countForm U w := h
  linarith

end Weight

/-! ## The slice kinetic form -/

section Kinetic

variable {S : Lattice} {N : ℕ}

private theorem sectorCoeff_sub_smul (f g : SpaceSpinL2 S N) (t : ℂ) (s : SectorSpin N)
    (m : SectorFreq N) :
    sectorCoeff S (f - t • g) s m = sectorCoeff S f s m - t * sectorCoeff S g s m := by
  simp only [sectorCoeff, inner_sub_right, inner_smul_right]

/-- The space `H¹` is closed under `f - t g`. -/
theorem sectorMemH1_sub_smul {f g : SpaceSpinL2 S N} (hf : sectorMemH1 S f)
    (hg : sectorMemH1 S g) (t : ℂ) : sectorMemH1 S (f - t • g) := by
  intro s
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg ?_ (sq_nonneg _)) (fun m => ?_)
    (((hf s).mul_left 2).add ((hg s).mul_left (2 * ‖t‖ ^ 2)))
  · linarith [sectorSymbol_nonneg S m]
  · rw [sectorCoeff_sub_smul]
    have hσ : 0 ≤ 1 + 2 * sectorSymbol S m := by linarith [sectorSymbol_nonneg S m]
    have h1 := norm_sub_le (sectorCoeff S f s m) (t * sectorCoeff S g s m)
    rw [norm_mul] at h1
    have h2 : ‖sectorCoeff S f s m - t * sectorCoeff S g s m‖ ^ 2 ≤
        2 * ‖sectorCoeff S f s m‖ ^ 2 + 2 * ‖t‖ ^ 2 * ‖sectorCoeff S g s m‖ ^ 2 := by
      nlinarith [norm_nonneg (sectorCoeff S f s m - t * sectorCoeff S g s m),
        sq_nonneg (‖sectorCoeff S f s m‖ - ‖t‖ * ‖sectorCoeff S g s m‖),
        mul_nonneg (norm_nonneg t) (norm_nonneg (sectorCoeff S g s m))]
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ]

private theorem sectorKin_sub_smul_right {h f g : SpaceSpinL2 S N} (hh : sectorMemH1 S h)
    (hf : sectorMemH1 S f) (hg : sectorMemH1 S g) (t : ℂ) :
    sectorKin S h (f - t • g) = sectorKin S h f - t * sectorKin S h g := by
  simp only [sectorKin, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← tsum_mul_left,
    ← (sectorKin_summable S hh hf s).tsum_sub ((sectorKin_summable S hh hg s).mul_left t)]
  refine tsum_congr fun m => ?_
  rw [sectorCoeff_sub_smul]
  ring

/-- **Expansion of the slice kinetic form** on `H¹`:
`Re K[f - t g] = Re K[f] - 2 Re(t K(f, g)) + |t|² Re K[g]`. -/
theorem sectorKin_sub_smul {f g : SpaceSpinL2 S N} (hf : sectorMemH1 S f)
    (hg : sectorMemH1 S g) (t : ℂ) :
    (sectorKin S (f - t • g) (f - t • g)).re =
      (sectorKin S f f).re - 2 * (t * sectorKin S f g).re + ‖t‖ ^ 2 * (sectorKin S g g).re := by
  have hc := sectorMemH1_sub_smul hf hg t
  rw [sectorKin_sub_smul_right hc hf hg, ← sectorKin_conj S f, ← sectorKin_conj S g,
    sectorKin_sub_smul_right hf hf hg, sectorKin_sub_smul_right hg hf hg, ← sectorKin_conj S f g]
  simp only [map_sub, map_mul, Complex.conj_conj, Complex.sub_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply, Complex.sub_im,
    Complex.mul_im]
  ring

end Kinetic

/-! ## The sesquilinear spectator form -/

section Column

variable {S : Lattice} {n : ℕ}

/-- The slices of `v - t w` are the slices of `v` minus `t` times those of `w`. -/
theorem columnSlice_sub_smul (v w : ColumnSpace S n) (t : ℂ) (k : ℕ) (σ : Fin 2) :
    columnSlice (v - t • w) k σ = columnSlice v k σ - t • columnSlice w k σ := by
  apply Lp.ext
  have hvw : ⇑(v - t • w) =ᵐ[columnMeasure S n] fun p => v p - t * w p := by
    filter_upwards [Lp.coeFn_sub v (t • w), Lp.coeFn_smul t w] with p h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
  filter_upwards [columnSlice_congr hvw k σ,
    Lp.coeFn_sub (columnSlice v k σ) (t • columnSlice w k σ),
    Lp.coeFn_smul t (columnSlice w k σ), columnSlice_ae v k σ, columnSlice_ae w k σ]
    with q h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]

/-- `‖v - t w‖² = ‖v‖² - 2 Re(t ⟪v, w⟫) + |t|² ‖w‖²`. -/
theorem norm_sub_smul_sq_eq (v w : ColumnSpace S n) (t : ℂ) :
    ‖v - t • w‖ ^ 2 = ‖v‖ ^ 2 - 2 * (t * inner ℂ v w).re + ‖t‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, mul_pow]
  rfl

/-- **Expansion of the kinetic form of the spectators.** If the slices of `v` and `w` are in `H¹`,
the kinetic form of `v` is finite, and the slices of `w` are in `H²` with kinetic images the slices
of `R`, then the kinetic form of `v - t w` is finite and
`K[v - t w] = K[v] - 2 Re(t ⟪v, R⟫) + |t|² Re ⟪w, R⟫`. The cross terms are
`sectorKin u w = ⟪u, K w⟫` slice by slice. -/
theorem columnKin_sub_smul {v w R : ColumnSpace S n}
    (hv1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice v k σ))
    (hvK : Summable fun k =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re)
    (hR : ∀ (k : ℕ) (σ : Fin 2), ∃ h2 : sectorMemH2 S (columnSlice w k σ),
      sectorKinOp S (columnSlice w k σ) h2 = columnSlice R k σ) (t : ℂ) :
    HasSum (fun k => ∑ σ : Fin 2,
        (sectorKin S (columnSlice (v - t • w) k σ) (columnSlice (v - t • w) k σ)).re)
      (columnKinForm v - 2 * (t * inner ℂ v R).re + ‖t‖ ^ 2 * (inner ℂ w R).re) := by
  have h1 : HasSum (fun k =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re)
      (columnKinForm v) := hvK.hasSum
  have h2 := hasSum_columnKinForm_of_kinOp hR
  have h3 : HasSum (fun k => ∑ σ : Fin 2, (t * inner ℂ (columnSlice v k σ)
      (columnSlice R k σ)).re) (t * inner ℂ v R).re := by
    have hs := Complex.reCLM.hasSum ((hasSum_inner_columnSlice v R).mul_left t)
    refine hs.congr_fun fun k => ?_
    rw [Complex.reCLM_apply, Finset.mul_sum, Complex.re_sum]
  refine ((h1.sub (h3.mul_left 2)).add (h2.mul_left (‖t‖ ^ 2))).congr_fun fun k => ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨hw2, hK⟩ := hR k σ
  rw [columnSlice_sub_smul, sectorKin_sub_smul (hv1 k σ) hw2.memH1,
    sectorKin_eq_inner_kinOp S _ _ (hv1 k σ) hw2, hK]

end Column

section Forms

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "n" => spectators M l

/-- The Coulomb energy with the tag at `z`, as a function on the column index. -/
def coulombWeight (E : GroundCell M l hl) (z : Cell) (p : ColumnIndex n) : ℝ :=
  coulomb M l hl E.cell.green (tagJoin hN ((z, p.2.1), p.2.2))

/-- **The sesquilinear spectator form** `𝔴_z(v, w) = ⟪v, R⟫ + ∫ V_z conj(v) w - E₀ ⟪v, w⟫`, where
`R` is the kinetic image `K_spec w` (slice by slice, see `spectatorForm_sub_smul`). -/
def spectatorPair (E : GroundCell M l hl) (z : Cell) (v w R : ColumnSpace S n) : ℂ :=
  inner ℂ v R + weightPair (coulombWeight E z) v w -
    (E.groundEnergy : ℂ) * inner ℂ v w

/-- **Expansion of the spectator form.** If `v` and `w` are in the form domain at `z` and the
slices of `w` are in `H²` with kinetic images the slices of `R`, then `v - t w`
is in the form domain at `z` and
`𝔳_z[v - t w] = 𝔳_z[v] - 2 Re(t 𝔴_z(v, w)) + |t|² 𝔳_z[w]`. -/
theorem spectatorForm_sub_smul (E : GroundCell M l hl) {z : Cell}
    {v w R : ColumnSpace S n} (hv : SpectatorFormDomain E z v) (hw : SpectatorFormDomain E z w)
    (hR : ∀ (k : ℕ) (σ : Fin 2), ∃ h2 : sectorMemH2 S (columnSlice w k σ),
      sectorKinOp S (columnSlice w k σ) h2 = columnSlice R k σ) (t : ℂ) :
    SpectatorFormDomain E z (v - t • w) ∧
      E.spectatorForm z (v - t • w) = E.spectatorForm z v -
        2 * (t * spectatorPair E z v w R).re + ‖t‖ ^ 2 * E.spectatorForm z w := by
  have hK := columnKin_sub_smul hv.memH1 hv.kin_summable hR t
  obtain ⟨hCi, hC⟩ := weightedMass_sub_smul (W := coulombWeight E z)
    hv.coulomb_integrable hw.coulomb_integrable t
  have hdom : SpectatorFormDomain E z (v - t • w) :=
    { fermion := fun k σ => by
        rw [columnSlice_sub_smul]
        exact Submodule.sub_mem _ (hv.fermion k σ) (Submodule.smul_mem _ t (hw.fermion k σ))
      memH1 := fun k σ => by
        rw [columnSlice_sub_smul]
        exact sectorMemH1_sub_smul (hv.memH1 k σ) (hw.memH1 k σ) t
      kin_summable := hK.summable
      coulomb_integrable := hCi }
  refine ⟨hdom, ?_⟩
  have hKw : columnKinForm w = (inner ℂ w R).re := columnKinForm_eq_re_inner hR
  have hKt : columnKinForm (v - t • w) =
      columnKinForm v - 2 * (t * inner ℂ v R).re + ‖t‖ ^ 2 * (inner ℂ w R).re := hK.tsum_eq
  have hCt : E.columnCoulombForm z (v - t • w) = E.columnCoulombForm z v -
      2 * (t * weightPair (coulombWeight E z) v w).re +
        ‖t‖ ^ 2 * E.columnCoulombForm z w := hC
  have hP : (t * spectatorPair E z v w R).re = (t * inner ℂ v R).re +
      (t * weightPair (coulombWeight E z) v w).re -
        E.groundEnergy * (t * inner ℂ v w).re := by
    simp only [spectatorPair, mul_add, mul_sub, Complex.add_re, Complex.sub_re]
    rw [mul_left_comm, Complex.re_ofReal_mul]
  simp only [GroundCell.spectatorForm]
  rw [hKt, hCt, norm_sub_smul_sq_eq, hP, hKw]
  ring

/-! ## The shifted pair -/

/-- **The shifted pair** `𝔴^K_y(v, w) = 𝔴_z(v, w) + (Z/|y - c|) ⟪v, w⟫ + K ∫ (1 + N_U)² conj(v) w`
with the tag at `z = greenProjection S y`: the sesquilinear form of `W^K_y`. -/
def shiftedPair (E : GroundCell M l hl) (c : Phys) (a K : ℝ) (y : Phys)
    (v w R : ColumnSpace S n) : ℂ :=
  spectatorPair E (greenProjection S y) v w R +
    ((centreCharge M c / ‖y - c‖ : ℝ) : ℂ) * inner ℂ v w +
    (K : ℂ) * weightPair
      (fun p : ColumnIndex n => (1 + electronCount (torusBall S c (2 * a)) p.2.2) ^ 2) v w

/-- **Expansion of the shifted form**: under the hypotheses of `spectatorForm_sub_smul`
at `z = greenProjection S y`,
`W^K_y[v - t w] = W^K_y[v] - 2 Re(t 𝔴^K_y(v, w)) + |t|² W^K_y[w]`. -/
theorem shiftedForm_sub_smul (E : GroundCell M l hl) (c : Phys) (a K : ℝ) (y : Phys)
    {v w R : ColumnSpace S n} (hv : SpectatorFormDomain E (greenProjection S y) v)
    (hw : SpectatorFormDomain E (greenProjection S y) w)
    (hR : ∀ (k : ℕ) (σ : Fin 2), ∃ h2 : sectorMemH2 S (columnSlice w k σ),
      sectorKinOp S (columnSlice w k σ) h2 = columnSlice R k σ) (t : ℂ) :
    SpectatorFormDomain E (greenProjection S y) (v - t • w) ∧
      E.shiftedForm c a K y (v - t • w) = E.shiftedForm c a K y v -
        2 * (t * shiftedPair E c a K y v w R).re +
          ‖t‖ ^ 2 * E.shiftedForm c a K y w := by
  obtain ⟨hdom, hS⟩ := spectatorForm_sub_smul E hv hw hR t
  refine ⟨hdom, ?_⟩
  have hU : MeasurableSet (torusBall S c (2 * a)) := measurableSet_radialCoreBall _ _ _
  obtain ⟨-, hc⟩ := weightedMass_sub_smul (integrable_countForm hU v)
    (integrable_countForm hU w) t
  have hct : countForm (torusBall S c (2 * a)) (v - t • w) =
      countForm (torusBall S c (2 * a)) v - 2 * (t * weightPair
        (fun p : ColumnIndex n => (1 + electronCount (torusBall S c (2 * a)) p.2.2) ^ 2)
          v w).re + ‖t‖ ^ 2 * countForm (torusBall S c (2 * a)) w := hc
  have hP : (t * shiftedPair E c a K y v w R).re =
      (t * spectatorPair E (greenProjection S y) v w R).re +
        centreCharge M c / ‖y - c‖ * (t * inner ℂ v w).re +
        K * (t * weightPair
          (fun p : ColumnIndex n => (1 + electronCount (torusBall S c (2 * a)) p.2.2) ^ 2)
            v w).re := by
    simp only [shiftedPair, mul_add, Complex.add_re]
    rw [mul_left_comm t ((centreCharge M c / ‖y - c‖ : ℝ) : ℂ), Complex.re_ofReal_mul,
      mul_left_comm t (K : ℂ), Complex.re_ofReal_mul]
  simp only [GroundCell.shiftedForm]
  rw [hS, hct, norm_sub_smul_sq_eq, hP]
  ring

/-- **Cauchy–Schwarz for the shifted pair.** Under the hypotheses of
`shiftedForm_sub_smul`, if the shifted form is nonnegative on the form domain at
`z = greenProjection S y`, then `|𝔴^K_y(v, w)| ≤ √(W^K_y[v]) √(W^K_y[w])`. -/
theorem shiftedPair_le (E : GroundCell M l hl) (c : Phys) (a K : ℝ) (y : Phys)
    {v w R : ColumnSpace S n} (hv : SpectatorFormDomain E (greenProjection S y) v)
    (hw : SpectatorFormDomain E (greenProjection S y) w)
    (hR : ∀ (k : ℕ) (σ : Fin 2), ∃ h2 : sectorMemH2 S (columnSlice w k σ),
      sectorKinOp S (columnSlice w k σ) h2 = columnSlice R k σ)
    (hpos : ∀ x : ColumnSpace S n, SpectatorFormDomain E (greenProjection S y) x →
      0 ≤ E.shiftedForm c a K y x) :
    ‖shiftedPair E c a K y v w R‖ ≤
      √(E.shiftedForm c a K y v) * √(E.shiftedForm c a K y w) := by
  refine norm_le_of_quadratic_nonneg (hpos w hw) fun t => ?_
  obtain ⟨hdom, h⟩ := shiftedForm_sub_smul E c a K y hv hw hR t
  rw [← h]
  exact hpos _ hdom

/-! ## The pair with the ground column -/

/-- For almost every tag position `z`, the Coulomb pair with the column is the inner product with
the potential column: `∫ V_z conj(v) F(z) = ⟪v, V_z F(z)⟫` for every column vector `v`. -/
theorem coulombPair_column (E : GroundCell M l hl) :
    ∀ᵐ z ∂cellMeasure S, ∀ v : ColumnSpace S n,
      weightPair (coulombWeight E z) v (E.column z) =
        inner ℂ v (E.potentialColumn z) := by
  have hC := ae_memLp_slice E.columnFun_stronglyMeasurable
    (by rw [E.lintegral_columnFun_total]; exact ENNReal.natCast_lt_top _)
  filter_upwards [E.ae_potentialColumnFun_memLp, hC] with z hV hCz v
  have hF : ⇑(E.column z) =ᵐ[columnMeasure S n] E.columnFun z := coeFn_curryL2 hCz
  have hP : ⇑(E.potentialColumn z) =ᵐ[columnMeasure S n] E.potentialColumnFun z :=
    coeFn_curryL2 hV
  rw [weightPair, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hP] with p h1 h2
  rw [h2, h1, RCLike.inner_apply']
  simp only [GroundCell.potentialColumnFun, GroundCell.columnFun, coulombWeight]
  ring

/-- **The pair with the ground column.** For almost every tag position `z`, the
column `F(z)` is in the form domain at `z`, its slices are in `H²` with kinetic
images the slices of the kinetic column of the spectators, and for every column vector `v`,
`𝔴_z(v, F(z)) = ⟪v, (K_spec + V_z - E₀) F(z)⟫`. -/
theorem spectatorPair_column (E : GroundCell M l hl) :
    ∀ᵐ z ∂cellMeasure S, SpectatorFormDomain E z (E.column z) ∧
      (∀ (k : ℕ) (σ : Fin 2), ∃ h2 : sectorMemH2 S (columnSlice (E.column z) k σ),
        sectorKinOp S (columnSlice (E.column z) k σ) h2 = columnSlice (E.restKinColumn z) k σ) ∧
      ∀ v : ColumnSpace S n, spectatorPair E z v (E.column z) (E.restKinColumn z) =
        inner ℂ v (E.stressColumn z) := by
  filter_upwards [E.column_mem_operatorDomain, E.ae_columnSlice_column,
    coulombPair_column E] with z hop hsl hcp
  refine ⟨hop.toSpectatorFormDomain, fun k σ => (hsl k σ).2, fun v => ?_⟩
  rw [spectatorPair, hcp v, GroundCell.stressColumn, inner_sub_right, inner_add_right,
    inner_smul_right]

end Forms

end ThermalCrystals.Ground
