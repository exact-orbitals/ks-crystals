import ThermalCrystals.Ground.SpectatorFormDensityHardy
import ThermalCrystals.SharedCountCalibratedForm
import ThermalCrystals.GibbsNuclearFormCore

/-!
# The spectator form on the form domain (density step)

The empty-shell form bound is proved on the operator domain of the spectator form: column
vectors whose slices are antisymmetric vectors of the `H²` graph domain. The transported vectors
of the next step are only in the form domain (`H¹` slices). This file carries a lower bound
`-C · countForm U ≤ spectatorForm z` from the operator domain to the form domain, and proves the
variational principle of the full sector on `H¹` vectors.

* `GroundCell.sectorForm_lower_of_graph` (sector density): a lower bound
  `-C ∫ (1 + N_U)² |w|² ≤ Re ⟪w, K w⟫ + ∫ U_z |w|² - E₀ ‖w‖²` for every antisymmetric `w` of the
  `H²` graph domain holds for every antisymmetric `w ∈ H¹`, with `Re sectorKin(w, w)` in place of
  `Re ⟪w, K w⟫`. No hypothesis on the receiver `z` and no integrability hypothesis is needed.
* `GroundCell.spectatorForm_lower_of_sector_form`: the column lift of the same sector hypothesis
  on `SpectatorFormDomain`.
* `GroundCell.sector_lower_of_spectatorForm_lower`: a bound on the operator domain of the column
  space gives the sector hypothesis, by testing it on columns with one nonzero slice.
* `GroundCell.spectatorForm_lower_form_of_operator`: a bound on the operator domain of the column
  space holds on the form domain.
* `GroundCell.variational_lower_form`: `E₀ ‖Φ‖² ≤ Re sectorKin(Φ, Φ) + ∫ V |Φ|²` for every
  antisymmetric `Φ ∈ H¹` of the full sector. `GroundCell.integrable_abs_coulomb_of_memH1` gives
  the integrability of `|V| |Φ|²` used there.

Proof of the density step. The Fourier truncations `w_k = sectorTruncate S k w` are antisymmetric
trigonometric polynomials, so they are in the graph domain. They converge to `w` in `L²` and in
the kinetic form. The count weight is bounded and the tagged potential is form-bounded by the
kinetic form (`GroundCell.taggedCoulomb_form_bound`), so both weighted integrals of `|w - w_k|²`
tend to zero, and then the weighted integrals of `|w_k|²` converge to those of `|w|²`
(`tendsto_integral_weight_of_abs`).
-/

noncomputable section

open MeasureTheory Set Function Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-! ## Fourier truncations -/

section Truncation

variable {S : Lattice} {N : ℕ}

/-- Fourier truncation preserves antisymmetry. -/
private theorem sectorTruncate_mem_fermion (k : ℕ) {f : SpaceSpinL2 S N}
    (hf : f ∈ FermionSpace S N) : sectorTruncate S k f ∈ FermionSpace S N := by
  classical
  refine (mem_fermionSpace _).mpr fun σ => ?_
  rw [sectorTruncate_perm, (mem_fermionSpace _).mp hf σ]
  simp [sectorTruncate, sectorCoeff, inner_smul_right, Finset.smul_sum, smul_smul]

/-- A Fourier truncation is in the `H²` graph domain: it has finitely many Fourier modes. -/
private theorem sectorTruncate_memH2 (k : ℕ) (f : SpaceSpinL2 S N) :
    sectorMemH2 S (sectorTruncate S k f) := by
  classical
  intro s
  exact summable_of_ne_finset_zero (s := sectorCutoff N k) fun m hm => by
    simp [sectorCoeff_truncate, hm]

/-- The Fourier coefficients of the remainder of a truncation. -/
private theorem sectorCoeff_sub_truncate (k : ℕ) (f : SpaceSpinL2 S N) (s : SectorSpin N)
    (m : SectorFreq N) :
    sectorCoeff S (f - sectorTruncate S k f) s m =
      if m ∈ sectorCutoff N k then 0 else sectorCoeff S f s m := by
  have hsub : sectorCoeff S (f - sectorTruncate S k f) s m =
      sectorCoeff S f s m - sectorCoeff S (sectorTruncate S k f) s m := inner_sub_right ..
  rw [hsub, sectorCoeff_truncate]
  split_ifs <;> simp

/-- The remainder of a truncation of an `H¹` vector is in `H¹`. -/
private theorem sectorMemH1_sub_truncate (k : ℕ) {f : SpaceSpinL2 S N} (hf : sectorMemH1 S f) :
    sectorMemH1 S (f - sectorTruncate S k f) := by
  classical
  intro s
  have hpos : ∀ m : SectorFreq N, 0 ≤ (1 + 2 * sectorSymbol S m) * ‖sectorCoeff S f s m‖ ^ 2 :=
    fun m => mul_nonneg (by linarith [sectorSymbol_nonneg S m]) (sq_nonneg _)
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (by linarith [sectorSymbol_nonneg S m]) (sq_nonneg _)) (fun m => ?_)
    (hf s)
  rw [sectorCoeff_sub_truncate]
  split_ifs
  · simpa using hpos m
  · exact le_rfl

/-- The kinetic form is at most half of the `H¹` Fourier sum. -/
private theorem re_sectorKin_le_half {g : SpaceSpinL2 S N} (hg : sectorMemH1 S g) :
    (sectorKin S g g).re ≤ (1 / 2 : ℝ) * ∑ s : SectorSpin N, ∑' m : SectorFreq N,
      (1 + 2 * sectorSymbol S m) * ‖sectorCoeff S g s m‖ ^ 2 := by
  have hterm (s : SectorSpin N) (m : SectorFreq N) :
      (sectorSymbol S m : ℂ) * (conj (sectorCoeff S g s m) * sectorCoeff S g s m) =
        ((sectorSymbol S m * ‖sectorCoeff S g s m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; norm_cast
  have hreal : sectorKin S g g = ((∑ s : SectorSpin N, ∑' m : SectorFreq N,
      sectorSymbol S m * ‖sectorCoeff S g s m‖ ^ 2 : ℝ) : ℂ) := by
    simp [sectorKin, hterm, Complex.ofReal_tsum]
  rw [hreal, Complex.ofReal_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hle : ∀ m : SectorFreq N, sectorSymbol S m * ‖sectorCoeff S g s m‖ ^ 2 ≤
      (1 / 2 : ℝ) * ((1 + 2 * sectorSymbol S m) * ‖sectorCoeff S g s m‖ ^ 2) := by
    intro m
    have h0 := sq_nonneg ‖sectorCoeff S g s m‖
    nlinarith
  have hs : Summable fun m : SectorFreq N => sectorSymbol S m * ‖sectorCoeff S g s m‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (sectorSymbol_nonneg S m) (sq_nonneg _)) hle ((hg s).mul_left _)
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum hle ((hg s).mul_left _)

end Truncation

/-! ## Convergence of weighted integrals -/

private theorem abs_sq_sub_sq_le {x y e t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : |x - y| ≤ e)
    (ht : 0 < t) : |x ^ 2 - y ^ 2| ≤ (1 + 1 / t) * e ^ 2 + t * y ^ 2 := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have hxe : x ≤ y + e := by linarith [(abs_le.1 he).2]
  have hye : 2 * y * e ≤ t * y ^ 2 + e ^ 2 / t := by
    have h : t * y ^ 2 + e ^ 2 / t - 2 * y * e = (t * y - e) ^ 2 / t := by
      field_simp
      ring
    have h' : 0 ≤ (t * y - e) ^ 2 / t := by positivity
    linarith
  have hmain : |x ^ 2 - y ^ 2| ≤ 2 * y * e + e ^ 2 := by
    have hfac : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + y)]
    calc |x - y| * (x + y) ≤ e * (x + y) := mul_le_mul_of_nonneg_right he (by linarith)
      _ ≤ e * (2 * y + e) := mul_le_mul_of_nonneg_left (by linarith) he0
      _ = 2 * y * e + e ^ 2 := by ring
  have hsplit : (1 + 1 / t) * e ^ 2 = e ^ 2 + e ^ 2 / t := by ring
  linarith

/-- **Convergence of a weighted integral.** If `∫ |V| |f|²` is finite and `∫ |V| |f - F k|²`
tends to zero, then `∫ V |F k|²` tends to `∫ V |f|²`. -/
private theorem tendsto_integral_weight_of_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V : α → ℝ} (hV : AEStronglyMeasurable V μ) (f : Lp ℂ 2 μ) (F : ℕ → Lp ℂ 2 μ)
    (hf : Integrable (fun x => |V x| * ‖f x‖ ^ 2) μ)
    (hd : ∀ k, Integrable (fun x => |V x| * ‖(f - F k) x‖ ^ 2) μ)
    (hlim : Tendsto (fun k => ∫ x, |V x| * ‖(f - F k) x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, V x * ‖F k x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, V x * ‖f x‖ ^ 2 ∂μ)) := by
  have hT0 : 0 ≤ ∫ x, |V x| * ‖f x‖ ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hfV : Integrable (fun x => V x * ‖f x‖ ^ 2) μ :=
    hf.mono' (hV.mul ((Lp.aestronglyMeasurable f).norm.pow 2)) (ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f x‖)])
  have key : ∀ t : ℝ, 0 < t → ∀ k,
      |(∫ x, V x * ‖F k x‖ ^ 2 ∂μ) - ∫ x, V x * ‖f x‖ ^ 2 ∂μ| ≤
        (1 + 1 / t) * (∫ x, |V x| * ‖(f - F k) x‖ ^ 2 ∂μ) +
          t * ∫ x, |V x| * ‖f x‖ ^ 2 ∂μ := by
    intro t ht k
    have hdom : Integrable (fun x => (1 + 1 / t) * (|V x| * ‖(f - F k) x‖ ^ 2) +
        t * (|V x| * ‖f x‖ ^ 2)) μ := ((hd k).const_mul _).add (hf.const_mul _)
    have hle : ∀ᵐ x ∂μ, ‖V x * ‖F k x‖ ^ 2 - V x * ‖f x‖ ^ 2‖ ≤
        (1 + 1 / t) * (|V x| * ‖(f - F k) x‖ ^ 2) + t * (|V x| * ‖f x‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub f (F k)] with x hx
      have h1 : |‖F k x‖ - ‖f x‖| ≤ ‖(f - F k) x‖ := by
        rw [hx, Pi.sub_apply, norm_sub_rev]
        exact abs_norm_sub_norm_le _ _
      have h2 := abs_sq_sub_sq_le (norm_nonneg (F k x)) (norm_nonneg (f x)) h1 ht
      have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (V x))
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      refine h3.trans_eq ?_
      ring
    have hdiff : Integrable (fun x => V x * ‖F k x‖ ^ 2 - V x * ‖f x‖ ^ 2) μ :=
      hdom.mono' ((hV.mul ((Lp.aestronglyMeasurable (F k)).norm.pow 2)).sub hfV.1) hle
    have hFk : Integrable (fun x => V x * ‖F k x‖ ^ 2) μ :=
      (hdiff.add hfV).congr (ae_of_all _ fun x => by simp)
    rw [← integral_sub hFk hfV]
    have h := norm_integral_le_of_norm_le hdom hle
    rw [Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    rw [integral_add ((hd k).const_mul _) (hf.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht : 0 < ε / (2 * ((∫ x, |V x| * ‖f x‖ ^ 2 ∂μ) + 1)) := by positivity
  have h1 : Tendsto (fun k => (1 + 1 / (ε / (2 * ((∫ x, |V x| * ‖f x‖ ^ 2 ∂μ) + 1)))) *
      ∫ x, |V x| * ‖(f - F k) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using hlim.const_mul (1 + 1 / (ε / (2 * ((∫ x, |V x| * ‖f x‖ ^ 2 ∂μ) + 1))))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h1.eventually_lt_const (half_pos hε))
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have h2 : ε / (2 * ((∫ x, |V x| * ‖f x‖ ^ 2 ∂μ) + 1)) * (∫ x, |V x| * ‖f x‖ ^ 2 ∂μ) ≤
      ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith [key _ ht k, hK k hk]

section TruncationLimit

variable {S : Lattice} {N : ℕ}

/-- **A form-bounded weight is continuous along Fourier truncations.** If `∫ |V| |u|²` is at most
`a · Re sectorKin(u, u) + b ‖u‖²` on `H¹`, the weighted integrals of the truncations of an `H¹`
vector converge. -/
private theorem tendsto_weight_truncate {V : SectorConfig N → ℝ}
    (hV : AEStronglyMeasurable V (fermionConfigMeasure S N)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : ∀ u : SpaceSpinL2 S N, sectorMemH1 S u →
      Integrable (fun x => |V x| * ‖u x‖ ^ 2) (fermionConfigMeasure S N) ∧
      (∫ x, |V x| * ‖u x‖ ^ 2 ∂fermionConfigMeasure S N) ≤
        a * (sectorKin S u u).re + b * ‖u‖ ^ 2)
    {w : SpaceSpinL2 S N} (hw : sectorMemH1 S w) :
    Tendsto (fun k => ∫ x, V x * ‖sectorTruncate S k w x‖ ^ 2 ∂fermionConfigMeasure S N) atTop
      (𝓝 (∫ x, V x * ‖w x‖ ^ 2 ∂fermionConfigMeasure S N)) := by
  refine tendsto_integral_weight_of_abs hV w (fun k => sectorTruncate S k w) (hab w hw).1
    (fun k => (hab _ (sectorMemH1_sub_truncate k hw)).1) ?_
  have hQ := sectorTruncate_tendsto S w hw
  have hL : Tendsto (fun k => ‖w - sectorTruncate S k w‖ ^ 2) atTop (𝓝 0) := by
    have h' : Tendsto (fun k => w - sectorTruncate S k w) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := w)).sub (sectorTruncate_tendsto_L2 S w)
    simpa using h'.norm.pow 2
  have hup : Tendsto (fun k => a * ((1 / 2 : ℝ) * ∑ s : SectorSpin N, ∑' m : SectorFreq N,
      (1 + 2 * sectorSymbol S m) * ‖sectorCoeff S (w - sectorTruncate S k w) s m‖ ^ 2) +
      b * ‖w - sectorTruncate S k w‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hQ.const_mul (1 / 2 : ℝ)).const_mul a).add (hL.const_mul b)
  refine squeeze_zero
    (fun k => integral_nonneg fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun k => ?_) hup
  have h1 := (hab _ (sectorMemH1_sub_truncate k hw)).2
  have h2 := mul_le_mul_of_nonneg_left (re_sectorKin_le_half (sectorMemH1_sub_truncate k hw)) ha
  linarith

/-- The count weight is bounded, so it is form-bounded with no kinetic part. -/
private theorem countWeight_form {U : Set Cell} (hU : MeasurableSet U) (u : SpaceSpinL2 S N) :
    Integrable (fun x => |(1 + taggedCount U x) ^ 2| * ‖u x‖ ^ 2) (fermionConfigMeasure S N) ∧
    (∫ x, |(1 + taggedCount U x) ^ 2| * ‖u x‖ ^ 2 ∂fermionConfigMeasure S N) ≤
      0 * (sectorKin S u u).re + (1 + (N : ℝ)) ^ 2 * ‖u‖ ^ 2 := by
  classical
  have e : ∀ x : SectorConfig N, |(1 + taggedCount U x) ^ 2| = (1 + taggedCount U x) ^ 2 :=
    fun x => abs_of_nonneg (sq_nonneg _)
  simp only [e]
  refine ⟨integrable_countWeight_slice hU u, ?_⟩
  have hb : ∀ x : SectorConfig N, (1 + taggedCount U x) ^ 2 ≤ (1 + (N : ℝ)) ^ 2 := by
    intro x
    have h0 : 0 ≤ taggedCount U x := by
      unfold taggedCount regionTagCount
      exact Nat.cast_nonneg _
    have h1 : taggedCount U x ≤ N := by
      unfold taggedCount regionTagCount
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc (∫ x, (1 + taggedCount U x) ^ 2 * ‖u x‖ ^ 2 ∂fermionConfigMeasure S N)
      ≤ ∫ x, (1 + (N : ℝ)) ^ 2 * ‖u x‖ ^ 2 ∂fermionConfigMeasure S N :=
        integral_mono (integrable_countWeight_slice hU u)
          ((L2_integrable_norm_sq u).const_mul _)
          fun x => mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)
    _ = 0 * (sectorKin S u u).re + (1 + (N : ℝ)) ^ 2 * ‖u‖ ^ 2 := by
        rw [integral_const_mul, L2_integral_norm_sq, zero_mul, zero_add]

end TruncationLimit

/-! ## Columns with one nonzero slice -/

section SingleSlice

variable {S : Lattice} {N : ℕ}

private theorem lintegral_columnMeasure_slices {f : ColumnIndex N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂columnMeasure S N =
      ∑' k, ∑ σ : Fin 2, ∫⁻ q, f (k, σ, q) ∂fermionConfigMeasure S N := by
  rw [lintegral_prod _ hf.aemeasurable, lintegral_count]
  refine tsum_congr fun k => ?_
  have hk : Measurable fun z : Fin 2 × (Fin N → Cell × Fin 2) => f (k, z) :=
    hf.comp measurable_prodMk_left
  rw [lintegral_prod _ hk.aemeasurable, lintegral_count, tsum_fintype]

/-- The function on the column index that is `w` on the slice `(0, 0)` and zero on all other
slices. -/
private def singleSliceFun (w : SpaceSpinL2 S N) (p : ColumnIndex N) : ℂ :=
  if p.1 = 0 ∧ p.2.1 = 0 then w p.2.2 else 0

private theorem measurableSet_slice :
    MeasurableSet {p : ColumnIndex N | p.1 = 0 ∧ p.2.1 = 0} :=
  (measurable_fst (measurableSet_singleton (0 : ℕ))).inter
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton (0 : Fin 2)))

private theorem singleSliceFun_measurable (w : SpaceSpinL2 S N) :
    Measurable (singleSliceFun w) :=
  Measurable.ite measurableSet_slice
    ((Lp.stronglyMeasurable w).measurable.comp (measurable_snd.comp measurable_snd))
    measurable_const

private theorem singleSliceFun_memLp (w : SpaceSpinL2 S N) :
    MemLp (singleSliceFun w) 2 (columnMeasure S N) := by
  refine (memLp_two_iff_lintegral (singleSliceFun_measurable w).aestronglyMeasurable).2 ?_
  rw [lintegral_columnMeasure_slices ((singleSliceFun_measurable w).eNorm.pow_const 2),
    tsum_eq_single 0 fun k hk => by simp [singleSliceFun, hk]]
  simp only [singleSliceFun, Fin.sum_univ_two, true_and, ite_true, Fin.isValue, one_ne_zero,
    ite_false, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    lintegral_const, zero_mul, add_zero]
  exact (memLp_two_iff_lintegral (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)

/-- The column vector whose slice `(0, 0)` is `w` and whose other slices vanish. -/
private def singleSliceColumn (w : SpaceSpinL2 S N) : ColumnSpace S N :=
  (singleSliceFun_memLp w).toLp _

private theorem singleSliceColumn_ae (w : SpaceSpinL2 S N) :
    ⇑(singleSliceColumn w) =ᵐ[columnMeasure S N] singleSliceFun w :=
  (singleSliceFun_memLp w).coeFn_toLp

/-- The slices of a single-slice column. -/
private theorem columnSlice_single (w : SpaceSpinL2 S N) (k : ℕ) (σ : Fin 2) :
    columnSlice (singleSliceColumn w) k σ = if k = 0 ∧ σ = 0 then w else 0 := by
  apply Lp.ext
  have h := columnSlice_congr (singleSliceColumn_ae w) k σ
  split_ifs with hc
  · filter_upwards [h] with q hq
    rw [hq]
    simp [singleSliceFun, hc]
  · filter_upwards [h, Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N)] with q hq h0
    rw [hq, h0]
    simp [singleSliceFun, hc]

/-- A sum over the slices of a single-slice column has one term. -/
private theorem hasSum_singleSlice (w : SpaceSpinL2 S N) (I : SpaceSpinL2 S N → ℝ)
    (h0 : I 0 = 0) :
    HasSum (fun k => ∑ σ : Fin 2, I (columnSlice (singleSliceColumn w) k σ)) (I w) := by
  have hf : ∀ k : ℕ, k ≠ 0 → (∑ σ : Fin 2, I (columnSlice (singleSliceColumn w) k σ)) = 0 :=
    fun k hk => by simp [columnSlice_single, hk, h0]
  have h := hasSum_single 0 hf
  simpa [columnSlice_single, Fin.sum_univ_two, h0] using h

/-- The column measure on the slice `(0, 0)` is the spectator measure. -/
private theorem columnMeasure_restrict_slice :
    (columnMeasure S N).restrict
        (({0} : Set ℕ) ×ˢ (({0} : Set (Fin 2)) ×ˢ (univ : Set (Fin N → Cell × Fin 2)))) =
      (Measure.dirac (0 : ℕ)).prod
        ((Measure.dirac (0 : Fin 2)).prod (fermionConfigMeasure S N)) := by
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_singleton, Measure.restrict_singleton, Measure.count_singleton,
    Measure.count_singleton, one_smul, one_smul]

/-- A function carried by the slice `(0, 0)` is integrable on the column index if its slice is
integrable. -/
private theorem integrable_singleSlice {g : (Fin N → Cell × Fin 2) → ℝ}
    (hg : Integrable g (fermionConfigMeasure S N)) :
    Integrable (fun p : ColumnIndex N => if p.1 = 0 ∧ p.2.1 = 0 then g p.2.2 else 0)
      (columnMeasure S N) := by
  classical
  have hA : MeasurableSet
      (({0} : Set ℕ) ×ˢ (({0} : Set (Fin 2)) ×ˢ (univ : Set (Fin N → Cell × Fin 2)))) :=
    (measurableSet_singleton 0).prod ((measurableSet_singleton 0).prod MeasurableSet.univ)
  have h : IntegrableOn (fun p : ColumnIndex N => g p.2.2)
      (({0} : Set ℕ) ×ˢ (({0} : Set (Fin 2)) ×ˢ (univ : Set (Fin N → Cell × Fin 2))))
      (columnMeasure S N) := by
    rw [IntegrableOn, columnMeasure_restrict_slice]
    exact (hg.comp_snd (Measure.dirac (0 : Fin 2))).comp_snd (Measure.dirac (0 : ℕ))
  refine ((integrable_indicator_iff hA).2 h).congr (ae_of_all _ fun p => ?_)
  simp [Set.indicator, Set.mem_prod]

private theorem sectorMemH2_zero : sectorMemH2 S (0 : SpaceSpinL2 S N) := by
  intro s
  simp only [sectorCoeff, inner_zero_right, norm_zero]
  simp

private theorem sectorKin_zero : sectorKin S (0 : SpaceSpinL2 S N) 0 = 0 := by
  simp [sectorKin, sectorCoeff]

private theorem integral_weight_zero (W : (Fin N → Cell × Fin 2) → ℝ) :
    ∫ q, W q * ‖(0 : SpaceSpinL2 S N) q‖ ^ 2 ∂fermionConfigMeasure S N = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N)] with q hq
  rw [hq]
  simp

end SingleSlice

/-! ## The spectator form on the form domain -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

section Forms

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "n" => spectators M l
local notation "NN" => M.q * l ^ 3

/-- **Sector density.** If the sector form with the tag at `z` is bounded below by
`-C ∫ (1 + N_U)² |w|²` for every antisymmetric spectator vector `w` of the `H²` graph domain, the
same bound holds for every antisymmetric `w` of the `H¹` form domain, with the kinetic form
`Re sectorKin(w, w)` in place of `Re ⟪w, K w⟫`. The receiver `z` is arbitrary and no
integrability hypothesis is needed: on `H¹` the Coulomb integrand is integrable
(`GroundCell.integrable_taggedCoulomb_of_memH1`). -/
theorem GroundCell.sectorForm_lower_of_graph (E : GroundCell M l hl) (z : Cell) {U : Set Cell}
    (hU : MeasurableSet U) {C : ℝ}
    (h : ∀ (w : SpaceSpinL2 S n), w ∈ FermionSpace S n → ∀ hw : sectorMemH2 S w,
      -C * ∫ q, (1 + taggedCount U q) ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n ≤
        (inner ℂ w (sectorKinOp S w hw)).re +
          (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖w q‖ ^ 2
            ∂fermionConfigMeasure S n) - E.groundEnergy * ‖w‖ ^ 2)
    (w : SpaceSpinL2 S n) (hw : w ∈ FermionSpace S n) (h1 : sectorMemH1 S w) :
    -C * ∫ q, (1 + taggedCount U q) ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n ≤
      (sectorKin S w w).re +
        (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖w q‖ ^ 2
          ∂fermionConfigMeasure S n) - E.groundEnergy * ‖w‖ ^ 2 := by
  obtain ⟨a, b, ha, -, hab⟩ := E.taggedCoulomb_form_bound z
  have lT := sectorKin_truncate_diag_tendsto S w h1
  have lV := tendsto_weight_truncate (E.taggedCoulomb_aestronglyMeasurable z) ha hab h1
  have lN := tendsto_weight_truncate
    (((measurable_taggedCount (N := n) hU).const_add 1).pow_const 2).aestronglyMeasurable
    le_rfl (fun u _ => countWeight_form hU u) h1
  have lm : Tendsto (fun k => ‖sectorTruncate S k w‖ ^ 2) atTop (𝓝 (‖w‖ ^ 2)) :=
    (sectorTruncate_tendsto_L2 S w).norm.pow 2
  refine le_of_tendsto_of_tendsto' (lN.const_mul (-C))
    ((lT.add lV).sub (lm.const_mul E.groundEnergy)) fun k => ?_
  have hk := h _ (sectorTruncate_mem_fermion k hw) (sectorTruncate_memH2 k w)
  rwa [← re_sectorKin_eq] at hk

/-- **Column lift of a sector form bound, on the form domain.** A lower bound
`-C ∫ (1 + N_U)² |w|²` for the sector form of every antisymmetric spectator vector `w` of the
`H²` graph domain gives `-C · countForm U v ≤ spectatorForm z v` for every column vector of the
form domain. -/
theorem GroundCell.spectatorForm_lower_of_sector_form (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) {U : Set Cell}
    (hU : MeasurableSet U) {C : ℝ}
    (h : ∀ (w : SpaceSpinL2 S n), w ∈ FermionSpace S n → ∀ hw : sectorMemH2 S w,
      -C * ∫ q, (1 + taggedCount U q) ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n ≤
        (inner ℂ w (sectorKinOp S w hw)).re +
          (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖w q‖ ^ 2
            ∂fermionConfigMeasure S n) - E.groundEnergy * ‖w‖ ^ 2) :
    -C * countForm U v ≤ E.spectatorForm z v := by
  have h1 := (hasSum_countForm hU v).mul_left (-C)
  have h2 := E.hasSum_spectatorForm hv
  refine hasSum_le (fun k => ?_) h1 h2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ =>
    E.sectorForm_lower_of_graph z hU h _ (hv.fermion k σ) (hv.memH1 k σ)

/-- A column with the single nonzero slice `w`, antisymmetric in the `H²` graph domain, is in the
operator domain at every receiver. -/
private theorem GroundCell.singleSlice_operatorDomain (E : GroundCell M l hl) (z : Cell)
    {w : SpaceSpinL2 S n} (hw : w ∈ FermionSpace S n) (h2 : sectorMemH2 S w) :
    SpectatorOperatorDomain E z (singleSliceColumn w) := by
  have hg : Integrable (fun q => coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) *
      ‖w q‖ ^ 2) (fermionConfigMeasure S n) := E.integrable_taggedCoulomb_of_memH1 z h2.memH1
  have hC : Integrable (fun p : ColumnIndex n =>
      coulomb M l hl E.cell.green (tagJoin hN ((z, p.2.1), p.2.2)) *
        ‖(singleSliceColumn w) p‖ ^ 2) (columnMeasure S n) := by
    refine (integrable_singleSlice hg).congr ?_
    filter_upwards [singleSliceColumn_ae w] with p hp
    rw [hp]
    by_cases hc : p.1 = 0 ∧ p.2.1 = 0
    · simp only [singleSliceFun, hc, and_self, ite_true]
    · simp [singleSliceFun, hc]
  exact
    { fermion := fun k σ => by
        rw [columnSlice_single]
        split_ifs
        · exact hw
        · exact Submodule.zero_mem _
      memH1 := fun k σ => by
        rw [columnSlice_single]
        split_ifs
        · exact h2.memH1
        · exact sectorMemH2_zero.memH1
      kin_summable := summable_of_ne_finset_zero (s := {0}) fun k hk => by
        have hk0 : k ≠ 0 := by simpa using hk
        simp [columnSlice_single, hk0, sectorKin_zero]
      coulomb_integrable := hC
      memH2 := fun k σ => by
        rw [columnSlice_single]
        split_ifs
        · exact h2
        · exact sectorMemH2_zero }

/-- **From the column space to the sector.** A lower bound `-C · countForm U v ≤ spectatorForm z v`
on the operator domain of the column space gives the sector bound for every antisymmetric
spectator vector `w` of the `H²` graph domain: test it on the column whose only nonzero slice is
`w`. This is the converse of `GroundCell.spectatorForm_lower_of_sector`. -/
theorem GroundCell.sector_lower_of_spectatorForm_lower (E : GroundCell M l hl) {z : Cell}
    {U : Set Cell} (hU : MeasurableSet U) {C : ℝ}
    (h : ∀ v : ColumnSpace S n, SpectatorOperatorDomain E z v →
      -C * countForm U v ≤ E.spectatorForm z v)
    (w : SpaceSpinL2 S n) (hw : w ∈ FermionSpace S n) (h2 : sectorMemH2 S w) :
    -C * ∫ q, (1 + taggedCount U q) ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n ≤
      (inner ℂ w (sectorKinOp S w h2)).re +
        (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖w q‖ ^ 2
          ∂fermionConfigMeasure S n) - E.groundEnergy * ‖w‖ ^ 2 := by
  have hv := E.singleSlice_operatorDomain z hw h2
  have hcount : countForm U (singleSliceColumn w) =
      ∫ q, (1 + taggedCount U q) ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n :=
    ((hasSum_countForm hU (singleSliceColumn w)).unique
      (hasSum_singleSlice w
        (fun u => ∫ q, (1 + taggedCount U q) ^ 2 * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n)
        (integral_weight_zero _)))
  have hform : E.spectatorForm z (singleSliceColumn w) =
      (sectorKin S w w).re +
        (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖w q‖ ^ 2
          ∂fermionConfigMeasure S n) - E.groundEnergy * ‖w‖ ^ 2 :=
    ((E.hasSum_spectatorForm hv.toSpectatorFormDomain).unique
      (hasSum_singleSlice w
        (fun u => (sectorKin S u u).re +
          (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) * ‖u q‖ ^ 2
            ∂fermionConfigMeasure S n) - E.groundEnergy * ‖u‖ ^ 2)
        (show (sectorKin S (0 : SpaceSpinL2 S n) 0).re +
            (∫ q, coulomb M l hl E.cell.green (tagJoin hN ((z, 0), q)) *
              ‖(0 : SpaceSpinL2 S n) q‖ ^ 2 ∂fermionConfigMeasure S n) -
            E.groundEnergy * ‖(0 : SpaceSpinL2 S n)‖ ^ 2 = 0 by
          rw [sectorKin_zero, integral_weight_zero, norm_zero]
          simp)))
  have key := h _ hv
  rwa [hcount, hform, re_sectorKin_eq w h2] at key

/-- **From the operator domain to the form domain.** A lower bound
`-C · countForm U v ≤ spectatorForm z v` for every column vector of the operator domain holds for
every column vector of the form domain. -/
theorem GroundCell.spectatorForm_lower_form_of_operator (E : GroundCell M l hl) {z : Cell}
    {U : Set Cell} (hU : MeasurableSet U) {C : ℝ}
    (h : ∀ v : ColumnSpace S n, SpectatorOperatorDomain E z v →
      -C * countForm U v ≤ E.spectatorForm z v) :
    ∀ v : ColumnSpace S n, SpectatorFormDomain E z v →
      -C * countForm U v ≤ E.spectatorForm z v :=
  fun _ hv => E.spectatorForm_lower_of_sector_form hv hU
    fun w hw h2 => E.sector_lower_of_spectatorForm_lower hU h w hw h2

/-! ### The variational principle on the form domain -/

/-- On the form domain the kinetic energy in `[0, ∞]` is finite. -/
private theorem sectorKinENN_ne_top {S' : Lattice} {N' : ℕ} {u : SpaceSpinL2 S' N'}
    (hu : sectorMemH1 S' u) : TraceForm.sectorKinENN S' u ≠ ⊤ := by
  unfold TraceForm.sectorKinENN
  refine ENNReal.sum_ne_top.2 fun s _ => ?_
  have hs : Summable fun m => sectorSymbol S' m * ‖sectorCoeff S' u s m‖ ^ 2 := by
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (sectorSymbol_nonneg S' m) (sq_nonneg _)) (fun m => ?_) (hu s)
    have h0 := sectorSymbol_nonneg S' m
    have h1 := sq_nonneg ‖sectorCoeff S' u s m‖
    nlinarith
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m => mul_nonneg (sectorSymbol_nonneg S' m) (sq_nonneg _)) hs]
  exact ENNReal.ofReal_ne_top

/-- The absolute Coulomb density `|V| |Φ|²` of an `H¹` vector of the full `N`-electron sector is
integrable: the Hardy bound of the cell (`GibbsCell.coulombFormBound`). -/
theorem GroundCell.integrable_abs_coulomb_of_memH1 (E : GroundCell M l hl)
    {Φ : SpaceSpinL2 S NN} (hΦ : sectorMemH1 S Φ) :
    Integrable (fun c => |coulomb M l hl E.cell.green c| * ‖Φ c‖ ^ 2)
      (fermionConfigMeasure S NN) := by
  obtain ⟨a, b, -, -, hab⟩ := E.cell.coulombFormBound
  have hVm : AEStronglyMeasurable (coulomb M l hl E.cell.green) (fermionConfigMeasure S NN) :=
    coulomb_aesm_of M l hl E.cell.green_eq.1.aestronglyMeasurable
  refine ⟨hVm.norm.mul ((Lp.aestronglyMeasurable Φ).norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun c => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  refine lt_of_le_of_lt (hab Φ) ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (sectorKinENN_ne_top hΦ).lt_top, ENNReal.ofReal_lt_top⟩

/-- **Variational principle on the form domain.** For every antisymmetric `N`-electron vector
`Φ` in the physical `H¹` form domain, the ground energy bounds the form energy from below:
`E₀ ‖Φ‖² ≤ Re sectorKin(Φ, Φ) + ∫ V |Φ|²`. No integrability hypothesis is needed: `|V| |Φ|²` is
integrable on `H¹` (`GroundCell.integrable_abs_coulomb_of_memH1`). -/
theorem GroundCell.variational_lower_form (E : GroundCell M l hl) (Φ : SpaceSpinL2 S NN)
    (hΦ : Φ ∈ FermionSpace S NN) (h1 : sectorMemH1 S Φ) :
    E.groundEnergy * ‖Φ‖ ^ 2 ≤
      (sectorKin S Φ Φ).re +
        ∫ c, coulomb M l hl E.cell.green c * ‖Φ c‖ ^ 2 ∂fermionConfigMeasure S NN := by
  have hsec : Φ ∈ E.cell.trace.space S := by
    rw [E.unrestricted]
    exact hΦ
  obtain ⟨-, hle⟩ := E.cell.form_energy_le Φ hsec h1 (E.integrable_abs_coulomb_of_memH1 h1)
    E.groundEnergy E.groundEnergy_le
  have h0 : 0 ≤ ∑' j, (E.cell.levels.energy j - E.groundEnergy) *
      ‖inner ℂ (E.cell.ψ j) Φ‖ ^ 2 :=
    tsum_nonneg fun j => mul_nonneg (sub_nonneg.2 (E.groundEnergy_le j)) (sq_nonneg _)
  linarith

end Forms

end ThermalCrystals.Ground
