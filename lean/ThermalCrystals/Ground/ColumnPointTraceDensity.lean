module

public import ThermalCrystals.Ground.ColumnTransport
public import ThermalCrystals.Ground.TransportContactKernel
public import ThermalCrystals.Ground.SupercellPointValueHolder
public import ThermalCrystals.Ground.OneHoleMask
public import ThermalCrystals.Ground.CellFourierSeries

/-!
# The density of the spectators as a point value

For a column `v ∈ ColumnSpace S n` with `n = m + 1` spectators, `columnFirstSpectator S hn v`
is `v` read as an `L²(rest)`-valued function of the position of the first spectator, and
`columnSpectatorCoeff S hn χ v` are the probability-normalised Fourier coefficients of the
localised slice `θ ↦ χ θ • F_v θ`. The density `columnPointDensity S hn χ v` is
`n · spectatorPointTrace` of these coefficients where `χ = 1`, and `n ‖F_v‖²` elsewhere.

* `isColumnDensity_columnPointDensity`: if `‖v‖²` is invariant under permutations of the
  spectators and the coefficients are absolutely summable, the density is an
  `IsColumnDensity` of `v`.
* `columnPointDensity_eq_pointTrace`: where `χ = 1` it is `n` times the point trace, at every
  point.
* `nuclearHolder_columnPointDensity`: a bound on the physical `H^t` norm of the localised
  coefficients makes the density Hölder continuous near the nuclei (`NuclearHolder`).

Fubini's theorem identifies `‖F_v‖²` with the marginal of the
first spectator. Fourier uniqueness on `⟪h, χ F_v⟫` for all `h` identifies
`χ F_v` a.e. with its absolutely convergent Fourier series. Permutation invariance makes all
spectator marginals equal.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

local notation "Modes" => Fin 3 → ℤ

section Defs

variable {n m : ℕ}

/-- The column as an `L²(rest)`-valued function of the first spectator position:
`F_v(θ) = v(·, ·, (θ, ·), ·)`, via `curryL2` (`0` on the null set of positions where the slice
is not square integrable). -/
def columnFirstSpectator (S : Lattice) (hn : n = m + 1) (v : ColumnSpace S n) :
    Cell → Lp ℂ 2 (twoTagColumnMeasure S m) :=
  curryL2 (twoTagColumnMeasure S m) fun θ y => v (holdOneMore hn (θ, y))

/-- Probability-normalised (`μcell`) Fourier coefficients, in the first spectator position, of
the localised column `χ F_v`. With `χ = 1` these are the coefficients of `v` itself. -/
def columnSpectatorCoeff (S : Lattice) (hn : n = m + 1) (χ : Cell → ℝ) (v : ColumnSpace S n)
    (k : Modes) : Lp ℂ 2 (twoTagColumnMeasure S m) :=
  ∫ θ, UnitAddTorus.mFourier (-k) θ • ((χ θ : ℂ) • columnFirstSpectator S hn v θ) ∂μcell

open Classical in
/-- The one-body spectator density of `v`: `n` times the point trace of the localised
coefficients where `χ = 1`, and `n ‖F_v(θ)‖²` elsewhere. -/
def columnPointDensity (S : Lattice) (hn : n = m + 1) (χ : Cell → ℝ) (v : ColumnSpace S n) :
    Cell → ℝ :=
  {θ | χ θ = 1}.piecewise
    (fun θ => (n : ℝ) * spectatorPointTrace (columnSpectatorCoeff S hn χ v) θ)
    (fun θ => (n : ℝ) * ‖columnFirstSpectator S hn v θ‖ ^ 2)

/-- `‖v‖²` is invariant under every permutation of the spectators. -/
def ColumnNormSymm (S : Lattice) (v : ColumnSpace S n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n, ‖v (p.1, p.2.1, p.2.2 ∘ σ)‖ = ‖v p‖

end Defs

/-! ## Reassembly of the first spectator -/

section Join

variable {n m : ℕ}

/-- The first spectator of the reassembled index is the reinserted position. -/
@[simp] theorem columnDensity_join_tag (hn : n = m + 1) (w : Cell × TwoColumnIndex m) :
    ((holdOneMore hn w).2.2 (tagIndex hn)).1 = w.1 := by
  simp only [holdOneMore, tagJoin_tagIndex]

end Join

/-! ## The first-spectator slice and its marginal -/

section Slice

variable {n m : ℕ} (S : Lattice) (hn : n = m + 1) (v : ColumnSpace S n)

private theorem columnDensity_slice_sm :
    StronglyMeasurable (Function.uncurry fun θ y => v (holdOneMore hn (θ, y))) :=
  (Lp.stronglyMeasurable v).comp_measurable (measurable_holdOneMore hn)

private theorem columnDensity_slice_lintegral :
    ∫⁻ w, ‖Function.uncurry (fun θ y => v (holdOneMore hn (θ, y))) w‖ₑ ^ 2
        ∂((cellMeasure S).prod (twoTagColumnMeasure S m)) =
      ∫⁻ p, ‖v p‖ₑ ^ 2 ∂columnMeasure S n :=
  (measurePreserving_holdOneMore S hn).lintegral_comp
    ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2)

private theorem columnDensity_slice_fin :
    ∫⁻ w, ‖Function.uncurry (fun θ y => v (holdOneMore hn (θ, y))) w‖ₑ ^ 2
        ∂((cellMeasure S).prod (twoTagColumnMeasure S m)) < ∞ := by
  rw [columnDensity_slice_lintegral]
  exact (memLp_two_iff_lintegral (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)

/-- The first-spectator slice is a square-integrable `L²(rest)`-valued function. -/
theorem columnDensity_memLp_slice : MemLp (columnFirstSpectator S hn v) 2 (cellMeasure S) :=
  memLp_curryL2 (columnDensity_slice_sm S hn v) (columnDensity_slice_fin S hn v)

/-- `‖F_v(θ)‖²` is the slice integral of `|v|²`, for almost every position. -/
theorem columnDensity_ae_norm_sq_slice :
    ∀ᵐ θ ∂cellMeasure S, ‖columnFirstSpectator S hn v θ‖ ^ 2 =
      ∫ y, ‖v (holdOneMore hn (θ, y))‖ ^ 2 ∂twoTagColumnMeasure S m :=
  (ae_memLp_slice (columnDensity_slice_sm S hn v) (columnDensity_slice_fin S hn v)).mono fun _ hθ =>
    norm_sq_curryL2 hθ

/-- `‖F_v‖²` is the marginal of the first spectator position of `|v|²`. -/
theorem integral_mul_norm_sq_columnFirstSpectator (f : Cell → ℝ) (hf : Measurable f)
    (hfb : ∃ B, ∀ θ, |f θ| ≤ B) :
    ∫ θ, f θ * ‖columnFirstSpectator S hn v θ‖ ^ 2 ∂cellMeasure S =
      ∫ p, f (p.2.2 (tagIndex hn)).1 * ‖v p‖ ^ 2 ∂columnMeasure S n := by
  obtain ⟨B, hB⟩ := hfb
  have hmp := measurePreserving_holdOneMore S hn
  have hv2 : Integrable (fun p => ‖v p‖ ^ 2) (columnMeasure S n) :=
    (Lp.memLp v).integrable_norm_pow two_ne_zero
  have hv2j : Integrable (fun w => ‖v (holdOneMore hn w)‖ ^ 2)
      ((cellMeasure S).prod (twoTagColumnMeasure S m)) :=
    (hmp.integrable_comp hv2.aestronglyMeasurable).2 hv2
  have hint : Integrable (fun w : Cell × TwoColumnIndex m =>
      f w.1 * ‖v (holdOneMore hn w)‖ ^ 2) ((cellMeasure S).prod (twoTagColumnMeasure S m)) :=
    hv2j.bdd_mul (c := B) (hf.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hB w.1)
  have hg : StronglyMeasurable fun p : ColumnIndex n => f (p.2.2 (tagIndex hn)).1 * ‖v p‖ ^ 2 :=
    ((hf.comp (measurable_fst.comp ((measurable_pi_apply _).comp
      (measurable_snd.comp measurable_snd)))).mul
      ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2)).stronglyMeasurable
  calc
    ∫ θ, f θ * ‖columnFirstSpectator S hn v θ‖ ^ 2 ∂cellMeasure S =
        ∫ θ, ∫ y, f θ * ‖v (holdOneMore hn (θ, y))‖ ^ 2 ∂twoTagColumnMeasure S m
          ∂cellMeasure S := by
      refine integral_congr_ae ((columnDensity_ae_norm_sq_slice S hn v).mono fun θ hθ => ?_)
      simp only [hθ, integral_const_mul]
    _ = ∫ w, f w.1 * ‖v (holdOneMore hn w)‖ ^ 2
          ∂((cellMeasure S).prod (twoTagColumnMeasure S m)) := (integral_prod _ hint).symm
    _ = ∫ p, f (p.2.2 (tagIndex hn)).1 * ‖v p‖ ^ 2 ∂columnMeasure S n := by
      have key : ∀ g : ColumnIndex n → ℝ, StronglyMeasurable g →
          ∫ p, g p ∂columnMeasure S n =
            ∫ w, g (holdOneMore hn w) ∂((cellMeasure S).prod (twoTagColumnMeasure S m)) :=
        fun g hg' => by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            (by rw [hmp.map_eq]; exact hg'.aestronglyMeasurable)]
      rw [key _ hg]
      simp only [columnDensity_join_tag]

end Slice

/-! ## Equal spectator marginals -/

section Symm

variable {n : ℕ}

theorem columnDensity_perm_mp (S : Lattice) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun p : ColumnIndex n => (p.1, p.2.1, p.2.2 ∘ σ)) (columnMeasure S n)
      (columnMeasure S n) := by
  have hP : MeasurePreserving (fun c : Fin n → Cell × Fin 2 => c ∘ σ)
      (fermionConfigMeasure S n) (fermionConfigMeasure S n) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod hP)

/-- Permutation invariance of `‖v‖²` makes all spectator marginals equal. -/
theorem integral_spectator_marginal_eq (S : Lattice) (v : ColumnSpace S n)
    (hsym : ColumnNormSymm S v) (f : Cell → ℝ) (hf : Measurable f) (i j : Fin n) :
    ∫ p, f (p.2.2 i).1 * ‖v p‖ ^ 2 ∂columnMeasure S n =
      ∫ p, f (p.2.2 j).1 * ‖v p‖ ^ 2 ∂columnMeasure S n := by
  have hmp := columnDensity_perm_mp S (Equiv.swap i j)
  have hg : StronglyMeasurable fun p : ColumnIndex n => f (p.2.2 i).1 * ‖v p‖ ^ 2 :=
    ((hf.comp (measurable_fst.comp ((measurable_pi_apply _).comp
      (measurable_snd.comp measurable_snd)))).mul
      ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2)).stronglyMeasurable
  have key : ∀ g : ColumnIndex n → ℝ, StronglyMeasurable g →
      ∫ p, g p ∂columnMeasure S n =
        ∫ p, g (p.1, p.2.1, p.2.2 ∘ Equiv.swap i j) ∂columnMeasure S n :=
    fun g hg' => by
      conv_lhs => rw [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hg'.aestronglyMeasurable)]
  rw [key _ hg]
  refine integral_congr_ae ((hsym (Equiv.swap i j)).mono fun p hp => ?_)
  simp only [Function.comp_apply, Equiv.swap_apply_left, hp]

end Symm

/-! ## Fourier inversion in the first spectator position -/

section Fourier

private theorem μcell_le_smul_cellMeasure (S : Lattice) :
    μcell ≤ (ENNReal.ofReal S.vol)⁻¹ • cellMeasure S := by
  have h0 : ENNReal.ofReal S.vol ≠ 0 := by simpa using vol_pos S
  rw [cellMeasure, smul_smul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_smul]

variable {n m : ℕ}

/-- Fourier inversion in the first spectator position: if the coefficients of the
localised slice are absolutely summable, `χ F_v` is a.e. its Fourier series. -/
theorem columnFirstSpectator_ae_eq_pointValue (S : Lattice) (hn : n = m + 1) (χ : Cell → ℝ)
    (v : ColumnSpace S n) (hχ : Measurable χ) (hχb : ∃ B, ∀ θ, |χ θ| ≤ B)
    (hz : Summable fun k => ‖columnSpectatorCoeff S hn χ v k‖) :
    ∀ᵐ θ ∂cellMeasure S, (χ θ : ℂ) • columnFirstSpectator S hn v θ =
      spectatorPointValue (columnSpectatorCoeff S hn χ v) θ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : MeasurableSpace.CountablyGenerated (TwoColumnIndex m) := inferInstance
  have : SFinite (twoTagColumnMeasure S m) := inferInstance
  have : IsSeparable (twoTagColumnMeasure S m) := inferInstance
  obtain ⟨B, hB⟩ := hχb
  set z := columnSpectatorCoeff S hn χ v with hz_def
  set F := columnFirstSpectator S hn v
  set G : Cell → Lp ℂ 2 (twoTagColumnMeasure S m) := fun θ => (χ θ : ℂ) • F θ with hG_def
  have h0 : ENNReal.ofReal S.vol ≠ 0 := by simpa using vol_pos S
  have hFμ : MemLp F 2 μcell :=
    (columnDensity_memLp_slice S hn v).of_measure_le_smul (ENNReal.inv_ne_top.mpr h0)
      (μcell_le_smul_cellMeasure S)
  have hGm : AEStronglyMeasurable G μcell :=
    (Complex.continuous_ofReal.measurable.comp hχ).aestronglyMeasurable.smul
      hFμ.aestronglyMeasurable
  have hGμ : MemLp G 2 μcell := by
    refine (hFμ.const_smul (B : ℂ)).of_le hGm (ae_of_all _ fun θ => ?_)
    simp only [hG_def, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((hB θ).trans (le_abs_self B)) (norm_nonneg _)
  have hGint : Integrable G μcell := hGμ.integrable one_le_two
  have hint : ∀ k, Integrable (fun θ => UnitAddTorus.mFourier (-k) θ • G θ) μcell := fun k =>
    hGint.norm.mono' ((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul hGm)
      (ae_of_all _ fun θ => by rw [norm_smul, norm_mFourier_apply, one_mul])
  have hcoef : ∀ (h : Lp ℂ 2 (twoTagColumnMeasure S m)) (k : Modes),
      coeff (fun θ => ⟪h, G θ⟫_ℂ) k = ⟪h, z k⟫_ℂ := by
    intro h k
    have hzk : z k = ∫ θ, UnitAddTorus.mFourier (-k) θ • G θ ∂μcell := rfl
    rw [hzk, ← integral_inner (hint k) h]
    unfold coeff
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [inner_smul_right]
  have hsum : ∀ h : Lp ℂ 2 (twoTagColumnMeasure S m),
      Summable fun k => ‖coeff (fun θ => ⟪h, G θ⟫_ℂ) k‖ := by
    intro h
    simp_rw [hcoef]
    exact (hz.mul_left ‖h‖).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_inner_le_norm h (z k))
  have hval : ∀ (h : Lp ℂ 2 (twoTagColumnMeasure S m)) (θ : Cell),
      ⟪h, spectatorPointValue z θ⟫_ℂ = ∑' k, ⟪h, z k⟫_ℂ * UnitAddTorus.mFourier k θ := by
    intro h θ
    have hs : Summable fun k => UnitAddTorus.mFourier k θ • z k :=
      Summable.of_norm (by simpa only [norm_smul, norm_mFourier_apply, one_mul] using hz)
    unfold spectatorPointValue
    rw [← innerSL_apply_apply (𝕜 := ℂ), (innerSL ℂ h).map_tsum hs]
    refine tsum_congr fun k => ?_
    rw [innerSL_apply_apply, inner_smul_right, mul_comm]
  have hae : ∀ h : Lp ℂ 2 (twoTagColumnMeasure S m),
      (fun θ => ⟪h, G θ - spectatorPointValue z θ⟫_ℂ) =ᵐ[μcell] 0 := by
    intro h
    filter_upwards [FieldWeightedJets.ae_eq_fourierSeries (hGμ.const_inner h) (hsum h)] with θ hθ
    rw [inner_sub_right, hθ, hval]
    simp only [hcoef, sub_self, Pi.zero_apply]
  have hzero := ae_eq_zero_of_forall_inner (𝕜 := ℂ) hae
  have hμ : ∀ᵐ θ ∂μcell, G θ = spectatorPointValue z θ :=
    hzero.mono fun θ hθ => sub_eq_zero.mp hθ
  exact Measure.ae_smul_measure hμ _

end Fourier

/-! ## The density -/

section Density

variable {n m : ℕ}

/-- Where `χ = 1`, the density is `n` times the point trace of the localised spectator
Fourier coefficients, at every point. -/
theorem columnPointDensity_eq_pointTrace (S : Lattice) (hn : n = m + 1) (χ : Cell → ℝ)
    (v : ColumnSpace S n) (θ : Cell) (hθ : χ θ = 1) :
    columnPointDensity S hn χ v θ =
      (n : ℝ) * spectatorPointTrace (columnSpectatorCoeff S hn χ v) θ := by
  simp only [columnPointDensity, Set.piecewise, Set.mem_ofPred_eq, hθ, ↓reduceIte]

/-- Under the hypotheses of the Fourier inversion the density is a.e. `n ‖F_v‖²`. -/
theorem columnDensity_density_ae_eq (S : Lattice) (hn : n = m + 1) (χ : Cell → ℝ)
    (v : ColumnSpace S n) (hχ : Measurable χ) (hχb : ∃ B, ∀ θ, |χ θ| ≤ B)
    (hz : Summable fun k => ‖columnSpectatorCoeff S hn χ v k‖) :
    columnPointDensity S hn χ v =ᵐ[cellMeasure S]
      fun θ => (n : ℝ) * ‖columnFirstSpectator S hn v θ‖ ^ 2 := by
  filter_upwards [columnFirstSpectator_ae_eq_pointValue S hn χ v hχ hχb hz] with θ hθ
  by_cases h1 : χ θ = 1
  · rw [columnPointDensity_eq_pointTrace S hn χ v θ h1, spectatorPointTrace, ← hθ, h1,
      Complex.ofReal_one, one_smul]
  · simp only [columnPointDensity, Set.piecewise, Set.mem_ofPred_eq, h1, ↓reduceIte]

/-- The point-trace density is a one-body spectator density of the column
(`IsColumnDensity`), when `‖v‖²` is permutation invariant in the spectators and the localised
coefficients are absolutely summable. -/
theorem isColumnDensity_columnPointDensity (S : Lattice) (hn : n = m + 1) (χ : Cell → ℝ)
    (v : ColumnSpace S n) (hχ : Measurable χ) (hχb : ∃ B, ∀ θ, |χ θ| ≤ B)
    (hsym : ColumnNormSymm S v)
    (hz : Summable fun k => ‖columnSpectatorCoeff S hn χ v k‖) :
    IsColumnDensity S v (columnPointDensity S hn χ v) := by
  have hae := columnDensity_density_ae_eq S hn χ v hχ hχb hz
  have hF2 : Integrable (fun θ => ‖columnFirstSpectator S hn v θ‖ ^ 2) (cellMeasure S) :=
    (columnDensity_memLp_slice S hn v).integrable_norm_pow two_ne_zero
  refine ⟨(hF2.const_mul (n : ℝ)).congr hae.symm, fun f hf hfb => ?_⟩
  obtain ⟨B, hB⟩ := hfb
  have hv2 : Integrable (fun p => ‖v p‖ ^ 2) (columnMeasure S n) :=
    (Lp.memLp v).integrable_norm_pow two_ne_zero
  have hterm : ∀ k : Fin n, Integrable (fun p : ColumnIndex n => f (p.2.2 k).1 * ‖v p‖ ^ 2)
      (columnMeasure S n) := fun k =>
    hv2.bdd_mul (c := B) (hf.comp (measurable_fst.comp ((measurable_pi_apply _).comp
      (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hB _)
  calc
    ∫ θ, f θ * columnPointDensity S hn χ v θ ∂cellMeasure S =
        ∫ θ, (n : ℝ) * (f θ * ‖columnFirstSpectator S hn v θ‖ ^ 2) ∂cellMeasure S :=
      integral_congr_ae (hae.mono fun θ hθ => by dsimp only; rw [hθ]; ring)
    _ = (n : ℝ) * ∫ θ, f θ * ‖columnFirstSpectator S hn v θ‖ ^ 2 ∂cellMeasure S :=
      integral_const_mul _ _
    _ = (n : ℝ) * ∫ p, f (p.2.2 (tagIndex hn)).1 * ‖v p‖ ^ 2 ∂columnMeasure S n := by
      rw [integral_mul_norm_sq_columnFirstSpectator S hn v f hf ⟨B, hB⟩]
    _ = ∑ k : Fin n, ∫ p, f (p.2.2 k).1 * ‖v p‖ ^ 2 ∂columnMeasure S n := by
      rw [Finset.sum_congr rfl fun k _ =>
          integral_spectator_marginal_eq S v hsym f hf k (tagIndex hn),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∫ p, (∑ k, f (p.2.2 k).1) * ‖v p‖ ^ 2 ∂columnMeasure S n := by
      rw [← integral_finsetSum _ fun k _ => hterm k]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [Finset.sum_mul]

end Density

/-! ## Hölder continuity near the nuclei -/

section FourierCoefficients

/-- The point trace is quadratic in the coefficients: `trace (c z) = ‖c‖² trace z`. With
`c = √n` this moves the spectator count into the coefficients. -/
theorem columnDensity_pointTrace_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (c : ℂ)
    (z : Modes → H) (θ : Cell) :
    spectatorPointTrace (fun k => c • z k) θ = ‖c‖ ^ 2 * spectatorPointTrace z θ := by
  unfold spectatorPointTrace spectatorPointValue
  have h : (∑' k, UnitAddTorus.mFourier k θ • c • z k) =
      c • ∑' k, UnitAddTorus.mFourier k θ • z k := by
    simp_rw [smul_comm (UnitAddTorus.mFourier _ θ) c]
    exact tsum_const_smul'' c
  rw [h, norm_smul, mul_pow]

/-- Physical `H^t` summability with `3/2 < t` makes the coefficients absolutely summable. -/
theorem columnDensity_summable_norm_of {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Lattice) {t : ℝ} (ht : 3 / 2 < t) (z : Modes → H)
    (hz : Summable fun k => supercellFourierWeight S k ^ t * ‖z k‖ ^ 2) :
    Summable fun k => ‖z k‖ :=
  summable_spectator_coefficient_norm ht z ((summable_supercellFourierWeight_iff S t z).1 hz)

/-- A Hölder bound on each chart ball gives `NuclearHolder`. -/
private theorem nuclearHolder_of_bound {Λ : Lattice} (M : NeutralMotif Λ) (S : Lattice)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (c : Phys) (r r₀ C₂ γ : ℝ)
    (ρ : Cell → ℝ) (w : Modes → H)
    (hbr : ∀ R : Phys, (∀ x ∈ closedBall R r₀,
        ρ (reducePosition S x) = spectatorPointTrace w (reducePosition S x)) →
      (∀ x ∈ closedBall R r₀, ρ (reducePosition S x) ≤ C₂) ∧
      (∀ x ∈ closedBall R r₀, ∀ x' ∈ closedBall R r₀,
        |ρ (reducePosition S x) - ρ (reducePosition S x')| ≤ C₂ * ‖x - x'‖ ^ γ))
    (hρ : ∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
      ∀ x ∈ closedBall (crystalNucleus M p) r₀,
        ρ (reducePosition S x) = spectatorPointTrace w (reducePosition S x)) :
    NuclearHolder M S c r ρ C₂ γ r₀ := by
  refine ⟨fun p hp y hy => ?_, fun p hp y hy => ?_⟩
  · have hx : crystalNucleus M p + y ∈ closedBall (crystalNucleus M p) r₀ := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      exact hy
    have hnn : 0 ≤ ρ (reducePosition S (crystalNucleus M p + y)) := by
      rw [hρ p hp _ hx]
      exact sq_nonneg _
    rw [abs_of_nonneg hnn]
    exact (hbr _ (hρ p hp)).1 _ hx
  · have hx : crystalNucleus M p + y ∈ closedBall (crystalNucleus M p) r₀ := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      exact hy
    have h0 : crystalNucleus M p ∈ closedBall (crystalNucleus M p) r₀ :=
      mem_closedBall_self ((norm_nonneg y).trans hy)
    have h := (hbr _ (hρ p hp)).2 _ hx _ h0
    rwa [add_sub_cancel_left] at h

/-- Scaling the coefficients by `c` scales the physical `H^t` norm by `‖c‖²`. -/
private theorem cartesianNorm_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Lattice) (t : ℝ) (a : ℂ) (z : Modes → H) :
    supercellSobolevNormSq S t (fun k => a • z k) =
      ‖a‖ ^ 2 * supercellSobolevNormSq S t z := by
  unfold supercellSobolevNormSq
  have h : (∑' k, supercellFourierWeight S k ^ t * ‖a • z k‖ ^ 2) =
      ∑' k, ‖a‖ ^ 2 * (supercellFourierWeight S k ^ t * ‖z k‖ ^ 2) :=
    tsum_congr fun k => by rw [norm_smul, mul_pow]; ring
  rw [h, tsum_mul_left]
  ring

/-- If `χ = 1` on the chart balls of radius `r₀` about the nuclei within `r` of `c`, the localised
coefficients are physically `H^t` summable and `n ‖z‖²_{H^t,phys} ≤ B`, then the density satisfies
`NuclearHolder` with constant `C B` and exponent `γ`. The constant `C` depends only on `(Λ, t, γ)`.
-/
theorem nuclearHolder_columnPointDensity (Λ : Lattice) {t γ : ℝ} (ht : 3 / 2 < t)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγt : γ < t - 3 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1)
      (χ : Cell → ℝ) (v : ColumnSpace (Λ.supercell l hl) n) (c : Phys) (r r₀ B : ℝ),
      (∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
        ∀ y : Phys, ‖y‖ ≤ r₀ → χ (reducePosition (Λ.supercell l hl) (crystalNucleus M p + y)) = 1) →
      Summable (fun k => supercellFourierWeight (Λ.supercell l hl) k ^ t *
        ‖columnSpectatorCoeff (Λ.supercell l hl) hn χ v k‖ ^ 2) →
      (n : ℝ) * supercellSobolevNormSq (Λ.supercell l hl) t
        (columnSpectatorCoeff (Λ.supercell l hl) hn χ v) ≤ B →
      NuclearHolder M (Λ.supercell l hl) c r (columnPointDensity (Λ.supercell l hl) hn χ v)
        (C * B) γ r₀ := by
  obtain ⟨C, hC0, hbridge⟩ :=
    spectatorPointTrace_bounds_near_nucleus.{0} Λ ht hγ0 hγ1 hγt
  refine ⟨C, hC0, fun M {l} hl {n m} hn χ v c r r₀ B hχ1 hzs hB => ?_⟩
  obtain ⟨a, ha_def⟩ : ∃ a : ℂ, a = ((Real.sqrt n : ℝ) : ℂ) := ⟨_, rfl⟩
  have ha : ‖a‖ ^ 2 = (n : ℝ) := by
    rw [ha_def, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hzs' : Summable fun k => supercellFourierWeight (Λ.supercell l hl) k ^ t *
      ‖a • columnSpectatorCoeff (Λ.supercell l hl) hn χ v k‖ ^ 2 :=
    (hzs.mul_left (n : ℝ)).congr fun k => by rw [norm_smul, mul_pow, ha]; ring
  have hB' : supercellSobolevNormSq (Λ.supercell l hl) t
      (fun k => a • columnSpectatorCoeff (Λ.supercell l hl) hn χ v k) ≤ B := by
    rw [cartesianNorm_smul, ha]
    exact hB
  refine nuclearHolder_of_bound M (Λ.supercell l hl) c r r₀ (C * B) γ _
    (fun k => a • columnSpectatorCoeff (Λ.supercell l hl) hn χ v k)
    (fun R hR => hbridge hl R r₀ B _ _ hzs' hR hB') ?_
  intro p hp x hx
  have h := hχ1 p hp (x - crystalNucleus M p) (mem_closedBall_iff_norm.mp hx)
  rw [add_sub_cancel] at h
  rw [columnPointDensity_eq_pointTrace _ hn χ v _ h, columnDensity_pointTrace_smul, ha]

end FourierCoefficients

/-! ## Antisymmetric columns -/

section Ground

/-- A column that is antisymmetric in the spectators has permutation-invariant `‖v‖²`. -/
theorem columnDensity_spectatorSymm_of_antisymm (S : Lattice) {n : ℕ} (v : ColumnSpace S n)
    (hv : ∀ σ : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      v (p.1, p.2.1, p.2.2 ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * v p) :
    ColumnNormSymm S v := fun σ => (hv σ).mono fun p hp => by
  rw [hp, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end Ground

end Transport

end ThermalCrystals.Ground
