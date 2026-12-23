module

public import ThermalCrystals.Ground.ColumnPointTraceDensity

/-! The local Fourier point values glue on overlapping cutoffs, yielding a column density with
uniform Hölder bounds at the nuclei. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

local notation "Modes" => Fin 3 → ℤ

variable {n m : ℕ}

/-! ## Gluing -/

section Glue

/-- With absolutely summable coefficients the Fourier point value is continuous. -/
theorem continuous_spectatorPointValue_of_summable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (z : Modes → H) (hz : Summable fun k => ‖z k‖) :
    Continuous (spectatorPointValue z) :=
  continuous_tsum (fun k => (UnitAddTorus.mFourier k).continuous.smul continuous_const) hz
    fun k θ => by rw [norm_smul, norm_mFourier_apply, one_mul]

private theorem a3glue_isOpenPosMeasure (S : Lattice) : (cellMeasure S).IsOpenPosMeasure := by
  have : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  have h0 : ENNReal.ofReal S.vol ≠ 0 := by simpa using vol_pos S
  unfold cellMeasure
  exact Measure.isOpenPosMeasure_smul μcell h0

/-- **Gluing of point values.** If two measurable bounded cutoffs with absolutely summable
localised coefficients agree on an open set `U`, the Fourier point values of the two localised
coefficient sequences agree at every point of `U`. -/
theorem columnDensity_pointValue_eqOn_of_eqOn (S : Lattice) (hn : n = m + 1) (χ χ' : Cell → ℝ)
    (v : ColumnSpace S n) (hχ : Measurable χ) (hχb : ∃ B, ∀ θ, |χ θ| ≤ B)
    (hχ' : Measurable χ') (hχ'b : ∃ B, ∀ θ, |χ' θ| ≤ B)
    (hz : Summable fun k => ‖columnSpectatorCoeff S hn χ v k‖)
    (hz' : Summable fun k => ‖columnSpectatorCoeff S hn χ' v k‖)
    {U : Set Cell} (hU : IsOpen U) (hχU : EqOn χ χ' U) :
    EqOn (spectatorPointValue (columnSpectatorCoeff S hn χ v))
      (spectatorPointValue (columnSpectatorCoeff S hn χ' v)) U := by
  have := a3glue_isOpenPosMeasure S
  refine Measure.eqOn_open_of_ae_eq (μ := cellMeasure S) ?_ hU
    (continuous_spectatorPointValue_of_summable _ hz).continuousOn
    (continuous_spectatorPointValue_of_summable _ hz').continuousOn
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [columnFirstSpectator_ae_eq_pointValue S hn χ v hχ hχb hz,
    columnFirstSpectator_ae_eq_pointValue S hn χ' v hχ' hχ'b hz'] with θ h1 h2 hθ
  rw [← h1, ← h2, hχU hθ]

/-- **Gluing of densities.** Under the hypotheses of `columnDensity_pointValue_eqOn_of_eqOn` the two
densities agree at every point of `U`. -/
theorem columnDensity_density_eqOn_of_eqOn (S : Lattice) (hn : n = m + 1) (χ χ' : Cell → ℝ)
    (v : ColumnSpace S n) (hχ : Measurable χ) (hχb : ∃ B, ∀ θ, |χ θ| ≤ B)
    (hχ' : Measurable χ') (hχ'b : ∃ B, ∀ θ, |χ' θ| ≤ B)
    (hz : Summable fun k => ‖columnSpectatorCoeff S hn χ v k‖)
    (hz' : Summable fun k => ‖columnSpectatorCoeff S hn χ' v k‖)
    {U : Set Cell} (hU : IsOpen U) (hχU : EqOn χ χ' U) :
    EqOn (columnPointDensity S hn χ v) (columnPointDensity S hn χ' v) U := by
  intro θ hθ
  have hv := columnDensity_pointValue_eqOn_of_eqOn S hn χ χ' v hχ hχb hχ' hχ'b hz hz' hU hχU hθ
  simp only [columnPointDensity, Set.piecewise, Set.mem_ofPred_eq, spectatorPointTrace, hv,
    hχU hθ]

/-- **Gluing lemma, density form.** If two measurable bounded cutoffs with absolutely summable
localised coefficients are both `1` on an open set `U`, the densities agree at every point
of `U`. -/
theorem columnDensity_density_glue (S : Lattice) (hn : n = m + 1) (χ χ' : Cell → ℝ)
    (v : ColumnSpace S n) (hχ : Measurable χ) (hχb : ∃ B, ∀ θ, |χ θ| ≤ B)
    (hχ' : Measurable χ') (hχ'b : ∃ B, ∀ θ, |χ' θ| ≤ B)
    (hz : Summable fun k => ‖columnSpectatorCoeff S hn χ v k‖)
    (hz' : Summable fun k => ‖columnSpectatorCoeff S hn χ' v k‖)
    {U : Set Cell} (hU : IsOpen U) (h1 : ∀ θ ∈ U, χ θ = 1) (h1' : ∀ θ ∈ U, χ' θ = 1) :
    ∀ θ ∈ U, columnPointDensity S hn χ v θ = columnPointDensity S hn χ' v θ := fun θ hθ =>
  columnDensity_density_eqOn_of_eqOn S hn χ χ' v hχ hχb hχ' hχ'b hz hz' hU
    (fun θ' hθ' => by rw [h1 θ' hθ', h1' θ' hθ']) hθ

end Glue

/-! ## Column densities up to null sets -/

section ColumnDensity

/-- `IsColumnDensity` depends only on the almost everywhere class of the density. -/
theorem columnDensity_isColumnDensity_congr_ae (S : Lattice) (v : ColumnSpace S n)
    {ρ ρ' : Cell → ℝ} (h : IsColumnDensity S v ρ) (he : ρ =ᵐ[cellMeasure S] ρ') :
    IsColumnDensity S v ρ' := by
  refine ⟨h.1.congr he, fun f hf hfb => ?_⟩
  rw [← h.2 f hf hfb]
  exact (integral_congr_ae (he.mono fun θ hθ => show f θ * ρ θ = f θ * ρ' θ by rw [hθ])).symm

private theorem a3glue_coeff_zero (S : Lattice) (hn : n = m + 1) (v : ColumnSpace S n)
    (k : Modes) : columnSpectatorCoeff S hn (fun _ => 0) v k = 0 := by
  simp only [columnSpectatorCoeff, Complex.ofReal_zero, zero_smul, smul_zero, integral_zero]

private theorem a3glue_density_zero (S : Lattice) (hn : n = m + 1) (v : ColumnSpace S n) :
    columnPointDensity S hn (fun _ => 0) v =
      fun θ => (n : ℝ) * ‖columnFirstSpectator S hn v θ‖ ^ 2 := by
  funext θ
  simp only [columnPointDensity, Set.piecewise, Set.mem_ofPred_eq, zero_ne_one, ↓reduceIte]

/-- `n ‖F_v‖²` is a column density when `‖v‖²` is permutation invariant in the spectators. No
summability is needed: this is `isColumnDensity_columnPointDensity` for the cutoff `0`. -/
theorem columnDensity_isColumnDensity_slice (S : Lattice) (hn : n = m + 1) (v : ColumnSpace S n)
    (hsym : ColumnNormSymm S v) :
    IsColumnDensity S v fun θ => (n : ℝ) * ‖columnFirstSpectator S hn v θ‖ ^ 2 := by
  have h := isColumnDensity_columnPointDensity S hn (fun _ => 0) v measurable_const
    ⟨0, fun _ => by simp⟩ hsym (by simp only [a3glue_coeff_zero, norm_zero, summable_zero])
  rwa [a3glue_density_zero] at h

end ColumnDensity



section Assembly

variable {Λ : Lattice}

/-- A cutoff that is `1` on an open set containing the chart ball of radius `r₀` about `R` meets
the `interior` hypothesis of the assemblies below. For the one-bump cutoff the open set is the
projection of the open ball of radius `3 r₀ / 2` about the nucleus. -/
theorem columnDensity_chartBall_mem_interior (S : Lattice) (χ : Cell → ℝ) (R : Phys) (r₀ : ℝ)
    {U : Set Cell} (hU : IsOpen U) (h1 : ∀ θ ∈ U, χ θ = 1)
    (hball : ∀ y : Phys, ‖y‖ ≤ r₀ → reducePosition S (R + y) ∈ U) :
    ∀ y : Phys, ‖y‖ ≤ r₀ → reducePosition S (R + y) ∈ interior {θ | χ θ = 1} := fun y hy =>
  interior_maximal (fun θ hθ => h1 θ hθ) hU (hball y hy)

/-- Hölder bounds about each nucleus within `r`
of `c`, with constants `C B_p ≤ C B`, for densities `ρp p` that agree with `ρ` on the chart
ball of radius `r₀` about that nucleus, give `NuclearHolder` for `ρ` with the constant `C B`. -/
theorem columnDensity_nuclearHolder_of_perNucleus (M : NeutralMotif Λ) (S : Lattice) (c : Phys)
    (r r₀ C B γ : ℝ) (hC : 0 ≤ C) (ρ : Cell → ℝ)
    (ρp : (_ : M.Site) × (Fin 3 → ℤ) → Cell → ℝ) (Bp : (_ : M.Site) × (Fin 3 → ℤ) → ℝ)
    (hH : ∀ p, ‖crystalNucleus M p - c‖ ≤ r →
      NuclearHolder M S (crystalNucleus M p) 0 (ρp p) (C * Bp p) γ r₀)
    (hB : ∀ p, ‖crystalNucleus M p - c‖ ≤ r → Bp p ≤ B)
    (hρ : ∀ p, ‖crystalNucleus M p - c‖ ≤ r → ∀ y : Phys, ‖y‖ ≤ r₀ →
      ρ (reducePosition S (crystalNucleus M p + y)) = ρp p (reducePosition S (crystalNucleus M p + y))) :
    NuclearHolder M S c r ρ (C * B) γ r₀ := by
  have hself : ∀ p : (_ : M.Site) × (Fin 3 → ℤ),
      ‖crystalNucleus M p - crystalNucleus M p‖ ≤ 0 := fun p => by simp
  refine ⟨fun p hp y hy => ?_, fun p hp y hy => ?_⟩
  · rw [hρ p hp y hy]
    exact ((hH p hp).1 p (hself p) y hy).trans (mul_le_mul_of_nonneg_left (hB p hp) hC)
  · have h0 : ‖(0 : Phys)‖ ≤ r₀ := norm_zero.trans_le ((norm_nonneg y).trans hy)
    have hc := hρ p hp 0 h0
    rw [add_zero] at hc
    rw [hρ p hp y hy, hc]
    exact ((hH p hp).2 p (hself p) y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB p hp) hC)
        (Real.rpow_nonneg (norm_nonneg y) γ))

end Assembly

/-! ## The glued density -/

section Glued

open Classical in
/-- The density glued from a family of cutoffs: at a point that lies in the interior of
`{χ i = 1}` for some `i`, the localised density of a chosen such `i`; elsewhere `n ‖F_v‖²`. By
`gluedColumnDensity_eq`, under the summability hypotheses the choice of `i` does not matter. -/
def gluedColumnDensity {ι : Type*} (S : Lattice) (hn : n = m + 1) (χ : ι → Cell → ℝ)
    (v : ColumnSpace S n) (θ : Cell) : ℝ :=
  if h : ∃ i, θ ∈ interior {θ' | χ i θ' = 1} then columnPointDensity S hn (χ h.choose) v θ
  else (n : ℝ) * ‖columnFirstSpectator S hn v θ‖ ^ 2

/-- On the interior of `{χ i = 1}` the glued density is the localised density of `χ i`, at
every point. -/
theorem gluedColumnDensity_eq {ι : Type*} (S : Lattice) (hn : n = m + 1) (χ : ι → Cell → ℝ)
    (v : ColumnSpace S n) (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i, ∃ B, ∀ θ, |χ i θ| ≤ B)
    (hz : ∀ i, Summable fun k => ‖columnSpectatorCoeff S hn (χ i) v k‖) (i : ι) {θ : Cell}
    (hθ : θ ∈ interior {θ' | χ i θ' = 1}) :
    gluedColumnDensity S hn χ v θ = columnPointDensity S hn (χ i) v θ := by
  unfold gluedColumnDensity
  split_ifs with h
  · exact columnDensity_density_glue S hn _ _ v (hχ _) (hχb _) (hχ i) (hχb i) (hz _) (hz i)
      (isOpen_interior.inter isOpen_interior)
      (fun θ' hθ' => interior_subset hθ'.1) (fun θ' hθ' => interior_subset hθ'.2) θ
      ⟨h.choose_spec, hθ⟩
  · exact absurd ⟨i, hθ⟩ h

/-- For a countable family of measurable bounded cutoffs with absolutely summable localised
coefficients, the glued density is almost everywhere `n ‖F_v‖²`. -/
theorem gluedColumnDensity_ae_eq {ι : Type*} [Countable ι] (S : Lattice) (hn : n = m + 1)
    (χ : ι → Cell → ℝ) (v : ColumnSpace S n) (hχ : ∀ i, Measurable (χ i))
    (hχb : ∀ i, ∃ B, ∀ θ, |χ i θ| ≤ B)
    (hz : ∀ i, Summable fun k => ‖columnSpectatorCoeff S hn (χ i) v k‖) :
    gluedColumnDensity S hn χ v =ᵐ[cellMeasure S]
      fun θ => (n : ℝ) * ‖columnFirstSpectator S hn v θ‖ ^ 2 := by
  have hall : ∀ᵐ θ ∂cellMeasure S, ∀ i, columnPointDensity S hn (χ i) v θ =
      (n : ℝ) * ‖columnFirstSpectator S hn v θ‖ ^ 2 :=
    ae_all_iff.2 fun i => columnDensity_density_ae_eq S hn (χ i) v (hχ i) (hχb i) (hz i)
  filter_upwards [hall] with θ hθ
  unfold gluedColumnDensity
  split_ifs with h
  · exact hθ _
  · rfl

/-- The glued density of a countable family as above is a column density when `‖v‖²` is
permutation invariant in the spectators. -/
theorem isColumnDensity_gluedColumnDensity {ι : Type*} [Countable ι] (S : Lattice)
    (hn : n = m + 1) (χ : ι → Cell → ℝ) (v : ColumnSpace S n) (hχ : ∀ i, Measurable (χ i))
    (hχb : ∀ i, ∃ B, ∀ θ, |χ i θ| ≤ B)
    (hz : ∀ i, Summable fun k => ‖columnSpectatorCoeff S hn (χ i) v k‖)
    (hsym : ColumnNormSymm S v) :
    IsColumnDensity S v (gluedColumnDensity S hn χ v) :=
  columnDensity_isColumnDensity_congr_ae S v (columnDensity_isColumnDensity_slice S hn v hsym)
    (gluedColumnDensity_ae_eq S hn χ v hχ hχb hz).symm

/-- Let `χ p` be per-nucleus cutoffs, one for every
nucleus, each measurable and bounded with absolutely summable localised coefficients. If every
chart ball about a nucleus within `r` of `c` lies in the interior of `{χ p = 1}`, and the
per-nucleus densities satisfy `NuclearHolder` about their own nucleus with constant
`C B_p ≤ C B`, then the glued density is a column density of `v` and satisfies `NuclearHolder` on
`B_r(c)` with constant `C B`. A nucleus farther
than `r` from `c` can be given `χ p = 0`, which meets the hypotheses and contributes nothing;
a nucleus within `r` of `c` needs `χ p = 1` near its chart ball. -/
theorem gluedColumnDensity_holder (M : NeutralMotif Λ) (S : Lattice)
    (hn : n = m + 1) (v : ColumnSpace S n) (hsym : ColumnNormSymm S v)
    (χ : (_ : M.Site) × (Fin 3 → ℤ) → Cell → ℝ) (Bp : (_ : M.Site) × (Fin 3 → ℤ) → ℝ)
    (hχ : ∀ p, Measurable (χ p)) (hχb : ∀ p, ∃ B, ∀ θ, |χ p θ| ≤ B)
    (hz : ∀ p, Summable fun k => ‖columnSpectatorCoeff S hn (χ p) v k‖)
    (c : Phys) (r r₀ C B γ : ℝ) (hC : 0 ≤ C)
    (hone : ∀ p, ‖crystalNucleus M p - c‖ ≤ r → ∀ y : Phys, ‖y‖ ≤ r₀ →
      reducePosition S (crystalNucleus M p + y) ∈ interior {θ | χ p θ = 1})
    (hH : ∀ p, ‖crystalNucleus M p - c‖ ≤ r →
      NuclearHolder M S (crystalNucleus M p) 0 (columnPointDensity S hn (χ p) v) (C * Bp p) γ r₀)
    (hB : ∀ p, ‖crystalNucleus M p - c‖ ≤ r → Bp p ≤ B) :
    IsColumnDensity S v (gluedColumnDensity S hn χ v) ∧
      NuclearHolder M S c r (gluedColumnDensity S hn χ v) (C * B) γ r₀ := by
  have : Fintype M.Site := M.fintypeSite
  refine ⟨isColumnDensity_gluedColumnDensity S hn χ v hχ hχb hz hsym,
    columnDensity_nuclearHolder_of_perNucleus M S c r r₀ C B γ hC _ _ Bp hH hB ?_⟩
  intro p hp y hy
  exact gluedColumnDensity_eq S hn χ v hχ hχb hz p (hone p hp y hy)

/-- As `gluedColumnDensity_holder`, with hypotheses only for the nuclei within `r` of `c`: the
cutoffs of the other nuclei are replaced by `0`. The density depends on `c` and `r`. -/
theorem gluedColumnDensity_holder_near (M : NeutralMotif Λ) (S : Lattice)
    (hn : n = m + 1) (v : ColumnSpace S n) (hsym : ColumnNormSymm S v)
    (χ : (_ : M.Site) × (Fin 3 → ℤ) → Cell → ℝ) (Bp : (_ : M.Site) × (Fin 3 → ℤ) → ℝ)
    (c : Phys) (r r₀ C B γ : ℝ) (hC : 0 ≤ C)
    (hχ : ∀ p, ‖crystalNucleus M p - c‖ ≤ r → Measurable (χ p))
    (hχb : ∀ p, ‖crystalNucleus M p - c‖ ≤ r → ∃ B, ∀ θ, |χ p θ| ≤ B)
    (hz : ∀ p, ‖crystalNucleus M p - c‖ ≤ r →
      Summable fun k => ‖columnSpectatorCoeff S hn (χ p) v k‖)
    (hone : ∀ p, ‖crystalNucleus M p - c‖ ≤ r → ∀ y : Phys, ‖y‖ ≤ r₀ →
      reducePosition S (crystalNucleus M p + y) ∈ interior {θ | χ p θ = 1})
    (hH : ∀ p, ‖crystalNucleus M p - c‖ ≤ r →
      NuclearHolder M S (crystalNucleus M p) 0 (columnPointDensity S hn (χ p) v) (C * Bp p) γ r₀)
    (hB : ∀ p, ‖crystalNucleus M p - c‖ ≤ r → Bp p ≤ B) :
    IsColumnDensity S v (gluedColumnDensity S hn
        (fun p => if ‖crystalNucleus M p - c‖ ≤ r then χ p else fun _ => 0) v) ∧
      NuclearHolder M S c r (gluedColumnDensity S hn
        (fun p => if ‖crystalNucleus M p - c‖ ≤ r then χ p else fun _ => 0) v) (C * B) γ r₀ := by
  have hsel : ∀ p, ‖crystalNucleus M p - c‖ ≤ r →
      (if ‖crystalNucleus M p - c‖ ≤ r then χ p else fun _ => 0) = χ p := fun p hp => by
    simp only [hp, ↓reduceIte]
  refine gluedColumnDensity_holder M S hn v hsym _ Bp (fun p => ?_) (fun p => ?_)
    (fun p => ?_) c r r₀ C B γ hC (fun p hp => ?_) (fun p hp => ?_) hB
  · split_ifs with hp
    exacts [hχ p hp, measurable_const]
  · split_ifs with hp
    exacts [hχb p hp, ⟨0, fun _ => by simp⟩]
  · split_ifs with hp
    exacts [hz p hp, by simp only [a3glue_coeff_zero, norm_zero, summable_zero]]
  · rw [hsel p hp]
    exact hone p hp
  · rw [hsel p hp]
    exact hH p hp

end Glued

end Transport

end ThermalCrystals.Ground
