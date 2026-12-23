module

public import ThermalCrystals.Ground.NucleusCutoffDensity
public import ThermalCrystals.Ground.ColumnAntisymm
public import ThermalCrystals.Ground.NuclearCutoffDefs

/-! Fractional Fourier regularity and count-weighted H¹ regularity of the selected spectator near a
nucleus. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting

/-! ## Selection of a spectator -/

/-- Pointwise on `Cell`, `holdOneMoreL2 S hn v θ` equals
`((√n : ℝ) : ℂ) • columnFirstSpectator S hn v θ`. -/
theorem holdOneMoreL2_eq_sqrt_smul_columnFirstSpectator (S : Lattice) {n m : ℕ}
    (hn : n = m + 1) (v : ColumnSpace S n) (θ : Cell) :
    (holdOneMoreL2 S hn v θ : Lp ℂ 2 (twoTagColumnMeasure S m)) =
      ((Real.sqrt n : ℝ) : ℂ) • Transport.columnFirstSpectator S hn v θ := by
  have hc : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.mpr (by subst hn; exact_mod_cast Nat.succ_pos m)
    exact_mod_cast hpos.ne'
  unfold holdOneMoreL2 Transport.columnFirstSpectator holdOneMoreFun
  by_cases h : MemLp (fun y => v (holdOneMore hn (θ, y))) 2
      (twoTagColumnMeasure S m)
  · have h' : MemLp (fun p => ((Real.sqrt n : ℝ) : ℂ) * v (holdOneMore hn (θ, p))) 2
        (twoTagColumnMeasure S m) := h.const_mul _
    rw [curryL2_of_memLp h', curryL2_of_memLp h]
    apply Lp.ext
    filter_upwards [h'.coeFn_toLp,
      Lp.coeFn_smul (((Real.sqrt n : ℝ) : ℂ)) (h.toLp _),
      h.coeFn_toLp] with p ha hb hc_eq
    rw [ha, hb, Pi.smul_apply, hc_eq, smul_eq_mul]
  · have h' : ¬ MemLp (fun p => ((Real.sqrt n : ℝ) : ℂ) * v (holdOneMore hn (θ, p))) 2
        (twoTagColumnMeasure S m) := by
      intro hm
      apply h
      have hmul := hm.const_mul (((Real.sqrt n : ℝ) : ℂ)⁻¹)
      convert hmul using 1
      funext p
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [curryL2_of_not_memLp h', curryL2_of_not_memLp h, smul_zero]

/-! ## Spectator norm symmetry -/

/-- Symmetry of the spectator column implies symmetry of its pointwise norm. -/
theorem Transport.ColumnNormSymm.norm_spectatorPermIndex {S : Lattice} {n : ℕ}
    {v : ColumnSpace S n} (hv : Transport.ColumnNormSymm S v) :
    ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖ :=
  hv

/-- Antisymmetry of the spectator column implies symmetry of its pointwise norm. -/
theorem Transport.ColumnSpectatorAntisymm.norm_spectatorPermIndex {S : Lattice} {n : ℕ}
    {v : ColumnSpace S n} (hv : Transport.ColumnSpectatorAntisymm S v) :
    ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖ :=
  hv.spectatorSymm

/-! ## Localized Fourier coefficients and fractional regularity -/

/-- The two nuclear chart cutoff profiles agree pointwise. -/
theorem nuclearChartCutoff_eq_nucleusCutoff (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys)
    (θ : Cell) :
    nuclearChartCutoff S hr₀ R θ = Transport.nucleusCutoff S hr₀ R θ :=
  rfl

/-- The localized selected spectator and the first-spectator column have Fourier coefficients
related by the factor √n. -/
theorem mFourierCoeff_nuclearChartCutoff_holdOneMoreL2_eq (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (v : ColumnSpace S n) (k : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierCoeff
        (fun θ => (nuclearChartCutoff S hr₀ R θ : ℂ) • holdOneMoreL2 S hn v θ) k :
        Lp ℂ 2 (twoTagColumnMeasure S m)) =
      ((Real.sqrt n : ℝ) : ℂ) •
        Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k := by
  unfold UnitAddTorus.mFourierCoeff Transport.columnSpectatorCoeff
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [nuclearChartCutoff_eq_nucleusCutoff,
    holdOneMoreL2_eq_sqrt_smul_columnFirstSpectator S hn v θ,
    smul_comm ((Transport.nucleusCutoff S hr₀ R θ : ℂ)),
    smul_comm (UnitAddTorus.mFourier (-k) θ)]

private theorem supercellFourierWeight_mul_norm_sq (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (t₁ : ℝ) (R : Phys) (v : ColumnSpace S n) (k : Fin 3 → ℤ) :
    supercellFourierWeight S k ^ t₁ *
        ‖UnitAddTorus.mFourierCoeff
          (fun θ => (nuclearChartCutoff S hr₀ R θ : ℂ) • holdOneMoreL2 S hn v θ) k‖ ^ 2 =
      (n : ℝ) * (supercellFourierWeight S k ^ t₁ *
        ‖Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k‖ ^ 2) := by
  rw [mFourierCoeff_nuclearChartCutoff_holdOneMoreL2_eq S hn hr₀ R v k,
    norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- The Fourier coefficients of `Transport.columnSpectatorCoeff` and those of the localized
`holdOneMoreL2` are summable with the weight of `H^{t₁}` at the same time. -/
theorem summable_columnSpectatorCoeff_iff_nuclearChartCutoff (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (t₁ : ℝ) (R : Phys) (v : ColumnSpace S n) :
    Summable (fun k => supercellFourierWeight S k ^ t₁ *
        ‖Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k‖ ^ 2) ↔
      Summable (fun k => supercellFourierWeight S k ^ t₁ *
        ‖UnitAddTorus.mFourierCoeff
          (fun θ => (nuclearChartCutoff S hr₀ R θ : ℂ) • holdOneMoreL2 S hn v θ) k‖ ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by subst hn; exact_mod_cast Nat.succ_ne_zero m
  simp_rw [supercellFourierWeight_mul_norm_sq S hn hr₀ t₁ R v]
  exact (summable_mul_left_iff hn0).symm

/-- The square of the `H^{t₁}` norm of the localized `holdOneMoreL2` is `n` times that of
`Transport.columnSpectatorCoeff`. -/
theorem mul_supercellSobolevNormSq_columnSpectatorCoeff (S : Lattice) {n m : ℕ}
    (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀) (t₁ : ℝ) (R : Phys) (v : ColumnSpace S n) :
    (n : ℝ) * supercellSobolevNormSq S t₁
        (Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v) =
      supercellSobolevNormSq S t₁
        (UnitAddTorus.mFourierCoeff
          (fun θ => (nuclearChartCutoff S hr₀ R θ : ℂ) • holdOneMoreL2 S hn v θ)) := by
  unfold supercellSobolevNormSq
  simp_rw [supercellFourierWeight_mul_norm_sq S hn hr₀ t₁ R v]
  rw [tsum_mul_left]
  exact mul_left_comm ..

/-- Fractional Fourier regularity of the localized selected spectator together with a count-weighted
first-order Sobolev jet near the nucleus, both with squared norm at most K. -/
def OneHoleNuclearFractionalSplitBound (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (t₁ : ℝ) (x₀ : Phys) (K : ℝ) (v : ColumnSpace S n) : Prop :=
  let z_full := UnitAddTorus.mFourierCoeff
    (fun θ => (nuclearChartCutoff S hr₀ x₀ θ : ℂ) • holdOneMoreL2 S hn v θ)
  (Summable (fun k => supercellFourierWeight S k ^ t₁ * ‖z_full k‖ ^ 2) ∧
    supercellSobolevNormSq S t₁ z_full ≤ K) ∧
  OneHoleNuclearSliceJetBound S hn 1 x₀ r₀ K v

/-- Monotonicity of `OneHoleNuclearFractionalSplitBound` in `K ≤ K'`. -/
theorem OneHoleNuclearFractionalSplitBound.mono_K {S : Lattice} {n m : ℕ} {hn : n = m + 1}
    {r₀ : ℝ} {hr₀ : 0 < r₀} {t₁ : ℝ} {x₀ : Phys} {K K' : ℝ} {v : ColumnSpace S n}
    (h : OneHoleNuclearFractionalSplitBound S hn hr₀ t₁ x₀ K v) (hK : K ≤ K') :
    OneHoleNuclearFractionalSplitBound S hn hr₀ t₁ x₀ K' v :=
  ⟨⟨h.1.1, h.1.2.trans hK⟩, h.2.mono_K hK⟩

/-- Complex scalar homogeneity of `OneHoleNuclearFractionalSplitBound`. -/
theorem OneHoleNuclearFractionalSplitBound.smul {S : Lattice} {n m : ℕ} {hn : n = m + 1}
    {r₀ : ℝ} {hr₀ : 0 < r₀} {t₁ : ℝ} {x₀ : Phys} {K : ℝ} {v : ColumnSpace S n}
    (h : OneHoleNuclearFractionalSplitBound S hn hr₀ t₁ x₀ K v) (a : ℂ) :
    OneHoleNuclearFractionalSplitBound S hn hr₀ t₁ x₀ (‖a‖ ^ 2 * K) (a • v) := by
  let z_full := UnitAddTorus.mFourierCoeff
    (fun θ => (nuclearChartCutoff S hr₀ x₀ θ : ℂ) • holdOneMoreL2 S hn v θ)
  let z_av := UnitAddTorus.mFourierCoeff
    (fun θ => (nuclearChartCutoff S hr₀ x₀ θ : ℂ) • holdOneMoreL2 S hn (a • v) θ)
  have hz_eq : z_av = fun k => a • z_full k := by
    have hae_μ := (ae_cellMeasure_iff S).mp (ae_holdOneMoreL2_smul S hn a v)
    funext k
    dsimp only [z_av, z_full]
    unfold UnitAddTorus.mFourierCoeff
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hae_μ] with θ hθ
    rw [hθ, smul_comm ((nuclearChartCutoff S hr₀ x₀ θ : ℂ)),
      smul_comm (UnitAddTorus.mFourier (-k) θ)]
  have hpt : ∀ k : Fin 3 → ℤ,
      supercellFourierWeight S k ^ t₁ * ‖z_av k‖ ^ 2 =
        ‖a‖ ^ 2 * (supercellFourierWeight S k ^ t₁ * ‖z_full k‖ ^ 2) := by
    intro k
    rw [hz_eq, norm_smul, mul_pow]
    ring
  refine ⟨⟨?_, ?_⟩, h.2.smul a⟩
  · dsimp only [z_av] at hpt
    simp_rw [hpt]
    exact h.1.1.mul_left (‖a‖ ^ 2)
  · unfold supercellSobolevNormSq
    dsimp only [z_av] at hpt
    simp_rw [hpt]
    rw [tsum_mul_left]
    calc
      S.vol * (‖a‖ ^ 2 * ∑' k, supercellFourierWeight S k ^ t₁ * ‖z_full k‖ ^ 2)
        = ‖a‖ ^ 2 * supercellSobolevNormSq S t₁ z_full := by
          unfold supercellSobolevNormSq
          ring
      _ ≤ ‖a‖ ^ 2 * K := mul_le_mul_of_nonneg_left h.1.2 (sq_nonneg ‖a‖)

/-- Real scalar homogeneity of `OneHoleNuclearFractionalSplitBound`. -/
theorem OneHoleNuclearFractionalSplitBound.real_smul {S : Lattice} {n m : ℕ} {hn : n = m + 1}
    {r₀ : ℝ} {hr₀ : 0 < r₀} {t₁ : ℝ} {x₀ : Phys} {K : ℝ} {v : ColumnSpace S n}
    (h : OneHoleNuclearFractionalSplitBound S hn hr₀ t₁ x₀ K v) (a : ℝ) :
    OneHoleNuclearFractionalSplitBound S hn hr₀ t₁ x₀ (a ^ 2 * K) (a • v) := by
  have h1 := h.smul (a : ℂ)
  have hnorm : ‖(a : ℂ)‖ ^ 2 = a ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsmul : ((a : ℂ) • v) = (a • v) := Complex.coe_smul a v
  rwa [hnorm, hsmul] at h1

end ThermalCrystals.Ground
