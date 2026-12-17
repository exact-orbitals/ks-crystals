import ThermalCrystals.Ground.OneHoleJetTailXLayer
import ThermalCrystals.Ground.OneHoleJetTailLocality
import ThermalCrystals.Ground.OneHoleJetTailPiece
import ThermalCrystals.Ground.OneHoleJetTailShells
import ThermalCrystals.Ground.OneHoleJetIncrementSplitRep

/-! # Piece 1 of the residual increment: the degree-`≥ k` tail

The regular increment `rep_x` times the pointwise degree-`≥ k` tail of the masked chart column
has physical shell mass `O(ε^{2k+3})`. Pointwise, `|rep_x| ≤ K ‖x‖ 𝔐` on the mask support, so
the integrand is at most `K ‖x‖` times the gated weighted tail, which is the localized pad tail
of the J3 x-layer at the weighted stage `k`. The J3 pad energy bounds its dyadic shell mass.

* `oneHole_piece_dom`: the pointwise domination by the localized pad tail.
* `memLp_localizedTail_of_continuous`: a localized tail with a continuous bounded radial factor
  is square integrable.
* `oneHole_tail_piece_cell`: the shell mass of the piece in one cell, from the localized pad tail.
* `oneHole_tail_piece_shell`: J3 at word length `0`, stage `weighted k`, pad `0`, field power
  `1` and count power `0`, at the mask scale `δ_*` with `2^{2k+9} δ_* ≤ δ`, gives the bound
  `B² ε^{2k+3}` uniformly in large cells, given the pointwise increment bound.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open ColumnEngine GateKinetic NormingFormRealization

/-- **Domination of the tail piece.** Let `|rep_x| ≤ K ‖x‖ Wt` on the support of the gate `s`
for `‖x‖ < R`, `|s| ≤ 1`, the pad gate `sw` be one on the support of `s` and `Wt ≥ 0`. If
`LT = √2 · (sw · Wt)` applied to the pointwise tail of `w`, a.e. on the ball, and the sphere
slices of `w` are integrable there, then `rep_x` applied to the pointwise tail of `s · w` is at
most `K ‖x‖ ‖LT x‖`, a.e. on the ball. -/
theorem oneHole_piece_dom {S : Lattice} {n : ℕ} (k : ℕ) (rep : Phys → Rep n) (s sw Wt : Rep n)
    {K R : ℝ} (hK : 0 ≤ K)
    (hrep : ∀ q, s q ≠ 0 → ∀ x : Phys, ‖x‖ < R → |rep x q| ≤ K * ‖x‖ * Wt q)
    (hs : ∀ q, |s q| ≤ 1) (hsw : ∀ q, s q ≠ 0 → sw q = 1) (hWt : ∀ q, 0 ≤ Wt q)
    (w LT : Phys → ColumnSpace S n)
    (hLT : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R →
      LT x = (Real.sqrt 2 : ℂ) • columnMult S (sw * Wt) (pointwiseTail k w x))
    (hslice : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R →
      Integrable (fun ω : sphere (0 : Phys) 1 => w (‖x‖ • (ω : Phys))) sphMeasure) :
    ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < R →
      ‖columnMult S (rep x) (pointwiseTail k (fun y => columnMult S s (w y)) x)‖ ≤
        K * ‖x‖ * ‖LT x‖ := by
  filter_upwards [hLT, hslice] with x h1 h2 hx
  have e : (fun y => columnMult S s (w y)) = fun y => gateCLM S n s (w y) :=
    funext fun y => (gateCLM_apply s (w y)).symm
  rw [e, pointwiseTail_comp_clm k (gateCLM S n s) w (h2 hx), gateCLM_apply, h1 hx, norm_smul]
  have hKx : 0 ≤ K * ‖x‖ := mul_nonneg hK (norm_nonneg x)
  have hpt : ∀ q, |rep x q * s q| ≤ K * ‖x‖ * |(sw * Wt) q| := by
    intro q
    by_cases hq : s q = 0
    · rw [hq, mul_zero, abs_zero]; exact mul_nonneg hKx (abs_nonneg _)
    · rw [ContinuousMap.mul_apply, hsw q hq, one_mul, abs_of_nonneg (hWt q), abs_mul]
      calc |rep x q| * |s q| ≤ |rep x q| * 1 :=
            mul_le_mul_of_nonneg_left (hs q) (abs_nonneg _)
        _ ≤ K * ‖x‖ * Wt q := by rw [mul_one]; exact hrep q hq x hx
  have hsq : (1 : ℝ) ≤ ‖(Real.sqrt 2 : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.one_le_sqrt.mpr (by norm_num)
  calc _ ≤ K * ‖x‖ * ‖columnMult S (sw * Wt) (pointwiseTail k w x)‖ :=
        norm_columnMult_columnMult_le (rep x) s (sw * Wt) hpt _
    _ ≤ K * ‖x‖ * (‖(Real.sqrt 2 : ℂ)‖ * ‖columnMult S (sw * Wt) (pointwiseTail k w x)‖) := by
        gcongr
        exact le_mul_of_one_le_left (norm_nonneg _) hsq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A localized tail whose radial factor is continuous in `x` and bounded by one is square
integrable. -/
theorem memLp_localizedTail_of_continuous (k : ℕ) (u : Lp H 2 (volume : Measure Phys))
    (J : H →L[ℂ] H) {γ : ℝ → ℝ} (hγc : Continuous fun x : Phys => γ ‖x‖)
    (hγ : ∀ r, |γ r| ≤ 1) : MemLp (localizedTail k u J γ) 2 (volume : Measure Phys) := by
  have mψ : AEStronglyMeasurable (fun x : Phys => (γ ‖x‖ : ℂ)) (volume : Measure Phys) :=
    (Complex.continuous_ofReal.comp hγc).aestronglyMeasurable
  change MemLp (fun x => (γ ‖x‖ : ℂ) • J.compLp (angularTail k u) x) 2 _
  refine (Lp.memLp (J.compLp (angularTail k u))).of_le_mul (c := 1)
    (mψ.smul (Lp.aestronglyMeasurable _)) (.of_forall fun x => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hγ _) (norm_nonneg _)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The squared norm of a square-integrable function is integrable on every set. -/
theorem integrableOn_norm_sq_of_memLp {f : Phys → H} (hf : MemLp f 2 (volume : Measure Phys))
    (s : Set Phys) : IntegrableOn (fun x => ‖f x‖ ^ 2) s := by
  have h := hf.integrable_norm_pow two_ne_zero
  exact h.integrableOn


/-- **The tail piece in one cell.** Abstract form of piece 1 for one cell: the root `Cr` of the
x-layer agrees after the gate `J` with the cut column `u`, whose evaluation is `χ · w` with
`χ = 1` on the ball; `J` is the pad gate `sw · Wt`; the target column is `s · w`; and the
dyadic shell mass of the localized pad tail is at most `Bsh`. Then the increment piece has
physical shell mass at most `K² ε² Bsh`. -/
theorem oneHole_tail_piece_cell {S : Lattice} {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (k : ℕ) (ev kin : F →L[ℂ] ColumnSpace S n)
    (hkv : ∀ v, kin v = (Real.sqrt 2 : ℂ) • ev v) (u Cr : Lp F 2 (volume : Measure Phys)) (J : ColumnSpace S n →L[ℂ] ColumnSpace S n)
    {χ γ₀ : ℝ → ℝ} (w wδ : Phys → ColumnSpace S n) (rep : Phys → Rep n) (s sw Wt : Rep n)
    {K ρ' r_row ε Bsh : ℝ}
    (hu : ∀ᵐ x ∂(volume : Measure Phys), ev (u x) = (χ ‖x‖ : ℂ) • w x)
    (hχ : ∀ r, r ≤ r_row → χ r = 1) (hρrow : ρ' ≤ r_row)
    (hroot : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < ρ' → J (ev (Cr x)) = J (ev (u x)))
    (hJ : ∀ v, J v = columnMult S (sw * Wt) v)
    (hγ1 : ∀ r, r < ρ' → γ₀ r = 1) (hγc : Continuous fun x : Phys => γ₀ ‖x‖)
    (hγb : ∀ r, |γ₀ r| ≤ 1) (hK : 0 ≤ K)
    (hrep : ∀ q, s q ≠ 0 → ∀ x : Phys, ‖x‖ < ρ' → |rep x q| ≤ K * ‖x‖ * Wt q)
    (hs : ∀ q, |s q| ≤ 1) (hsw : ∀ q, s q ≠ 0 → sw q = 1) (hWt : ∀ q, 0 ≤ Wt q)
    (hwδ : ∀ y, wδ y = columnMult S s (w y)) (hε : 0 < ε) (hερ : ε ≤ ρ')
    (hsh : ∫ x in {x : Phys | ε / 2 < ‖x‖ ∧ ‖x‖ < 2 * ε},
      ‖localizedTail k (kin.compLp Cr) J γ₀ x‖ ^ 2 ≤ Bsh) :
    (∫⁻ x in oneHolePhysShell ε, ‖columnMult S (rep x) (pointwiseTail k wδ x)‖ₑ ^ 2) ≤
      ENNReal.ofReal (K ^ 2 * ε ^ 2 * Bsh) := by
  have hU : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < ρ' → kin.compLp u x = (Real.sqrt 2 : ℂ) • w x := by
    filter_upwards [kin.coeFn_compLp u, hu] with x h1 h2 hx
    rw [h1, hkv, h2, hχ ‖x‖ (by linarith), Complex.ofReal_one, one_smul]
  have hR : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < ρ' → J (kin.compLp Cr x) = J (kin.compLp u x) := by
    filter_upwards [kin.coeFn_compLp Cr, kin.coeFn_compLp u, hroot] with x h1 h2 h3 hx
    rw [h1, h2, hkv, hkv, map_smul, map_smul, h3 hx]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']; norm_num
  have hslice := ae_integrable_slice_of_ae_eq_Lp (kin.compLp u) w hsq hU
  have hLT := localizedTail_ae_eq_pointwiseTail k (kin.compLp u) (kin.compLp Cr) J γ₀ w _ hR hU
    hγ1 hslice
  have hLT' : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < ρ' →
      localizedTail k (kin.compLp Cr) J γ₀ x =
        (Real.sqrt 2 : ℂ) • columnMult S (sw * Wt) (pointwiseTail k w x) := by
    filter_upwards [hLT] with x h hx
    rw [h hx, hJ]
  have hdom := oneHole_piece_dom k rep s sw Wt hK hrep hs hsw hWt w _ hLT' hslice
  have hwδ' : wδ = fun y => columnMult S s (w y) := funext hwδ
  rw [hwδ']
  exact oneHole_shell_lintegral_le_of_dom hK hε hερ hdom
    (integrableOn_norm_sq_of_memLp (memLp_localizedTail_of_continuous k _ J hγc hγb) _) hsh

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The pad bounds are nonnegative for nonnegative constants. -/
theorem padBound_nonneg_of {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (r : ℕ) : 0 ≤ padBound K M r := by
  induction r with
  | zero => exact mul_nonneg hK (by linarith)
  | succ r ih => exact le_max_of_le_left ih

open PhysicalBoundary Transport in
/-- **Piece 1: the tail piece has shell mass `O(ε^{2k+3})`.** Take observation data at the
mask scale `δ_*` with `2^{2k+9} δ_* ≤ δ` and weighted chart moments through `A ≥ 1`, and a
pointwise increment bound `|rep_x| ≤ K ‖x‖ 𝔐` on the support of the `δ` mask. Then the
increment rep applied to the pointwise degree-`≥ k` tail of the `δ`-masked chart column has
mass at most `B² ε^{2k+3}` on the physical shell of every scale `ε < R`, uniformly in large
cells and ground mixtures. -/
theorem oneHole_tail_piece_shell {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (k A : ℕ) (hA : 1 ≤ A) {δs : ℝ} (hδs : 0 < δs)
    (hδsδ : 2 ^ (2 * k + 9) * δs ≤ δ) {r_obs ρ : ℝ} {η : NeutralSmear}
    (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (mom : oneHoleChartMoments M c δs r_obs η A)
    (hinc : ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
      (_g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (q : SectorConfig (spectators M l)),
      oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (spectators M l) q ≠ 0 →
      ∀ x : Phys, ‖x‖ < r_obs / 2 →
        |E.oneHoleIncrementRep η hη c x q| ≤ K * ‖x‖ * E.oneHoleFieldFn η c r_obs (fun i => (q i).1)) :
    ∃ (R B : ℝ) (L₀ : ℕ), 0 < R ∧ 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (_g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (ε : ℝ), 0 < ε → ε < R →
        (∫⁻ x in oneHolePhysShell ε, ‖columnMult (Λ.supercell l hl) (E.oneHoleIncrementRep η hη c x)
          (pointwiseTail k (fun y => oneHoleSmoothMask (Λ.supercell l hl) (spectators M l)
            (cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (E.chartColumn c y)) x)‖ₑ ^ 2) ≤
          ENNReal.ofReal (B ^ 2 * ε ^ (2 * k + 3)) := by
  obtain ⟨Li, Ki, hKi, hinc⟩ := hinc
  have J3 := oneHole_xword_pad_bounds_of_data M c ρ_c Z δs hc hδs A hη mom 1 0 hA 0 k k
      (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨r_row, shift, κ₀, C₁, K, Cm, r₀, L₃, χ, γ, J3⟩ := J3
  obtain ⟨hrow, -, -, -, -, hK, hCm, -, -, -, χ1, -, J3⟩ := J3
  obtain ⟨hr₀, γb, γ1, -, γs, J3⟩ := J3
  obtain ⟨P, hP⟩ : ∃ P, P = padBound K Cm ((ConormalIndex.mk [] [] (ConormalStage.weighted k)).rank k) :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ padBound_nonneg_of hK hCm _
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = min (r_row / 2) (min r₀ (r_obs / 2)) := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := hρ' ▸ lt_min (by linarith) (lt_min hr₀ (by linarith))
  refine ⟨min 1 ρ', Ki * Real.sqrt ((20 : ℝ) ^ (k + 1) * P), max Li L₃, lt_min one_pos hρ'0,
    mul_nonneg hKi (Real.sqrt_nonneg _), ?_⟩
  intro l hl hL E g ε hε hεR
  have hε1 : ε ≤ 1 := (hεR.trans_le (min_le_left _ _)).le
  have hερ : ε ≤ ρ' := (hεR.trans_le (min_le_right _ _)).le
  obtain ⟨g', Q, inj, κ, u, du, -, -, hu, -, C, Rw, -, hroot, hJ, -, hsec⟩ := J3 l hl (le_of_max_le_right hL) E
  have hρrow : ρ' ≤ r_row / 2 := hρ' ▸ min_le_left _ _
  have hρr₀ : ρ' ≤ r₀ := hρ' ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hρobs : ρ' ≤ r_obs / 2 := hρ' ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hkin : ∀ v, (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic v =
      (Real.sqrt 2 : ℂ) • Q.evaluation v := fun v => by
    rw [AngularChartDomain.oneTag_kinetic]; rfl
  -- the gate of pad `0`
  have hJv : ∀ v, (Rw 0).J.value v = columnMult (Λ.supercell l hl)
      (oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c)
          (2 ^ (0 + 1 + 2 + (2 * k + 5 - 0)) * (δs / (l : ℝ))) (spectators M l) *
        E.oneHoleWeightRep η hη c r_obs ((1 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) / 2)) v := by
    intro v; rw [hJ 0]; exact gateMask_value Q inj _ _ v
  have hWt : ∀ q, E.oneHoleWeightRep η hη c r_obs ((1 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) / 2) q =
      E.oneHoleFieldFn η c r_obs (fun i => (q i).1) := by
    intro q; rw [GroundCell.oneHoleWeightRep_apply]; simp
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hδs0 : 0 < δs / (l : ℝ) := div_pos hδs hl0
  have hpad : (0 + 1 + 2 + (2 * k + 5 - 0)) = 2 * k + 8 := by omega
  have hwpad : 0 < 2 ^ (0 + 1 + 2 + (2 * k + 5 - 0)) * (δs / (l : ℝ)) := by positivity
  have h2pad : 2 * (2 ^ (0 + 1 + 2 + (2 * k + 5 - 0)) * (δs / (l : ℝ))) ≤ δ / (l : ℝ) := by
    rw [hpad]
    calc 2 * (2 ^ (2 * k + 8) * (δs / (l : ℝ))) = (2 ^ (2 * k + 9) * δs) / l := by
          rw [show 2 * k + 9 = (2 * k + 8) + 1 by omega, pow_succ]; ring
      _ ≤ δ / l := div_le_div_of_nonneg_right hδsδ hl0.le
  have h2δs : 2 * (δs / (l : ℝ)) ≤ δ / (l : ℝ) := by
    refine le_trans ?_ h2pad
    have : (1 : ℝ) ≤ 2 ^ (0 + 1 + 2 + (2 * k + 5 - 0)) := one_le_pow₀ (by norm_num)
    nlinarith
  have hsw : ∀ q, oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (spectators M l) q ≠ 0 →
      oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c)
        (2 ^ (0 + 1 + 2 + (2 * k + 5 - 0)) * (δs / (l : ℝ))) (spectators M l) q = 1 := by
    intro q hq
    have h := oneHoleSmoothRep_mul_of_scale (cellPoint (Λ.supercell l hl) c) hwpad h2pad
      (spectators M l) q
    exact mul_right_cancel₀ hq (h.trans (one_mul _).symm)
  have hwδ : ∀ y, oneHoleSmoothMask (Λ.supercell l hl) (spectators M l) (cellPoint (Λ.supercell l hl) c)
      (δ / (l : ℝ)) (E.chartColumn c y) =
      columnMult (Λ.supercell l hl) (oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ))
        (spectators M l)) (oneHoleSmoothMask (Λ.supercell l hl) (spectators M l)
          (cellPoint (Λ.supercell l hl) c) (δs / (l : ℝ)) (E.chartColumn c y)) := by
    intro y
    rw [oneHoleSmoothMask_eq_columnMult, oneHoleSmoothMask_eq_columnMult, ← columnMult_gate_mul]
    congr 1
    ext q
    rw [ContinuousMap.mul_apply, mul_comm]
    exact (oneHoleSmoothRep_mul_of_scale (cellPoint (Λ.supercell l hl) c) hδs0 h2δs
      (spectators M l) q).symm
  have hroot0 : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < ρ' →
      (Rw 0).J.value (Q.evaluation ((C.level []).val.fst x)) = (Rw 0).J.value (Q.evaluation (u x)) := by
    filter_upwards [hroot 0] with x h hx
    exact h (by norm_num; linarith)
  obtain ⟨hne, hB⟩ := hsec (δa := ε) hε hε1 [] (ConormalStage.weighted k) 0 (by simp)
    (by simp [ConormalStage.slot]) (by simp [ConormalIndex.rank, ConormalStage.slot])
  have ha : (0 : ℝ) ≤ (ConormalStage.weighted k).lemA (1 / 8) := by
    show 0 ≤ angularExponent k (1 / 8)
    unfold angularExponent
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hsh := shell_mass_le_of_secEnergy ha hε hne hB
  have hcell := oneHole_tail_piece_cell k Q.evaluation _ hkin u (C.level []).val.fst (Rw 0).J.value
    _ _ (fun x => E.oneHoleIncrementRep η hη c x) _ _ _ hu χ1 (hρrow.trans (by linarith))
    hroot0 hJv (fun r hr => γ1 0 r (hr.le.trans hρr₀)) (γs 0).continuous
    (fun r => abs_le.mpr ⟨by linarith [(γb 0 r).1], (γb 0 r).2⟩) hKi
    (fun q hq x hx => by
      rw [hWt q]; exact hinc l hl (le_of_max_le_left hL) E g q hq x (hx.trans_le hρobs))
    (fun q => abs_oneHoleSmoothRep_le _ _ _ q) hsw
    (fun q => by rw [hWt q]; exact zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _))
    hwδ hε hερ hsh
  refine hcell.trans (ENNReal.ofReal_le_ofReal ?_)
  have hrate := oneHole_shell_rate_le k hε hε1 (ε' := 1 / 8) (by norm_num) (by norm_num) hP0
  have e : (ConormalStage.weighted k).lemA (1 / 8) = (k : ℝ) + 1 / 2 - 1 / 8 := rfl
  rw [e, ← hP, mul_pow, Real.sq_sqrt (by positivity)]
  calc Ki ^ 2 * ε ^ 2 * ((5 * ε ^ 2) ^ ((k : ℝ) + 1 / 2 - 1 / 8) * (4 * ε ^ 2) * P)
      = Ki ^ 2 * (ε ^ 2 * ((5 * ε ^ 2) ^ ((k : ℝ) + 1 / 2 - 1 / 8) * (4 * ε ^ 2) * P)) := by ring
    _ ≤ Ki ^ 2 * ((20 : ℝ) ^ (k + 1) * P * ε ^ (2 * k + 3)) :=
        mul_le_mul_of_nonneg_left hrate (sq_nonneg _)
    _ = Ki ^ 2 * ((20 : ℝ) ^ (k + 1) * P) * ε ^ (2 * k + 3) := by ring

end ThermalCrystals.Ground
