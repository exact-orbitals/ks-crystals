import ThermalCrystals.Ground.SignedTransportDensityPremises
import ThermalCrystals.Ground.ColumnSignedAntisymm
import ThermalCrystals.Ground.AuxiliaryHoleRemovalStatements

/-!
# Shared `1H` ↔ `A3`/LOC glue, split-jet (`t = 2` unweighted + `t = 1` weighted), and symmetry adapters

Bridges between the shared `1H` proposition `OneHoleNuclearSliceJetBound`
(`OneHoleNuclearJetProp.lean`), its refined split form `OneHoleNuclearSplitJetBound` (unweighted
order-`2` promoted slice jet + count-weighted order-`1` promoted slice jet, avoiding order-`2`
count-weight commutator terms in `1H`), the `AuxiliaryHoleRemoval` spectator norm-symmetry hypothesis, and the
`A3`/LOC signed-transport glue (`PointTraceGlueChain.lean`, `ColumnSignedAntisymm.lean`):

* `OneHoleNuclearSplitJetBound`: pairs an order-`2`
  local Hilbert Sobolev jet for the unweighted promoted slice `singleSelection S hn v ∘ cellPoint S`
  with `OneHoleNuclearSliceJetBound S hn 1 x₀ r₀ K v` (order-`1` count-weighted jet).
* `singleSelection_eq_sqrt_smul_columnFirstSpectator`: pointwise on `Cell`,
  `singleSelection S hn v θ = √n • Transport.columnFirstSpectator S hn v θ`.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-! ## 1. Split `1H` proposition: unweighted `t = 2` + count-weighted `t = 1` -/

/-- **Refined `1H` ↔ `AuxiliaryHoleRemoval`/`A3` split jet proposition:** on `closedBall x₀ (2 * r₀)`,
1. the **unweighted** promoted slice `singleSelection S hn v ∘ Transport.cellPoint S` admits an
   order-`2` local Hilbert Sobolev jet `IsHilbertSobolevJetOn O 2 J` on an open `O ⊇ closedBall x₀ (2 * r₀)`
   with squared `H²` jet energy at most `K`; and
2. the **`nuclearRestCountMul`-weighted** promoted slice satisfies
   `OneHoleNuclearSliceJetBound S hn 1 x₀ r₀ K v` (order-`1` local Hilbert Sobolev jet with squared
   `H¹` jet energy at most `K`).

This suffices for both `AuxiliaryHoleRemoval.lean` (where Hardy loss uses only `t = 1` of the
count-weighted jet and Fourier localization uses only `t = 2` of the unweighted jet) and `A3`/LOC. -/
def OneHoleNuclearSplitJetBound (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (x₀ : Phys) (r₀ K : ℝ) (v : ColumnSpace S n) : Prop :=
  (∃ (O : Set Phys) (J : List (Fin 3) → Phys → ColumnSpace' S m),
    IsOpen O ∧ closedBall x₀ (2 * r₀) ⊆ O ∧
    IsHilbertSobolevJetOn O 2 J ∧
    (∀ x ∈ closedBall x₀ (2 * r₀),
      J [] x = singleSelection S hn v (Transport.cellPoint S x)) ∧
    ∑ k ∈ Finset.range (2 + 1), ∑ w : Fin k → Fin 3,
      ∫ y in closedBall x₀ (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2 ≤ K) ∧
  OneHoleNuclearSliceJetBound S hn 1 x₀ r₀ K v

/-! ## 2. `singleSelection` ↔ `columnFirstSpectator` and `A3`/LOC glue adapters -/

/-- Pointwise on `Cell`, `singleSelection S hn v θ` equals `((√n : ℝ) : ℂ) • columnFirstSpectator S hn v θ`. -/
theorem singleSelection_eq_sqrt_smul_columnFirstSpectator (S : Lattice) {n m : ℕ}
    (hn : n = m + 1) (v : ColumnSpace S n) (θ : Cell) :
    (singleSelection S hn v θ : Lp ℂ 2 (Transport.colTraceRestMeasure S m)) =
      ((Real.sqrt n : ℝ) : ℂ) • Transport.columnFirstSpectator S hn v θ := by
  have hc : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.mpr (by subst hn; exact_mod_cast Nat.succ_pos m)
    exact_mod_cast hpos.ne'
  unfold singleSelection Transport.columnFirstSpectator singleSelectionFun
  by_cases h : MemLp (fun y => v (Transport.colTraceJoin hn (θ, y))) 2
      (Transport.colTraceRestMeasure S m)
  · have h' : MemLp (fun p => ((Real.sqrt n : ℝ) : ℂ) * v (singleSelectionMap hn (θ, p))) 2
        (Transport.colTraceRestMeasure S m) := h.const_mul _
    rw [curryL2_of_memLp h', curryL2_of_memLp h]
    apply Lp.ext
    filter_upwards [h'.coeFn_toLp,
      Lp.coeFn_smul (((Real.sqrt n : ℝ) : ℂ)) (h.toLp _),
      h.coeFn_toLp] with p ha hb hc_eq
    rw [ha, hb, Pi.smul_apply, hc_eq, smul_eq_mul]
    rfl
  · have h' : ¬ MemLp (fun p => ((Real.sqrt n : ℝ) : ℂ) * v (singleSelectionMap hn (θ, p))) 2
        (Transport.colTraceRestMeasure S m) := by
      intro hm
      apply h
      have hmul := hm.const_mul (((Real.sqrt n : ℝ) : ℂ)⁻¹)
      convert hmul using 1
      funext p
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rfl
    rw [curryL2_of_not_memLp h', curryL2_of_not_memLp h, smul_zero]

/-! ## 3. Spectator symmetry bridges (`m2`) -/

/-- Direct projection from `Transport.ColumnSpectatorSymm` to the `AuxiliaryHoleRemoval` norm-symmetry premise. -/
theorem Transport.ColumnSpectatorSymm.norm_spectatorPermIndex {S : Lattice} {n : ℕ}
    {v : ColumnSpace S n} (hv : Transport.ColumnSpectatorSymm S v) :
    ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖ :=
  hv

/-- Signed spectator antisymmetry (`Transport.ColumnSpectatorAntisymm`, preserved by `ColumnSignedAntisymm`
under ground slicing, `oneHoleMask`, linear combinations, normalization, and `L²` limits) directly
implies the `AuxiliaryHoleRemoval` spectator norm-symmetry premise. -/
theorem Transport.ColumnSpectatorAntisymm.norm_spectatorPermIndex {S : Lattice} {n : ℕ}
    {v : ColumnSpace S n} (hv : Transport.ColumnSpectatorAntisymm S v) :
    ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖ :=
  hv.spectatorSymm

/-! ## 4. Cutoff & Fourier coefficient equivalence and fractional `t₁ ∈ (3/2, 2)` split bridge -/

/-- Pointwise on `Cell`, `s3aNuclearCutoff` and `Transport.nucleusCutoff` are definitionally equal. -/
theorem s3aNuclearCutoff_eq_nucleusCutoff (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys)
    (θ : Cell) :
    s3aNuclearCutoff S hr₀ R θ = Transport.nucleusCutoff S hr₀ R θ :=
  rfl

/-- Mode-by-mode relation between the `AuxiliaryHoleRemoval` localized `singleSelection` Fourier coefficients and
`A3`'s `Transport.columnSpectatorCoeff` with `Transport.nucleusCutoff`. -/
theorem mFourierCoeff_s3aCutoff_singleSelection_eq (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (v : ColumnSpace S n) (k : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierCoeff
        (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k :
        Lp ℂ 2 (Transport.colTraceRestMeasure S m)) =
      ((Real.sqrt n : ℝ) : ℂ) •
        Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k := by
  unfold UnitAddTorus.mFourierCoeff Transport.columnSpectatorCoeff
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  dsimp only
  rw [s3aNuclearCutoff_eq_nucleusCutoff,
    singleSelection_eq_sqrt_smul_columnFirstSpectator S hn v θ,
    smul_comm ((Transport.nucleusCutoff S hr₀ R θ : ℂ)),
    smul_comm (UnitAddTorus.mFourier (-k) θ)]

/-- Equivalence of physical Fourier `H^{t₁}` summability between `Transport.columnSpectatorCoeff`
and the `AuxiliaryHoleRemoval` localized `singleSelection` coefficients. -/
theorem summable_columnSpectatorCoeff_iff_s3aCutoff (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (t₁ : ℝ) (R : Phys) (v : ColumnSpace S n) :
    Summable (fun k => physicalFourierWeight S k ^ t₁ *
        ‖Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k‖ ^ 2) ↔
      Summable (fun k => physicalFourierWeight S k ^ t₁ *
        ‖UnitAddTorus.mFourierCoeff
          (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k‖ ^ 2) := by
  have hnpos : (0 : ℝ) < n := by subst hn; exact_mod_cast Nat.succ_pos m
  have hpt : ∀ k : Fin 3 → ℤ,
      physicalFourierWeight S k ^ t₁ *
        ‖UnitAddTorus.mFourierCoeff
          (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k‖ ^ 2 =
        (n : ℝ) * (physicalFourierWeight S k ^ t₁ *
          ‖Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k‖ ^ 2) := by
    intro k
    have h1 : ‖(UnitAddTorus.mFourierCoeff
        (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k :
        Lp ℂ 2 (Transport.colTraceRestMeasure S m))‖ ^ 2 =
        (n : ℝ) *
          ‖Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k‖ ^ 2 := by
      rw [mFourierCoeff_s3aCutoff_singleSelection_eq S hn hr₀ R v k,
        norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnpos.le]
    change physicalFourierWeight S k ^ t₁ *
        ‖(UnitAddTorus.mFourierCoeff
          (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k :
          Lp ℂ 2 (Transport.colTraceRestMeasure S m))‖ ^ 2 = _
    rw [h1]
    ring
  simp_rw [hpt]
  exact ⟨fun h => h.mul_left (n : ℝ), fun h => by
    simpa only [← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul] using h.mul_left (n : ℝ)⁻¹⟩

/-- Exact `n`-scaling between `A3`'s `physicalSpectatorSobolevNormSq` on
`Transport.columnSpectatorCoeff` and the `AuxiliaryHoleRemoval` localized `singleSelection` Fourier coefficients. -/
theorem mul_physicalSpectatorSobolevNormSq_columnSpectatorCoeff (S : Lattice) {n m : ℕ}
    (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀) (t₁ : ℝ) (R : Phys) (v : ColumnSpace S n) :
    (n : ℝ) * physicalSpectatorSobolevNormSq S t₁
        (Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v) =
      physicalSpectatorSobolevNormSq S t₁
        (UnitAddTorus.mFourierCoeff
          (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ)) := by
  have hnpos : (0 : ℝ) < n := by subst hn; exact_mod_cast Nat.succ_pos m
  unfold physicalSpectatorSobolevNormSq
  have hpt : ∀ k : Fin 3 → ℤ,
      physicalFourierWeight S k ^ t₁ *
        ‖UnitAddTorus.mFourierCoeff
          (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k‖ ^ 2 =
        (n : ℝ) * (physicalFourierWeight S k ^ t₁ *
          ‖Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k‖ ^ 2) := by
    intro k
    have h1 : ‖(UnitAddTorus.mFourierCoeff
        (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k :
        Lp ℂ 2 (Transport.colTraceRestMeasure S m))‖ ^ 2 =
        (n : ℝ) *
          ‖Transport.columnSpectatorCoeff S hn (Transport.nucleusCutoff S hr₀ R) v k‖ ^ 2 := by
      rw [mFourierCoeff_s3aCutoff_singleSelection_eq S hn hr₀ R v k,
        norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnpos.le]
    change physicalFourierWeight S k ^ t₁ *
        ‖(UnitAddTorus.mFourierCoeff
          (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k :
          Lp ℂ 2 (Transport.colTraceRestMeasure S m))‖ ^ 2 = _
    rw [h1]
    ring
  simp_rw [hpt]
  rw [tsum_mul_left]
  ring

/-- **Fractional `1H` ↔ `AuxiliaryHoleRemoval`/`A3` split hypothesis:** pairs
1. fractional physical Fourier `H^{t₁}` regularity (`t₁ > 3 / 2`, e.g. `t₁ = 7 / 4`) of the
   unweighted localized promoted slice `(s3aNuclearCutoff S hr₀ x₀ : ℂ) • singleSelection S hn v`
   with squared physical `H^{t₁}` norm at most `K`; and
2. `OneHoleNuclearSliceJetBound S hn 1 x₀ r₀ K v` (count-weighted order-`1` local Hilbert Sobolev
   jet on `closedBall x₀ (2 * r₀)` with squared `H¹` energy at most `K`).

This avoids any count-weighted residual moment at order `2` while discharging both `AuxiliaryHoleRemoval`
(`oneHole_removal_holeTailModulus_uniform_of_fractionalSplit`) and `A3` signed transport. -/
def OneHoleNuclearFractionalSplitBound (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (t₁ : ℝ) (x₀ : Phys) (K : ℝ) (v : ColumnSpace S n) : Prop :=
  let z_full := UnitAddTorus.mFourierCoeff
    (fun θ => (s3aNuclearCutoff S hr₀ x₀ θ : ℂ) • singleSelection S hn v θ)
  (Summable (fun k => physicalFourierWeight S k ^ t₁ * ‖z_full k‖ ^ 2) ∧
    physicalSpectatorSobolevNormSq S t₁ z_full ≤ K) ∧
  OneHoleNuclearSliceJetBound S hn 1 x₀ r₀ K v

/-- Sequence-level packaging of `OneHoleNuclearFractionalSplitBound`. -/
def OneHoleSequenceFractionalSplitHypothesis (Λ : Lattice) {l n m : ℕ → ℕ}
    (hl : ∀ j, 1 ≤ l j) (hn : ∀ j, n j = m j + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (t₁ : ℝ) (x₀ : Phys)
    (z : ∀ j, ColumnSpace (Λ.supercell (l j) (hl j)) (n j)) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in Filter.atTop,
    OneHoleNuclearFractionalSplitBound (Λ.supercell (l j) (hl j)) (hn j) hr₀ t₁ x₀ K (z j)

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
    (fun θ => (s3aNuclearCutoff S hr₀ x₀ θ : ℂ) • singleSelection S hn v θ)
  let z_av := UnitAddTorus.mFourierCoeff
    (fun θ => (s3aNuclearCutoff S hr₀ x₀ θ : ℂ) • singleSelection S hn (a • v) θ)
  have hz_eq : z_av = fun k => a • z_full k := by
    have hae_μ := (ae_cellMeasure_iff S).mp (ae_singleSelection_smul S hn a v)
    funext k
    dsimp only [z_av, z_full]
    unfold UnitAddTorus.mFourierCoeff
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hae_μ] with θ hθ
    rw [hθ, smul_comm ((s3aNuclearCutoff S hr₀ x₀ θ : ℂ)),
      smul_comm (UnitAddTorus.mFourier (-k) θ)]
  have hpt : ∀ k : Fin 3 → ℤ,
      physicalFourierWeight S k ^ t₁ * ‖z_av k‖ ^ 2 =
        ‖a‖ ^ 2 * (physicalFourierWeight S k ^ t₁ * ‖z_full k‖ ^ 2) := by
    intro k
    rw [hz_eq, norm_smul, mul_pow]
    ring
  refine ⟨⟨?_, ?_⟩, h.2.smul a⟩
  · dsimp only [z_av] at hpt
    simp_rw [hpt]
    exact h.1.1.mul_left (‖a‖ ^ 2)
  · unfold physicalSpectatorSobolevNormSq
    dsimp only [z_av] at hpt
    simp_rw [hpt]
    rw [tsum_mul_left]
    calc
      S.vol * (‖a‖ ^ 2 * ∑' k, physicalFourierWeight S k ^ t₁ * ‖z_full k‖ ^ 2)
        = ‖a‖ ^ 2 * physicalSpectatorSobolevNormSq S t₁ z_full := by
          unfold physicalSpectatorSobolevNormSq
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
