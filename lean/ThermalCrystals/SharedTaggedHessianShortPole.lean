import ThermalCrystals.SharedTaggedHessianRelocSplit
import ThermalCrystals.NewtonPoint

/-! # The short relocation profile through explicit nonnegative short poles

By Newton's shell law (`green_smear_split`) the short kernel `G - K_η` of
every Gibbs cell equals, almost everywhere on the cell, the nonnegative
periodized short kernel `w = positiveShort S η` minus a constant. The
constant drops out of every relocation difference, and for a nonnegative
pair kernel the change of the Coulomb energy when tag `0` moves from `x₀` to
`r` is at most `Φ_x(r) + Φ_x(x₀)`, where the **short pole potential**

`Φ_x(z) = Σ_{i ≠ 0} w(x_i - z) + Σ_{nuclei R} Z_R w(z - R)`

sees only the other tags and the nuclei. So `ShortRelocationProfile` follows
from one bound on the Gibbs average of `∫_{r ∈ U} (Φ_x(r) + Φ_x(x₀))² dr`,
in which no Green function and no almost-everywhere identification remains
(`ShortPoleRelocation`). -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

variable {Λ : Lattice}

/-- The nuclear position `(j, b)` of the supercell, reduced to the cell. -/
def shortNucleusCell (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (j : Fin 3 → Fin l) (b : M.Site) : Cell :=
  toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j b))

/-- **Short pole potential** seen by tag `0` at `z`: the pair kernel `w` to
every other tag and the nuclear attraction kernel to every nucleus. -/
def shortPole (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (w : Cell → ℝ) (x : SectorConfig (M.q*l^3))
    (z : Cell) : ℝ := by
  classical
  let _ := M.fintypeSite
  exact (∑ i ∈ Finset.univ.erase ⟨0, particles_pos M hl⟩, w ((x i).1 - z)) +
    ∑ j : Fin 3 → Fin l, ∑ b : M.Site, M.charge b * w (z - shortNucleusCell M l hl j b)

/-- **Relocation difference of a nonnegative pair kernel.** -/
theorem coulomb_relocation_le (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {w : Cell → ℝ} (hw : ∀ θ, 0 ≤ w θ)
    (x : SectorConfig (M.q*l^3)) (r : Cell × Fin 2) :
    |coulomb M l hl w (Function.update x ⟨0, particles_pos M hl⟩ r) - coulomb M l hl w x| ≤
      shortPole M l hl w x r.1 + shortPole M l hl w x (x ⟨0, particles_pos M hl⟩).1 := by
  classical
  let _ := M.fintypeSite
  set i0 : Fin (M.q*l^3) := ⟨0, particles_pos M hl⟩
  set x' := Function.update x i0 r
  have hx'0 : x' i0 = r := Function.update_self _ _ _
  have hx'i (i : Fin (M.q*l^3)) (hi : i ≠ i0) : x' i = x i := Function.update_of_ne hi _ _
  have pos (i : Fin (M.q*l^3)) (hi : i ≠ i0) : i0 < i := by
    rw [Fin.lt_iff_val_lt_val]
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    change 0 < (i : ℕ); omega
  -- the pair part
  let E (z : SectorConfig (M.q*l^3)) := ∑ i, ∑ j ∈ Finset.Iio i, w ((z i).1 - (z j).1)
  let Nu (z : SectorConfig (M.q*l^3)) := ∑ i, ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
    M.charge b * w ((z i).1 - shortNucleusCell M l hl j b)
  have e (z : SectorConfig (M.q*l^3)) : coulomb M l hl w z = E z - Nu z := rfl
  let f (i : Fin (M.q*l^3)) := w ((x i).1 - r.1) + w ((x i).1 - (x i0).1)
  have hE : |E x' - E x| ≤ ∑ i ∈ Finset.univ.erase i0, f i := by
    have step : |E x' - E x| ≤ ∑ i, ∑ j ∈ Finset.Iio i, if j = i0 then f i else 0 := by
      simp only [E, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hji := Finset.mem_Iio.mp hj
      have hi : i ≠ i0 := fun h => by
        subst h; exact absurd hji (by simp [Fin.lt_iff_val_lt_val, i0])
      split_ifs with hj0
      · subst hj0
        rw [hx'0, hx'i i hi]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hw _), abs_of_nonneg (hw _)])
      · rw [hx'i i hi, hx'i j hj0, sub_self, abs_zero]
    refine step.trans (le_of_eq ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : ∑ j ∈ Finset.Iio i0, (if j = i0 then f i0 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [if_neg (ne_of_lt (Finset.mem_Iio.mp hj))]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq' (Finset.Iio i) i0 (fun _ => f i), if_pos (Finset.mem_Iio.mpr (pos i (Finset.ne_of_mem_erase hi)))]
  have hNu : |Nu x' - Nu x| ≤ ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
      M.charge b * (w (r.1 - shortNucleusCell M l hl j b) + w ((x i0).1 - shortNucleusCell M l hl j b)) := by
    simp only [Nu, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i0 (fun i _ hi => by
      simp [hx'i i hi]) (by simp)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [hx'0, ← mul_sub, abs_mul, abs_of_pos (M.charge_pos b)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by rw [abs_of_nonneg (hw _), abs_of_nonneg (hw _)]))
      (M.charge_pos b).le
  rw [e, e]
  calc |E x' - Nu x' - (E x - Nu x)| = |(E x' - E x) - (Nu x' - Nu x)| := by ring_nf
    _ ≤ |E x' - E x| + |Nu x' - Nu x| := abs_sub _ _
    _ ≤ _ := add_le_add hE hNu
    _ = _ := by
        simp only [shortPole, f, Finset.sum_add_distrib, mul_add]
        ring

/-! ## The short kernel almost everywhere -/

variable {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The short Coulomb energy is the Coulomb energy of the nonnegative short
kernel plus a constant, almost everywhere. -/
theorem shortCoulomb_ae (hN : NewtonEnclosedMassLaw) (B : GibbsCell M β l hl) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) :
    ∃ c : ℝ, ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      shortCoulomb η l hl B x = coulomb M l hl (positiveShort (Λ.supercell l hl) η) x + c := by
  let S := Λ.supercell l hl
  let m := shortKernelMass η.profile / S.vol
  have split : (fun θ => B.green θ - symmetricSmearPair S B.green η θ) =ᵐ[μcell]
      (positiveShort S η + fun _ => -m) := by
    filter_upwards [green_smear_split hN euclidean_newton_poisson hη B.green_eq,
      positiveShort_eq_ae S η hη hN] with θ h1 h2
    simp only [Pi.add_apply]
    rw [h1, h2, symmetricSmearPair_eq_greenPhysicalConvolution S B.green_eq η hη]
    ring
  refine ⟨-(-m) * ((M.q*l^3 : ℕ) : ℝ) * (((M.q*l^3 : ℕ) : ℝ) + 1) / 2, ?_⟩
  filter_upwards [coulomb_congr_ae M l hl split] with x hx
  change coulomb M l hl (fun θ => B.green θ - symmetricSmearPair S B.green η θ) x = _
  rw [hx, coulomb_add, coulomb_constant]

/-- Almost-everywhere equal potentials up to a constant have almost
everywhere equal relocation profiles. -/
theorem relocProfile_congr {n : ℕ} (S' : Lattice) (hN : 1 ≤ n) {V V' : SectorConfig n → ℝ} {c : ℝ}
    (h : ∀ᵐ x ∂fermionConfigMeasure S' n, V x = V' x + c) (U : Set Cell) :
    ∀ᵐ x ∂fermionConfigMeasure S' n, relocProfile S' hN V U x = relocProfile S' hN V' U x := by
  have h2 : ∀ᵐ p ∂(fermionConfigMeasure S' n).prod (spaceSpinMeasure S'),
      V (Function.update p.1 ⟨0, hN⟩ p.2) = V' (Function.update p.1 ⟨0, hN⟩ p.2) + c :=
    (quasiMeasurePreserving_update_zero S' hN).ae h
  filter_upwards [h, Measure.ae_ae_of_ae_prod h2] with x hx hx2
  unfold relocProfile
  refine lintegral_congr_ae (hx2.mono fun r hr => ?_)
  by_cases hm : r ∈ Prod.fst ⁻¹' U
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hr, hx, add_sub_add_right_eq_sub]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]

/-! ## The reduced short estimate -/

local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- The short pole profile of a window: the squared pole bound of the
relocation difference, integrated over new positions in `U`. -/
def shortPoleProfile (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (η : NeutralSmear) (U : Set Cell)
    (x : SectorConfig (M.q*l^3)) : ℝ≥0∞ :=
  ∫⁻ r, (Prod.fst ⁻¹' U).indicator (fun r => ENNReal.ofReal
    ((shortPole M l hl (positiveShort (Λ.supercell l hl) η) x r.1 +
      shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2)) r
    ∂spaceSpinMeasure (Λ.supercell l hl)

/-- The Gibbs-column cost of the short pole profile (same weights as
`relocProfileCost`). -/
def GibbsCell.shortPoleCost (B : GibbsCell M β l hl) (η : NeutralSmear) (y : Phys) {a : ℝ} (ha : 0 < a)
    (t : ℕ) : ℝ≥0∞ :=
  ((N : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((1 + taggedCount (countWindow S y (a/2)) x) *
      ((physicalCountProfile S y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2) *
    shortPoleProfile M l hl η (countWindow S y (a/2)) x * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S N

/-- **Short pole relocation bound.** For every smear of
radius at most `a/8`, the Gibbs average of the short pole profile on windows
of every small radius `a` is at most `A + C·W`. It concerns only the
nonnegative periodized short kernel, the tags and the nuclei. -/
def ShortPoleRelocation (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∀ (η : NeutralSmear) (r : ℝ), GreenSmear r η.profile → 8 * r ≤ a →
    ∃ A C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) * B.shortPoleCost η y ha t ≤
        ENNReal.ofReal (A + C * W l hl B y a ha J k)

theorem relocProfile_short_le (η : NeutralSmear) (U : Set Cell)
    (x : SectorConfig N) :
    relocProfile S (particles_pos M hl) (coulomb M l hl (positiveShort S η)) U x ≤
      shortPoleProfile M l hl η U x := by
  unfold relocProfile shortPoleProfile
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Prod.fst ⁻¹' U
  · simp only [Set.indicator_of_mem hr]
    have hw : ∀ θ, 0 ≤ positiveShort S η θ := fun _ => le_max_right _ _
    have h := coulomb_relocation_le M l hl hw x r
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · simp [Set.indicator_of_notMem hr]

/-- **`ShortRelocationProfile` from the short pole bound** (Newton's shell
law enters through `green_smear_split`). -/
theorem shortRelocationProfile_of_pole (hN : NewtonEnclosedMassLaw) {W : ShellCost Λ M β} {k : ℕ}
    (h : ShortPoleRelocation Λ M β W k) : ShortRelocationProfile Λ M β W k := by
  obtain ⟨a₀, ha₀, h⟩ := h
  refine ⟨a₀, ha₀, fun a ha hle η r hη hr => ?_⟩
  obtain ⟨A, C, hC, ev⟩ := h a ha hle η r hη hr
  refine ⟨A, C, hC, ?_⟩
  filter_upwards [ev] with l hev hl B y J
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) (hev hl B y J)
  gcongr
  obtain ⟨c, hc⟩ := shortCoulomb_ae hN B η hη
  unfold GibbsCell.relocProfileCost GibbsCell.shortPoleCost
  refine mul_le_mul' le_rfl ?_
  refine lintegral_mono_ae ((relocProfile_congr _ (particles_pos M hl) hc
    (countWindow (Λ.supercell l hl) y (a/2))).mono fun x hx => ?_)
  rw [hx]
  gcongr
  exact relocProfile_short_le η _ x

/-! ## New position and old position -/

/-- The new-position pole mass: the squared short pole potential integrated
over new positions in `U`. -/
def shortAnchorPole (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (η : NeutralSmear) (U : Set Cell)
    (x : SectorConfig (M.q*l^3)) : ℝ≥0∞ :=
  ∫⁻ r, (Prod.fst ⁻¹' U).indicator (fun r => ENNReal.ofReal
    ((shortPole M l hl (positiveShort (Λ.supercell l hl) η) x r.1)^2)) r ∂spaceSpinMeasure (Λ.supercell l hl)

theorem shortPoleProfile_le (η : NeutralSmear) {U : Set Cell} (hU : MeasurableSet U) (x : SectorConfig N) :
    shortPoleProfile M l hl η U x ≤ 2 * shortAnchorPole M l hl η U x +
      2 * spaceSpinMeasure S (Prod.fst ⁻¹' U) *
        ENNReal.ofReal ((shortPole M l hl (positiveShort S η) x (x ⟨0, particles_pos M hl⟩).1)^2) := by
  set Φ := shortPole M l hl (positiveShort S η) x
  set c := ENNReal.ofReal ((Φ (x ⟨0, particles_pos M hl⟩).1)^2)
  have hs : MeasurableSet (Prod.fst ⁻¹' U : Set (Cell × Fin 2)) := measurable_fst hU
  have e : 2 * spaceSpinMeasure S (Prod.fst ⁻¹' U) * c =
      ∫⁻ r, (Prod.fst ⁻¹' U).indicator (fun _ => 2 * c) r ∂spaceSpinMeasure S := by
    rw [lintegral_indicator_const hs]; ring
  rw [e, shortAnchorPole, ← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_add_right _ ((measurable_const.indicator hs))]
  unfold shortPoleProfile
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Prod.fst ⁻¹' U
  · simp only [Set.indicator_of_mem hr]
    change ENNReal.ofReal ((Φ r.1 + Φ (x ⟨0, particles_pos M hl⟩).1)^2) ≤ 2 * ENNReal.ofReal (Φ r.1 ^ 2) + 2 * c
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (Φ r.1 - Φ (x ⟨0, particles_pos M hl⟩).1)])
  · simp [Set.indicator_of_notMem hr]

/-- **New-position short pole bound (no derivatives).** -/
def ShortAnchorPoleCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∀ (η : NeutralSmear) (r : ℝ), GreenSmear r η.profile → 8 * r ≤ a →
    ∃ A C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
        (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal
          ((1 + taggedCount (countWindow (Λ.supercell l hl) y (a/2)) x) *
            ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2) *
          shortAnchorPole M l hl η (countWindow (Λ.supercell l hl) y (a/2)) x * ‖B.ψ t x‖ₑ^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) ≤
        ENNReal.ofReal (A + C * W l hl B y a ha J k)

/-- **Tag short pole Hardy bound.** The short pole
potential at the tag itself, weighted by the window mass of new positions. -/
def ShortTagPoleCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∀ (η : NeutralSmear) (r : ℝ), GreenSmear r η.profile → 8 * r ≤ a →
    ∃ A C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
        (spaceSpinMeasure (Λ.supercell l hl) (Prod.fst ⁻¹' countWindow (Λ.supercell l hl) y (a/2)) *
          (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal
          ((1 + taggedCount (countWindow (Λ.supercell l hl) y (a/2)) x) *
            ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2 *
            (shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2) *
          ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3))) ≤
        ENNReal.ofReal (A + C * W l hl B y a ha J k)

/-- **`ShortPoleRelocation` from the new-position and the tag bounds.** -/
theorem shortPoleRelocation_of_parts {W : ShellCost Λ M β} {k : ℕ}
    (hW : ∀ a (ha : 0 < a), ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      0 ≤ W l hl B y a ha J k)
    (h1 : ShortAnchorPoleCost Λ M β W k) (h2 : ShortTagPoleCost Λ M β W k) : ShortPoleRelocation Λ M β W k := by
  obtain ⟨a₁, ha₁, h1⟩ := h1
  obtain ⟨a₂, ha₂, h2⟩ := h2
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun a ha hle η r hη hr => ?_⟩
  obtain ⟨A₁, C₁, hC₁, e₁⟩ := h1 a ha (hle.trans (min_le_left _ _)) η r hη hr
  obtain ⟨A₂, C₂, hC₂, e₂⟩ := h2 a ha (hle.trans (min_le_right _ _)) η r hη hr
  refine ⟨2 * max A₁ 0 + 2 * max A₂ 0, 2 * C₁ + 2 * C₂, by positivity, ?_⟩
  filter_upwards [e₁, e₂, hW a ha] with l b₁ b₂ hWl hl B y J
  have hU : MeasurableSet (countWindow (Λ.supercell l hl) y (a/2)) := measurableSet_radialCoreBall _ y _
  set Wv := W l hl B y a ha J k
  have w0 := hWl hl B y J
  set U := countWindow (Λ.supercell l hl) y (a/2)
  set mU := spaceSpinMeasure (Λ.supercell l hl) (Prod.fst ⁻¹' U)
  let wt (x : SectorConfig (M.q*l^3)) := ENNReal.ofReal ((1 + taggedCount U x) *
      ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2)
  let φ (x : SectorConfig (M.q*l^3)) :=
    ENNReal.ofReal ((shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2)
  have hwt : Measurable wt := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul (measurable_const.add (measurable_taggedCount hU)) ?_)
    have hm : Measurable (fun x : SectorConfig (M.q*l^3) => (x ⟨0, particles_pos M hl⟩).1) := by fun_prop
    exact ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val.continuous.measurable.comp hm).pow_const 2
  have hψ (t : ℕ) : Measurable (fun x => ‖B.ψ t x‖ₑ^2) := (Lp.stronglyMeasurable (B.ψ t)).measurable.eNorm.pow_const 2
  have col (t : ℕ) : B.shortPoleCost η y ha t ≤
      2 * (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, wt x * shortAnchorPole M l hl η U x * ‖B.ψ t x‖ₑ^2
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) +
      2 * (mU * (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((1 + taggedCount U x) *
          ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2 *
          (shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2) *
        ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3))) := by
    unfold GibbsCell.shortPoleCost
    have e2 : (∫⁻ x, ENNReal.ofReal ((1 + taggedCount U x) *
          ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2 *
          (shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2) *
        ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) =
        ∫⁻ x, wt x * φ x * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
      refine lintegral_congr fun x => ?_
      simp only [wt, φ]
      rw [ENNReal.ofReal_mul (mul_nonneg (by linarith [(taggedCount_le U x).1]) (sq_nonneg _))]
    rw [e2]
    have hmA : AEMeasurable (fun x => wt x * shortAnchorPole M l hl η U x * ‖B.ψ t x‖ₑ^2)
        (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
      refine (hwt.aemeasurable.mul ?_).mul (hψ t).aemeasurable
      have hF : AEMeasurable (fun p : SectorConfig (M.q*l^3) × (Cell × Fin 2) =>
          (Prod.fst ⁻¹' U).indicator (fun r => ENNReal.ofReal
            ((shortPole M l hl (positiveShort (Λ.supercell l hl) η) p.1 r.1)^2)) p.2)
          ((fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)).prod (spaceSpinMeasure (Λ.supercell l hl))) := by
        have hw := positiveShort_measurable (Λ.supercell l hl) η hη
        have hΦ : Measurable (fun p : SectorConfig (M.q*l^3) × (Cell × Fin 2) =>
            shortPole M l hl (positiveShort (Λ.supercell l hl) η) p.1 p.2.1) := by
          classical
          let _ := M.fintypeSite
          have hz : Measurable (fun p : SectorConfig (M.q*l^3) × (Cell × Fin 2) => p.2.1) :=
            measurable_fst.comp measurable_snd
          have m1 : Measurable (fun p : SectorConfig (M.q*l^3) × (Cell × Fin 2) =>
              ∑ i ∈ Finset.univ.erase ⟨0, particles_pos M hl⟩, positiveShort (Λ.supercell l hl) η ((p.1 i).1 - p.2.1)) := by
            refine Finset.measurable_sum _ fun i _ => ?_
            exact hw.comp ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).sub hz)
          have m2 : Measurable (fun p : SectorConfig (M.q*l^3) × (Cell × Fin 2) =>
              ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
                M.charge b * positiveShort (Λ.supercell l hl) η (p.2.1 - shortNucleusCell M l hl j b)) := by
            refine Finset.measurable_sum _ fun j _ => ?_
            refine Finset.measurable_sum _ fun b _ => ?_
            exact measurable_const.mul (hw.comp (hz.sub measurable_const))
          exact m1.add m2
        have h := ((ENNReal.measurable_ofReal.comp (hΦ.pow_const 2)).indicator
          (measurable_snd (measurable_fst hU)))
        refine h.aemeasurable.congr (.of_forall fun p => ?_)
        by_cases hp : p.2.1 ∈ U <;> simp [Set.indicator, hp]
      exact hF.lintegral_prod_right'
    have hne : 2 * mU ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
      (ne_top_of_le_ne_top (measure_ne_top (spaceSpinMeasure _) univ) (measure_mono (subset_univ _)))
    have key : (∫⁻ x, wt x * shortPoleProfile M l hl η U x * ‖B.ψ t x‖ₑ^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) ≤
        2 * (∫⁻ x, wt x * shortAnchorPole M l hl η U x * ‖B.ψ t x‖ₑ^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) +
        2 * mU * ∫⁻ x, wt x * φ x * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
      calc _ ≤ ∫⁻ x, (2 * (wt x * shortAnchorPole M l hl η U x * ‖B.ψ t x‖ₑ^2) +
              2 * mU * (wt x * φ x * ‖B.ψ t x‖ₑ^2)) ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
            refine lintegral_mono fun x => ?_
            calc wt x * shortPoleProfile M l hl η U x * ‖B.ψ t x‖ₑ^2
                ≤ wt x * (2 * shortAnchorPole M l hl η U x + 2 * mU * φ x) * ‖B.ψ t x‖ₑ^2 := by
                  gcongr; exact shortPoleProfile_le η hU x
              _ = _ := by ring
        _ = _ := by
            rw [lintegral_add_left' (hmA.const_mul 2), lintegral_const_mul'' _ hmA, lintegral_const_mul' _ _ hne]
    calc ((M.q*l^3 : ℕ) : ℝ≥0∞) * (∫⁻ x, wt x * shortPoleProfile M l hl η U x * ‖B.ψ t x‖ₑ^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3))
        ≤ ((M.q*l^3 : ℕ) : ℝ≥0∞) * (2 * (∫⁻ x, wt x * shortAnchorPole M l hl η U x * ‖B.ψ t x‖ₑ^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) +
          2 * mU * ∫⁻ x, wt x * φ x * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) :=
          mul_le_mul' le_rfl key
      _ = _ := by ring
  calc ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) * B.shortPoleCost η y ha t
      ≤ ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) * (2 * _ + 2 * _) :=
        Finset.sum_le_sum fun t _ => mul_le_mul' le_rfl (col t)
    _ = 2 * ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
            (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, wt x * shortAnchorPole M l hl η U x * ‖B.ψ t x‖ₑ^2
              ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) +
          2 * ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
            (mU * (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((1 + taggedCount U x) *
              ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2 *
              (shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2) *
            ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ 2 * ENNReal.ofReal (max A₁ 0 + C₁ * Wv) + 2 * ENNReal.ofReal (max A₂ 0 + C₂ * Wv) := by
        gcongr
        · exact (b₁ hl B y J).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left A₁ 0]))
        · exact (b₂ hl B y J).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left A₂ 0]))
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end ThermalCrystals.PhysicalBoundary
