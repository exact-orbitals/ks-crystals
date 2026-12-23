module

public import ThermalCrystals.Ground.NuclearFormBound
public import ThermalCrystals.Ground.ShiftedFormSupermean
public import ThermalCrystals.Ground.TransportContactKernel
public import ThermalCrystals.Ground.TagSmear

/-!
# Averages of the form over positions of the held electron

Let `η_t` be a radial probability density at the scale `t`. The average of `𝔳_{y+x}[v]` over `x`,
with the weight `η_t(x)`, is `𝔳_y[v]` plus a term from the nucleus at `c`, minus a nonnegative
number `Def_t` (`nuclear_average_eq`). This number is the expected short part of the
repulsion by the other electrons plus a term from the neutralizing background. For the form `𝔴`,
which contains `Z ‖v‖² / |y - c|`, the term from the nucleus cancels. The function `t ↦ t Def_t`
is convex, so `t` times the average of `𝔴` is concave in `t`. For `r ≤ s` it follows that the
integral of `𝔴[v]` over the ball of radius `r` is at most `C r² s 𝔴_y[v]`, for `y` in the ball of
radius `s` (`GroundCell.crossBall_core`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator


variable {Λ : Lattice}

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The amount by which the average of the form over positions near `y`, with the weight `η`, is
below its value at `y`: the expected short part of the repulsion by the other electrons, plus the
term from the background. -/
def averageDeficit {S : Lattice} {n : ℕ} (η : Phys → ℝ) (y : Phys) (v : ColumnSpace S n) : ℝ :=
  (∫ p, (∑ k, greenPeriodize S (smearKernel η) ((p.2.2 k).1 - greenProjection S y)) * ‖v p‖ ^ 2
      ∂columnMeasure S n) +
    pointShortMass η / S.vol * ‖v‖ ^ 2

/-- The average of the potential of the held electron over positions near `y`. -/
theorem GroundCell.tagPotential_average_eq (E : GroundCell M l hl) {c : Phys} {a : ℝ}
    (hsep : ChartSeparated M c a) {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) {y : Phys}
    (hy : ‖y - c‖ + b ≤ a) (hnuc : ∀ p, crystalNucleus M p ≠ y)
    (hrep : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s)) :
    ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      ∫ t, η t * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (y + t)) p.2.2 =
        tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 -
          (∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel η)
            ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) +
          centreCharge M c * smearKernel η (y - c) -
          pointShortMass η / (Λ.supercell l hl).vol := by
  filter_upwards [E.ae_spectatorPoint_ne (greenProjection (Λ.supercell l hl) y)] with p hp
  have hcy : c + (y - c) = y := add_sub_cancel c y
  have hnuc' : ∀ p, crystalNucleus M p ≠ c + (y - c) := by rw [hcy]; exact hnuc
  have key := tagged_smear E c a hsep b η hη (y - c) hy hnuc'
  simp only [hcy] at key
  rw [key p.2.2 fun k => (hp k).1, tagPotential_congr M hl (fun k => (hp k).2) hrep]

/-- **The average of the form over positions of the held electron.** -/
theorem GroundCell.nuclear_average_eq (E : GroundCell M l hl) {c : Phys} {a : ℝ}
    (hsep : ChartSeparated M c a) {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) {y : Phys}
    (hy : ‖y - c‖ + b ≤ a) (hnuc : ∀ p, crystalNucleus M p ≠ y)
    (hrep : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s))
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v) :
    Integrable (fun t => η t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v) ∧
    Integrable (fun p : ColumnIndex (spectators M l) =>
      (∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel η)
        ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) ∧
      ∫ t, η t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v =
        E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
          centreCharge M c * smearKernel η (y - c) * ‖v‖ ^ 2 - averageDeficit η y v := by
  obtain ⟨hm, hB, hR⟩ := smear_measurable_bounded hη
  have hint := E.integrable_tagAverage_spectatorForm hv y hm hB hR
  have hI := integrable_tagAverage_tagPotential_column E y hm hB hR v
  have hT := E.integrable_tagPotential_column hv
  have hV : Integrable (fun p => ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hnorm : ‖v‖ ^ 2 =
      ∫ p, ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
    have h' := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h'
  have htag := E.tagPotential_average_eq hsep hη hy hnuc hrep
  -- the deficit integrand is integrable
  have hDef : Integrable (fun p : ColumnIndex (spectators M l) =>
      (∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel η)
        ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
    have h1 := (hT.add ((hV.const_mul (centreCharge M c * smearKernel η (y - c) -
      pointShortMass η / (Λ.supercell l hl).vol)))).sub hI
    refine h1.congr ?_
    filter_upwards [htag] with p hp
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hp]
    ring
  refine ⟨hint, hDef, ?_⟩
  rw [E.integral_tagAverage_spectatorForm hv y hm hB hR, hη.mass_one, one_mul, one_mul]
  unfold GroundCell.spectatorForm averageDeficit
  rw [E.columnCoulombForm_eq_tagPotential_add hv]
  have hsum : (∫ p, (∫ t, η t * tagPotential M l hl E.cell.green
        (greenProjection (Λ.supercell l hl) (y + t)) p.2.2) * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l)) =
      (∫ p, tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 *
          ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
        (∫ p, (∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel η)
          ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) * ‖v p‖ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l)) +
        (centreCharge M c * smearKernel η (y - c) - pointShortMass η / (Λ.supercell l hl).vol) *
          ‖v‖ ^ 2 := by
    have e1 : (∫ p, (∫ t, η t * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (y + t)) p.2.2) * ‖v p‖ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l)) =
        ∫ p, ((tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 *
          ‖v p‖ ^ 2 - (∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel η)
            ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) * ‖v p‖ ^ 2) +
          (centreCharge M c * smearKernel η (y - c) -
            pointShortMass η / (Λ.supercell l hl).vol) * ‖v p‖ ^ 2)
            ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
      refine integral_congr_ae ?_
      filter_upwards [htag] with p hp
      rw [hp]
      ring
    have h2 : Integrable (fun p : ColumnIndex (spectators M l) =>
        tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 *
          ‖v p‖ ^ 2 - (∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel η)
            ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) * ‖v p‖ ^ 2)
        (columnMeasure (Λ.supercell l hl) (spectators M l)) := hT.sub hDef
    rw [e1, integral_add h2 (hV.const_mul _), integral_sub hT hDef,
      integral_const_mul, ← hnorm]
  rw [hsum]
  ring

end Cell

/-! ## The scaled family `η_t` -/

/-- The substitution `z = t z'` in an integral with the weight `η_t`. -/
theorem smear_integral_scale {t : ℝ} (ht : 0 < t) (G : Phys → ℝ) :
    ∫ z, plateauSmear t z * G z = ∫ z, plateauSmear 1 z * G (t • z) := by
  have hd : Module.finrank ℝ Phys = 3 := by simp
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Phys)
    (fun x : Phys => plateauBump x * G (t • x)) ht.le
  simp only [smul_inv_smul₀ ht.ne'] at h
  rw [hd] at h
  have e1 : (fun z => plateauSmear t z * G z) =
      fun z => (t ^ 3 * plateauBumpMass)⁻¹ * (plateauBump (t⁻¹ • z) * G z) := by
    funext z; simp only [plateauSmear]; ring
  have e2 : (fun z => plateauSmear 1 z * G (t • z)) =
      fun z => (1 ^ 3 * plateauBumpMass)⁻¹ * (plateauBump z * G (t • z)) := by
    funext z; simp only [plateauSmear, inv_one, one_smul]; ring
  rw [e1, e2, integral_const_mul, integral_const_mul]
  have h' : ∫ z, plateauBump (t⁻¹ • z) * G z = t ^ 3 * ∫ z, plateauBump z * G (t • z) := by
    simpa [smul_eq_mul] using h
  rw [h']
  have : t ^ 3 ≠ 0 := pow_ne_zero 3 ht.ne'
  field_simp

/-- The function `t ↦ t / max A (t B)` is concave, stated for three points. -/
theorem annularMoment_concave_three {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) {t₁ t₂ t₃ : ℝ}
    (h1 : 0 < t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    t₁ / max A (t₁ * B) * (t₃ - t₂) + t₃ / max A (t₃ * B) * (t₂ - t₁) ≤
      t₂ / max A (t₂ * B) * (t₃ - t₁) := by
  have h2 : 0 < t₂ := h1.trans_le h12
  have h3 : 0 < t₃ := h2.trans_le h23
  have gle : ∀ t, 0 < t → t / max A (t * B) ≤ t / A := fun t ht =>
    div_le_div_of_nonneg_left ht.le hA (le_max_left _ _)
  by_cases hcase : t₂ * B ≤ A
  · rw [max_eq_left hcase]
    have e1 := gle t₁ h1
    have e3 := gle t₃ h3
    have : t₁ / A * (t₃ - t₂) + t₃ / A * (t₂ - t₁) = t₂ / A * (t₃ - t₁) := by
      field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_right e1 (sub_nonneg.2 h23),
      mul_le_mul_of_nonneg_right e3 (sub_nonneg.2 h12)]
  · push Not at hcase
    have hBpos : 0 < B := by
      by_contra hh
      have : B = 0 := le_antisymm (not_lt.1 hh) hB
      rw [this] at hcase; linarith
    rw [max_eq_right hcase.le, div_mul_cancel_left₀ h2.ne' B]
    have gB : ∀ t, 0 < t → t / max A (t * B) ≤ 1 / B := fun t ht => by
      rw [div_le_div_iff₀ (lt_max_of_lt_left hA) hBpos]
      nlinarith [le_max_right A (t * B)]
    have e1 : t₁ / max A (t₁ * B) ≤ B⁻¹ := by simpa using gB t₁ h1
    have e3 : t₃ / max A (t₃ * B) ≤ B⁻¹ := by simpa using gB t₃ h3
    have : B⁻¹ * (t₃ - t₂) + B⁻¹ * (t₂ - t₁) = B⁻¹ * (t₃ - t₁) := by ring
    nlinarith [mul_le_mul_of_nonneg_right e1 (sub_nonneg.2 h23),
      mul_le_mul_of_nonneg_right e3 (sub_nonneg.2 h12)]

/-- The scaled smear kernel: `t K_{η_t}(u) = ∫ η₁(z) (t/‖u‖ - t / max ‖u‖ (t‖z‖)) dz`. -/
theorem smearKernel_scale {t : ℝ} (ht : 0 < t) {u : Phys} (hu : u ≠ 0) :
    t * smearKernel (plateauSmear t) u =
      ∫ z, plateauSmear 1 z * (t / ‖u‖ - t / max ‖u‖ (t * ‖z‖)) := by
  have h := (Transport.smearKernel_eq_integral_of_greenSmear (plateauSmear_greenSmear ht) hu).1
  rw [h, smear_integral_scale ht (fun z => 1 / ‖u‖ - 1 / max ‖u‖ ‖z‖),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  ring

/-- Integrability of the scaled kernel integrand. -/
theorem kernel_integrand_integrable {t : ℝ} (ht : 0 < t) {u : Phys} (hu : u ≠ 0) :
    Integrable (fun z : Phys => plateauSmear 1 z * (t / ‖u‖ - t / max ‖u‖ (t * ‖z‖))) := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hη := plateauSmear_greenSmear (show (0 : ℝ) < 1 by norm_num)
  refine (hη.integrable.mul_const (t / ‖u‖)).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact (hη.smooth.continuous.measurable.mul
      ((measurable_const.div measurable_const).sub
        (measurable_const.div (measurable_const.max
          (measurable_const.mul measurable_norm))))).aestronglyMeasurable
  · have hmax : ‖u‖ ≤ max ‖u‖ (t * ‖z‖) := le_max_left _ _
    have hmaxpos : 0 < max ‖u‖ (t * ‖z‖) := hu'.trans_le hmax
    have h0 : 0 ≤ t / ‖u‖ - t / max ‖u‖ (t * ‖z‖) :=
      sub_nonneg.2 (div_le_div_of_nonneg_left ht.le hu' hmax)
    have h1 : t / ‖u‖ - t / max ‖u‖ (t * ‖z‖) ≤ t / ‖u‖ :=
      sub_le_self _ (div_nonneg ht.le hmaxpos.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hη.nonneg z) h0)]
    exact mul_le_mul_of_nonneg_left h1 (hη.nonneg z)

/-- **The function `t ↦ t K_{η_t}(u)` is convex**, stated for three points. -/
theorem kernel_convex {t₁ t₂ t₃ : ℝ} (h1 : 0 < t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃)
    {u : Phys} (hu : u ≠ 0) :
    t₂ * smearKernel (plateauSmear t₂) u * (t₃ - t₁) ≤
      t₁ * smearKernel (plateauSmear t₁) u * (t₃ - t₂) +
        t₃ * smearKernel (plateauSmear t₃) u * (t₂ - t₁) := by
  have h2 : 0 < t₂ := h1.trans_le h12
  have h3 : 0 < t₃ := h2.trans_le h23
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [smearKernel_scale h1 hu, smearKernel_scale h2 hu,
    smearKernel_scale h3 hu]
  have hη := plateauSmear_greenSmear (show (0 : ℝ) < 1 by norm_num)
  rw [← integral_mul_const, ← integral_mul_const, ← integral_mul_const, ← integral_add
    ((kernel_integrand_integrable h1 hu).mul_const _)
    ((kernel_integrand_integrable h3 hu).mul_const _)]
  refine integral_mono ((kernel_integrand_integrable h2 hu).mul_const _)
    (((kernel_integrand_integrable h1 hu).mul_const _).add
      ((kernel_integrand_integrable h3 hu).mul_const _)) fun z => ?_
  have hc := annularMoment_concave_three hu' (norm_nonneg z) h1 h12 h23
  have hη0 := hη.nonneg z
  simp only
  have key : (t₂ / ‖u‖ - t₂ / max ‖u‖ (t₂ * ‖z‖)) * (t₃ - t₁) ≤
      (t₁ / ‖u‖ - t₁ / max ‖u‖ (t₁ * ‖z‖)) * (t₃ - t₂) +
        (t₃ / ‖u‖ - t₃ / max ‖u‖ (t₃ * ‖z‖)) * (t₂ - t₁) := by
    have : t₂ / ‖u‖ * (t₃ - t₁) = t₁ / ‖u‖ * (t₃ - t₂) + t₃ / ‖u‖ * (t₂ - t₁) := by
      field_simp; ring
    nlinarith [this, hc]
  calc plateauSmear 1 z * (t₂ / ‖u‖ - t₂ / max ‖u‖ (t₂ * ‖z‖)) * (t₃ - t₁)
      = plateauSmear 1 z * ((t₂ / ‖u‖ - t₂ / max ‖u‖ (t₂ * ‖z‖)) * (t₃ - t₁)) := by ring
    _ ≤ plateauSmear 1 z * ((t₁ / ‖u‖ - t₁ / max ‖u‖ (t₁ * ‖z‖)) * (t₃ - t₂) +
        (t₃ / ‖u‖ - t₃ / max ‖u‖ (t₃ * ‖z‖)) * (t₂ - t₁)) :=
        mul_le_mul_of_nonneg_left key hη0
    _ = _ := by ring

/-- The second moment of `η_t` is `t²` times that of `η₁`. -/
theorem secondMoment_scale {t : ℝ} (ht : 0 < t) :
    smearSecondMoment (plateauSmear t) = t ^ 2 * smearSecondMoment (plateauSmear 1) := by
  unfold smearSecondMoment
  have h := smear_integral_scale ht (fun z => ‖z‖ ^ 2)
  have e : ∀ s : ℝ, (fun z => ‖z‖ ^ 2 * plateauSmear s z) =
      fun z => plateauSmear s z * ‖z‖ ^ 2 := fun s => funext fun z => by ring
  simp only [e]
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  ring

/-- The scaled smear kernel vanishes outside the ball of radius `3 t`. -/
theorem smearKernel_zero_outside {t : ℝ} (ht : 0 < t) {w : Phys} (hw : 3 * t ≤ ‖w‖) :
    smearKernel (plateauSmear t) w = 0 := by
  rw [← pointShort_eq_smearKernel]
  exact pointShort_zero_outside (plateauSmear_greenSmear ht) hw

/-- **The periodic version of `t ↦ t K_{η_t}` is convex** away from the lattice points. -/
theorem periodized_convex (S : Lattice) {t₁ t₂ t₃ : ℝ} (h1 : 0 < t₁) (h12 : t₁ ≤ t₂)
    (h23 : t₂ ≤ t₃) {θ : Cell} (hθ : θ ≠ 0) :
    t₂ * greenPeriodize S (smearKernel (plateauSmear t₂)) θ * (t₃ - t₁) ≤
      t₁ * greenPeriodize S (smearKernel (plateauSmear t₁)) θ * (t₃ - t₂) +
        t₃ * greenPeriodize S (smearKernel (plateauSmear t₃)) θ * (t₂ - t₁) := by
  have h2 : 0 < t₂ := h1.trans_le h12
  have h3 : 0 < t₃ := h2.trans_le h23
  obtain ⟨x₀, rfl⟩ := greenProjection_surjective S θ
  have hv : ∀ {t : ℝ}, 0 < t → t ≤ t₃ → ∀ w, 3 * t₃ ≤ ‖w‖ → smearKernel (plateauSmear t) w = 0 :=
    fun ht hle w hw => smearKernel_zero_outside ht (by linarith)
  have hsum : ∀ {t : ℝ}, 0 < t → t ≤ t₃ →
      Summable (fun m : Fin 3 → ℤ => smearKernel (plateauSmear t) (x₀ + greenLatticeVector S m)) := by
    intro t ht hle
    obtain ⟨F, hvan, -⟩ := greenPeriodize_eventually_eq_sum S (hv ht hle) x₀
    exact summable_of_ne_finset_zero (s := F) fun m hm => hvan m hm _ (mem_ball_self one_pos)
  have s1 := hsum h1 (h12.trans h23)
  have s2 := hsum h2 h23
  have s3 := hsum h3 le_rfl
  rw [greenPeriodize_greenProjection, greenPeriodize_greenProjection,
    greenPeriodize_greenProjection, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
  rw [← Summable.tsum_add ((s1.mul_left t₁).mul_right (t₃ - t₂)) ((s3.mul_left t₃).mul_right (t₂ - t₁))]
  refine Summable.tsum_le_tsum (fun m => ?_) ((s2.mul_left t₂).mul_right (t₃ - t₁))
    (((s1.mul_left t₁).mul_right (t₃ - t₂)).add ((s3.mul_left t₃).mul_right (t₂ - t₁)))
  have hne := add_latticeVector_ne_zero S hθ m
  have := kernel_convex h1 h12 h23 hne
  linarith

section Cell2

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The function `t ↦ t Def_t` is convex**, stated for three points. -/
theorem GroundCell.averageDeficit_convex (E : GroundCell M l hl) {c : Phys} {a : ℝ}
    (hsep : ChartSeparated M c a) {y : Phys} (hnuc : ∀ p, crystalNucleus M p ≠ y)
    (hrep : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s))
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v)
    {t₁ t₂ t₃ : ℝ} (h1 : 0 < t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (hy : ‖y - c‖ + 3 * t₃ ≤ a) :
    t₂ * averageDeficit (plateauSmear t₂) y v * (t₃ - t₁) ≤
      t₁ * averageDeficit (plateauSmear t₁) y v * (t₃ - t₂) +
        t₃ * averageDeficit (plateauSmear t₃) y v * (t₂ - t₁) := by
  have h2 : 0 < t₂ := h1.trans_le h12
  have h3 : 0 < t₃ := h2.trans_le h23
  have hyi : ∀ {t : ℝ}, 0 < t → t ≤ t₃ → ‖y - c‖ + 3 * t ≤ a := fun ht hle => by linarith
  obtain ⟨-, hI1, -⟩ := E.nuclear_average_eq hsep (plateauSmear_greenSmear h1)
    (hyi h1 (h12.trans h23)) hnuc hrep hv
  obtain ⟨-, hI2, -⟩ := E.nuclear_average_eq hsep (plateauSmear_greenSmear h2)
    (hyi h2 h23) hnuc hrep hv
  obtain ⟨-, hI3, -⟩ := E.nuclear_average_eq hsep (plateauSmear_greenSmear h3)
    (hyi h3 le_rfl) hnuc hrep hv
  have hpt : ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      t₂ * ((∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel (plateauSmear t₂))
        ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) * ‖v p‖ ^ 2) * (t₃ - t₁) ≤
      t₁ * ((∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel (plateauSmear t₁))
        ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) * ‖v p‖ ^ 2) * (t₃ - t₂) +
      t₃ * ((∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel (plateauSmear t₃))
        ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) * ‖v p‖ ^ 2) * (t₂ - t₁) := by
    filter_upwards [E.ae_spectatorPoint_ne (greenProjection (Λ.supercell l hl) y)] with p hp
    have hk : ∀ k, t₂ * greenPeriodize (Λ.supercell l hl) (smearKernel (plateauSmear t₂))
        ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y) * (t₃ - t₁) ≤
        t₁ * greenPeriodize (Λ.supercell l hl) (smearKernel (plateauSmear t₁))
          ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y) * (t₃ - t₂) +
        t₃ * greenPeriodize (Λ.supercell l hl) (smearKernel (plateauSmear t₃))
          ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y) * (t₂ - t₁) := fun k =>
      periodized_convex _ h1 h12 h23 (sub_ne_zero.2 (hp k).1)
    have hsumk := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hk k)
    simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at hsumk
    have hv0 : 0 ≤ ‖v p‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hsumk hv0]
  have hint := integral_mono_ae (((hI2.const_mul t₂).mul_const (t₃ - t₁)))
    (((hI1.const_mul t₁).mul_const (t₃ - t₂)).add ((hI3.const_mul t₃).mul_const (t₂ - t₁))) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add ((hI1.const_mul t₁).mul_const (t₃ - t₂)) ((hI3.const_mul t₃).mul_const (t₂ - t₁)),
    integral_mul_const, integral_mul_const, integral_mul_const, integral_const_mul,
    integral_const_mul, integral_const_mul] at hint
  have hm := Transport.pointShortMass_greenSmear _ _ (plateauSmear_greenSmear h1)
  have hm2 := Transport.pointShortMass_greenSmear _ _ (plateauSmear_greenSmear h2)
  have hm3 := Transport.pointShortMass_greenSmear _ _ (plateauSmear_greenSmear h3)
  rw [secondMoment_scale h1] at hm
  rw [secondMoment_scale h2] at hm2
  rw [secondMoment_scale h3] at hm3
  unfold averageDeficit
  rw [hm, hm2, hm3]
  have hsm : 0 ≤ smearSecondMoment (plateauSmear 1) :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _)
      ((plateauSmear_greenSmear (show (0 : ℝ) < 1 by norm_num)).nonneg z)
  have hvol : 0 ≤ (Λ.supercell l hl).vol := abs_nonneg _
  obtain ⟨q, hq, hq0⟩ : ∃ q : ℝ, q = 2 * Real.pi / 3 * smearSecondMoment (plateauSmear 1) /
      (Λ.supercell l hl).vol * ‖v‖ ^ 2 ∧ 0 ≤ q :=
    ⟨_, rfl, by positivity⟩
  have eq : ∀ t : ℝ, 2 * Real.pi / 3 * (t ^ 2 * smearSecondMoment (plateauSmear 1)) /
      (Λ.supercell l hl).vol * ‖v‖ ^ 2 = t ^ 2 * q := fun t => by rw [hq]; ring
  rw [eq t₁, eq t₂, eq t₃]
  have hcub : t₂ * t₂ ^ 2 * (t₃ - t₁) ≤ t₁ * t₁ ^ 2 * (t₃ - t₂) + t₃ * t₃ ^ 2 * (t₂ - t₁) := by
    have ha : 0 ≤ t₂ - t₁ := sub_nonneg.2 h12
    have hb : 0 ≤ t₃ - t₂ := sub_nonneg.2 h23
    have hpos : 0 ≤ 3 * t₂ * ((t₂ - t₁) + (t₃ - t₂)) + (t₃ - t₂) ^ 2 - (t₂ - t₁) ^ 2 := by
      nlinarith [mul_nonneg ha hb, mul_pos h1 h2]
    have := mul_nonneg (mul_nonneg ha hb) hpos
    nlinarith [this]
  have hmass : t₂ * (t₂ ^ 2 * q) * (t₃ - t₁) ≤ t₁ * (t₁ ^ 2 * q) * (t₃ - t₂) +
      t₃ * (t₃ ^ 2 * q) * (t₂ - t₁) := by
    have := mul_le_mul_of_nonneg_right hcub hq0
    nlinarith [this]
  nlinarith [hint, hmass]

/-- **The average of the form `𝔴`** over positions of the held electron near `y`, with a radial
weight `η` of radius `b` such that `‖y - c‖ + b ≤ a`, is `𝔴_y[v]` minus the number
`averageDeficit`. -/
theorem GroundCell.shiftedForm_average_eq (E : GroundCell M l hl) {c : Phys} {a K : ℝ}
    (hsep : ChartSeparated M c a) {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) {y : Phys}
    (hy : ‖y - c‖ + b ≤ a) (hnuc : ∀ p, crystalNucleus M p ≠ y)
    (hrep : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s))
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v) :
    Integrable (fun t => η t * E.shiftedForm c a K (y + t) v) ∧
      ∫ t, η t * E.shiftedForm c a K (y + t) v =
        E.shiftedForm c a K y v - averageDeficit η y v := by
  obtain ⟨hint, -, heq⟩ := E.nuclear_average_eq hsep hη hy hnuc hrep hv
  have hP := integrable_smear_inv_norm hη (y - c)
  set Kc := K * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v with hKc
  have hfun : (fun t => η t * E.shiftedForm c a K (y + t) v) = fun t =>
      η t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
        centreCharge M c * ‖v‖ ^ 2 * (η t / ‖y - c + t‖) + η t * Kc := by
    funext t
    have hcy : y + t - c = y - c + t := by abel
    simp only [GroundCell.shiftedForm, hcy, hKc]
    ring
  have hI : Integrable (fun t => η t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v +
        centreCharge M c * ‖v‖ ^ 2 * (η t / ‖y - c + t‖)) := hint.add (hP.const_mul _)
  rw [hfun]
  refine ⟨hI.add (hη.integrable.mul_const Kc), ?_⟩
  rw [integral_add hI (hη.integrable.mul_const Kc), integral_add hint (hP.const_mul _),
    integral_const_mul, integral_mul_const, hη.mass_one, integral_smear_inv_norm hη (y - c),
    heq]
  simp only [GroundCell.shiftedForm]
  ring

/-- **The function `t ↦ t · (average of 𝔴 with the weight η_t)` is concave**, stated for three
points. -/
theorem GroundCell.shiftedForm_scale_three (E : GroundCell M l hl) {c : Phys} {a K : ℝ}
    (hsep : ChartSeparated M c a) {y : Phys} (hnuc : ∀ p, crystalNucleus M p ≠ y)
    (hrep : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s))
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v)
    {t₁ t₂ t₃ : ℝ} (h1 : 0 < t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (hy : ‖y - c‖ + 3 * t₃ ≤ a) :
    t₁ * (∫ u, plateauSmear t₁ u * E.shiftedForm c a K (y + u) v) * (t₃ - t₂) +
      t₃ * (∫ u, plateauSmear t₃ u * E.shiftedForm c a K (y + u) v) * (t₂ - t₁) ≤
    t₂ * (∫ u, plateauSmear t₂ u * E.shiftedForm c a K (y + u) v) * (t₃ - t₁) := by
  have h2 : 0 < t₂ := h1.trans_le h12
  have h3 : 0 < t₃ := h2.trans_le h23
  have hyi : ∀ {t : ℝ}, 0 < t → t ≤ t₃ → ‖y - c‖ + 3 * t ≤ a := fun ht hle => by linarith
  rw [(E.shiftedForm_average_eq hsep (plateauSmear_greenSmear h1) (hyi h1 (h12.trans h23))
      hnuc hrep hv).2,
    (E.shiftedForm_average_eq hsep (plateauSmear_greenSmear h2) (hyi h2 h23) hnuc hrep hv).2,
    (E.shiftedForm_average_eq hsep (plateauSmear_greenSmear h3) (hyi h3 le_rfl) hnuc hrep hv).2]
  have hc := E.averageDeficit_convex hsep hnuc hrep hv h1 h12 h23 hy
  nlinarith [hc]

/-- Translation of an integral over a ball. -/
theorem chart_shift {G : Phys → ℝ} (d : Phys) (ρ : ℝ) :
    (IntegrableOn (fun x => G (x + d)) (ball (0 : Phys) ρ) ↔ IntegrableOn G (ball d ρ)) ∧
      ∫ x in ball (0 : Phys) ρ, G (x + d) = ∫ t in ball d ρ, G t := by
  have hmp := measurePreserving_add_right (volume : Measure Phys) d
  have hme := measurableEmbedding_addRight d
  have hpre : (fun x : Phys => x + d) ⁻¹' ball d ρ = ball (0 : Phys) ρ := by
    ext x
    simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  constructor
  · have := hmp.integrableOn_comp_preimage hme (f := G) (s := ball d ρ)
    rw [hpre] at this
    exact this
  · have := hmp.setIntegral_preimage_emb hme G (ball d ρ)
    rw [hpre] at this
    exact this

theorem plateauSmear_le_inv {ρ : ℝ} (hρ : 0 < ρ) (x : Phys) :
    plateauSmear ρ x ≤ (ρ ^ 3 * plateauBumpMass)⁻¹ := by
  have hκ : 0 ≤ (ρ ^ 3 * plateauBumpMass)⁻¹ :=
    inv_nonneg.2 (mul_pos (pow_pos hρ 3) plateauBumpMass_pos).le
  have hb : plateauBump (ρ⁻¹ • x) ≤ 1 := by
    unfold plateauBump
    exact Real.smoothTransition.le_one _
  unfold plateauSmear
  nlinarith [mul_le_mul_of_nonneg_left hb hκ]

/-- **The average of the form over a small ball.** For `r ≤ s` the integral of `𝔴_{c+x}[v]` over
`|x| < r` is at most a constant times `r² s 𝔴_y[v]`, if the integral over the ball of radius `4s`
is at most its volume times `𝔴_y[v]`, up to a constant. -/
theorem GroundCell.crossBall_core (E : GroundCell M l hl) {a K r s : ℝ} {c y : Phys}
    (hsep : ChartSeparated M c a) (hr : 0 < r) (hrs : r ≤ s) (hsa : 16 * s ≤ a / 24)
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v)
    (hnn : ∀ᵐ t : Phys, ‖t - c‖ < a / 24 → 0 ≤ E.shiftedForm c a K t v)
    (hgood : ∀ᵐ y₀ : Phys, (∀ p, crystalNucleus M p ≠ y₀) ∧
      ∀ (j : Fin 3 → Fin l) (s : M.Site),
        E.greenRep (greenProjection (Λ.supercell l hl) y₀ - nucleusCell M l hl j s) =
          E.cell.green (greenProjection (Λ.supercell l hl) y₀ - nucleusCell M l hl j s))
    (hB4 : IntegrableOn (fun x => E.shiftedForm c a K (c + x) v) (ball (0 : Phys) (4 * s)) ∧
      ∫ x in ball (0 : Phys) (4 * s), E.shiftedForm c a K (c + x) v ≤
        plateauBumpMass * (4 * s) ^ 3 * E.shiftedForm c a K y v) :
    IntegrableOn (fun x => E.shiftedForm c a K (c + x) v) (ball (0 : Phys) r) ∧
      ∫ x in ball (0 : Phys) r, E.shiftedForm c a K (c + x) v ≤
        128 * plateauBumpMass * r ^ 2 * s * E.shiftedForm c a K y v := by
  obtain ⟨y₀, hy₀ball, hnuc, hrep⟩ : ∃ y₀ ∈ ball c r, (∀ p, crystalNucleus M p ≠ y₀) ∧
      ∀ (j : Fin 3 → Fin l) (s : M.Site),
        E.greenRep (greenProjection (Λ.supercell l hl) y₀ - nucleusCell M l hl j s) =
          E.cell.green (greenProjection (Λ.supercell l hl) y₀ - nucleusCell M l hl j s) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (measure_ball_pos volume c hr).ne'
      (ae_restrict_of_ae hgood)
  have hy₀c : ‖y₀ - c‖ < r := by rwa [mem_ball, dist_eq_norm] at hy₀ball
  have hs : 0 < s := hr.trans_le hrs
  have ha : 0 < a := by linarith
  have hv₀ := spectatorFormDomain_of_tag E _ (greenProjection (Λ.supercell l hl) y₀) v hv
  set W : Phys → ℝ := fun t => E.shiftedForm c a K t v with hW
  set G : Phys → ℝ := fun u => W (y₀ + u) with hG
  set m := plateauBumpMass with hm
  have hm0 : 0 < m := plateauBumpMass_pos
  have hGnn : ∀ᵐ u : Phys, ‖u‖ < 6 * s → 0 ≤ G u := by
    filter_upwards [(measurePreserving_add_left (volume : Measure Phys) y₀).quasiMeasurePreserving.ae
      hnn] with u hu hu6
    refine hu ?_
    have e : y₀ + u - c = (y₀ - c) + u := by abel
    rw [e]
    have := norm_add_le (y₀ - c) u
    linarith
  have hInt : ∀ {t : ℝ}, 0 < t → t ≤ 2 * s →
      Integrable (fun u => plateauSmear t u * G u) := fun {t} ht hts =>
    (E.shiftedForm_average_eq hsep (plateauSmear_greenSmear ht) (by linarith) hnuc hrep hv₀).1
  have hAnn : ∀ {t : ℝ}, 0 < t → t ≤ 2 * s → 0 ≤ ∫ u, plateauSmear t u * G u := by
    intro t ht hts
    refine integral_nonneg_of_ae ?_
    filter_upwards [hGnn] with u hu
    by_cases h0 : plateauSmear t u = 0
    · simp [h0]
    · have hb := mem_ball_zero_iff.1 ((plateauSmear_greenSmear ht).support_ball h0)
      exact mul_nonneg ((plateauSmear_greenSmear ht).nonneg u) (hu (by linarith))
  have h3 := E.shiftedForm_scale_three (K := K) hsep hnuc hrep hv₀ (t₁ := r) (t₂ := s)
    (t₃ := 2 * s) hr hrs (by linarith) (by linarith)
  have hAr := hAnn hr (by linarith)
  have hAs := hAnn hs (by linarith)
  have hA2 := hAnn (by linarith : 0 < 2 * s) le_rfl
  set Ar := ∫ u, plateauSmear r u * G u with hArdef
  set As := ∫ u, plateauSmear s u * G u with hAsdef
  set A2 := ∫ u, plateauSmear (2 * s) u * G u with hA2def
  -- scale step: `r * Ar ≤ 2 s * As`
  have hscale : r * Ar ≤ 2 * s * As := by
    have h4 : r * Ar * s ≤ s * (2 * s - r) * As := by
      have : 0 ≤ 2 * s * A2 * (s - r) := mul_nonneg (mul_nonneg (by linarith) hA2) (by linarith)
      nlinarith [h3, this]
    have h5 : r * Ar ≤ (2 * s - r) * As := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon hs]
    nlinarith [mul_nonneg hr.le hAs]
  -- shift the chart balls
  set d : Phys := c - y₀ with hd
  have hd_lt : ‖d‖ < r := by rw [hd, norm_sub_rev]; exact hy₀c
  have hWG : ∀ x : Phys, E.shiftedForm c a K (c + x) v = G (x + d) := fun x => by
    simp only [hG, hW, hd]
    congr 1
    abel
  have hchart : ∀ ρ, (∫ x in ball (0 : Phys) ρ, E.shiftedForm c a K (c + x) v) =
      ∫ t in ball d ρ, G t := fun ρ => by
    rw [integral_congr_ae (ae_of_all _ fun x => hWG x)]
    exact (chart_shift (G := G) d ρ).2
  have hchartI : ∀ ρ, IntegrableOn (fun x => E.shiftedForm c a K (c + x) v) (ball (0 : Phys) ρ) ↔
      IntegrableOn G (ball d ρ) := fun ρ => by
    have : (fun x => E.shiftedForm c a K (c + x) v) = fun x => G (x + d) := funext hWG
    rw [this]
    exact (chart_shift (G := G) d ρ).1
  have hGint4 : IntegrableOn G (ball d (4 * s)) := (hchartI _).1 hB4.1
  have hGint_r : IntegrableOn G (ball d r) :=
    hGint4.mono_set (ball_subset_ball (by linarith))
  -- lower bound for `Ar`
  have hκr : 0 < r ^ 3 * m := mul_pos (pow_pos hr 3) hm0
  have hlow : ∫ t in ball d r, G t ≤ r ^ 3 * m * Ar := by
    have hball : ∀ t ∈ ball d r, plateauSmear r t = (r ^ 3 * m)⁻¹ := fun t ht => by
      refine plateauSmear_eq_on_ball hr ?_
      have h1 : ‖t - d‖ < r := by rwa [mem_ball, dist_eq_norm] at ht
      have h3 : ‖t‖ ≤ ‖t - d‖ + ‖d‖ := by
        have e : t = (t - d) + d := by abel
        calc ‖t‖ = ‖(t - d) + d‖ := by rw [← e]
          _ ≤ ‖t - d‖ + ‖d‖ := norm_add_le _ _
      linarith
    have heq : EqOn G (fun t => (r ^ 3 * m) * (plateauSmear r t * G t)) (ball d r) :=
      fun t ht => by
        simp only
        rw [hball t ht, ← mul_assoc, mul_inv_cancel₀ hκr.ne', one_mul]
    have hpos : 0 ≤ᵐ[volume] fun u => plateauSmear r u * G u := by
      filter_upwards [hGnn] with u hu
      by_cases h0 : plateauSmear r u = 0
      · simp [h0]
      · have hb := mem_ball_zero_iff.1 ((plateauSmear_greenSmear hr).support_ball h0)
        exact mul_nonneg ((plateauSmear_greenSmear hr).nonneg u) (hu (by linarith))
    rw [setIntegral_congr_fun measurableSet_ball heq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (hInt hr (by linarith)) hpos) hκr.le
  -- upper bound for `As`
  have hκs : 0 < s ^ 3 * m := mul_pos (pow_pos hs 3) hm0
  have hup : As ≤ (s ^ 3 * m)⁻¹ * ∫ t in ball d (4 * s), G t := by
    have hgi : Integrable ((ball d (4 * s)).indicator fun t => (s ^ 3 * m)⁻¹ * G t) :=
      IntegrableOn.integrable_indicator (hGint4.const_mul _) measurableSet_ball
    have hle : ∫ u, plateauSmear s u * G u ≤
        ∫ u, (ball d (4 * s)).indicator (fun t => (s ^ 3 * m)⁻¹ * G t) u := by
      refine integral_mono_of_nonneg ?_ hgi ?_
      · filter_upwards [hGnn] with u hu
        by_cases h0 : plateauSmear s u = 0
        · simp [h0]
        · have hb := mem_ball_zero_iff.1 ((plateauSmear_greenSmear hs).support_ball h0)
          exact mul_nonneg ((plateauSmear_greenSmear hs).nonneg u) (hu (by linarith))
      · filter_upwards [hGnn] with u hu
        by_cases hu4 : u ∈ ball d (4 * s)
        · rw [indicator_of_mem hu4]
          have h1 : ‖u - d‖ < 4 * s := by rwa [mem_ball, dist_eq_norm] at hu4
          have hu6 : ‖u‖ < 6 * s := by
            have := norm_add_le (u - d) d
            have e : u - d + d = u := by abel
            rw [e] at this
            linarith
          exact mul_le_mul_of_nonneg_right (plateauSmear_le_inv hs u) (hu hu6)
        · rw [indicator_of_notMem hu4]
          have h0 : plateauSmear s u = 0 := by
            by_contra h0
            apply hu4
            have hb := mem_ball_zero_iff.1 ((plateauSmear_greenSmear hs).support_ball h0)
            rw [mem_ball, dist_eq_norm]
            have := norm_sub_le u d
            linarith
          simp [h0]
    rw [integral_indicator measurableSet_ball, integral_const_mul] at hle
    exact hle
  -- assemble
  have hB := hB4.2
  rw [hchart] at hB
  refine ⟨(hchartI r).2 hGint_r, ?_⟩
  rw [hchart]
  have hInv : (s ^ 3 * m)⁻¹ * (m * (4 * s) ^ 3) = 64 := by
    field_simp
    ring
  calc ∫ t in ball d r, G t ≤ r ^ 3 * m * Ar := hlow
    _ ≤ r ^ 2 * m * (2 * s * As) := by nlinarith [hscale, mul_pos (pow_pos hr 2) hm0]
    _ ≤ r ^ 2 * m * (2 * s * ((s ^ 3 * m)⁻¹ * ∫ t in ball d (4 * s), G t)) := by
        gcongr
    _ ≤ r ^ 2 * m * (2 * s * ((s ^ 3 * m)⁻¹ * (m * (4 * s) ^ 3 * E.shiftedForm c a K y v))) := by
        gcongr
    _ = 128 * m * r ^ 2 * s * E.shiftedForm c a K y v := by
        have : (s ^ 3 * m)⁻¹ * (m * (4 * s) ^ 3 * E.shiftedForm c a K y v) =
          64 * E.shiftedForm c a K y v := by
          rw [← mul_assoc, hInv]
        rw [this]; ring

end Cell2

end ThermalCrystals.Ground
