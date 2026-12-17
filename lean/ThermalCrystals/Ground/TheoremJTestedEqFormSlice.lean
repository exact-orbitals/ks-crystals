import ThermalCrystals.Ground.TheoremJInstanceVolume
import ThermalCrystals.Ground.TwoHoleLiftStatements

/-! # The tested frozen form commutes with the angular projection

Fix a norming Hilbert realization `Q` of the two-hole form domain, a test `Θ = Q.evaluation θ`
and a receiver displacement `y`. On the form domain, `w ↦ q_{(0,y)}[Θ, Q.evaluation w]` is a
continuous linear functional of `w`: it is `⟨θ, w⟩ − C ⟨Θ, ev w⟩ + ⟨t, ev w⟩` with the multiplier
test `t = (u_R(y; ·) + p(0, y)) Θ`. The smooth mask and the evaluation are continuous linear maps,
so they commute with the angular coefficient on a sphere. Hence the tested form of the masked
harmonic coefficient `a_d^a(r, y)` is the harmonic coefficient of the tested form of the masked
chart column.

* `exists_multiplier_vector`: a real multiplier bounded on the support of `Θ` acts on `Θ` as a
  vector, with the norm bound.
* `GroundCell.exists_receiverTest`: the receiver multiplier test `t`.
* `GroundCell.exists_testedPair_functional`: the tested form as a continuous linear functional.
* `angCoeff_comm_masked_form`: the generic slice identity.
* `GroundCell.testedPair_harmonicCoeff`: the slice identity (4b) at one radius and receiver
  displacement.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- **Multiplier vectors.** A measurable real multiplier bounded by `B` on the support of `Θ`
acts on `Θ` as a vector of norm at most `max B 0 ‖Θ‖`. -/
theorem exists_multiplier_vector {S : Lattice} {n : ℕ} (a : ColumnIndex' n → ℝ)
    (ha : Measurable a) (Θ : ColumnSpace' S n) {B : ℝ}
    (hB : ∀ᵐ p ∂columnMeasure' S n, Θ p ≠ 0 → |a p| ≤ B) :
    ∃ t : ColumnSpace' S n, ‖t‖ ≤ max B 0 * ‖Θ‖ ∧
      t =ᵐ[columnMeasure' S n] fun p => (a p : ℂ) * Θ p := by
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  let m : ColumnIndex' n → ℝ := fun p => clampAbs B' (a p)
  have hm : Measurable m := measurable_const.max (measurable_const.min ha)
  have hmB : ∀ p, |m p| ≤ B' := fun p => abs_clampAbs_le hB' _
  refine ⟨spectatorMul' S n m Θ, ?_, ?_⟩
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [spectatorMul'_coe hm hmB Θ] with p hp
    rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hmB p) (norm_nonneg _)
  · filter_upwards [spectatorMul'_coe hm hmB Θ, hB] with p hp hb
    rw [hp]
    by_cases h0 : Θ p = 0
    · rw [h0, mul_zero, mul_zero]
    · have e : m p = a p := clampAbs_of_abs_le ((hb h0).trans (le_max_left _ _))
      rw [e]

/-- **Generic slice identity.** Let `q` be a functional on `K` that is homogeneous in its
argument and continuous linear on the range of `I`. If `I (W(rω)) = J₀ (F(rω))` for almost every
direction `ω` and both sphere slices are integrable, then `q ∘ J₀` commutes with the angular
coefficient on the sphere of radius `r`, and with a real factor `s`. -/
theorem angCoeff_comm_masked_form {K Car : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup Car] [InnerProductSpace ℂ Car] [CompleteSpace Car]
    (J₀ : K →L[ℂ] K) (I : Car →L[ℂ] K) (q : K → ℂ) (hq : ∀ (b : ℂ) (v : K), q (b • v) = b * q v)
    (L : Car →L[ℂ] ℂ) (hL : ∀ w, q (I w) = L w) (F : Phys → K) (W : Phys → Car) (k : SphIdx)
    (r s : ℝ) (hF : Integrable (fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys))) sphMeasure)
    (hWi : Integrable (fun ω : sphere (0 : Phys) 1 => W (r • (ω : Phys))) sphMeasure)
    (hW : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, I (W (r • (ω : Phys))) = J₀ (F (r • (ω : Phys)))) :
    q (J₀ (s • angCoeff k F r)) = s • angCoeff k (fun x => q (J₀ (F x))) r := by
  have hreal (b : ℝ) (v : K) : q (b • v) = b • q v := by
    rw [← Complex.coe_smul, hq, Complex.real_smul]
  have h1 : J₀ (angCoeff k F r) = I (∫ ω : sphere (0 : Phys) 1, Yk k ω • W (r • (ω : Phys))
      ∂sphMeasure) := by
    unfold angCoeff
    rw [← J₀.integral_comp_comm (integrable_Yk_smul _ hF),
      ← I.integral_comp_comm (integrable_Yk_smul _ hWi)]
    refine integral_congr_ae ?_
    filter_upwards [hW] with ω hω
    rw [J₀.map_smul_of_tower, I.map_smul_of_tower, hω]
  rw [J₀.map_smul_of_tower, hreal, h1, hL, ← L.integral_comp_comm (integrable_Yk_smul _ hWi)]
  unfold angCoeff
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hW] with ω hω
  rw [L.map_smul_of_tower, ← hL, hω]

/-! ## From the chart to sphere slices -/

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- **The receiver multiplier test** `t = (u_R(y; ·) + p(0, y)) Θ`, when `u_R(y; ·)` is bounded by
`Bd` on the support of `Θ`. -/
theorem exists_receiverTest (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (y : Phys)
    (Θ : ColumnSpace' (Λ.supercell l hl) n) {Bd : ℝ}
    (hB : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) n, Θ p ≠ 0 →
      |twoHoleOneTagIncrement M l hl g R y p.2.2.2| ≤ Bd) :
    ∃ t : ColumnSpace' (Λ.supercell l hl) n,
      ‖t‖ ≤ (max Bd 0 + |twoHoleSelectedPairIncrement g c R 0 y|) * ‖Θ‖ ∧
      t =ᵐ[columnMeasure' (Λ.supercell l hl) n] fun p =>
        ((twoHoleOneTagIncrement M l hl g R y p.2.2.2 + twoHoleSelectedPairIncrement g c R 0 y : ℝ)
          : ℂ) * Θ p := by
  set s := twoHoleSelectedPairIncrement g c R 0 y
  have hq : Measurable (fun p : ColumnIndex' n => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have ha : Measurable fun p : ColumnIndex' n => twoHoleOneTagIncrement M l hl g R y p.2.2.2 + s :=
    ((Γ.measurable_oneTagIncrement hN g c R y).comp hq).add_const _
  obtain ⟨t, htn, ht⟩ := exists_multiplier_vector _ ha Θ (B := max Bd 0 + |s|) (by
    filter_upwards [hB] with p hp hne
    exact (abs_add_le _ _).trans (add_le_add ((hp hne).trans (le_max_left _ _)) le_rfl))
  refine ⟨t, htn.trans_eq ?_, ht⟩
  rw [max_eq_left (add_nonneg (le_max_right _ _) (abs_nonneg _))]

/-- **The tested form pair as a functional.** For `Θ = ev θ` and a receiver displacement `y` at
which `u_R(y; ·)` is bounded on the support of `Θ`, `w ↦ q_{(0,y)}[Θ, ev w]` is a continuous
linear functional on the carrier. -/
theorem exists_testedPair_functional {hN : M.q * l ^ 3 = n + 2}
    {g g' : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Cell} {δ C : ℝ}
    (hcR : R - c ≠ 0) (hδ : 0 < δ) (Q : Γ.NormingExteriorForm hN g' c R δ C) (θ : Q.Carrier)
    (y : Phys) {Bd : ℝ}
    (hB : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) n, Q.evaluation θ p ≠ 0 →
      |twoHoleOneTagIncrement M l hl g R y p.2.2.2| ≤ Bd) :
    ∃ L : Q.Carrier →L[ℂ] ℂ, ∀ w : Q.Carrier,
      Γ.twoHoleRegularFormPair hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R)
        0 y (Q.evaluation θ) (Q.evaluation w) = L w := by
  obtain ⟨t, -, ht⟩ := Γ.exists_receiverTest hN g c R y (Q.evaluation θ) hB
  refine ⟨innerSL ℂ θ - (C : ℂ) • (innerSL ℂ (Q.evaluation θ)).comp Q.evaluation +
    (innerSL ℂ t).comp Q.evaluation, fun w => ?_⟩
  have h := Γ.testedPair_eq hcR hδ Q θ w 1 y hB t ht
  rw [Complex.ofReal_one, one_smul, one_mul] at h
  rw [h]
  simp

/-- **The slice identity (4b).** Let `W` be a carrier field whose evaluation is the masked chart
column `J₀ F(rω, y)` for almost every direction `ω`, with both `ω ↦ F(rω, y)` and
`ω ↦ W(rω, y)` integrable on the unit sphere. If `u_R(y; ·)` is bounded on the support of
`Θ = ev θ`, then the tested form of the masked harmonic coefficient is the harmonic coefficient of
the tested form of the masked chart column:
`q_{(0,y)}[Θ, J₀ a_d^a(r, y)] = r^{−d} [q_{(0,y)}[Θ, J₀ F(·, y)]]_d^a(r)`. -/
theorem testedPair_harmonicCoeff (hN : 2 ≤ M.q * l ^ 3)
    {hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
    {g g' : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} (c R : Phys) {δJ C : ℝ}
    (hcR : cellPoint (Λ.supercell l hl) R - cellPoint (Λ.supercell l hl) c ≠ 0) (hδ : 0 < δJ)
    (Q : Γ.NormingExteriorForm hN' g' (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) δJ C) (θ : Q.Carrier)
    (W : Phys × Phys → Q.Carrier) (d : ℕ) (a : Fin (2 * d + 1)) (r : ℝ) (y : Phys)
    (hF : Integrable (fun ω : sphere (0 : Phys) 1 =>
      Γ.twoHoleChartColumn hN c R (r • (ω : Phys), y)) sphMeasure)
    (hWi : Integrable (fun ω : sphere (0 : Phys) 1 => W (r • (ω : Phys), y)) sphMeasure)
    (hW : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      Q.evaluation (W (r • (ω : Phys), y)) =
        twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) δJ (Γ.twoHoleChartColumn hN c R (r • (ω : Phys), y)))
    {Bd : ℝ}
    (hB : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2), Q.evaluation θ p ≠ 0 →
      |twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) R) y p.2.2.2| ≤ Bd) :
    Γ.twoHoleRegularFormPair hN' g (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
        (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
        (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) 0 y (Q.evaluation θ)
        (twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) δJ (Γ.twoHoleHarmonicCoeff hN c R d a r y)) =
      (r⁻¹ ^ d) • angCoeff ⟨d, a⟩ (fun x =>
        Γ.twoHoleRegularFormPair hN' g (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
          (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) 0 y (Q.evaluation θ)
          (twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) δJ (Γ.twoHoleChartColumn hN c R (x, y)))) r := by
  obtain ⟨L, hL⟩ := Γ.exists_testedPair_functional hcR hδ Q θ y hB
  exact angCoeff_comm_masked_form _ Q.evaluation _ (fun b v => Γ.regularFormPair_smul_right hN' g
    _ _ _ _ 0 y _ v b) L hL (fun x => Γ.twoHoleChartColumn hN c R (x, y)) (fun x => W (x, y))
    ⟨d, a⟩ r (r⁻¹ ^ d) hF hWi hW

end GroundCell
end ThermalCrystals.Ground
