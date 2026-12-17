import ThermalCrystals.Ground.ColdCountCalibratedWindow
import ThermalCrystals.SharedCountCalibratedCoulomb

/-! # Configuration laws and the core gain of individual gated eigenstates -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate BlobBudget GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Probability density of a single normalized eigenket, before gating. -/
def levelLaw (B : GibbsCell M β l hl) (k : ℕ) : Measure (SectorConfig (M.q*l^3)) :=
  (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)).withDensity
    fun x => ENNReal.ofReal (‖B.ψ k x‖^2)

instance levelLaw_probability (B : GibbsCell M β l hl) (k : ℕ) : IsProbabilityMeasure (levelLaw B k) := by
  constructor
  rw [levelLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (L2_integrable_norm_sq (B.ψ k)) (ae_of_all _ fun _ => sq_nonneg _),
    L2_integral_norm_sq, B.ortho.norm_eq_one k]
  norm_num

theorem levelLaw_ac (B : GibbsCell M β l hl) (k : ℕ) :
    levelLaw B k ≪ fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) :=
  withDensity_absolutelyContinuous _ _

theorem levelLaw_ac_canonical (B : GibbsCell M β l hl) (k : ℕ) :
    levelLaw B k ≪ B.configurationLaw := by
  apply Measure.absolutelyContinuous_sum_right k
  exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr (canonicalGibbs_pos B.levels k)).ne'

theorem levelLaw_integrable (B : GibbsCell M β l hl) (k : ℕ)
    {f : SectorConfig (M.q*l^3) → ℝ} (hi : Integrable f B.configurationLaw) :
    Integrable f (levelLaw B k) := by
  apply (integrable_smul_measure (ENNReal.ofReal_pos.mpr (canonicalGibbs_pos B.levels k)).ne'
    ENNReal.ofReal_ne_top).mp
  exact hi.mono_measure (Measure.le_sum (fun j => ENNReal.ofReal (canonicalGibbs B.levels j) • levelLaw B j) k)

theorem levelLaw_integral (B : GibbsCell M β l hl) (k : ℕ) (f : SectorConfig (M.q*l^3) → ℝ) :
    (∫ x, f x ∂levelLaw B k) = ∫ x, ‖B.ψ k x‖^2 * f x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
  have hm : Measurable fun x => ENNReal.ofReal (‖B.ψ k x‖^2) :=
    ENNReal.measurable_ofReal.comp (((Lp.stronglyMeasurable (B.ψ k)).measurable.norm).pow_const 2)
  rw [levelLaw, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

variable {W : ℝ} {d : CalibratedData W}

theorem levelLaw_gate_mass (w : CalibratedWindow d M β) (k : ℕ) :
    (∫ x, (w.D.gate x)^2 ∂levelLaw w.D.B k) = ‖w.D.level k‖^2 := by
  rw [levelLaw_integral, ← L2_integral_norm_sq]
  have hrep : ⇑(w.D.level k) =ᵐ[fermionConfigMeasure w.D.S w.D.N] fun x => (w.D.gate x : ℂ) * w.D.B.ψ k x := by
    unfold CountWindow.level GibbsCell.radialGatedKet
    exact MemLp.coeFn_toLp _
  exact integral_congr_ae (hrep.mono fun x hx => by
    dsimp only at hx ⊢
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm])

theorem levelLaw_even_coulomb (w : CalibratedWindow d M β) (k : ℕ) :
    (∫ x, w.trial.coulomb x ∂levelLaw w.D.B k) =
    ∫ x, blobCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq) (w.D.inside x)
      (w.trial.profile x) x * ‖w.D.level k x‖^2 ∂fermionConfigMeasure w.D.S w.D.N := by
  rw [levelLaw_integral]
  have hrep : ⇑(w.D.level k) =ᵐ[fermionConfigMeasure w.D.S w.D.N] fun x => (w.D.gate x : ℂ) * w.D.B.ψ k x := by
    unfold CountWindow.level GibbsCell.radialGatedKet
    exact MemLp.coeFn_toLp _
  apply integral_congr_ae
  filter_upwards [hrep, w.blobCoulombChange_even_ae_eq.2.1] with x hx hΔ
  rw [← hΔ, hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

namespace GroundCountGate
variable {z : Phys} {A r K : ℝ}
variable (G : GroundCountGate (Λ.supercell l hl) (M.q*l^3) z W r K (A*K)) (Γ : GroundCell M l hl)
  (hA : 0 < A) (hK : 4 ≤ K)

/-- The volume core comparison and the deterministic small-count leakage
bound apply under each normalized eigenstate law. -/
theorem Calibration.level_core_gain (cal : G.Calibration Γ hA hK d) (k : ℕ) :
    ENNReal.ofReal ((K^2/(256*r))*((∫ x, (G.f x)^2 ∂levelLaw Γ.cell k) - (G.countWindow Γ hA hK).leak)) ≤
      ∫⁻ x, ENNReal.ofReal ((G.f x)^2 * corePairReadout (Λ.supercell l hl) Γ.cell.green
        (d.ζ r G.hr) ((G.countWindow Γ hA hK).core x) x) ∂levelLaw Γ.cell k := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let ν := levelLaw Γ.cell k
  let a := K^2/(256*r)
  let E := {x : SectorConfig N | taggedCount (radialCoreBall S z (2*r)) x ≤ K/2}
  let w := fun x => (G.f x)^2
  have hr := G.hr
  have apos : 0 ≤ a := by dsimp only [a]; positivity
  have mE : MeasurableSet E := measurableSet_le
    (measurable_taggedCount (measurableSet_radialCoreBall S z (2*r))) measurable_const
  have iw : Integrable w ν := (G.f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have low : (∫ x in E, w x ∂ν) ≤ Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ)) :=
    G.low_count_mass ν hK
  have split := integral_add_compl mE iw
  let h := Eᶜ.indicator (fun x => a*w x)
  have ih : Integrable h ν := (iw.const_mul a).indicator mE.compl
  have hm : a*((∫ x,w x ∂ν)-Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))) ≤ ∫ x,h x ∂ν := by
    rw [show (∫ x,h x ∂ν)=a*∫ x in Eᶜ,w x ∂ν by
      dsimp only [h]; rw [integral_indicator mE.compl,integral_const_mul]]
    apply mul_le_mul_of_nonneg_left _ apos
    linarith
  calc
    _ ≤ ENNReal.ofReal (∫ x,h x ∂ν) := ENNReal.ofReal_le_ofReal hm
    _ = ∫⁻ x, ENNReal.ofReal (h x) ∂ν := ofReal_integral_eq_lintegral_ofReal ih (ae_of_all _ fun x =>
      indicator_nonneg (fun y _ => mul_nonneg apos (sq_nonneg _)) x)
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [(levelLaw_ac Γ.cell k).ae_le cal.core_volume] with x hx
      apply ENNReal.ofReal_le_ofReal
      by_cases low : x ∈ E
      · rw [show h x=0 from indicator_of_notMem (by simpa using low) _]
        exact mul_nonneg (sq_nonneg _) hx.1
      · rw [show h x=a*w x from indicator_of_mem low _]
        exact (mul_le_mul_of_nonneg_right (hx.2 (lt_of_not_ge low)) (sq_nonneg (G.f x))).trans_eq (mul_comm _ _)

end GroundCountGate
end ThermalCrystals.Ground
