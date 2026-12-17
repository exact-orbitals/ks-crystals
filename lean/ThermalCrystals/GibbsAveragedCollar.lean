import ThermalCrystals.GibbsFieldComparison
import ThermalCrystals.GibbsFieldCollar

/-! # Translating the full Gibbs field intensity on a physical collar -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary

/-- The sum of the true translated collar expectations, normalized per
primitive cell, costs at most the fixed collar covering number times the
total physical field mass per cell. Every translation is applied to the
observation point before the field is squared. -/
theorem averaged_gibbs_field_collar (Λ : Lattice) {O : Set Phys} (hO : IsCompact O) :
    ∃ K : ℕ, ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (η : NeutralSmear) (a : Fin 3 → ℝ),
      let S := Λ.supercell l hl
      (∑ j : Fin 3 → Fin l, ∫ v in O, B.expectedFieldSquare η
        (toCell (a + toCoord S v) + toCell (fun i => ((j i : ℕ) : ℝ)/l))) / (l : ℝ)^3 ≤
        (K : ℝ) * ((∫ θ, B.expectedFieldSquare η θ ∂cellMeasure S) / (l : ℝ)^3) := by
  obtain ⟨K,hK⟩ := primitive_field_collar Λ hO
  refine ⟨K, fun M l hl β B η a => ?_⟩
  intro S
  obtain ⟨F,hpos,hF,hm⟩ := B.averaged_primitive_expectedFieldSquare η
  let b := l • toCell a
  let q (v : Phys) := toCell (a + toCoord S v)
  let f (j : Fin 3 → Fin l) (v : Phys) :=
    B.expectedFieldSquare η (q v + toCell (fun i => ((j i : ℕ) : ℝ)/l))
  have hq : Continuous q := by
    have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add red)
  have hi (j) : IntegrableOn (f j) O volume :=
    ((B.continuous_expectedFieldSquare η).comp (hq.add continuous_const)).continuousOn.integrableOn_compact hO
  have fold (v) : l • q v = Λ.lift id v + b := by
    have eqn := congrFun (primitive_lift_fold Λ l hl (id : Cell → Cell)) v
    change l • toCell (toCoord S v) = Λ.lift id v at eqn
    change l • (toCell a + toCell (toCoord S v)) = _
    rw [nsmul_add, eqn, add_comm]
  have rhs (v) : (∑ j, f j v) / (l : ℝ)^3 = F (Λ.lift id v + b) := by
    rw [← fold]
    exact (hF (q v)).symm
  have hf := F.continuous.integrable_of_hasCompactSupport (μ := μcell) (.of_compactSpace _)
  have cover := hK l hl F F.continuous.measurable hf hpos b
  rw [primitive_cover_integral Λ l hl hf] at cover
  have vol : Λ.vol*(∫ θ, F θ ∂μcell) = ∫ θ, F θ ∂cellMeasure Λ := by
    rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le, smul_eq_mul]
  have nz : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  change (∑ j, ∫ v in O, f j v) / (l : ℝ)^3 ≤ _
  rw [← integral_finsetSum _ (fun j _ => hi j), div_eq_mul_inv, ← integral_mul_const]
  calc
    _ = ∫ v in O, F (Λ.lift id v+b) := integral_congr_ae (ae_of_all _ fun v => rhs v)
    _ ≤ _ := cover.trans_eq (by
      rw [← hm, ← vol]
      field_simp)

/-- The same inequality in terms of precisely the unweighted lower
integrals on the right of the Hamiltonian count-shell estimate. -/
theorem averaged_ward_collar_energy (Λ : Lattice) {O : Set Phys} (hO : IsCompact O) :
    ∃ K : ℕ, ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (η : NeutralSmear) (a : Fin 3 → ℝ),
      let S := Λ.supercell l hl
      (∑ j : Fin 3 → Fin l, (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy O
        (fullSmearChart B η x (a + fun i => ((j i : ℕ) : ℝ)/l))) ∂B.configurationLaw).toReal) / (l : ℝ)^3 ≤
        (K : ℝ) * ((∫ θ, B.expectedFieldSquare η θ ∂cellMeasure S) / (l : ℝ)^3) := by
  obtain ⟨K,hK⟩ := averaged_gibbs_field_collar Λ hO
  refine ⟨K, fun M l hl β B η a => ?_⟩
  intro S
  convert hK M l hl β B η a using 2
  congr 1
  funext j
  let r := fun i => ((j i : ℕ) : ℝ)/l
  rw [B.collar_expectedFieldSquare η (a+r) hO, ENNReal.toReal_ofReal (by
    apply integral_nonneg
    intro v
    exact integral_nonneg fun x => sq_nonneg _)]
  apply integral_congr_ae
  filter_upwards with v
  apply congrArg (B.expectedFieldSquare η)
  change toCell (a+r+toCoord S v) = toCell (a+toCoord S v+r)
  rw [add_right_comm]

end ThermalCrystals.PhysicalBoundary
