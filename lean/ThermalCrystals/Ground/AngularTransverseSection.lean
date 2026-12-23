module

public import ThermalCrystals.Ground.AngularDriftTest

/-! # Transverse derivatives of the angular energy section -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H F Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {n k : ℕ} {A : AngularEnergyFibre H Q n} {a δ : ℝ}
local notation "μ" => (volume : Measure Phys)

/-- The transverse cutoff cost uses the derivatives of the once-applied y mask. -/
def angularTransverseCost (p : Phys → H) (g : ℝ → ℝ) (D : Fin n → H →L[ℂ] H) : ℝ :=
  ∑ j, ∫ x : Phys, ‖g ‖x‖ • D j (p x)‖^2

/-- The entire original transverse kinetic energy against the squared test, summed
over the physical transverse derivatives. Single-valuedness of those derivatives
identifies their computed values with the section's given energy graph. -/
theorem AngularEnergySection.original_y_test (D : AngularEnergySection A k a δ)
    (E : F →L[ℂ] H) (dy : Fin n → F →L[ℂ] H) (B : F →L[ℂ] F) (J' : Fin n → H →L[ℂ] H)
    (leibniz : ∀ i f, dy i (B f)=D.J.adjoint (D.J (dy i f))+(2:ℝ) • D.J.adjoint (J' i (E f)))
    (once : ∀ i f, (D.J (E f),D.J (dy i f)+J' i (E f)) ∈ A.derivativeGraph i)
    (unique : ∀ i (h : H), (0,h)∈A.derivativeGraph i → h=0)
    (u w : Lp F 2 μ) (rep : E.compLp u=D.u)
    (hg : MemLp (fun x : Phys => angularWeight a δ ‖x‖*D.χ ‖x‖) ∞ μ)
    (test : ⇑w =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • B (angularTail k u x)) :
    let g := fun r => angularWeight a δ r * D.χ r
    let v := angularTail k u
    (∀ i, D.dy i =ᵐ[μ] fun x => g ‖x‖ • (D.J (dy i (v x)) + J' i (E (v x)))) ∧
      (∑ i, (inner ℂ ((dy i).compLp w) ((dy i).compLp u)).re)/2 =
        D.yEnergy/2 - angularTransverseCost (fun x => E (v x)) g J'/2 := by
  intro g v
  have val : D.weighted =ᵐ[μ] fun x => g ‖x‖ • D.J (E (v x)) := by
    unfold AngularEnergySection.weighted localizedTail
    rw [←rep,angularTail_compLp_between]
    filter_upwards [D.J.coeFn_compLp (E.compLp v),E.coeFn_compLp v] with x hj he
    change (g ‖x‖ : ℂ) • D.J.compLp (E.compLp v) x=_
    rw [hj,he,Complex.coe_smul]
  have ident (i : Fin n) : D.dy i =ᵐ[μ] fun x => g ‖x‖ • (D.J (dy i (v x))+J' i (E (v x))) := by
    filter_upwards [D.dy_weak i,val] with x original hx
    change (D.weighted x,D.dy i x) ∈ _ at original
    rw [hx] at original
    have h := (A.derivativeGraph i).smul_mem (g ‖x‖ : ℂ) (once i (v x))
    simp only [Prod.smul_mk,Complex.coe_smul] at h
    have sub := (A.derivativeGraph i).sub_mem original h
    simp only [Prod.mk_sub_mk,sub_self] at sub
    exact sub_eq_zero.mp (unique i _ sub)
  refine ⟨ident,?_⟩
  have pair (i : Fin n) := angularChart_transverse_test k u w g hg E (dy i) B D.J (J' i) (leibniz i) test
  change _ = (∫ x : Phys, ∑ i, ‖D.dy i x‖^2)/2 - (∑ j, ∫ x : Phys, ‖g ‖x‖ • J' j (E (v x))‖^2)/2
  rw [integral_finsetSum _ (fun i _ => (memLp_two_iff_integrable_sq_norm (D.dy_mem i).aestronglyMeasurable).mp (D.dy_mem i))]
  rw [←sub_div,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pair i]
  congr 1
  exact integral_congr_ae ((ident i).symm.mono fun x e => congrArg (fun v : H => ‖v‖^2) e)

end ThermalCrystals.Ground.ColumnRegularity
