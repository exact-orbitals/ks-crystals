module

public import ThermalCrystals.Ground.AngularSections

/-! # The four energy terms for a localized angular tail -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

/-- Coefficient fibre for the other tag and the spectator form. In the two-tag chart,
`H` contains the `L²_y` variable; the transverse derivative graphs are the weak y gradients.
One-tag uses no transverse directions. -/
structure AngularEnergyFibre (H Q : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (ny : ℕ) where
  embed : Q →L[ℂ] H
  derivativeGraph : Fin ny → Submodule ℂ (H × H)

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ}

/-- A fixed regularized weighted sector of the original x-column and its weak
derivatives and form-domain representative. The multiplier `J` includes the spectator
weight and the y mask. `χ` is the x-radial cutoff. -/
structure AngularEnergySection (A : AngularEnergyFibre H Q ny) (k : ℕ) (a δ : ℝ) where
  u : Lp H 2 (volume : Measure Phys)
  J : H →L[ℂ] H
  χ : ℝ → ℝ
  dx : Fin 3 → Phys → H
  dy : Fin ny → Phys → H
  formRep : Phys → Q
  bare_mem : MemLp (localizedTail k u J χ) 2 (volume : Measure Phys)
  weighted_mem : MemLp (localizedTail k u J (fun r => angularWeight a δ r*χ r)) 2 (volume : Measure Phys)
  dx_mem : ∀ i, MemLp (dx i) 2 (volume : Measure Phys)
  dy_mem : ∀ i, MemLp (dy i) 2 (volume : Measure Phys)
  form_mem : MemLp formRep 2 (volume : Measure Phys)
  dx_weak : HasHilbertWeakGradient (localizedTail k u J (fun r => angularWeight a δ r*χ r)) dx
  dy_weak : ∀ i, ∀ᵐ x ∂(volume : Measure Phys),
    (localizedTail k u J (fun r => angularWeight a δ r*χ r) x, dy i x) ∈ A.derivativeGraph i
  form_coe : ∀ᵐ x ∂(volume : Measure Phys), A.embed (formRep x) = localizedTail k u J (fun r => angularWeight a δ r*χ r) x

namespace AngularEnergySection
variable {A : AngularEnergyFibre H Q ny} {k : ℕ} {a δ : ℝ} (D : AngularEnergySection A k a δ)

/-- Unregularized local vector `JWχ E_k u`. -/
def bare := localizedTail k D.u D.J D.χ
/-- The same vector after radial weighting. -/
def weighted := localizedTail k D.u D.J (fun r => angularWeight a δ r*D.χ r)

/-- The squared norm of the gradient in the first tag variable. -/
def xEnergy : ℝ := ∫ x, ∑ j, ‖D.dx j x‖^2
/-- The squared norm weighted with the inverse square of the first tag radius. -/
def invEnergy : ℝ := ∫ x : Phys, ‖D.weighted x‖^2 / ‖x‖^2
/-- The squared norm of the gradient in the second tag variable. -/
def yEnergy : ℝ := ∫ x, ∑ j, ‖D.dy j x‖^2
/-- The integrated squared form norm. -/
def formEnergy : ℝ := ∫ x, ‖D.formRep x‖^2
/-- The integrated squared norm of the weighted column. -/
def mass : ℝ := ∫ x, ‖D.weighted x‖^2
/-- The bare local mass integrated over the full outer radius set. -/
def outerMass (ρ : ℝ) : ℝ := ∫ x : Phys in {x | ρ ≤ ‖x‖}, ‖D.bare x‖^2
/-- The regularized angular energy, including all four terms. -/
def energy : ℝ := D.xEnergy+D.invEnergy+D.yEnergy+D.formEnergy

theorem weighted_eq (x : Phys) : D.weighted x = angularWeight a δ ‖x‖ • D.bare x := by
  simp only [weighted,bare,localizedTail,Complex.ofReal_mul,mul_smul,Complex.coe_smul]

theorem hardy [TopologicalSpace.SeparableSpace H] :
    ((k:ℝ)+1/2)^2 * D.invEnergy ≤ D.xEnergy := by
  have h := (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).2
  change D.invEnergy ≤ _ * D.xEnergy at h
  have hpos : 0 < (k:ℝ)+1/2 := by positivity
  rw [inv_pow, ←div_eq_inv_mul] at h
  have h' := (le_div_iff₀ (sq_pos_of_pos hpos)).mp h
  simpa [mul_comm] using h'

/-- The weighted mass is bounded by the inverse-radius energy in the inner ball and the unweighted
mass outside it. -/
theorem mass_split [TopologicalSpace.SeparableSpace H] (ha : 0 ≤ a) (hδ : 0 < δ) {ρ : ℝ} (hρ : 0 < ρ) :
    D.mass ≤ ρ^2*D.invEnergy+ρ^(-2*a)*D.outerMass ρ := by
  have hn (x : Phys) : ‖D.weighted x‖^2 = (angularWeight a δ ‖x‖)^2 * ‖D.bare x‖^2 := by
    rw [D.weighted_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (angularWeight_pos a hδ _),mul_pow]
  have h := angularWeight_mass_split (volume : Measure Phys) continuous_norm.measurable
    ((volume.ae_ne 0).mono fun x hx => norm_pos_iff.mpr hx) D.bare ha hδ hρ
  simp_rw [←hn] at h
  have hm := (memLp_two_iff_integrable_sq_norm D.weighted_mem.aestronglyMeasurable).mp D.weighted_mem
  have hb := (memLp_two_iff_integrable_sq_norm D.bare_mem.aestronglyMeasurable).mp D.bare_mem
  have hi := (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).1
  change Integrable (fun x : Phys => ‖D.weighted x‖^2/‖x‖^2) at hi
  change Integrable (fun x : Phys => ‖D.weighted x‖^2) at hm
  change Integrable (fun x : Phys => ‖D.bare x‖^2) at hb
  rw [←ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun _ => sq_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)),
    ←ofReal_integral_eq_lintegral_ofReal hb.integrableOn (ae_of_all _ fun _ => sq_nonneg _)] at h
  have hp : 0 ≤ D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have ho : 0 ≤ D.outerMass ρ := integral_nonneg fun _ => sq_nonneg _
  change ENNReal.ofReal D.mass ≤ ENNReal.ofReal (ρ^2)*ENNReal.ofReal D.invEnergy+
    ENNReal.ofReal (ρ^(-2*a))*ENNReal.ofReal (D.outerMass ρ) at h
  rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _),
    ←ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hp) (mul_nonneg (Real.rpow_nonneg hρ.le _) ho)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (sq_nonneg _) hp) (mul_nonneg (Real.rpow_nonneg hρ.le _) ho))).mp h

end AngularEnergySection
end ThermalCrystals.Ground.ColumnRegularity
