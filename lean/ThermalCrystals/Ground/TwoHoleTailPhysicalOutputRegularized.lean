import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputDensity
import ThermalCrystals.Ground.TwoHoleTailPhysicalStatementBare

/-! Convert a fixed statement-carrier read into the regularized
weighted payment. The two identities needed for the cancellation
hold in L² in y before choosing pointwise representatives. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

variable {K Q V : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup V]
    {Y : Set Phys} {mY : MeasurableSet Y} {k : ℕ} {a δ B C : ℝ}
    {A : AngularEnergyFibre (Lp K 2 μ) (supported Q mY) 3}

private theorem restore_on_flat {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (u : P) {t χ : ℝ} (pos : 0 < t) (flat : χ = 1) :
    u = t • ((χ * t⁻¹) • u) := by
  rw [flat, one_mul, smul_smul, mul_inv_cancel₀ pos.ne', one_smul]

private theorem output_restore_form (D : AngularEnergySection A k a δ) (hd : 0 < δ)
    {x : Phys} (flat : D.χ ‖x‖ = 1) :
    (D.formRep x).val = angularWeight a δ ‖x‖ • (physicalBareForm D x).val := by
  exact restore_on_flat (D.formRep x).val (angularWeight_pos a hd ‖x‖) flat

private theorem output_flat_scalar (t χ : ℝ) (flat : χ = 1) :
    ‖((t * χ : ℝ) : ℂ)‖^2 = t^2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, flat, mul_one]

/-- Evaluate a single scalar action before specializing to a chart. -/
private theorem output_smul_eval {𝕜 P : Type} [NormedField 𝕜]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    (c : 𝕜) (t : ℝ) (hc : ‖c‖^2 = t^2)
    (u v : Lp P 2 μ) (eq : u = c • v) :
    ∀ᵐ y ∂μ, ‖u y‖^2 = t^2 * ‖v y‖^2 := by
  subst u
  filter_upwards [Lp.coeFn_smul c v] with y hy
  have ev : (c • v : Lp P 2 μ) y = c • v y := hy
  have sq : ‖c • v y‖^2 = t^2 * ‖v y‖^2 := by rw [norm_smul, mul_pow, hc]
  exact (congrArg (fun p : P => ‖p‖^2) ev).trans sq

private theorem output_kinetic_on_flat (t χ : ℝ) (flat : χ = 1)
    (p q : Lp K 2 μ) (projected : p = q) :
    ∀ᵐ y ∂μ, ‖(((t * χ : ℝ) : ℂ) • p : Lp K 2 μ) y‖^2 = t^2 * ‖q y‖^2 := by
  subst p
  exact output_smul_eval ((t * χ : ℝ) : ℂ) t (output_flat_scalar t χ flat) _ q rfl

private theorem output_scalar_bound {p q f g : ℝ} (t r : ℝ)
    (kin : p = t^2 * f) (form : q = t^2 * g) {z : ℝ} (price : z ≤ B * g) :
    t^2 * (f / r^2 + z) ≤ p / r^2 + B * q := by
  rw [kin, form, mul_add, ← mul_div_assoc]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left price (sq_nonneg t)).trans_eq
    (mul_left_comm _ _ _))

theorem physical_output_regularized [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
    (D : AngularEnergySection A k a δ) (hd : 0 < δ) (hB : 0 ≤ B) (cap : D.energy ≤ C)
    (r s : ℝ) (flat : ∀ x ∈ ball (0:Phys) r, D.χ ‖x‖ = 1)
    (u : Phys × Phys → K) (v : Phys × Phys → V)
    (mu : MemLp u 2 ν) (mv : MemLp v 2 ν)
    (read : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ ball (0:Phys) r → y ∈ ball (0:Phys) s →
      u (x,y) = D.J (angularTail k D.u x) y ∧
      ‖v (x,y)‖^2 ≤ B * ‖(physicalBareForm D x).val y‖^2) :
    (∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) s, ENNReal.ofReal
      ((angularWeight a δ ‖z.1‖)^2 * (‖u z‖^2 / ‖z.1‖^2 + ‖v z‖^2)) ∂ν) ≤
      ENNReal.ofReal (max 1 B * C) := by
  have hu := mu.aestronglyMeasurable.norm.aemeasurable.pow_const (2:ℕ)
  have hv := mv.aestronglyMeasurable.norm.aemeasurable.pow_const (2:ℕ)
  have hn : Measurable (fun z : Phys × Phys => ‖z.1‖) := measurable_fst.norm
  have hw := ((weight_continuous a hd).measurable.comp hn).pow_const (2:ℕ)
  refine physical_output_density D hB cap r s _
    (hw.aemeasurable.mul ((hu.div (hn.pow_const (2:ℕ)).aemeasurable).add hv)) ?_
  filter_upwards [read, D.J.coeFn_compLp (angularTail k D.u)] with x hx hj
  by_cases inside : x ∈ ball (0:Phys) r
  · let t := angularWeight a δ ‖x‖
    let U := D.J (angularTail k D.u x)
    have projected : D.J.compLp (angularTail k D.u) x = U := hj
    have kin : ∀ᵐ y ∂μ, ‖D.weighted x y‖^2 = t^2 * ‖U y‖^2 :=
      output_kinetic_on_flat t (D.χ ‖x‖) (flat x inside)
        (D.J.compLp (angularTail k D.u) x) U projected
    have form : (D.formRep x).val = t • (physicalBareForm D x).val :=
      output_restore_form D hd (flat x inside)
    have readForm := output_smul_eval t t (by rw [Real.norm_eq_abs, sq_abs])
      (D.formRep x).val (physicalBareForm D x).val form
    filter_upwards [hx, kin, readForm] with y hy h₁ h₂ _hx inner
    obtain ⟨value, cost⟩ := hy inside inner
    change t^2 * (‖u (x,y)‖^2 / ‖x‖^2 + ‖v (x,y)‖^2) ≤
      ‖D.weighted x y‖^2 / ‖x‖^2 + B * ‖(D.formRep x).val y‖^2
    change u (x,y) = U y at value
    exact output_scalar_bound t ‖x‖
      (h₁.trans (congrArg (fun p : K => t^2 * ‖p‖^2) value.symm)) h₂ cost
  · exact ae_of_all _ fun _ h => (inside h).elim

end ThermalCrystals.Ground.ColumnEngine
