import ThermalCrystals.Ground.GenericAngularAmbientSource
import ThermalCrystals.Ground.PhysicalUnrestrictedFrozenEquation

/-! # Real scalar testing of the complex physical tag equation -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem real_product_test_kinetic (w u : Fin 3 → P → H)
    (integ : ∀ i, Integrable (fun z => inner ℂ (w i z) (u i z)) μ) :
    (∀ i, Integrable (fun z => inner ℝ (w i z) (u i z)) μ) ∧
    ((2:ℂ)⁻¹*(∑ i : Fin 3, ∫ z, inner ℂ (w i z) (u i z))).re =
      (1/2:ℝ)*(∑ i : Fin 3, ∫ z, inner ℝ (w i z) (u i z)) := by
  refine ⟨fun i => (integ i).re,?_⟩
  rw [show (2:ℂ)⁻¹=((1/2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,Complex.re_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (integral_re (integ i)).symm

theorem physical_ofReal_test (φ : Phys → ℝ) (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) :
    let f := fun x => ((φ x:ℝ):ℂ)
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f=tsupport φ ∧
    ∀ x e, fderiv ℝ f x e=((fderiv ℝ φ x e:ℝ):ℂ) := by
  intro f
  have smooth := Complex.ofRealCLM.contDiff.comp sφ
  have supp : Function.support f=Function.support φ := by ext x; simp [f,Function.mem_support]
  have support : tsupport f=tsupport φ := congrArg closure supp
  have cf : HasCompactSupport f := by
    change IsCompact (tsupport f)
    rw [support]
    exact cφ
  refine ⟨smooth,cf,support,?_⟩
  intro x e
  have d := Complex.ofRealCLM.hasFDerivAt.comp x ((sφ.differentiable (by simp)) x).hasFDerivAt
  exact congrArg (fun L : Phys →L[ℝ] ℂ => L e) d.fderiv

end ThermalCrystals.Ground
