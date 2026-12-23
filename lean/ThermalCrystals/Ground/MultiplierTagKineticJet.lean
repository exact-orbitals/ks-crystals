module

public import ThermalCrystals.Ground.MultiplierWeakGreen

/-! # Tag kinetic energy from two first-derivative graphs -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity
variable {n : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "X" => Euclid n
local notation "μ" => (volume : Measure X)
local notation "V" => Lp K 2 μ

/-- The kinetic energy of a compactly supported bounded localization. Here hⱼ is the masked original
first derivative, while dⱼ and d'ⱼ are the cutoff derivatives on the original column and on its jth
derivative. The double product rule and the operator trace then give localization, with its exact
factor ½. -/
theorem tagged_graph_kinetic_ims (p : ProductChartGraph n K K) (h : Fin n → ProductChartGraph n K K)
    (d d' : Fin n → V) (T : V)
    (hp : HasHilbertWeakGradientN (⇑p.1) (fun j => p.2 j))
    (hh : ∀ j, HasHilbertWeakGradientN (⇑(h j).1) (fun a => (h j).2 a))
    {B : Set X} (compact : IsCompact B) (support : ∀ᵐ x ∂μ, x ∉ B → p.1 x=0)
    (first : ∀ j, p.2 j = d j+(h j).1)
    (trace : (∑ j, (h j).2 j) = (∑ j, d' j)+(-2:ℂ) • T)
    (comm : ∀ j, (inner ℂ (d' j) p.1).re = (inner ℂ (h j).1 (d j)).re) :
    (inner ℂ p.1 T).re = (1/2:ℝ)*((∑ j, ‖p.2 j‖^2) - ∑ j, ‖d j‖^2) := by
  have byparts (j) := chart_integral_gradient_by_parts (h j).1 (h j).2 (hh j) p hp compact support j
  have green : (∑ j, (inner ℂ (h j).1 (p.2 j)).re) = -∑ j, (inner ℂ ((h j).2 j) p.1).re := by
    simp only [byparts,Complex.neg_re,Finset.sum_neg_distrib]
  have eq : (∑ j, (inner ℂ ((h j).2 j) p.1).re) =
      (∑ j, (inner ℂ (h j).1 (d j)).re) - 2*(inner ℂ p.1 T).re := by
    rw [←Complex.re_sum,←sum_inner,trace,inner_add_left,sum_inner,inner_smul_left,
      Complex.add_re,Complex.re_sum]
    simp only [comm,map_neg,map_ofNat,neg_mul,Complex.neg_re,Complex.mul_re,(show (2:ℂ).re = 2 by rfl),
      (show (2:ℂ).im = 0 by rfl),zero_mul,sub_zero]
    have symm : (inner ℂ T p.1).re = (inner ℂ p.1 T).re := @inner_re_symm ℂ _ _ _ _ T p.1
    rw [symm]
    ring
  have per (j) : (inner ℂ (h j).1 (p.2 j)).re+(inner ℂ (h j).1 (d j)).re =
      ‖p.2 j‖^2-‖d j‖^2 := by
    rw [first,inner_add_right,Complex.add_re,@norm_add_sq ℂ]
    have self : (inner ℂ (h j).1 (h j).1).re = ‖(h j).1‖^2 := @inner_self_eq_norm_sq ℂ _ _ _ _ _
    have symm : (inner ℂ (h j).1 (d j)).re = (inner ℂ (d j) (h j).1).re := @inner_re_symm ℂ _ _ _ _ _ _
    rw [self,symm]
    change _ = ‖d j‖^2+2*(inner ℂ (d j) (h j).1).re+‖(h j).1‖^2-‖d j‖^2
    ring
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => per j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at sum
  linarith

end ThermalCrystals.Ground.ColumnRegularity
