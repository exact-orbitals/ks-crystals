import ThermalCrystals.SharedWardW3Base
import ThermalCrystals.SharedWardFoldedCurrentBound
import ThermalCrystals.SharedWardDirectionalGraph
import ThermalCrystals.QuotientProducts

/-! Strongly measurable folded products represent the physical stress and
its distributional divergence on every primitive Fourier character. -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.SharedWard
variable {N l : ℕ} (L : Lattice) (hl : 1≤l)
local notation "S" => L.supercell l hl
local notation "H" => SpaceSpinL2 S N
local notation "Mode" => Fin 3 → ℤ

theorem tagRealProduct_integrable (i : Fin N) (u v : H) : Integrable (tagRealProduct L hl i u v) μcell :=
  let h (w : H) := (tagSquareLaw_data L hl i w).2.2.1
  (((h (u+v)).sub (h u)).sub (h v)).div_const 2

/-- The real product on the primitive cell has the two symmetric cross
matrix elements of the original many-body columns. -/
theorem tag_real_product_mode (i : Fin N) (u v : H) (k : Mode) :
    coeff (fun x => (tagRealProduct L hl i u v x:ℂ)) (-k) = (1/2:ℂ)*
      (tagCross S i (l • k) u v + tagCross S i (l • k) v u) := by
  let D := tagSquareDensity L hl i
  let χ := UnitAddTorus.mFourier k
  let f (w : H) (x : Cell) := χ x * (D w x:ℂ)
  have hi (w : H) : Integrable (f w) μcell := (tagSquareLaw_data L hl i w).2.2.1.ofReal.bdd_mul
    χ.continuous.aestronglyMeasurable (ae_of_all _ fun x => (norm_mFourier_apply _ x).le)
  have integ (w : H) : (∫ x, f w x ∂μcell) = tagCross S i (l • k) w w := by
    simpa only [f,χ,D,coeff,neg_neg] using ((tagSquareLaw_data L hl i w).2.2.2 k).symm
  have split : tagModeKet S i (-(l • k)) (u+v) = tagModeKet S i (-(l • k)) u + tagModeKet S i (-(l • k)) v := by
    apply Lp.ext
    filter_upwards [tagModeKet_ae S i (-(l • k)) (u+v), Lp.coeFn_add u v,
      Lp.coeFn_add (tagModeKet S i (-(l • k)) u) (tagModeKet S i (-(l • k)) v),
      tagModeKet_ae S i (-(l • k)) u,tagModeKet_ae S i (-(l • k)) v] with x hs ha add hx hy
    simp only [hs,ha,add,Pi.add_apply,hx,hy,mul_add]
  have eqn x : χ x*(tagRealProduct L hl i u v x:ℂ) = (1/2:ℂ)*(f (u+v) x-f u x-f v x) := by
    simp only [tagRealProduct,D,f,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  unfold coeff
  simp only [neg_neg,← show χ = UnitAddTorus.mFourier k from rfl,eqn]
  have idiff : Integrable (fun x => f (u+v) x - f u x) μcell := (hi (u+v)).sub (hi u)
  rw [integral_const_mul,integral_sub idiff (hi v),integral_sub (hi (u+v)) (hi u)]
  simp only [integ,tagCross,split,inner_add_left,inner_add_right]
  ring

/-- Differentiating a tagged cross matrix element costs only the two first
derivatives. The sign corresponds to testing at the positive character. -/
theorem tag_cross_derivative (T : Lattice) (i : Fin N) (a : Fin 3) (k : Mode)
    (u v : SpaceSpinL2 T N) (hu : sectorMemH1 T u) (hv : sectorMemH1 T v) :
    tagCross T i k (WardPilot.first T u i a) v + tagCross T i k u (WardPilot.first T v i a) =
      -(I*(T.momentum 0 k a:ℂ))*tagCross T i k u v := by
  let row := tagCross_hasSum T i k
  apply ((row (WardPilot.first T u i a) v).add (row u (WardPilot.first T v i a))).unique
  apply ((row u v).mul_left (-(I*(T.momentum 0 k a:ℂ)))).congr_fun
  intro ⟨s,n⟩
  simp only [first_coefficient T u hu,first_coefficient T v hv,Pi.add_apply,Pi.single_eq_same,
    momentum_add,Complex.ofReal_add,map_mul,map_add,Complex.conj_I,Complex.conj_ofReal]
  ring

/-- Each summand of the physical stress divergence, before the canonical
trace and without requiring a third derivative of the Gibbs ket. -/
def tagStressPartial (i : Fin N) (a j : Fin 3) (u : H) : Cell → ℝ :=
  let d := WardPilot.first S u i
  let P := tagRealProduct L hl i
  fun x => P (WardPilot.first S (d a) i a) (d j) x + P (WardPilot.first S (d j) i a) (d a) x

theorem tag_stress_partial_mode (i : Fin N) (a j : Fin 3) (u : H) (hu : sectorMemH2 S u) (k : Mode) :
    coeff (fun x => (tagStressPartial L hl i a j u x:ℂ)) (-k) =
      -(I*(L.momentum 0 k a:ℂ))*tagStress S i (l • k) u j a := by
  let d := WardPilot.first S u i
  let R (w z : H) (x : Cell) := (tagRealProduct L hl i w z x:ℂ)
  let t := l • k
  have mode w z := tag_real_product_mode L hl i w z k
  have swap := tag_cross_derivative S i a t (d j) (d a) (first_memH1 S u hu i j) (first_memH1 S u hu i a)
  have base := tag_cross_derivative S i a t (d a) (d j) (first_memH1 S u hu i a) (first_memH1 S u hu i j)
  have ff (x) : (tagStressPartial L hl i a j u x:ℂ) = R (WardPilot.first S (d a) i a) (d j) x + R (WardPilot.first S (d j) i a) (d a) x := Complex.ofReal_add _ _
  simp only [ff, R]
  have h1 : Integrable (fun x => (tagRealProduct L hl i (WardPilot.first S (d a) i a) (d j) x:ℂ)) μcell :=
    (tagRealProduct_integrable L hl i _ _).ofReal
  have h2 : Integrable (fun x => (tagRealProduct L hl i (WardPilot.first S (d j) i a) (d a) x:ℂ)) μcell :=
    (tagRealProduct_integrable L hl i _ _).ofReal
  rw [Quotient.coeff_add_integrable h1 h2 (-k), mode, mode]
  rw [tagStress]
  rw [show L.momentum 0 k = (S).momentum 0 t from (PhysicalBoundary.folded_tag_momentum L l hl k).symm]
  change _ = -(I*((S).momentum 0 t a:ℂ))*((1/2:ℂ)*(tagCross S i t (d j) (d a)+tagCross S i t (d a) (d j)))
  linear_combination (1/2:ℂ)*base + (1/2:ℂ)*swap

end ThermalCrystals.SharedWard
