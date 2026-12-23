module

public import ThermalCrystals.ForceBalanceGibbsStress
public import ThermalCrystals.GibbsPrimitiveDensity

/-! # Bounds for the stress of one electron

The sum of the squared first derivatives over the electrons is twice the kinetic energy, and the
density of one function satisfies the product rule. -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.ForceBalance
variable {N : ℕ}

theorem tagCross_bound (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (u v : SpaceSpinL2 S N) :
    ‖tagCross S i k u v‖ ≤ ‖u‖*‖v‖ := by
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [tagModeKet_ae S i (-k) u] with x hx
  simp [hx,tagMode,norm_mFourier_apply]

/-- The sum of the squared norms of all first derivatives is twice the kinetic energy. -/
theorem first_trace (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    (∑ i : Fin N, ∑ j : Fin 3, ‖WeightedDerivatives.first S u i j‖^2) = 2*(sectorKin S u u).re := by
  let D := WeightedDerivatives.first S u
  have left := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      Complex.hasSum_re (sector_parseval S (D i j) (D i j))
  have right := (Complex.hasSum_re (sector_parseval S u (sectorKinOp S u hu))).mul_left 2
  have eq := left.unique (right.congr_fun (fun ⟨s,n⟩ => by
    have re_sq (z : ℂ) : (conj z * z).re = ‖z‖^2 := by
      rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
    simp only [D, re_sq,first_coefficient S u hu.memH1,sectorCoeff_kinOp,norm_mul,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [← mul_left_comm, Complex.re_ofReal_mul, re_sq]
    simp only [sectorSymbol,Lattice.kin,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring))
  have ip (v : SpaceSpinL2 S N) : (inner ℂ v v).re = ‖v‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖v‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  simpa only [← sectorKin_eq_inner_kinOp S u u hu.memH1 hu,ip] using eq

theorem tag_product_integrable (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (u v : SpaceSpinL2 S N) :
    Integrable (fun x => tagMode i k x * (conj (u x) * v x)) (fermionConfigMeasure S N) := by
  have base : Integrable (fun x => conj (u x) * v x) (fermionConfigMeasure S N) := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) u v
  exact base.bdd_mul (tagMode_continuous i k).aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => (norm_mFourier_apply _ _).le)

/-- The stress of one electron is bounded by its kinetic energy. -/
theorem norm_tagStress_le (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N)
    (j a : Fin 3) : ‖tagStress S i k u j a‖ ≤ ∑ b, ‖WeightedDerivatives.first S u i b‖^2 := by
  let D := WeightedDerivatives.first S u i
  have cross := tagCross_bound S i k (D j) (D a)
  have flip := tagCross_bound S i k (D a) (D j)
  have iso := norm_add_le (tagCross S i k (D j) (D a)) (tagCross S i k (D a) (D j))
  have ja := Finset.single_le_sum (f:=fun b => ‖D b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have aa := Finset.single_le_sum (f:=fun b => ‖D b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  change ‖(1/2:ℂ) * _‖ ≤ ∑ b : Fin 3, ‖D b‖^2
  rw [norm_mul]
  norm_num
  nlinarith [sq_nonneg (‖D j‖-‖D a‖)]

/-- The Fourier coefficients of the derivative of the density of electron `i`, by the product
rule. -/
theorem tag_density_derivative (S : Lattice) (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ)
    (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) :
    let D := WeightedDerivatives.first S u i j
    tagCross S i k D u + tagCross S i k u D = -(I*(S.momentum 0 k j:ℂ))*tagCross S i k u u := by
  intro D
  let a := I*(S.momentum 0 k j:ℂ)
  let p (v w : SpaceSpinL2 S N) (x : SectorConfig N) := tagMode i k x*(conj (v x)*w x)
  have integ v w : Integrable (p v w) (fermionConfigMeasure S N) := tag_product_integrable S i k v w
  have z := spectator_force_zero S i j k u u hu (fun _ => 1)
    (.of_forall fun x => by simp) (fun _ => .of_forall fun _ => rfl)
  have expn (x : SectorConfig N) : ((1:ℝ):ℂ)*tagMode i k x*
      (I*(S.momentum 0 k j:ℂ)*(conj (u x)*u x)+conj (D x)*u x+conj (u x)*D x) =
      a*p u u x + p D u x + p u D x := by
    dsimp only [a,p]
    push_cast
    ring
  change (∫ x, ((1:ℝ):ℂ)*tagMode i k x*
    (I*(S.momentum 0 k j:ℂ)*(conj (u x)*u x)+conj (D x)*u x+conj (u x)*D x)
    ∂fermionConfigMeasure S N) = 0 at z
  simp_rw [expn] at z
  have ip : Integrable (fun x => a*p u u x + p D u x) (fermionConfigMeasure S N) :=
    ((integ u u).const_mul a).add (integ D u)
  rw [integral_add ip (integ u D),
    integral_add ((integ u u).const_mul a) (integ D u),integral_const_mul] at z
  simp only [tagCross_integral]
  change (∫ x, p D u x ∂_) + (∫ x, p u D x ∂_) = -a*(∫ x, p u u x ∂_)
  linear_combination z

end ThermalCrystals.ForceBalance
