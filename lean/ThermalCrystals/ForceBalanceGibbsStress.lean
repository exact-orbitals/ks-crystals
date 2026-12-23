module

public import ThermalCrystals.ForceBalanceFoldMomentum
public import ThermalCrystals.ForceBalanceKineticStress
public import ThermalCrystals.ForceBalanceGibbsWeakForce

/-! # The force balance of an eigenfunction for one electron -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology
namespace ThermalCrystals.Interacting
open ForceBalance

/-- An eigenfunction of the kinetic energy plus a real multiplier `W` satisfies the force balance
of one electron at every frequency. No symmetry between electrons is used. -/
theorem eigenfunction_force_stress {N : ℕ} (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (W : SectorConfig N → ℝ) (E : ℝ)
    (eigen : ∀ᵐ x ∂fermionConfigMeasure S N, sectorKinOp S u hu x + (W x:ℂ)*u x = (E:ℂ)*u x)
    (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ) :
    let D := WeightedDerivatives.first S u i j
    let q := S.momentum 0 k
    (∫ x, (W x:ℂ) * tagMode i k x *
      (I * (q j:ℂ) * (conj (u x)*u x) + conj (D x)*u x + conj (u x)*D x) ∂fermionConfigMeasure S N) =
      (∑ a : Fin 3, -(I * (q a:ℂ)) * tagStress S i k u j a) -
        (I * (q j:ℂ) * (S.kin 0 k : ℂ) / 2) * tagCross S i k u u := by
  intro D q
  let T := sectorKinOp S u hu
  have rep : ∀ᵐ x ∂fermionConfigMeasure S N, T x = ((E - W x:ℝ):ℂ)*u x := by
    filter_upwards [eigen] with x hx
    push_cast
    linear_combination hx
  have one : ∀ᵐ x ∂fermionConfigMeasure S N, u x = ((1:ℝ):ℂ)*u x := .of_forall fun x => by simp
  obtain ⟨iT,slope⟩ := scalar_forceTerm S i j k u T hu.memH1 _ rep
  have i1 := (scalar_forceTerm S i j k u u hu.memH1 _ one).1
  have zero := spectator_force_zero S i j k u u hu.memH1 _ one fun _ => .of_forall fun _ => rfl
  have current : tagCross S i k u T - tagCross S i k T u = 0 := by
    rw [sub_eq_zero,tagCross_integral,tagCross_integral]
    refine integral_congr_ae (rep.mono fun x hx => ?_)
    simp only [hx,map_mul,Complex.conj_ofReal]
    ring
  have e := centered_kinetic_stress S u hu i j k
  simp only at e zero
  rw [← e,current,mul_zero,add_zero,slope,← integral_neg]
  refine sub_eq_zero.mp (((integral_sub ?_ iT.neg).symm.trans ?_).trans
    ((integral_const_mul (E:ℂ) _).trans (by rw [zero,mul_zero])))
  · exact ((i1.const_mul (E:ℂ)).sub iT).congr (.of_forall fun x => by
      simp only [Pi.sub_apply]; push_cast; ring)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.neg_apply]
    push_cast
    ring

/-- The character of frequency `m k` in one electron is the character of frequency `k` at `m`
times its position. -/
theorem folded_tag_mode {N : ℕ} (m : ℕ) (i : Fin N) (k : Fin 3 → ℤ) (x : SectorConfig N) :
    tagMode i (m • k) x = UnitAddTorus.mFourier k (m • (x i).1) := by
  have add (a b : Cell) : UnitAddTorus.mFourier k (a+b) =
      UnitAddTorus.mFourier k a * UnitAddTorus.mFourier k b := by
    simp [UnitAddTorus.mFourier,fourier_apply,AddCircle.toCircle_add,Finset.prod_mul_distrib]
  unfold tagMode
  induction m with
  | zero => simp [UnitAddTorus.mFourier,fourier_apply]
  | succ m ih => rw [succ_nsmul,succ_nsmul,UnitAddTorus.mFourier_add,add,ih]

end ThermalCrystals.Interacting
