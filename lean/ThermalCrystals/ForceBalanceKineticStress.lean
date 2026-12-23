module

public import ThermalCrystals.ForceBalanceStressModes
public import ThermalCrystals.FourierCoefficients

/-! # The kinetic part of the force balance is the divergence of the stress

The derivative of the kinetic matrix elements under translations of one electron is the divergence
of the kinetic stress density minus a quarter of the gradient of the Laplacian of the density. -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology
namespace ThermalCrystals.ForceBalance
variable {N : ℕ}

/-- The Fourier coefficient of the density of `v̄ w` in electron `i`. -/
def tagCross (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (v w : SpaceSpinL2 S N) :=
  inner ℂ (tagModeKet S i (-k) v) w

theorem tagCross_integral (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (v w : SpaceSpinL2 S N) :
    tagCross S i k v w = ∫ x, tagMode i k x * (conj (v x) * w x) ∂fermionConfigMeasure S N := by
  rw [tagCross, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tagModeKet_ae S i (-k) v] with x h
  rw [h]
  simp [tagMode,RCLike.inner_apply,UnitAddTorus.mFourier_neg]
  ring

theorem tagCross_hasSum (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (v w : SpaceSpinL2 S N) :
    HasSum (fun a : SectorSpin N × SectorFreq N => conj (sectorCoeff S v a.1 (a.2 + Pi.single i k)) *
      sectorCoeff S w a.1 a.2) (tagCross S i k v w) := by
  simpa only [tagModeKet_coeff, neg_neg, tagCross] using sector_parseval S (tagModeKet S i (-k) v) w

private theorem mul_bra (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (v w : SpaceSpinL2 S N) :
    inner ℂ v (tagModeKet S i k w) = tagCross S i k v w := by
  rw [tagCross_integral, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tagModeKet_ae S i k w] with x h
  rw [h]
  simp [RCLike.inner_apply]
  ring

/-- The Fourier coefficient of the kinetic stress density of electron `i`, symmetric in the two
directions. -/
def tagStress (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N) (j a : Fin 3) : ℂ :=
  (1/2:ℂ) * (tagCross S i k (WeightedDerivatives.first S u i j) (WeightedDerivatives.first S u i a) +
    tagCross S i k (WeightedDerivatives.first S u i a) (WeightedDerivatives.first S u i j))

/-- The derivative of the kinetic matrix elements, corrected by half of the momentum of the
character, is the divergence of the stress plus a term with the third power of the momentum times
the density. No third derivative of `u` occurs. -/
theorem centered_kinetic_stress (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ) :
    let T := sectorKinOp S u hu
    let q := S.momentum 0 k
    testedCommutatorSlope S i j k u T + (I * (q j:ℂ) / 2) *
        (tagCross S i k u T - tagCross S i k T u) =
      (∑ a : Fin 3, -(I * (q a:ℂ)) * tagStress S i k u j a) -
        (I * (q j:ℂ) * (S.kin 0 k : ℂ) / 2) * tagCross S i k u u := by
  intro T q
  let D := WeightedDerivatives.first S u i
  let h := tagCross_hasSum S i k
  have A := (((h u T).mul_left (-(I*(q j:ℂ)))).sub (h (D j) T)).sub (h T (D j))
  have B := ((h u T).sub (h T u)).mul_left (I*(q j:ℂ)/2)
  have C := (hasSum_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    (((h (D j) (D a)).add (h (D a) (D j))).mul_left (1/2:ℂ)).mul_left (-(I*(q a:ℂ))))
  have F := (h u u).mul_left (I*(q j:ℂ)*(S.kin 0 k:ℂ)/2)
  rw [testedCommutatorSlope, axisPairDerivative_eq_inner_first S _ u hu.memH1,
    axisPairDerivative_eq_inner_first S _ u hu.memH1, inner_conj_symm,inner_conj_symm,mul_bra,mul_bra]
  apply (A.add B).unique
  apply (C.sub F).congr_fun
  intro ⟨s,n⟩
  have sym := symbol_one_tag_shift S i k n
  have SY : (sectorSymbol S (n+Pi.single i k) : ℂ) =
      (sectorSymbol S n : ℂ) + ((∑ a, S.momentum 0 (n i) a * S.momentum 0 k a : ℝ):ℂ) +
        (S.kin 0 k : ℂ) := by exact_mod_cast (show _ = _ by linarith [sym])
  simp only [D,T,q,first_coefficient S u hu.memH1,sectorCoeff_kinOp,Pi.add_apply,Pi.single_eq_same,
    momentum_zero_add, map_mul, Complex.conj_I, Complex.conj_ofReal,SY,Complex.ofReal_add,Complex.ofReal_mul,
    Fin.sum_univ_three, Lattice.kin,Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_pow,Complex.ofReal_one,map_add,map_pow,map_div₀,map_one,map_ofNat]
  ring_nf
  simp only [show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq]; ring]
  ring

end ThermalCrystals.ForceBalance
