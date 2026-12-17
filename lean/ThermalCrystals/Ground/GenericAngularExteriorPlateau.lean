import ThermalCrystals.Ground.GenericTwoTagExteriorGateTest
import ThermalCrystals.Ground.GenericTwoTagExteriorFormAction

/-! # Exterior cutoff commutators on the squared inner physical test -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals
namespace GateKinetic
open private kin_by_first from ThermalCrystals.Ground.TwoHoleMultiplierIMS
open private mult_comm from ThermalCrystals.SmoothGateKinetic
variable {n : ℕ} {S : Lattice} {a b : Rep n}

private theorem plateau_first (A : FirstDerivatives S a) (B : FirstDerivatives S b)
    (fix : ∀ q, a q*b q=b q) (i : Fin n) (j : Fin 3) (q : SectorConfig n) : A.d i j q*b q=0 := by
  let z := fun t => sectorDisplace S (sectorAxis i j t) q
  have da : HasDerivAt (fun t => a (z t)) (A.d i j (z 0)) 0 := A.first i j q 0
  have db : HasDerivAt (fun t => b (z t)) (B.d i j (z 0)) 0 := B.first i j q 0
  have h := da.mul db
  have eqn : ((fun t => a (z t))*(fun t => b (z t))) = (fun t => b (z t)) := funext fun t => fix (z t)
  rw [eqn] at h
  have p := h.unique db
  simp only [z,sectorDisplace_axis_zero] at p
  by_cases zero : b q=0
  · rw [zero,mul_zero]
  have one : a q=1 := (mul_eq_right₀ zero).mp (fix q)
  rw [one,one_mul] at p
  linarith

private theorem mult_fix (fix : ∀ q, a q*b q=b q) (v : SpaceSpinL2 S n) :
    mult S a (mult S b v) = mult S b v := by
  apply Lp.ext
  filter_upwards [mult_ae S a (mult S b v),mult_ae S b v] with q h e
  rw [h,e,←mul_assoc,←Complex.ofReal_mul,fix q]

private theorem mult_annul (fix : ∀ q, a q*b q=0) (v : SpaceSpinL2 S n) :
    mult S a (mult S b v)=0 := by
  apply Lp.ext
  filter_upwards [mult_ae S a (mult S b v),mult_ae S b v,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=fermionConfigMeasure S n)] with q h e z
  rw [h,e,z,←mul_assoc,←Complex.ofReal_mul,fix q]
  simp

/-- An outer multiplier identically one on the nonzero part of an inner
multiplier has no contribution to either slot of the kinetic pairing against
the squared inner test. The two input sectors need only be H¹. -/
theorem sectorKin_squared_plateau (A : FirstDerivatives S a) (B : FirstDerivatives S b)
    (fix : ∀ q, a q*b q=b q) {u v : SpaceSpinL2 S n} (hu : sectorMemH1 S u) (hv : sectorMemH1 S v) :
    sectorKin S (mult S a u) (mult S b (mult S b v))=sectorKin S u (mult S b (mult S b v)) := by
  have ha := A.mult_H1 u hu
  have hb := B.mult_H1 v hv
  have hbb := B.mult_H1 _ hb.1
  rw [kin_by_first ha.1 hbb.1,kin_by_first hu hbb.1]
  apply congrArg ((1/2:ℂ)*·)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let t := hardySectorGradient S (mult S b (mult S b v)) i j
  let k := mult S (B.d i j) v + hardySectorGradient S (mult S b v) i j
  have tk : t=mult S b k := by
    rw [show t = _ from hbb.2 i j,mult_comm S (B.d i j) b]
    exact ((mult S b).map_add ..).symm
  change inner ℂ (hardySectorGradient S (mult S a u) i j) t = inner ℂ (hardySectorGradient S u i j) t
  rw [ha.2 i j,inner_add_left,mult_symm,mult_symm,tk,mult_fix fix,
    mult_annul (plateau_first A B fix i j),inner_zero_right,zero_add]

end GateKinetic

namespace Ground
open GateKinetic PhysicalBoundary
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl

/-- The complete x,y-dependent complex regular Coulomb form has no exterior
padded-mask defect on a squared inner test, for arbitrary physical H¹ slices
and any inner C¹ mask fixed by the outer multiplier. -/
theorem twoHoleRegularFormPair_squared_plateau (Γ : GroundCell M l hl) {n : ℕ} (hn : M.q*l^3=n+2)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Cell) (Z ζ : ℝ) (x y : Phys)
    {a b : Rep n} (A : FirstDerivatives S a) (B : FirstDerivatives S b) (fix : ∀ q, a q*b q=b q)
    {u v : ColumnSpace' S n} (hu : ∀ k s t, sectorMemH1 S (twoHoleSlice u k s t))
    (hv : ∀ k s t, sectorMemH1 S (twoHoleSlice v k s t)) :
    let T := twoHoleColumnMult S a
    let J := twoHoleColumnMult S b
    Γ.twoHoleRegularFormPair hn green c R Z ζ x y (T u) (J (J v)) =
      Γ.twoHoleRegularFormPair hn green c R Z ζ x y u (J (J v)) := by
  intro T J
  unfold twoHoleRegularFormPair
  apply congrArg₂ (·+·)
  · apply tsum_congr
    intro k
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    simpa only [T,J,twoHoleSlice_mult] using sectorKin_squared_plateau A B fix (hu k s t) (hv k s t)
  · apply integral_congr_ae
    filter_upwards [twoHoleColumnMult_ae a u,twoHoleColumnMult_ae b (J v),twoHoleColumnMult_ae b v] with p wa wb wc
    change _*(conj ((twoHoleColumnMult S a u) p)*(twoHoleColumnMult S b (J v)) p) =
      _*(conj (u p)*(twoHoleColumnMult S b (J v)) p)
    rw [wa,wb,wc,map_mul,Complex.conj_ofReal]
    have e : (a p.2.2.2 : ℂ) * b p.2.2.2 = b p.2.2.2 := by exact_mod_cast fix p.2.2.2
    linear_combination (norm := ring) (Γ.twoHoleRegularPotential hn green c R Z ζ x y p.2.2.2:ℂ) *
      conj (u p) * (b p.2.2.2:ℂ) * v p * e

end GroundCell
end Ground
end ThermalCrystals
