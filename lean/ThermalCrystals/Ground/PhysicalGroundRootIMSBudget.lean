import ThermalCrystals.Ground.GenericTwoTagExteriorTraceEnergy
import ThermalCrystals.Ground.GenericMultiplierTagLadder
import ThermalCrystals.Ground.GenericMultiplierCountChart
import ThermalCrystals.Ground.PhysicalConormalFixedMasks
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # The original root's shifted exterior energy from a padded ordinary two-tag mass -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open GateKinetic PhysicalBoundary ColumnEngine GroundCell
open private thresholdMask from ThermalCrystals.Ground.PhysicalConormalFixedMasks

private theorem root_cost_le_mass {S : Lattice} {n : ℕ} (cut wide : FieldTagCutoffs S) (g : Rep n)
    (d : FirstDerivatives S g) {A B : ℝ} (hb : 0≤B)
    (mass : ∀ z, (jointTagCutoff cut.χ cut.η z)^2≤(jointTagCutoff wide.χ wide.η z)^2)
    (tag : ∀ z, (∑ j, (cut.delta j z)^2)≤A*(jointTagCutoff wide.χ wide.η z)^2)
    (gate : ∀ q, |g q|≤1) (jet : ∀ q, (∑ i,∑ k,(d.d i k q)^2)≤B)
    (z : ProductChartSpace 6) (p : ColumnIndex' n) :
    twoColumnGateCost cut g d z p≤(1+A+B)*(jointTagCutoff wide.χ wide.η z)^2 := by
  let m := jointTagCutoff cut.χ cut.η z
  let w := jointTagCutoff wide.χ wide.η z
  let q := p.2.2.2
  have cap : (g q)^2≤1 := (sq_le_one_iff_abs_le_one _).2 (gate q)
  have eq : twoColumnGateCost cut g d z p=m^2*(g q)^2+(∑ i,(cut.delta i z)^2)*(g q)^2+m^2*(∑ i,∑ k,(d.d i k q)^2) := by
    simp only [twoColumnGateCost,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
      mul_pow,Finset.sum_mul,Finset.mul_sum,m,q,add_assoc]
  rw [eq]
  have first := (mul_le_of_le_one_right (sq_nonneg m) cap).trans (mass z)
  have second := (mul_le_of_le_one_right (Finset.sum_nonneg (fun i _ => sq_nonneg (cut.delta i z))) cap).trans (tag z)
  have third : m^2*(∑ i,∑ k,(d.d i k q)^2)≤w^2*B :=
    (mul_le_mul_of_nonneg_left (jet q) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right (mass z) hb)
  linarith only [first,second,third]

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nₛ" => N-2
local notation "K" => ColumnSpace' S nₛ

private theorem one_column (S₀ : Lattice) (n : ℕ) (v : ColumnSpace' S₀ n) : twoHoleColumnMult S₀ (1 : Rep n) v=v := by
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae (1 : Rep n) v] with p hp
  simpa using hp

/-- The ordinary mass of the wider physical chart controls the complete shifted
exterior form and a quarter of all six localized tag kinetic energies. -/
theorem root_shifted_energy_le_wide_mass (hn : 2≤N) (green : GreenLocalRepresentative S Γ.cell.green)
    (c R : Phys) (Z ζ σ : ℝ) (hZ : 0≤Z) (hζ : 0≤ζ) (g : Rep nₛ) (d : FirstDerivatives S g)
    (perm : ∀ (π : Equiv.Perm (Fin nₛ)) q, g (q ∘ π)=g q)
    {j : ℕ} {a b A B : ℝ} (ha : 0≤A) (hb : 0≤B) (p : FieldTagLadder S j c R a b A) (i : Fin j)
    (gate : ∀ q, |g q|≤1) (jet : ∀ q, (∑ i,∑ k,(d.d i k q)^2)≤B) :
    Γ.fieldChartShiftedEnergy hn green c R Z ζ σ (p.cut i.castSucc) g ≤
      max (1/2:ℝ) ((2*(Z+ζ))^2+σ)*(1+A+B)*‖Γ.fieldChartValue hn (p.cut i.succ) (ContinuousLinearMap.id ℂ K) Γ.cell.ψ‖^2 := by
  let a := p.cut i.castSucc
  let b := p.cut i.succ
  let C := 1+A+B
  let k := max (1/2:ℝ) ((2*(Z+ζ))^2+σ)
  have ck : 0≤k := (by norm_num : (0:ℝ)≤1/2).trans (le_max_left ..)
  have cc : 0≤C := by dsimp only [C]; linarith
  have one : twoHoleColumnMult S (1 : Rep nₛ)=ContinuousLinearMap.id ℂ K := ContinuousLinearMap.ext (one_column S nₛ)
  have trace := Γ.twoColumn_chart_mass_trace hn b (1 : Rep nₛ)
  rw [one] at trace
  simp only [ContinuousMap.one_apply,mul_one] at trace
  have raw := Γ.twoColumn_gate_cost_trace hn a g d
  have cost : ENNReal.ofReal (Γ.fieldChartIMSCost hn a g d)≤ENNReal.ofReal C*ENNReal.ofReal (‖Γ.fieldChartValue hn b (ContinuousLinearMap.id ℂ K) Γ.cell.ψ‖^2) := by
    rw [raw,trace,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro w
    dsimp only
    rw [←ENNReal.ofReal_mul cc]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right (root_cost_le_mass a b g d hb (p.mass i) (p.gradient i) gate jet w.1 w.2)
      (sq_nonneg _)).trans_eq (mul_assoc ..)
  rw [←ENNReal.ofReal_mul cc] at cost
  have ur := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg cc (sq_nonneg _))).mp cost
  have p₀ := Γ.twoColumn_shifted_energy_le_cost hn green c R Z ζ hZ hζ g d perm a (p.green i.castSucc).1 (p.green i.castSucc).2 σ
  exact p₀.trans ((mul_le_mul_of_nonneg_left ur ck).trans_eq (mul_assoc ..).symm)
end GroundCell
end ThermalCrystals.Ground
