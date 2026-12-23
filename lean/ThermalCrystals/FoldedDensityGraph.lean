module

public import ThermalCrystals.ForceBalanceElementaryBounds
public import ThermalCrystals.TaggedHessianCost
public import ThermalCrystals.FoldedDensityFourier
public import ThermalCrystals.SmoothMultiplierKinetic
public import ThermalCrystals.FourierCoefficients

/-! # The weighted sum of the Fourier amplitudes -/

@[expose] public noncomputable section
open MeasureTheory Complex
namespace ThermalCrystals.Interacting
open ForceBalance
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl
local notation "H" => SpaceSpinL2 S N
local notation "F" => SectorSpin N × SectorFreq N

theorem tag_graph_row (u : H) (hu : sectorMemH2 S u) (i : Fin N) :
    let D j := WeightedDerivatives.second S u i j
    let f (p : F) := ((1+(S).kin 0 (p.2 i))*‖sectorCoeff S u p.1 p.2‖)^2
    Summable f ∧ (∑' p, f p) ≤ 2*(‖u‖^2 + ∑ j, ‖D j‖^2) := by
  intro D f
  have total := ((hasSum_norm_sectorCoeff_sq S u).add (hasSum_sum (s:=(Finset.univ:Finset (Fin 3)))
    (fun j _ => hasSum_norm_sectorCoeff_sq S (D j)))).mul_left 2
  have bound (p : F) : f p ≤ 2*(‖sectorCoeff S u p.1 p.2‖^2+∑ j, ‖sectorCoeff S (D j) p.1 p.2‖^2) := by
    let k j := (S).momentum 0 (p.2 i) j
    let v := ‖sectorCoeff S u p.1 p.2‖
    have het (j) : ‖sectorCoeff S (D j) p.1 p.2‖^2 = (k j)^4*v^2 := by
      rw [show D j = WeightedDerivatives.second S u i j from rfl,SmoothMultiplier.second_coefficient S u hu]
      simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,k,v]
      ring
    have power : ((S).kin 0 (p.2 i))^2 ≤ ∑ j, k j^4 := kin_sq_le_quartic S (p.2 i)
    have key : (1+(S).kin 0 (p.2 i))^2 ≤ 2*(1+∑ j, k j^4) := by
      nlinarith [sq_nonneg ((S).kin 0 (p.2 i)-1), power]
    calc f p = (1+(S).kin 0 (p.2 i))^2*v^2 := by simp only [f, mul_pow, v]
      _ ≤ 2*(1+∑ j, k j^4)*v^2 := mul_le_mul_of_nonneg_right key (sq_nonneg v)
      _ = _ := by
        simp only [het]
        rw [← Finset.sum_mul]
        ring
  have hs := Summable.of_nonneg_of_le (fun p => sq_nonneg _) bound total.summable
  exact ⟨hs,(hs.tsum_le_tsum bound total.summable).trans_eq total.tsum_eq⟩

/-- The sum of the squared amplitudes with the squared weight is at most a constant times the
number of electrons per primitive cell plus the tagged Hessian. The constant depends only on the
primitive lattice. -/
theorem StateMixture.folded_amplitude_graph (B : StateMixture M β l hl)
    (hc : Summable B.tagHessianCost) :
    let Z (a : TaggedCoefficientIndex N) := (modeWeight (tagBlock l a)*‖B.tagFourierAmplitude a‖)^2
    Summable Z ∧ (∑' a, Z a) ≤
      2*(19+2*(kinCoercConst L)⁻¹)^2*((M.q:ℝ) + ∑' t, B.tagHessianCost t) := by
  intro Z
  let C := 19+2*(kinCoercConst L)⁻¹
  let w t := ((l:ℝ)^3)⁻¹*B.weight t
  let D t i j := WeightedDerivatives.second S (B.ψ t) i j
  have wn t : 0 ≤ w t := mul_nonneg (by positivity) (B.weight_nonneg _)
  have one t i : Summable (fun p : F => Z (t,i,p)) ∧ (∑' p : F, Z (t,i,p)) ≤
      (2*C^2)*w t*(1+∑ j, ‖D t i j‖^2) := by
    obtain ⟨hs,hb⟩ := tag_graph_row (B.ψ t) (B.graph t) i
    let factor := C^2*w t
    have upper (p : F) : Z (t,i,p) ≤ factor*((1+(S).kin 0 (p.2 i))*‖sectorCoeff S (B.ψ t) p.1 p.2‖)^2 := by
      have q := pow_le_pow_left₀ (modeWeight_pos _).le (quotient_weight_kinetic L hl (p.2 i)) 2
      change (modeWeight (tagQuotient l (p.2 i))*‖B.tagFourierAmplitude (t,i,p)‖)^2 ≤ _
      rw [mul_pow,B.tagFourierAmplitude_sq]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right q (mul_nonneg (wn t) (sq_nonneg _))
        _ = _ := by dsimp only [factor,C,w,StateMixture.foldedWeight]; ring
    have ss := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) upper (hs.mul_left factor)
    refine ⟨ss,(ss.tsum_le_tsum upper (hs.mul_left factor)).trans ?_⟩
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg C) (wn t))).trans_eq
      (by simp only [B.ortho.norm_eq_one t,one_pow,D]; ring)
  have oneSum t : Summable (fun p : Fin N × F => Z (t,p)) :=
    (summable_prod_of_nonneg (f:=fun p : Fin N × F => Z (t,p)) (fun _ => sq_nonneg _)).mpr
      ⟨fun i => (one t i).1,(hasSum_fintype _).summable⟩
  have rb t : (∑' p : Fin N × F, Z (t,p)) ≤ (2*C^2)*((N:ℝ)*w t+B.tagHessianCost t) := by
    rw [(oneSum t).tsum_prod' fun i => (one t i).1,tsum_fintype]
    apply (Finset.sum_le_sum (fun i _ => (one t i).2)).trans_eq
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
      StateMixture.tagHessianCost,D,w]
    ring
  have mass : HasSum (fun t => (N:ℝ)*w t) (M.q:ℝ) := by
    have h := B.weight_sum.mul_left (M.q:ℝ)
    rw [mul_one] at h
    apply h.congr_fun
    intro t
    dsimp only [w]
    field_simp [show (l:ℝ) ≠ 0 by positivity]
  have bud := (mass.add hc.hasSum).mul_left (2*C^2)
  have rs := Summable.of_nonneg_of_le (fun t => tsum_nonneg fun p : Fin N × F => sq_nonneg _) rb bud.summable
  have joint : Summable Z := (summable_prod_of_nonneg (f:=Z) (fun _ => sq_nonneg _)).mpr ⟨oneSum,rs⟩
  exact ⟨joint,(joint.tsum_prod' oneSum).le.trans ((rs.tsum_le_tsum rb bud.summable).trans_eq bud.tsum_eq)⟩

end ThermalCrystals.Interacting
