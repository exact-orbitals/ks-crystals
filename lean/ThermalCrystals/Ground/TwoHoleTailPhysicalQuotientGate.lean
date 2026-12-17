import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticFactor
import ThermalCrystals.Ground.TwoHoleTailPhysicalGateFactor
import ThermalCrystals.Ground.TwoHoleTailPhysicalPlateau
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootRungs
import ThermalCrystals.Ground.TwoHoleTailYQuotientLimit

/-! Quotient base mass. The spectator weight belongs inside the plain
difference. Only the division-free factor needs an operator norm bound. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem yQuot_value_ae (i : Fin 3) (t : ℝ) (u : Lp K 2 μ) :
    ∀ᵐ y ∂μ, yQuot i t u y = t⁻¹ • (u (y + t • EuclideanSpace.single i 1) - u y) := by
  let h : Phys := t • EuclideanSpace.single i 1
  rw [yQuot_apply]
  filter_upwards [Lp.coeFn_smul t⁻¹ (yShift h u - u), Lp.coeFn_sub (yShift h u) u,
    yShift_ae h u] with y hs hd hy
  change (t⁻¹ • (yShift h u - u)) y = t⁻¹ • (u (y + h) - u y)
  rw [hs]
  simp only [Pi.smul_apply, hd, Pi.sub_apply, hy]

/-- The wider cutoff is one at both arguments before taking the
difference. There is no inverse step cost and no derivative of a weight. -/
theorem physical_quot_gate_contraction (M T W : K →L[ℂ] K)
    (contraction : ‖M‖ ≤ 1) (factor : ∀ z, M (W z) = T z)
    (a b : Phys → ℝ) (unit : ∀ y, |a y| ≤ 1)
    (J J' : Lp K 2 μ →L[ℂ] Lp K 2 μ)
    (read : ∀ u, ⇑(J u) =ᵐ[μ] fun y => a y • T (u y))
    (wide : ∀ u, ⇑(J' u) =ᵐ[μ] fun y => b y • W (u y))
    (i : Fin 3) (t : ℝ)
    (flat : ∀ y, a y ≠ 0 → b y = 1 ∧ b (y + t • EuclideanSpace.single i 1) = 1)
    (u : Lp K 2 μ) : ‖J (yQuot i t u)‖ ≤ ‖yQuot i t (J' u)‖ := by
  let h : Phys := t • EuclideanSpace.single i 1
  rw [← one_mul ‖yQuot i t (J' u)‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have tr := (measurePreserving_add_right μ h).quasiMeasurePreserving.tendsto_ae.eventually (wide u)
  filter_upwards [read (yQuot i t u), yQuot_value_ae i t u, yQuot_value_ae i t (J' u),
    wide u, tr] with y he hq hw hz ht
  rw [he]
  by_cases ha : a y = 0
  · rw [ha, zero_smul, norm_zero, one_mul]
    exact norm_nonneg _
  obtain ⟨f0, f1⟩ := flat y ha
  change J' u (y + t • EuclideanSpace.single i 1) =
    b (y + t • EuclideanSpace.single i 1) • W (u (y + t • EuclideanSpace.single i 1)) at ht
  have eq : T (yQuot i t u y) = M (yQuot i t (J' u) y) := by
    rw [hq, hw, ht, hz, f0, f1, one_smul, one_smul, M.map_smul_of_tower, M.map_sub,
      factor, factor, T.map_smul_of_tower, T.map_sub]
  rw [eq, norm_smul, Real.norm_eq_abs]
  have le : ‖M (yQuot i t (J' u) y)‖ ≤ ‖yQuot i t (J' u) y‖ :=
    (M.le_opNorm _).trans ((mul_le_mul_of_nonneg_right contraction (norm_nonneg _)).trans_eq (one_mul _))
  exact mul_le_mul (unit y) le (norm_nonneg _) zero_le_one

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)

local notation "L" => Λ.supercell l hl
local notation "μ" => (volume : Measure Phys)

private theorem root_radial_both {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ)
    (h : Phys) (small : ‖h‖ < h₀) (y : Phys) (hy : rootRadialCut h₀ j y ≠ 0) :
    rootRadialCut h₀ (j+1) y = 1 ∧ rootRadialCut h₀ (j+1) (y+h) = 1 := by
  constructor
  · apply radial_pad_plateau hh₀ j 0 (by simpa using hh₀) y
    simpa only [neg_zero, add_zero] using hy
  · apply radial_pad_plateau hh₀ j h small (y+h)
    simpa only [← sub_eq_add_neg, add_sub_cancel_right] using hy

theorem physical_radial_quot_gate {α : ℝ} (ha : 0 < α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {g g' m : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (d' : FirstDerivatives L g') (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π) = g' q)
    (fac : ∀ z, m z * g' z = g z) (unit : ∀ z, |m z| ≤ 1)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (i : Fin 3) (t : ℝ)
    (small : ‖t • EuclideanSpace.single i (1:ℝ)‖ < h₀) (u : Lp (ColumnSpace' L n) 2 μ) :
    let J := conormalGate Q ha mY d sg (rootRadialCut h₀ j)
      (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
    let J' := conormalGate Q ha mY d' sg' (rootRadialCut h₀ (j+1))
      (radial_pad_smooth hh₀ (j+1)).1 (radial_pad_smooth hh₀ (j+1)).2
    ‖J.value (yQuot i t u)‖ ≤ ‖yQuot i t (J'.value u)‖ := by
  intro J J'
  have cutoff (y : Phys) : |rootRadialCut h₀ j y| ≤ 1 := by
    unfold rootRadialCut ConormalInteriorStep.variableRadialCut
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  exact physical_quot_gate_contraction (twoHoleColumnMult L m) (twoHoleColumnMult L g)
    (twoHoleColumnMult L g') (norm_twoHoleColumnMult_le_one unit)
    (fun v => columnMult_apply_of_symbol_factor fac v) (rootRadialCut h₀ j) (rootRadialCut h₀ (j+1)) cutoff
    J.value J'.value
    (plateau_conormalGate_value_ae Q ha mY d sg _ (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2)
    (plateau_conormalGate_value_ae Q ha mY d' sg' _
      (radial_pad_smooth hh₀ (j+1)).1 (radial_pad_smooth hh₀ (j+1)).2)
    i t (root_radial_both hh₀ j _ small) u

/-- At the literal count weights the correcting multiplier has exponent
minus one half and unit norm bound, uniformly in the cell. -/
theorem physical_literal_quot_gate {Λ' : Lattice} {M' : NeutralMotif Λ'}
    {l' : ℕ} {hl' : 1 ≤ l'} (Γ' : GroundCell M' l' hl')
    {hN' : M'.q*l'^3 = (M'.q*l'^3-2)+2}
    {gr' : GreenLocalRepresentative (Λ'.supercell l' hl') Γ'.cell.green}
    {X' Y' : Cell} {width' C' α : ℝ}
    (Q' : Γ'.NormingExteriorForm hN' gr' X' Y' width' C') (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys)
    (Z ζ r_obs p q δg : ℝ) (hδg : 0 < δg) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (i : Fin 3) (t : ℝ) (small : ‖t • EuclideanSpace.single i (1:ℝ)‖ < h₀) :
    let d := fun k : ℕ => Γ'.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ'.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalGate Q' ha mY (d k) (sg k) (rootRadialCut h₀ k)
      (radial_pad_smooth hh₀ k).1 (radial_pad_smooth hh₀ k).2
    ∀ j u, ‖(J j).value (yQuot i t u)‖ ≤ ‖yQuot i t ((J (j+1)).value u)‖ := by
  intro d sg J j u
  refine physical_radial_quot_gate Q' ha mY
    (m := Γ'.twoHoleGateRep η hη c R Z ζ r_obs 0 (-1/2) δg j)
    (d j) (sg j) (d (j+1)) (sg (j+1)) ?_
    (Γ'.twoHoleGateRep_factor_abs_le_one η hη c R Z ζ r_obs δg j) hh₀ j i t small u
  intro z
  have hf := Γ'.twoHoleGateRep_factor η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg hδg j z
  have ex : q + (j:ℝ)/2 + 1/2 = q + ((j+1:ℕ):ℝ)/2 := by push_cast; ring
  rw [ex] at hf
  exact hf

end ThermalCrystals.Ground.GroundCell
