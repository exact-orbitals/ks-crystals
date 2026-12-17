import ThermalCrystals.Ground.TwoHoleTailPhysicalDoublePayment
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders

/-! Match the shifted wider mask and the radial weights at one
x slice. Both steps together spend less than one transverse rung. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain LiftRegularity

/-- Use the count increment on the moved source only. -/
theorem physical_literal_mixed_factor {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile)
    (c R : Phys) (Z ζ r_obs p q δg : ℝ) (hδg : 0 < δg) (j : ℕ) :
    let S := Λ.supercell l hl
    let symbol := fun m : ℕ => Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+(m:ℝ)/2) δg m
    let T := twoHoleColumnMult S (symbol j)
    let W := twoHoleColumnMult S (symbol (j+1))
    let L := twoHoleColumnMult S (Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs 0 (-1/2) δg j)
    T.adjoint = T ∧ (∀ v, L (W v) = T v) ∧ ‖L‖ ≤ 1 := by
  intro S symbol T W L
  refine ⟨(isSelfAdjoint_twoHoleColumnMult S (symbol j)).adjoint_eq, ?_,
    norm_twoHoleColumnMult_le_one (Γ.twoHoleGateRep_factor_abs_le_one ηs hηs c R Z ζ r_obs δg j)⟩
  intro v
  refine columnMult_apply_of_symbol_factor ?_ v
  intro z
  have fac := Γ.twoHoleGateRep_factor ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg hδg j z
  rw [show q+(j:ℝ)/2+1/2 = q+((j+1:ℕ):ℝ)/2 by push_cast; ring] at fac
  exact fac

end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ThermalCrystals.Ground.GroundCell
open private root_radial_both from ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientGate

local notation "μ" => (volume : Measure Phys)

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [CompleteSpace Q] (E : Q →L[ℂ] K) (inj : Function.Injective E)
    {b : ℝ} (mY : MeasurableSet (ball (0:Phys) b))

local notation "G₀" => (supportedChart E inj mY)
local notation "F₀" => (graph (embed E mY))

/-- At each x use the slices Vᵢ(x) supplied by physical_three_wider_reads.
There is no derivative of either x weight in this argument. -/
theorem physical_double_rung_slice {h₀ : ℝ} (hh₀ : 0 < h₀) (step : h₀ ≤ b/32)
    {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) (j : ℕ) (hj : j ≤ top)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h k : Phys) (small : ‖h‖+‖k‖ < h₀) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    (T W L : K →L[ℂ] K) (fac : T.adjoint = T ∧ (∀ v, L (W v) = T v) ∧ ‖L‖ ≤ 1)
    (c d : ℝ) (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    (J : (G₀).Mask) (read : ∀ v, ∀ᵐ y ∂μ, J.value v y = rootRadialCut h₀ j y • T (v y))
    {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (x : Phys) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (f w : F₀) (V : Fin 3 → F₀) :
    let «ω» := fun i => angularWeight a δ ‖x‖ * χ i ‖x‖
    (∀ i, ∀ᵐ z ∂μ, (G₀).kinetic (V i) z =
      «ω» (j+1) • (rootRadialCut h₀ (j+1) z • W ((G₀).dy i w z))) →
    let S := graphShift E mY η sm cp off k
    let R := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let B := driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let p := («ω» j)^2 • J.full (J.full f)
    ‖(c*d) • (B p (S w) - B (R p) w)‖ ≤
      32 * ‖(«ω» j) • J.full f‖ * Real.sqrt (∑ i, ‖V i‖^2) := by
  intro «ω» wide
  have nest : |«ω» j| ≤ «ω» (j+1) := by
    have nn := (angularWeight_pos a hδ ‖x‖).le
    unfold «ω»
    rw [abs_mul, abs_of_nonneg nn]
    exact mul_le_mul_of_nonneg_left (cuts.nest j _) nn
  have unit (y : Phys) : |rootRadialCut h₀ j y| ≤ 1 := by
    unfold rootRadialCut ConormalInteriorStep.variableRadialCut
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have shift (y : Phys) (hy : rootRadialCut h₀ j y ≠ 0) :
      rootRadialCut h₀ (j+1) (y+h+k) = 1 := by
    rw [add_assoc]
    exact (root_radial_both hh₀ j (h+k) ((norm_add_le h k).trans_lt small) y hy).2
  refine physical_double_supported_bound E inj mY η sm cp off h k ok T W L fac.1 fac.2.1 fac.2.2
    (rootRadialCut h₀ j) (rootRadialCut h₀ (j+1)) («ω» j) («ω» (j+1)) nest unit shift ?_ c d hs ks J read f w V wide
  intro y hy
  have inner := mem_closedBall_zero_iff.mp
    (physical_radial_root_support hh₀ room j hj (subset_tsupport _ hy))
  have left : y ∈ ball (0:Phys) (b/2) := mem_ball_zero_iff.mpr (by linarith)
  have ph : y+h ∈ ball (0:Phys) (b/2) :=
    mem_ball_zero_iff.mpr ((norm_add_le y h).trans_lt (by linarith [norm_nonneg k]))
  have pk : y+k ∈ ball (0:Phys) (b/2) :=
    mem_ball_zero_iff.mpr ((norm_add_le y k).trans_lt (by linarith [norm_nonneg h]))
  exact ⟨flat left, flat pk, flat ph, fderiv_eq_zero_of_eqOn_open isOpen_ball flat ph⟩

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
