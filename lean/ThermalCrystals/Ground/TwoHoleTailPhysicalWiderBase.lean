import ThermalCrystals.Ground.TwoHoleTailMomentBridge
import ThermalCrystals.Ground.TwoHoleTailPhysicalPadCutoff
import ThermalCrystals.Ground.TwoHoleTailAssemblyPadPays
import ThermalCrystals.Ground.TwoHoleTailBaseMass

/-! The physical base payment for the same weighted rung used by the drift. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

private theorem wider_gauge_budget {ζ ζmax s Cc Cm : ℝ} (hs : 0 ≤ s) (hζ : ζ ≤ ζmax)
    (hCm : 0 ≤ Cm) :
    (Cc * Real.exp (ζ * s)) ^ 2 * Cm ≤ (Cc * Real.exp (ζmax * s)) ^ 2 * Cm := by
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hζ hs)) 2) (sq_nonneg _)) hCm

/-- The width check only needs to be made at the finest rung. -/
theorem physical_root_rung_plateau {l j top : ℕ} {δg width : ℝ} (hδg : 0 < δg)
    (hj : j ≤ top) (fine : 4 * width ≤ 2 * ((8 * δg) / (2:ℝ)^top / (l:ℝ))) :
    4 * width ≤ 2 * ((8 * δg) / (2:ℝ)^j / (l:ℝ)) := by
  have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * δg)
    (by positivity : 0 < (2 : ℝ)^j) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
  exact fine.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg l)) zero_le_two)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {c R : Phys} {width C D b : ℝ}

local notation "L" => Λ.supercell l hl
local notation "ns" => (M.q*l^3-2)

/-- At every consumed wider gate, the field moment and the native jet
readout give the x-layer payment uniformly in the angular regularizer.
The x cutoff is the given one. The y cutoff is the literal radial pad. -/
theorem physical_wider_root_base
    (Q : Γ.NormingExteriorForm hN gr (greenProjection L c) (greenProjection L R) width C)
    (hD : 1 ≤ D) (w : (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).Column)
    (hn : 2 ≤ M.q*l^3) (cut : FieldTagCutoffs L)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (Z ζ r_obs p q δg : ℝ) (hδg : 0 < δg) (hw : 0 < width)
    {ζmax : ℝ} (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax)
    (read : ∀ᵐ x ∂μ, ⇑(((conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).kinetic.compLp w) x)
      =ᵐ[μ] fun y => (Γ.conormalGroundJet hn c R cut
        (twoHoleSmoothMask L ns (greenProjection L c) (greenProjection L R) width) ζ).value (x,y))
    {top : ℕ} (fine : 4 * width ≤ 2 * ((8 * δg) / (2:ℝ)^top / (l:ℝ)))
    {h₀ r s Cc Cm : ℝ} (hh₀ : 0 < h₀) (hs : 0 ≤ s) (outer : (2*(top:ℝ)+2)*h₀ ≤ s)
    (hcut : ∀ x y, |cut.χ (x+c) * cut.η (y+R)| ≤ Cc)
    (χ : ℕ → ℝ → ℝ) (unit : ∀ j ≤ top, ∀ t, |χ j t| ≤ 1)
    (vanish : ∀ j ≤ top, ∀ t > r, χ j t = 0)
    (hCm : 0 ≤ Cm)
    (moment : ∀ j ≤ top, ∫⁻ z in closedBall (0:Phys) r ×ˢ ball (0:Phys) s,
      ‖twoHoleColumnMult L (Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j)
        (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ∂(Measure.prod μ μ) ≤ ENNReal.ofReal Cm) :
    ∀ (δr : ℝ) (j : ℕ), j ≤ top →
      Pays (fun t => χ j t * angularWeight 0 δr t)
        (conormalGate Q (conormalAlpha_pos hD) (mYb b)
          (Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j)
          (Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j)
          (fun y => variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y‖)
          (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2).value
        (angularTail 0 ((conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)).kinetic.compLp w))
        ((Cc * Real.exp (ζmax * s)) ^ 2 * Cm) := by
  intro δr j hj
  let a := (2*(j:ℝ)+1)*h₀
  let b' := (2*(j:ℝ)+2)*h₀
  have hab : a < b' := by dsimp [a, b']; nlinarith
  have hb' : b' ≤ s := by
    have idx : (j : ℝ) ≤ (top : ℝ) := by exact_mod_cast hj
    exact (mul_le_mul_of_nonneg_right (by linarith : 2*(j:ℝ)+2 ≤ 2*(top:ℝ)+2) hh₀.le).trans outer
  have unitY (y : Phys) : |variableRadialCut a b' ‖y‖| ≤ 1 :=
    (abs_of_nonneg (show 0 ≤ variableRadialCut a b' ‖y‖ from Real.smoothTransition.nonneg _)).le.trans
      (Real.smoothTransition.le_one _)
  have outY (y : Phys) (hy : s ≤ ‖y‖) : variableRadialCut a b' ‖y‖ = 0 :=
    variableRadialCut_outer hab (hb'.trans hy)
  have keep := Γ.twoHoleGateRep_keep η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg hδg j hw
    (physical_root_rung_plateau hδg hj fine)
  refine Pays.mono ?_ (wider_gauge_budget hs hζm hCm)
  exact twoHole_root_pays Q hD w hn c R cut width ζ hζ rfl _ HEq.rfl read
    (Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j)
    (Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δg j) keep
    (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2 unitY outY hcut
    (χ j) (unit j hj) (vanish j hj) δr hCm (moment j hj)

end ThermalCrystals.Ground.GroundCell
