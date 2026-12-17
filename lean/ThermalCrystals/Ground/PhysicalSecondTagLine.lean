import ThermalCrystals.Ground.PhysicalSecondTagFields
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Operator-norm directional derivatives of the physical form -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary

/-- A norm-continuous candidate derivative and exact scalar derivative
identities determine the operator derivative by the Bochner fundamental
theorem along the line. -/
private theorem operator_deriv_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b b' : ℝ → H →L[ℝ] H) (hc : Continuous b')
    (weak : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u v, HasDerivAt (fun s => inner ℝ (b s u) v)
      (inner ℝ (b' t u) v) t) : HasDerivAt b (b' 0) 0 := by
  obtain ⟨ε,hε,small⟩ := Metric.mem_nhds_iff.mp weak
  let I (t : ℝ) := ∫ s in (0:ℝ)..t, b' s
  have dI : HasDerivAt I (b' 0) 0 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (dI.const_add (b 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε : (0:ℝ)∈ball 0 ε)] with t ht
  have sub : uIcc (0:ℝ) t ⊆ ball 0 ε := by
    rw [Real.ball_eq_Ioo] at ht ⊢
    exact ordConnected_Ioo.uIcc_subset (by simpa using And.intro (neg_lt_zero.mpr hε) hε) ht
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  let L : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSLFlip ℝ v).comp (ContinuousLinearMap.apply ℝ H u)
  have word : ∀ s ∈ uIcc 0 t, HasDerivAt (fun x => L (b x)) (L (b' s)) s :=
    fun s hs => small (sub hs) u v
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt word ((L.continuous.comp hc).intervalIntegrable 0 t)
  rw [L.intervalIntegral_comp_comm (hc.intervalIntegrable ..)] at eq
  change L (b t)=L (b 0+I t)
  rw [map_add]
  change L (I t)=L (b t)-L (b 0) at eq
  linarith

namespace GroundCell
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

/-- On the open chart, differentiating the actual operator field in operator
norm gives the physical field with the new direction prepended. -/
theorem PhysicalSecondTagFields.operator_line (F : PhysicalSecondTagFields Q a D K)
    (d : ℕ) (dir : Fin d → Phys) (e : Phys) {y : Phys} (hy : y∈ball (0:Phys) a) :
    HasLineDerivAt ℝ (F.op d dir) (F.op (d+1) (Fin.cons e dir) y) y e := by
  let z (t : ℝ) := y+t•e
  have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : z 0=y := by simp [z]
  have small : ∀ᶠ t in 𝓝 (0:ℝ), z t∈ball 0 a := (hz.tendsto 0) (isOpen_ball.mem_nhds (h0 ▸ hy))
  have h := operator_deriv_zero (fun t => F.op d dir (z t)) (fun t => F.op (d+1) (Fin.cons e dir) (z t))
    ((F.continuous ..).comp hz) (by
      filter_upwards [small] with s hs
      intro u v
      have hweak := F.matrix_line d dir e hs u v
      change HasDerivAt (fun t : ℝ => inner ℝ (F.op d dir (z s+t•e) u) v) _ 0 at hweak
      have at0 : s+(-s)=(0:ℝ) := by ring
      rw [←at0] at hweak
      convert hweak.comp_add_const s (-s) using 1
      ext t
      dsimp only [z]
      rw [add_smul,neg_smul]
      abel_nf)
  change HasDerivAt (fun t : ℝ => F.op d dir (z t)) (F.op (d+1) (Fin.cons e dir) y) (0:ℝ)
  exact h0 ▸ h

end GroundCell
end ThermalCrystals.Ground
