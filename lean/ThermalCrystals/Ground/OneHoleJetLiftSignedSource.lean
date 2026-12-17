import ThermalCrystals.Ground.OneHoleJetLiftDisplaced
import ThermalCrystals.Ground.OneHoleJetLiftForm
import ThermalCrystals.Ground.OneHoleJetTailGates

/-! # The actual signed increment against a single masked column

The shift and the increment stay together. The bound is independent of
the shift, of the weights inside the half-width gate and of the cell.
Only the ambient multipliers commute. No transverse commutator is used.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
attribute [local instance] InnerProductSpace.complexToReal

/-- The concrete L² fibre and its complex restriction have the same
real pairing. Normalize before using conjugate symmetry. -/
private theorem signed_real_pair {S : Lattice} {n : ℕ} (x y : ColumnSpace S n) :
    inner ℝ x y = (inner ℂ y x).re := by
  let native : InnerProductSpace ℝ (ColumnSpace S n) := MeasureTheory.L2.innerProductSpace
  let restricted : InnerProductSpace ℝ (ColumnSpace S n) := InnerProductSpace.complexToReal
  have eq : @inner ℝ _ native.toInner x y = @inner ℝ _ restricted.toInner x y :=
    (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
      _ _ native x y).trans
    (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
      _ _ restricted x y).symm
  exact eq.trans ((real_inner_eq_re_inner ℂ x y).trans (inner_re_symm (𝕜 := ℂ) x y))

private theorem signed_gate_commute (S : Lattice) (n : ℕ) (z : Cell) (s : ℝ) (W β : Rep n)
    (t : ℝ) (v : ColumnSpace S n) :
    let K := (gateCLM S n W).comp (oneHoleSmoothMask S n z s)
    K ((t : ℂ) • v - columnMult S β v) = (t : ℂ) • K v - columnMult S β (K v) := by
  intro K
  rw [map_sub,map_smul]
  refine congrArg ((t : ℂ) • K v - ·) ?_
  simp only [K,ContinuousLinearMap.comp_apply,gateCLM_apply,oneHoleSmoothMask_eq_columnMult]
  rw [columnMult_comm (oneHoleSmoothRep z s n) β,columnMult_comm W β]

/-- Apply the displaced form bound on the image of one half-width gate.
The vector a is the carrier lift of the gated f. -/
theorem oneHole_lift_signed_source {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let s := δ / 2 / (l : ℝ)
        let t := shift + oneHoleNuclearPart M l hl g z 0
        let β := E.oneHoleIncrementRep η hη c
        ∀ᵐ x : Phys, ‖x‖ ≤ r_obs/4 → ∀ W : Rep n,
          let K := (gateCLM S n W).comp (oneHoleSmoothMask S n z s)
          ∀ a f : Q.Carrier, Q.evaluation a = K (Q.evaluation f) →
          inner ℝ (K ((t : ℂ) • Q.evaluation f - columnMult S (β x) (Q.evaluation f)))
              (K (Q.evaluation f)) ≤ ‖a‖^2 + C * ‖K (Q.evaluation f)‖^2 := by
  have hρ := hη.radius_pos
  have size : ‖toCoordCLM Λ‖ * r_obs < δ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : r_obs ≤ r_obs+2*ρ)
      (norm_nonneg _)) hfit
  obtain ⟨C,L₁,hC,lower⟩ := oneHole_lift_regular_lower M c hc hr (by linarith) size
  obtain ⟨L₂,clear⟩ := oneHole_lift_clear_increment_of_fit M c hc
    (δ := δ/2) η hη hr (by linarith) hclear
  refine ⟨C,max L₁ L₂,hC,?_⟩
  intro l hl hL E g shift Q S n z s t β
  have hs : 0 < s := div_pos (by positivity) (Nat.cast_pos.mpr (show 0 < l from hl))
  filter_upwards [lower l hl ((le_max_left _ _).trans hL) E g] with x low hx W K a f ev
  have dom : OneHoleFormDomain z s (Q.evaluation a) := by
    have d := Q.evaluation_mem a
    refine ⟨d.fermion,d.memH1,d.kin_summable,?_⟩
    rw [ev]
    have gate (v : ColumnSpace S n) :
        K v = oneHoleSmoothMask S n z s (gateCLM S n W v) := by
      simp only [K,ContinuousLinearMap.comp_apply,gateCLM_apply,oneHoleSmoothMask_eq_columnMult]
      exact columnMult_comm _ _ _
    rw [gate]
    exact oneHoleSmoothMask_exterior S n z hs _
  have pair := oneHole_lift_form_pair E g c x _ shift Q a a (β x) s dom
    (clear l hl ((le_max_right _ _).trans hL) E g x (by linarith))
  let G := (t : ℂ) • Q.evaluation a - columnMult S (β x) (Q.evaluation a)
  have self : (inner ℂ a a).re = ‖a‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) a
  have bound : -C * ‖Q.evaluation a‖^2 ≤ ‖a‖^2 - (inner ℂ (Q.evaluation a) G).re := by
    calc
      _ ≤ E.oneHoleRegularForm g z (twoHoleSiteCharge M l hl z) x (Q.evaluation a) :=
        low hx (Q.evaluation a) dom
      _ = (inner ℂ a a - inner ℂ (Q.evaluation a) G).re :=
        (E.re_oneHoleRegularFormPair g z s _ x dom).symm.trans (congrArg Complex.re pair)
      _ = _ := by rw [Complex.sub_re,self]
  have commute : K ((t : ℂ) • Q.evaluation f - columnMult S (β x) (Q.evaluation f)) = G := by
    unfold G
    rw [ev]
    exact signed_gate_commute S n z s W (β x) t (Q.evaluation f)
  rw [commute,← ev,signed_real_pair]
  linarith only [bound]

end ThermalCrystals.Ground
