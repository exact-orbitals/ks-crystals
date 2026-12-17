import ThermalCrystals.Ground.OneHoleJetLiftResolvent
import ThermalCrystals.Ground.LiftPhysicalModeTrace

/-! # Reduce the signed increment Hessian to a physical kinetic trace

The pole on the signed increment costs one field power and no inverse
radius. The only remaining derivative input is the weak negative half
Laplacian on the original concentric ball.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology ContDiff ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private tag_cost two_cost from ThermalCrystals.Ground.OneHoleJetLiftPayment
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- A local representative of −Δu/2. There is no condition on its values
outside the ball. -/
def OneHoleKineticTrace (R : ℝ) (du : Fin 3 → Column 3 H) (k : Column 3 H) : Prop :=
  ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
    (1/2 : ℝ) • modeKinetic φ (fun i => du i) = ∫ x, φ x • k x

theorem oneHole_kinetic_of_second {R : ℝ} (du : Fin 3 → Column 3 H)
    (dd : Fin 3 → Fin 3 → Column 3 H)
    (grad : ∀ i, HasHilbertWeakGradientN (du i) (fun j => dd i j)) :
    OneHoleKineticTrace R du ((-(1/2) : ℝ) • ∑ i, dd i i) := by
  intro φ sm cp _
  rw [modeKinetic_trace du dd grad φ sm cp,smul_neg,← neg_smul,← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (-(1/2) : ℝ) (∑ i, dd i i),
    Lp.coeFn_finsetSum Finset.univ (fun i => dd i i)] with x h e
  rw [h,Pi.smul_apply,e,Finset.sum_apply,smul_comm]

private theorem trace_law (Z : ℝ) {R : ℝ} (u k : Column 3 H) (du : Fin 3 → Column 3 H)
    (trace : OneHoleKineticTrace R du k) :
    OneHoleTagTrace Z R u (u - parentPrimaryPole Z u + k) du := by
  intro φ sm cp sub z
  have inte (v : Column 3 H) : Integrable (fun x => φ x • v x) :=
    ((Lp.memLp v).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      sm.continuous cp
  rw [show parentPrimaryPole Z u + (u - parentPrimaryPole Z u + k) = u + k by abel,
    ← real_inner_smul_left,trace φ sm cp sub,← inner_add_left,← integral_add (inte u) (inte k)]
  apply congrArg (fun v => inner ℝ v z)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u k] with x h
  rw [h,Pi.add_apply,smul_add]

private theorem trace_mass {Z R A U V : ℝ} (hZ : 0 ≤ Z) (hR : 0 < R) (hA : 0 ≤ A)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (u k : Column 3 H) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => du i))
    (v : Phys → H) (mv : AEStronglyMeasurable v volume)
    (val : (∫⁻ x in ball (0 : Phys) R, ‖v x‖ₑ^2) ≤ ENNReal.ofReal U)
    (kin : (∫⁻ x in ball (0 : Phys) R, ‖k x‖ₑ^2) ≤ ENNReal.ofReal V)
    (lin : ∀ᵐ x ∂volume, x ∈ ball 0 R → ‖u x‖ ≤ A * ‖x‖ * ‖v x‖) :
    let B := 2*((A*(R+Z))^2*U+1^2*V)
    (∫⁻ x in ball (0 : Phys) R, ‖(u - parentPrimaryPole Z u + k : Column 3 H) x‖ₑ^2) ≤
      ENNReal.ofReal B ∧
    (∫⁻ x in ball (0 : Phys) R, ‖u x‖ₑ^2) ≤ ENNReal.ofReal B := by
  intro B
  have bound : ∀ᵐ x ∂volume, x ∈ ball 0 R →
      ‖u x‖ + ‖parentPrimaryPole Z u x‖ ≤ A*(R+Z)*‖v x‖ := by
    filter_upwards [lin,parentPrimaryPole_ae Z u du weak,volume.ae_ne (0 : Phys)] with x e h ne hx
    have pos := norm_pos_iff.mpr ne
    have low := (e hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le hA) (norm_nonneg _))
    rw [h,norm_smul,norm_smul,Real.norm_of_nonneg hZ,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹)]
    have pole : ‖x‖⁻¹ * ‖u x‖ ≤ A * ‖v x‖ := by
      rw [inv_mul_le_iff₀ pos]
      exact (e hx).trans_eq (by ring)
    exact (add_le_add low (mul_le_mul_of_nonneg_left pole hZ)).trans_eq (by ring)
  constructor
  · refine two_cost _ v (⇑k) (C := A*(R+Z)) (J := 1) hU hV mv val kin ?_
    filter_upwards [bound,Lp.coeFn_add (u - parentPrimaryPole Z u) k,
      Lp.coeFn_sub u (parentPrimaryPole Z u)] with x h b c hx
    rw [b,Pi.add_apply,c,Pi.sub_apply,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (h hx)) le_rfl)
  · refine two_cost _ v (⇑k) (C := A*(R+Z)) (J := 1) hU hV mv val kin ?_
    filter_upwards [bound] with x h hx
    rw [one_mul]
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (h hx)).trans
      (le_add_of_nonneg_right (norm_nonneg _))

-- With the gate bound and projection identity fixed, the remaining
-- estimate uses only the Hilbert column.
private theorem signed_trace_projected {Z R A U V D : ℝ} (hZ : 0 ≤ Z) (hR : 0 < R)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (u k : Column 3 H) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => du i)) (trace : OneHoleKineticTrace R du k)
    (v : Phys → H) (mv : AEStronglyMeasurable v volume)
    (val : (∫⁻ x in ball (0 : Phys) R, ‖v x‖ₑ^2) ≤ ENNReal.ofReal U)
    (kin : (∫⁻ x in ball (0 : Phys) R, ‖k x‖ₑ^2) ≤ ENNReal.ofReal V)
    (lin : ∀ᵐ x ∂volume, x ∈ ball 0 R → ‖u x‖ ≤ A * ‖x‖ * ‖v x‖)
    (d : ℕ) (a : Fin (2*d+1)) (χ φ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (inside : tsupport (⇑φ) ⊆ ball 0 R) (cap : OneHoleCutBudget φ D)
    (y : Column (2*d+3) H)
    (proj : y = cutColumn φ (cuspSourceColumn (oneHoleCuspRate Z d) χ
      (jetColumn (normalizedRealMode d a u)))) :
    let C := 2*((A*(R+Z))^2*U+1^2*V)
    let κ := oneHoleCuspRate Z d
    let N := Real.sqrt (D^2 * ((partialWaveArea d).toReal * Real.exp (κ * R)^2 * C))
    OneHoleHessian y (oneHoleResolventCost (2*d+3) κ N) := by
  intro C κ N
  have hC : 0 ≤ C := by unfold C; positivity
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have mass := trace_mass hZ hR hA hU hV u k du weak v mv val kin lin
  let f := u - parentPrimaryPole Z u + k
  rw [proj]
  refine oneHole_hessian_of_tag_trace Z hR u f du weak (trace_law Z u k du trace)
    d a χ plateau φ inside cap hN ?_
  intro ψ sub hψ
  exact ⟨oneHole_radial_row_mass d a hZ χ ψ plateau sub hψ f hC mass.1,
    oneHole_radial_row_mass d a hZ χ ψ plateau sub hψ u hC mass.2⟩

private theorem signed_resolvent_nonneg (n : ℕ) (κ B : ℝ) (hB : 0 ≤ B) :
    0 ≤ oneHoleResolventCost n κ B := by
  have drift : 0 ≤ oneHoleDriftBudget n κ B := Real.sqrt_nonneg _
  dsimp only [oneHoleResolventCost]
  positivity

end LiftRegularity

/-- Only the kinetic trace of the three-dimensional signed product remains
as input. The radius, gate indices and kinetic budget precede the bound
for the lifted Hessian, which in turn precedes the cell and the mode. -/
theorem oneHole_increment_hessian_of_kinetic {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hR : 0 < R) (hRo : R ≤ r_obs/4) (D : ℝ) (d p q m : ℕ)
    {V : ℝ} (hV : 0 ≤ V) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+4)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        let t := shift + oneHoleNuclearPart M l hl g z 0
        ∀ (u k : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
          HasHilbertWeakGradientN u (fun i => du i) →
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (b (E.chartColumn c x)))) →
          OneHoleKineticTrace R du k →
          (∫⁻ x in ball (0 : Phys) R, ‖k x‖ₑ^2) ≤ ENNReal.ofReal V →
          ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
            ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R → OneHoleCutBudget φ D →
              OneHoleHessian (tagMaskedColumn φ K (F - t • energyValue I w)) B := by
  refine Exists.elim (oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear)
    (fun A byInc => ?_)
  refine Exists.elim byInc (fun L₀ inc => ?_)
  refine Exists.elim (oneHole_tag_power_mass M c hc hδ η hη hr hfit hclear R (p+1) q)
    (fun U byMass => ?_)
  refine Exists.elim byMass (fun L₁ ma => ?_)
  let C := 2*((A*(R+Z))^2*U+1^2*V)
  let κ := oneHoleCuspRate Z d
  let N := Real.sqrt (D^2 * ((partialWaveArea d).toReal * Real.exp (κ * R)^2 * C))
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  refine ⟨oneHoleResolventCost (2*d+3) κ N,max L₀ L₁,
    LiftRegularity.signed_resolvent_nonneg (2*d+3) κ N hN,?_⟩
  intro l hl hL E g shift Q S n z I W K b t u k du weak rep trace kin a χ w F mode φ inside cap
  have limits := max_le_iff.mp hL
  let r := δ / 2 / (l : ℝ)
  let T := E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q
  let J := (oneHoleLiftGateMap S z r T (m+4)).restrictScalars ℝ
  refine Exists.elim mode.source (fun P byPair => ?_)
  refine Exists.elim byPair (fun _ byGrad => ?_)
  refine Exists.elim byGrad (fun _ row => ?_)
  have read : ∀ᵐ x ∂volume, x ∈ ball 0 R → P x = b (E.chartColumn c x) := row.2.1
  have lin : ∀ᵐ x ∂volume, x ∈ ball 0 R → ‖u x‖ ≤ A * ‖x‖ * ‖J (P x)‖ := by
    filter_upwards [read,rep] with x e h hx
    rw [h hx,norm_neg,← e hx]
    exact tag_cost E η hη c r_obs z r p q (m+4) (E.oneHoleIncrementRep η hη c x)
      (C := A*‖x‖) (fun v hv => inc.2 l hl limits.1 E v hv x
        ((mem_ball_zero_iff.mp hx).trans_le hRo)) (P x)
  have mass := ma.2 l hl limits.2 E P read (m+4)
  have proj := oneHole_increment_projection mode hR K u rep φ inside
  exact LiftRegularity.signed_trace_projected hc.charge_nonneg hR inc.1 ma.1 hV u k du weak trace
    (fun x => J (P x)) (J.comp_memLp' (Lp.memLp P)).aestronglyMeasurable
    mass kin lin d a χ φ mode.plateau inside cap (tagMaskedColumn φ K (F - t • energyValue I w)) proj

end ThermalCrystals.Ground
