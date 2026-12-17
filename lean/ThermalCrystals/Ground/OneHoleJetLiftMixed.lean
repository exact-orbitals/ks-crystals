import ThermalCrystals.Ground.OneHoleJetLiftWeakColumns
import ThermalCrystals.Ground.OneHoleJetLiftSecond
import ThermalCrystals.Ground.OneHoleJetLiftCutRows
import ThermalCrystals.Ground.OneHoleJetLiftPayment

/-! # Two mixed derivatives of the physical one-hole mode

The forcing is differentiated once after the compact cutoff. The error
graph uses count power q+1 and one fewer spectator mask. Both graphs use
the same shift, the same original quarter-width row and the same tag ball.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private source_sub from ThermalCrystals.Ground.OneHoleJetLiftWeakColumns
variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Graph representatives through level two for the complete cut mode. -/
def OneHoleMixedRows (I : F →L[ℝ] H) (K : H →L[ℝ] H)
    (w : energyGraph n I) (ψ : Cutoff n) (B : ℝ) : Prop :=
  ∃ (b : energyGraph n I) (v : Fin n → energyGraph n I) (z : Fin n → Fin n → energyGraph n I),
    energyValue I b = cutColumn ψ (K.compLpL 2 volume (energyValue I w)) ∧ ‖b‖ ≤ B ∧
    (∀ i, energyValue I (v i) = energyGradient I i b) ∧ (∀ i, ‖v i‖ ≤ B) ∧
    (∀ i j, energyValue I (z i j) = energyGradient I j (v i)) ∧ (∀ i j, ‖z i j‖ ≤ B)

theorem oneHole_gradient_of_value (I : F →L[ℝ] H) {u v : energyGraph n I}
    (h : energyValue I u = energyValue I v) (j : Fin n) :
    energyGradient I j u = energyGradient I j v := by
  have a := difference_tendsto _ _ (energyValue_gradient I u) j
  rw [h] at a
  exact tendsto_nhds_unique a (difference_tendsto _ _ (energyValue_gradient I v) j)

/-- The first summand comes from differentiating the cut force and the
chart commutator. The only IMS summand is the error graph bound Y. -/
theorem oneHole_mixed_of_cut_rows (I : F →L[ℝ] H) (D : F → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D (A (A f))) (ψ : Cutoff n) (inside : tsupport (⇑ψ) ⊆ U)
    {B Y T : ℝ} (target : OneHoleCutRows I K w ψ B) (err : OneHoleCutRows I J w ψ Y)
    (dG : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN (cutColumn ψ (K.compLpL 2 volume G)) (fun i => dG i))
    (cost : ∀ i, ‖dG i‖ ≤ T) :
    OneHoleMixedRows I K w ψ
      (max B (Real.sqrt 2 * (T + Real.sqrt 2 * B) + Real.sqrt C * (Real.sqrt 2 * Y))) := by
  obtain ⟨b,v,r,ev,hb,read,paid,obs,hr⟩ := target
  obtain ⟨_,u,_,_,_,errRead,errPaid,-⟩ := err
  let W := cutEnergy I ψ w
  let P := cutColumn ψ G - chartError I ψ w
  let dP := fun j => dG j - energyGradient I j r
  have src : HasHilbertWeakGradientN (K.compLpL 2 volume P) (fun i => dP i) := by
    dsimp only [P]
    rw [map_sub,cutColumn_compLp,← obs]
    exact source_sub _ _ dG (fun i => energyGradient I i r) weak (energyValue_gradient I r)
  have price (j : Fin n) : ‖dP j‖ ≤ T + Real.sqrt 2 * B :=
    (norm_sub_le _ _).trans (add_le_add (cost j) (((energyGradient I j).le_opNorm r).trans
      (mul_le_mul (energyGradient_norm_le I j) hr (norm_nonneg _) (Real.sqrt_nonneg _))))
  have step (i j : Fin n) : ∃ z : energyGraph n I, energyValue I z = energyGradient I j (v i) ∧
      ‖z‖ ≤ Real.sqrt 2 * (T + Real.sqrt 2 * B) + Real.sqrt C * (Real.sqrt 2 * Y) := by
    obtain ⟨z,hz,h⟩ := oneHole_lift_second_graph I A K compat J C sym ims W P dP src i j
      (v i) (u i) (read i) (errRead i)
      (oneHole_lift_difference_law I A K compat D range w G U base ψ inside (EuclideanSpace.single j 1))
    exact ⟨z,hz,h.trans (add_le_add (mul_le_mul_of_nonneg_left (price j) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (errPaid i) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)))⟩
  choose z hz hzB using step
  refine ⟨b,v,z,?_,hb.trans (le_max_left _ _),?_,fun i => (paid i).trans (le_max_left _ _),
    hz,fun i j => (hzB i j).trans (le_max_right _ _)⟩
  · rw [ev,cutEnergy_value,cutColumn_compLp]
  · have eq : energyValue I b = energyValue I (transverseMask I A K compat W) :=
      ev.trans (transverseMask_value I A K compat W).symm
    intro i
    rw [oneHole_gradient_of_value I eq i,transverseMask_gradient]
    exact read i

-- Identify the masked source with the cut column before specializing
-- the fibre to the spectator space.
private theorem mixed_cut_gradient (ψ : Cutoff n) (K : H →L[ℝ] H) (G : Column n H)
    (dG : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN (tagMaskedColumn ψ K G) (fun i => dG i)) :
    HasHilbertWeakGradientN (cutColumn ψ (K.compLpL 2 volume G)) (fun i => dG i) :=
  weak

end LiftRegularity

/-- Two mixed levels on the original chart. The actual target mask has
index m+3, the IMS error mask m+2 at count weight q+1. -/
theorem oneHole_lift_second_paid {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D : ℝ) (d p q m : ℕ),
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+3)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ ψ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R → (∀ X, |ψ X| ≤ D) →
            (∀ i X, |cutDeriv i ψ X| ≤ D) → (∀ i j X, |cutDeriv j (cutDeriv i ψ) X| ≤ D) →
            (∀ i j k X, |cutDeriv k (cutDeriv j (cutDeriv i ψ)) X| ≤ D) →
            OneHoleMixedRows I K w ψ B := by
  refine Exists.elim (oneHole_lift_higher_forcing_paid M c hc hδ η hη hr hfit hclear)
    (fun r source => ?_)
  refine ⟨r,source.1,source.2.1,source.2.2.1,?_⟩
  intro R hR le shift D d p q m
  have hRo : R ≤ r_obs / 4 := le.trans source.2.2.1
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q (m+2))
    (fun C byGate => ?_)
  refine Exists.elim byGate (fun L₀ gates => ?_)
  refine Exists.elim (oneHole_lift_cut_rows M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q (m+1)) (fun B byTarget => ?_)
  refine Exists.elim byTarget (fun L₁ target => ?_)
  refine Exists.elim (oneHole_lift_cut_rows M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p (q+1) m) (fun Y byError => ?_)
  refine Exists.elim byError (fun L₂ err => ?_)
  refine Exists.elim (source.2.2.2 R hR le shift D d p q (m+1)) (fun T byForce => ?_)
  refine Exists.elim byForce (fun L₃ force => ?_)
  refine ⟨max B (Real.sqrt 2 * (T + Real.sqrt 2 * B) + Real.sqrt C * (Real.sqrt 2 * Y)),
    max (max L₀ L₁) (max L₂ L₃),target.1.trans (le_max_left _ _),?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode ψ inside hψ dψ ddψ dddψ
  have h01 := max_le_iff.mp (max_le_iff.mp hL).1
  have h23 := max_le_iff.mp (max_le_iff.mp hL).2
  let t := δ / 2 / (l : ℝ)
  let N := E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ)
  let J := (oneHoleLiftGateMap S z t N (m+2)).restrictScalars ℝ
  let H := fun f : Q.Carrier => OneHoleLiftTest z t (δ / 4 / (l : ℝ)) (Q.evaluation f)
  let G := originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w
  have mainRow : OneHoleCutRows I K w ψ B :=
    target.2 l hl h01.2 E g Q a χ w F mode ψ inside hψ dψ ddψ dddψ
  have errRow : OneHoleCutRows I J w ψ Y :=
    err.2 l hl h23.1 E g Q a χ w F mode ψ inside hψ dψ ddψ dddψ
  refine Exists.elim (gates.2 l hl h01.1 E g shift Q) (fun A gate => ?_)
  refine Exists.elim (force.2 l hl h23.2 E g Q a χ w F mode ψ inside hψ dψ ddψ)
    (fun dG grad => ?_)
  have compat : I.comp A = K.comp I := gate.1
  have weak := mixed_cut_gradient ψ K G dG grad.1
  exact oneHole_mixed_of_cut_rows I H w G (ball 0 R) mode.law A K J C compat
    gate.2.1 gate.2.2.2 gate.2.2.1 ψ inside (B := B) (Y := Y) (T := T)
    mainRow errRow dG weak grad.2

end ThermalCrystals.Ground
