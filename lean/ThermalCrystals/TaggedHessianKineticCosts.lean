module

public import ThermalCrystals.TaggedHessianCutoff
public import ThermalCrystals.TaggedHessianSpin
public import ThermalCrystals.SpectatorLocalOrbitalRows

/-! # Sums over the plane waves of the kinetic commutators -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting ForceBalance SmoothMultiplier
/-- The sum over the spins and plane waves of the squared norms after the moves is at most the
bound of the squared norms of the new orbitals times the squared norm of the wave function
localized by `θ`. -/
theorem localized_replacement_sum (S : Lattice) {n : ℕ} (θ : C(Cell,ℝ)) (g : Fin 2 → SpinOrbital S)
    {D : ℝ} (bd : ∀ s, ‖g s‖^2 ≤ D) (u : FermionSpace S (n+1)) :
    let A (p : OrbitalIndex) := taggedReplacement S (cutoffPlaneWave S θ p.1 p.2) (g p.1) (n+1)
    let a := θ.comp (⟨Prod.fst,continuous_fst⟩ : C(Cell × Fin 2,Cell))
    Summable (fun p => ‖A p u‖^2) ∧ (∑' p, ‖A p u‖^2) ≤ D*((n+1:ℝ)*‖timesAmplitude S n a u.val‖^2) := by
  intro A a
  let f (p : OrbitalIndex) := cutoffPlaneWave S θ p.1 p.2
  let z (p) := (createMode (f p)).adjoint u
  have cs := (hasSum_weighted_removal S a u).mul_left D
  change HasSum (fun p => D * ‖z p‖^2) _ at cs
  have cmp (p : OrbitalIndex) : ‖A p u‖^2 ≤ D*‖z p‖^2 := by
    have h := ((createMode (g p.1)).le_opNorm (z p)).trans (mul_le_mul_of_nonneg_right (createMode_norm_le _) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (bd _) (sq_nonneg _))
  have hs := Summable.of_nonneg_of_le (fun p => sq_nonneg ‖A p u‖) cmp cs.summable
  exact ⟨hs,(hs.tsum_le_tsum cmp cs.summable).trans_eq cs.tsum_eq⟩

set_option maxHeartbeats 1000000 in
/-- The sum over the plane waves of the squared terms in which the cutoff is differentiated is at
most the number of electrons times the squared norm of a first-order operator applied to the wave
function. -/
theorem cutoff_kinetic_sum (S : Lattice) {n : ℕ} (θ : WeightedDerivatives.Profile S) (g : Fin 2 → SpinOrbital S)
    (unit : ∀ s,‖g s‖=1) (u : FermionSpace S (n+1)) (hu : sectorMemH2 S u.val) :
    let f (p : OrbitalIndex) := cutoffPlaneWave S θ.val p.1 p.2
    let A (p : OrbitalIndex) := taggedReplacement S (f p) (g p.1) (n+1)
    let C (p : OrbitalIndex) := taggedReplacement S (kineticOrbital S (f p) (clipped_mode_graph S θ p.1 p.2)) (g p.1) (n+1) u -
      (S.kin 0 p.2 : ℂ) • (A p u)
    Summable (fun p => ‖C p‖^2) ∧
      (∑' p,‖C p‖^2) ≤ (n+1:ℝ)*‖correction S (tagCutJet (0:Fin (n+1)) θ) u.val‖^2 := by
  intro f A C
  let v := correction S (tagCutJet (0:Fin (n+1)) θ) u.val
  let h (p : OrbitalIndex) := (insertMode S n (planeWaveMode S p.1 p.2)).adjoint v
  let old (p : OrbitalIndex) := (createMode (kineticOrbital S (f p) (clipped_mode_graph S θ p.1 p.2))).adjoint u -
    (S.kin 0 p.2 : ℂ) • ((createMode (f p)).adjoint u)
  have id (p) : (old p).val = -((Real.sqrt (n+1):ℂ) • h p) := by
    have com : (insertMode S n (kineticOrbital S (f p) (clipped_mode_graph S θ p.1 p.2))).adjoint u.val -
        (S.kin 0 p.2 : ℂ) • ((insertMode S n (f p)).adjoint u.val) =
        -((insertMode S n (planeWaveMode S p.1 p.2)).adjoint v) :=
      cutoff_removal_commutator S θ p.1 p.2 u.val hu
    have e1 := createMode_adjoint_val S (kineticOrbital S (f p) (clipped_mode_graph S θ p.1 p.2)) u
    have e2 := createMode_adjoint_val S (f p) u
    change ((createMode (kineticOrbital S (f p) (clipped_mode_graph S θ p.1 p.2))).adjoint u).val -
      (S.kin 0 p.2 : ℂ) • ((createMode (f p)).adjoint u).val = _
    rw [e1, e2]
    change _ = -((Real.sqrt (n+1):ℂ) • (insertMode S n (planeWaveMode S p.1 p.2)).adjoint v)
    rw [sub_eq_iff_eq_add.mp com, smul_add, smul_comm (Real.sqrt (n+1) : ℂ) (S.kin 0 p.2 : ℂ),
      add_sub_cancel_right, smul_neg]
  have col (p : OrbitalIndex) : C p = createMode (g p.1) (old p) := by
    simp only [C,A,taggedReplacement,old,map_sub,map_smul,ContinuousLinearMap.comp_apply]
  have cs := (hasSum_head_removal S v).mul_left (n+1:ℝ)
  change HasSum (fun p => (n+1:ℝ)*‖h p‖^2) _ at cs
  have cmp (p : OrbitalIndex) : ‖C p‖^2 ≤ (n+1:ℝ)*‖h p‖^2 := by
    have h₁ := ((createMode (g p.1)).le_opNorm (old p)).trans (mul_le_mul_of_nonneg_right
      ((createMode_norm_le _).trans_eq (unit _)) (norm_nonneg _))
    rw [one_mul] at h₁
    rw [col]
    apply (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans_eq
    change ‖(old p).val‖^2 = _
    rw [id,norm_neg,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  have hs := Summable.of_nonneg_of_le (fun p => sq_nonneg ‖C p‖) cmp cs.summable
  exact ⟨hs,(hs.tsum_le_tsum cmp cs.summable).trans_eq cs.tsum_eq⟩

end ThermalCrystals.Spectator
