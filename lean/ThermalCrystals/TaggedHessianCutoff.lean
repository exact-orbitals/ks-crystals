module

public import ThermalCrystals.TaggedHessianFourier
public import ThermalCrystals.OneElectronCutoff

/-! # The kinetic energy of a localized plane wave

The removed orbital is a plane wave times a smooth cutoff. Applying the kinetic energy to it gives
the kinetic energy of the plane wave and terms in which the cutoff is differentiated. Moved to the
wave function, these terms contain at most one derivative of it and no factor of the frequency. -/

@[expose] public noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting SmoothMultiplier ForceBalance
private abbrev headEquiv := MeasurableEquiv.piUnique (fun _ : Fin 1 => SpaceSpin)
/-- Removing an electron from the localized plane wave is removing it from the plane wave after
multiplication by the cutoff. -/
theorem remove_cutoff (S : Lattice) {n : ℕ} (θ : C(Cell,ℝ)) (s : Fin 2) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S (n+1)) :
    (insertMode S n (cutoffPlaneWave S θ s k)).adjoint u =
      (insertMode S n (planeWaveMode S s k)).adjoint (mult S (tagCut 0 θ) u) := by
  rw [cutoffPlaneWave,removal_multiplier]
  congr 1

theorem oneElectron_cutoff (S : Lattice) (θ : C(Cell,ℝ)) (s : Fin 2) (k : Fin 3 → ℤ) :
    oneElectron S (cutoffPlaneWave S θ s k) = mult S (tagCut 0 θ) (oneElectron S (planeWaveMode S s k)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (cutoffPlaneWave S θ s k) (spaceSpinMeasure_piUnique S),
    Lp.coeFn_compMeasurePreserving (planeWaveMode S s k) (spaceSpinMeasure_piUnique S),
    (spaceSpinMeasure_piUnique S).quasiMeasurePreserving.ae (cutoffPlaneWave_ae S θ s k),
    mult_ae S (tagCut 0 θ) (oneElectron S (planeWaveMode S s k))] with q hf he hq hm
  exact hf.trans (hq.trans ((congrArg ((θ (q 0).1:ℂ) * ·) he.symm).trans hm.symm))

private theorem kin_remove_difference {X : Type*} [AddCommGroup X] {s₁ s₂ t v w : X}
    (h : s₁-s₂ = t+v-w) (id : t=s₁) : s₂-w = -v := by
  subst t
  calc
    s₂-w = -(s₁-s₂)+s₁-w := by abel
    _ = -(s₁+v-w)+s₁-w := by rw [h]
    _ = -v := by abel

theorem clipped_mode_graph (S : Lattice) (P : WeightedDerivatives.Profile S) (s : Fin 2) (k : Fin 3 → ℤ) :
    sectorMemH2 S (oneElectron S (cutoffPlaneWave S P.val s k)) := by
  rw [oneElectron_cutoff,oneElectron_planeWave]
  exact (graph_mult S (tagCutJet 0 P) _ (sectorMode_memH2 S (fun _ => s) (fun _ => k))).choose

theorem bare_mode_graph (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) :
    sectorMemH2 S (oneElectron S (planeWaveMode S s k)) := by
  rw [oneElectron_planeWave]
  exact sectorMode_memH2 S (fun _ => s) (fun _ => k)

theorem bare_mode_energy (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) :
    kineticOrbital S (planeWaveMode S s k) (bare_mode_graph S s k) = (S.kin 0 k : ℂ) • planeWaveMode S s k := by
  let U := Lp.compMeasurePreservingₗᵢ (E:=ℂ) (p:=2) ℂ headEquiv (spaceSpinMeasure_piUnique S)
  apply U.injective
  rw [map_smul]
  change oneElectron S (kineticOrbital S _ _) = _ • oneElectron S _
  rw [oneElectron_kineticOrbital]
  simp only [oneElectron_planeWave,sectorKinOp_mode]
  simp [sectorSymbol]

/-- **The commutator with the cutoff.** The difference of the two kinetic terms is the removal
from the plane wave of the first-order operator `correction`. -/
theorem cutoff_removal_commutator (S : Lattice) {n : ℕ} (P : WeightedDerivatives.Profile S) (s : Fin 2)
    (k : Fin 3 → ℤ) (u : SpaceSpinL2 S (n+1)) (hu : sectorMemH2 S u) :
    let f := cutoffPlaneWave S P.val s k
    let e := planeWaveMode S s k
    let D := tagCutJet (0 : Fin (n+1)) P
    (insertMode S n (kineticOrbital S f (clipped_mode_graph S P s k))).adjoint u -
      (S.kin 0 k : ℂ) • ((insertMode S n f).adjoint u) =
      -((insertMode S n e).adjoint (correction S D u)) := by
  intro f e D
  let G := mult S (tagCut (0 : Fin (n+1)) P.val)
  obtain ⟨hg,gg⟩ := graph_mult S D u hu
  obtain ⟨df,fg⟩ := removeMode_graph S f (clipped_mode_graph S P s k) u hu
  obtain ⟨de,eg⟩ := removeMode_graph S e (bare_mode_graph S s k) (G u) hg
  have eqn := remove_cutoff S P.val s k u
  change (insertMode S n f).adjoint u = (insertMode S n e).adjoint (G u) at eqn
  have same : sectorKinOp S _ df = sectorKinOp S _ de := by
    simp only [eqn]
  rw [fg,eg] at same
  rw [bare_mode_energy,insertMode_smul,ContinuousLinearMap.adjoint.map_smulₛₗ,smul_apply,
    Complex.conj_ofReal,gg,map_add] at same
  change _ - (S.kin 0 k:ℂ) • _ = _
  rw [eqn]
  exact kin_remove_difference same (remove_cutoff S P.val s k (sectorKinOp S u hu)).symm

end ThermalCrystals.Spectator
