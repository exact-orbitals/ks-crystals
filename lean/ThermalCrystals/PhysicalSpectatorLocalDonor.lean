import ThermalCrystals.PhysicalSpectatorLocalDonorNet
import ThermalCrystals.PhysicalSpectatorLocalDonorHamiltonian

/-! A fixed finite bank of smooth, normalized physical donors for the
spectator transfer. The bank has uniform support, graph and occupation
bounds on the actual full and fixed-spin Gibbs traces. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator BlobBudget

/-- An actually occupied donor in a fixed primitive collar. The same mode
has the physical Hilbert norm, spin support and the uniform kinetic graph
required for the transfer energy estimate. -/
theorem uniform_localized_donor {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0<β) (hN : NewtonEnclosedMassLaw) :
    ∃ (u : Phys → ℝ) (hu : UnitBlob u) (a : ℝ) (ha : 0<a) (P : Finset Phys) (p R K : ℝ),
      0<p ∧ ∀ l (hl : 1≤l) (B : GibbsCell M β l hl), let S := Λ.supercell l hl
      ∃ (s : Fin 2) (z : Phys), z ∈ P ∧ let V := donorTranslate (donorSpatialPacket hu S ha) (greenProjection S z)
        let f := donorSpinLift S s V
        ‖f‖=1 ∧ p≤B.donorOccupation f ∧
        (∃ g : sectorMemH2 S (oneElectron S f), ‖probeKinOp S f g‖ ≤ K) ∧
        (∀ θ, θ ∉ greenProjection S '' closedBall 0 R → V θ=0) ∧
        (∀ᵐ q ∂spaceSpinMeasure S, f q = if q.2=s then V q.1 else 0) := by
  classical
  obtain ⟨u,hu,a,ha,P,p,hp,clear,bank⟩ := uniform_finite_donor_bank M hβ hN
  let w := blobRoot u a 0
  obtain ⟨smooth,compact,supp⟩ := compact_donor_root_spec hu ha
  let K := packetGraphPrice w
  have kin := compact_packet_graph_budget smooth compact supp
  let R := (∑ z ∈ P, ‖z‖) + a
  refine ⟨u,hu,a,ha,P,p,R,K,hp,fun l hl B => ?_⟩
  let S := Λ.supercell l hl
  have hsr : a<greenInjectivityRadius S := by
    rw [window_supercell_injectivity]
    exact (show a<greenInjectivityRadius Λ by linarith).trans_le (le_mul_of_one_le_left (greenInjectivityRadius_spec Λ).1.le (by exact_mod_cast hl))
  obtain ⟨s,z,hz,unit,occ⟩ := bank l hl B
  let U := donorTranslate (donorSpatialPacket hu S ha) (greenProjection S z)
  refine ⟨s,z,hz,unit,occ,kin S hsr s (greenProjection S z),fun θ outside => ?_,?_⟩
  · change (periodizedSmear S w (greenProjection S z-θ):ℂ) = 0
    rcases cellWindow_common_lift hu S ha hsr.le 0 (greenProjection S z-θ) with zero | ⟨x,hx,hr,_⟩
    · exact_mod_cast (by simpa only [mul_one] using zero (fun _=>1) : periodizedSmear S w (greenProjection S z-θ)=0)
    · exfalso
      apply outside
      refine ⟨z-x,?_,?_⟩
      · have hs := Finset.single_le_sum (f:=fun y:Phys => ‖y‖) (fun i _ => norm_nonneg i) hz
        have hh : ‖x‖≤a := by simpa using hr.le
        exact mem_closedBall.mpr (by simpa only [dist_zero_right] using (norm_sub_le z x).trans (add_le_add hs hh))
      · have q := donor_projection_add S (z-x) x
        rw [sub_add_cancel] at q
        rw [hx] at q
        exact (eq_sub_of_add_eq q.symm).trans (sub_sub_cancel _ _)
  · filter_upwards [donorSpinLift_ae S s U] with q hq
    rw [hq]
    by_cases hs : q.2=s <;> simp [hs, U] <;> rfl

end ThermalCrystals.PhysicalBoundary
