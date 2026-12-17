import ThermalCrystals.PhysicalSpectatorTransferGraph
import ThermalCrystals.SharedTaggedHessianKinetic

/-! # The four-term many-body commutator of the actual damped transfer

For the physical damped transfer `B_f = a†(f) J a(u)` acting on an H²
eigenket `ψ` with `Kψ = Eψ − Vψ`, the kinetic product rule
`dampedTransfer_kinetic_graph` becomes the exact identity

`K (B_f ψ) = B_{Kf} ψ + E B_f ψ − B_f (Vψ) − a†(f) J a(Ku) ψ + a†(f) [K, J] a(u) ψ`

in the fermionic sector. The four terms are the kinetic leading term, the
eigenvalue term, the potential term (to be combined with `V B_f ψ`), the
removed-donor term and the spectator commutator of the damping. The last one
is the physical correction vector `correction` of the damping multiplier,
which lies in the fermionic sector.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
open GateKinetic RadialCountGate PhysicalBoundary
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

/-- The continuous damping representative is the physical damping multiplier. -/
theorem periodicDamping_value (g : WardPilot.Profile S) (ε : ℝ) {n : ℕ} (q : SectorConfig n) :
    periodicDamping (n := n) ε g q = Real.exp (-ε * ∑ i, g.val (q i).1 ^ 4) := by
  change Real.exp (-ε * profileCount _ q) = _
  rw [profileCount_value]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change (g.val (q i).1 * g.val (q i).1) * (g.val (q i).1 * g.val (q i).1) = _
  ring

theorem mult_periodicDamping (g : WardPilot.Profile S) {ε : ℝ} (hε : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (profile : ∀ x, g.val x = h (pos x)) {n : ℕ} (y : FermionSpace S n) :
    mult S (periodicDamping ε g) y.val = (sectorDamping S n hε hh hp y).val := by
  apply Lp.ext
  filter_upwards [sectorDamping_ae S hε hh hp y, mult_ae S (periodicDamping ε g) y.val] with q hj hm
  rw [hj, hm, periodicDamping_value]
  simp only [profile, spectatorWeight]

theorem annihilate_eq_adjoint (S : Lattice) (n : ℕ) (u : Mode S) (hu : ‖u‖ = 1) :
    annihilate S n u hu = (createMode u).adjoint := by
  rw [createMode_unit u hu, ContinuousLinearMap.adjoint_adjoint]

/-- The spectator commutator of the damping lies in the fermionic sector. -/
theorem correction_fermionic (g : WardPilot.Profile S) {ε : ℝ} (hε : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (profile : ∀ x, g.val x = h (pos x)) {n : ℕ} (z : FermionSpace S n) (hz : sectorMemH2 S z.val) :
    correction S (periodicDampingDerivatives ε g) z.val ∈ FermionSpace S n := by
  obtain ⟨d, e⟩ := sectorDamping_graph g hε hh hp profile z hz
  have hk := fermionKin_mem S _ d
  have e2 := mult_periodicDamping g hε hh hp profile (fermionKin S z hz)
  change mult S (periodicDamping ε g) (sectorKinOp S z.val hz) = _ at e2
  rw [e, e2] at hk
  have hJ := (sectorDamping S n hε hh hp (fermionKin S z hz)).property
  have := Submodule.sub_mem _ hk hJ
  simpa using this

set_option maxHeartbeats 1500000 in
/-- **The many-body commutator of the actual damped transfer at an H² eigenket.** -/
theorem dampedTransfer_residual (S : Lattice) {n : ℕ} (f u : Mode S) (hu : ‖u‖ = 1)
    (hf : sectorMemH2 S (oneElectron S f)) (hku : sectorMemH2 S (oneElectron S u))
    (g : WardPilot.Profile S) {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (profile : ∀ x, g.val x = h (pos x))
    (ψ : FermionSpace S (n+1)) (hψ : sectorMemH2 S ψ.val) (E : ℂ) (Vψ : FermionSpace S (n+1))
    (eigen : sectorKinOp S ψ.val hψ = E • ψ.val - Vψ.val) :
    let J := sectorDamping S n hε hh hp
    let z := annihilate S n u hu ψ
    ∃ w : FermionSpace S n, w.val = correction S (periodicDampingDerivatives ε g) z.val ∧
    ∃ hv : sectorMemH2 S (probeTransfer S n u hu J f ψ).val,
      sectorKinOp S (probeTransfer S n u hu J f ψ).val hv =
        (probeTransfer S n u hu J (probeKinOp S f hf) ψ).val + E • (probeTransfer S n u hu J f ψ).val
          - (probeTransfer S n u hu J f Vψ).val
          - (createMode f (J ((createMode (probeKinOp S u hku)).adjoint ψ))).val
          + (createMode f w).val := by
  intro J z
  have same := annihilate_eq_adjoint S n u hu
  have hz' := createMode_adjoint_graph S u hku ψ hψ
  rw [← same] at hz'
  obtain ⟨dz, _⟩ := hz'
  let w : FermionSpace S n :=
    ⟨correction S (periodicDampingDerivatives ε g) z.val, correction_fermionic g hε hh hp profile z dz⟩
  refine ⟨w, rfl, ?_⟩
  obtain ⟨hv, ev⟩ := dampedTransfer_kinetic_graph S f u hu hf hku g hε hh hp profile ψ hψ
  refine ⟨hv, ?_⟩
  rw [ev]
  let c := (Real.sqrt (n+1) : ℂ)
  let a₁ := (createMode (probeKinOp S u hku)).adjoint ψ
  let y : FermionSpace S n := E • z - annihilate S n u hu Vψ - a₁
  have hy : c • ((insertMode S n u).adjoint (sectorKinOp S ψ.val hψ) -
      (insertMode S n (probeKinOp S u hku)).adjoint ψ.val) = y.val := by
    have e1 : (annihilate S n u hu ψ).val = c • (insertMode S n u).adjoint ψ.val := by
      rw [same]; exact createMode_adjoint_val S u ψ
    have e2 : (annihilate S n u hu Vψ).val = c • (insertMode S n u).adjoint Vψ.val := by
      rw [same]; exact createMode_adjoint_val S u Vψ
    have e3 : a₁.val = c • (insertMode S n (probeKinOp S u hku)).adjoint ψ.val :=
      createMode_adjoint_val S _ ψ
    simp only [y, z, Submodule.coe_sub, Submodule.coe_smul, e1, e2, e3, eigen, map_sub, map_smul]
    rw [smul_comm E c]
    simp only [smul_sub]
  rw [hy, mult_periodicDamping g hε hh hp profile y]
  have lin : c • ((FermionSpace S (n+1)).orthogonalProjectionOnto
      (insertMode S n f ((J y).val + w.val))).val = (createMode f (J y) + createMode f w).val := by
    have cm (x : FermionSpace S n) : (createMode f x).val =
        c • ((FermionSpace S (n+1)).orthogonalProjectionOnto (insertMode S n f x.val)).val := rfl
    rw [Submodule.coe_add, cm, cm, map_add, map_add, Submodule.coe_add, smul_add]
  rw [lin]
  simp only [y, map_sub, map_smul, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul]
  simp only [probeTransfer, ContinuousLinearMap.coe_comp, Function.comp_apply]
  abel

end ThermalCrystals.PhysicalSpectator
