module

public import ThermalCrystals.SpectatorTransferGraph
public import ThermalCrystals.TaggedHessianKinetic

/-!
# The kinetic operator on the transfer of an eigenstate

For `B_f = a†(f) J a(u)` and an H² state `ψ` with `Kψ = Eψ − Vψ`,

`K (B_f ψ) = B_{Kf} ψ + E B_f ψ − B_f (Vψ) − a†(f) J a(Ku) ψ + a†(f) [K, J] a(u) ψ`. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open SmoothMultiplier RadialCountCutoff Interacting
/-- The value of the damping at a configuration. -/
theorem periodicDamping_value (g : WeightedDerivatives.Profile S) (ε : ℝ) {n : ℕ} (q : SectorConfig n) :
    periodicDamping (n := n) ε g q = Real.exp (-ε * ∑ i, g.val (q i).1 ^ 4) := by
  change Real.exp (-ε * profileCount _ q) = _
  rw [profileCount_value]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change (g.val (q i).1 * g.val (q i).1) * (g.val (q i).1 * g.val (q i).1) = _
  ring

theorem mult_periodicDamping (g : WeightedDerivatives.Profile S) {ε : ℝ} (hε : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (profile : ∀ x, g.val x = h (pos x)) {n : ℕ} (y : FermionSpace S n) :
    mult S (periodicDamping ε g) y.val = (sectorDamping S n hε hh hp y).val := by
  apply Lp.ext
  filter_upwards [sectorDamping_ae S hε hh hp y, mult_ae S (periodicDamping ε g) y.val] with q hj hm
  rw [hj, hm, periodicDamping_value]
  simp only [profile, spectatorWeight]

theorem annihilate_eq_adjoint (S : Lattice) (n : ℕ) (u : SpinOrbital S) (hu : ‖u‖ = 1) :
    annihilate S n u hu = (createMode u).adjoint := by
  rw [createMode_unit u hu, ContinuousLinearMap.adjoint_adjoint]

/-- The commutator `[K, J] z` is antisymmetric if `z` is. -/
theorem correction_fermionic (g : WeightedDerivatives.Profile S) {ε : ℝ} (hε : 0 ≤ ε)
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
/-- The identity for `K (B_f ψ)`. -/
theorem dampedTransfer_residual (S : Lattice) {n : ℕ} (f u : SpinOrbital S) (hu : ‖u‖ = 1)
    (hf : sectorMemH2 S (oneElectron S f)) (hku : sectorMemH2 S (oneElectron S u))
    (g : WeightedDerivatives.Profile S) {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (profile : ∀ x, g.val x = h (pos x))
    (ψ : FermionSpace S (n+1)) (hψ : sectorMemH2 S ψ.val) (E : ℂ) (Vψ : FermionSpace S (n+1))
    (eigen : sectorKinOp S ψ.val hψ = E • ψ.val - Vψ.val) :
    let J := sectorDamping S n hε hh hp
    let z := annihilate S n u hu ψ
    ∃ w : FermionSpace S n, w.val = correction S (periodicDampingDerivatives ε g) z.val ∧
    ∃ hv : sectorMemH2 S (replacement S n u hu J f ψ).val,
      sectorKinOp S (replacement S n u hu J f ψ).val hv =
        (replacement S n u hu J (kineticOrbital S f hf) ψ).val + E • (replacement S n u hu J f ψ).val
          - (replacement S n u hu J f Vψ).val
          - (createMode f (J ((createMode (kineticOrbital S u hku)).adjoint ψ))).val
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
  let a₁ := (createMode (kineticOrbital S u hku)).adjoint ψ
  let y : FermionSpace S n := E • z - annihilate S n u hu Vψ - a₁
  have hy : c • ((insertMode S n u).adjoint (sectorKinOp S ψ.val hψ) -
      (insertMode S n (kineticOrbital S u hku)).adjoint ψ.val) = y.val := by
    have e1 : (annihilate S n u hu ψ).val = c • (insertMode S n u).adjoint ψ.val := by
      rw [same]; exact createMode_adjoint_val S u ψ
    have e2 : (annihilate S n u hu Vψ).val = c • (insertMode S n u).adjoint Vψ.val := by
      rw [same]; exact createMode_adjoint_val S u Vψ
    have e3 : a₁.val = c • (insertMode S n (kineticOrbital S u hku)).adjoint ψ.val :=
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
  simp only [replacement, ContinuousLinearMap.coe_comp, Function.comp_apply]
  abel

end ThermalCrystals.Spectator
