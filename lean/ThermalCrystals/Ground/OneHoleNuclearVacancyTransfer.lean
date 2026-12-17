import ThermalCrystals.Ground.OneHoleNuclearFibreCoulomb
import ThermalCrystals.WeightedShellGateKinetic

/-! # A replacement estimate without an auxiliary neutral packet

The orbitals in the replacement are supported outside a smaller hole at c.
The observation nucleus stays inside the probe. The only change in the
spectral shift compared to the neutral problem is the uniform one-hole
lower bound D. Its contribution multiplies mass alone.
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate Transport

private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => spectators M l
local notation "Ferm" => FermionSpace S N

private theorem shell_action (E : GroundCell M l hl) (c : Phys) (χ : WardPilot.Profile S)
    (j : ℕ) (u R : Ferm) (hu : sectorMemH2 S u.val)
    (hR : ∀ᵐ q ∂fermionConfigMeasure S N,
      R.val q = sectorKinOp S u.val hu q + (oneHoleNuclear_fibrePotential E c q : ℂ) * u.val q) :
    let G := physicalShell S N χ.val j
    (G (R - fermionKin S u hu)).val =ᵐ[fermionConfigMeasure S N] fun q =>
      (oneHoleNuclear_fibrePotential E c q : ℂ) * (G u).val q := by
  intro G
  let K := fermionKin S u hu
  let F : C(ℝ, ℝ) := ⟨shellGate j, (shellGate_smooth j).continuous⟩
  filter_upwards [hR, Lp.coeFn_sub R.val K.val, countMultiplier_ae S χ.val F (R - K),
    countMultiplier_ae S χ.val F u] with q hr hsub hs hg
  let b := (F (∑ i, χ.val (q i).1) : ℂ)
  change R.val q = K.val q + (oneHoleNuclear_fibrePotential E c q : ℂ) * u.val q at hr
  change (R - K).val q = R.val q - K.val q at hsub
  change (G (R - K)).val q = b * (R - K).val q at hs
  change (G u).val q = b * u.val q at hg
  change (G (R - K)).val q = (oneHoleNuclear_fibrePotential E c q : ℂ) * (G u).val q
  rw [hs, hg, hsub, hr]
  ring

private theorem shell_vacancy {n : ℕ} {L : Lattice} {U : Set Cell}
    (χ : C(Cell, ℝ)) (j : ℕ) (u : FermionSpace L n)
    (h : ∀ᵐ q ∂fermionConfigMeasure L n, u.val q ≠ 0 → taggedCount U q = 0) :
    ∀ᵐ q ∂fermionConfigMeasure L n, (physicalShell L n χ j u).val q ≠ 0 →
      taggedCount U q = 0 := by
  let F : C(ℝ, ℝ) := ⟨shellGate j, (shellGate_smooth j).continuous⟩
  filter_upwards [h, countMultiplier_ae L χ F u] with q hq hg hn
  apply hq
  intro hz
  change (physicalShell L n χ j u).val q = (F (∑ i, χ (q i).1) : ℂ) * u.val q at hg
  exact hn (by rw [hg, hz, mul_zero])

/-- Single-shell estimate on a slice of the actual residual. No input
bound on the Coulomb commutator is required to form the equation.
The test characterization makes the strong column unique. -/
theorem oneHoleNuclear_selected_shell_transfer {E : GroundCell M l hl} {c : Phys}
    {z Rz : ColumnSpace S N} (hres : IsOneHoleSpectatorResidual E c z Rz)
    {a D : ℝ} (ha : 0 < a) (fit : 2 * a < greenInjectivityRadius S)
    (vac : HasHole S c (2 * a) z) (floor : OneHoleLowerAt E c a D)
    (k : ℕ) (σ : Fin 2) (χ : WardPilot.Profile S) (j : ℕ)
    (f g : Lp ℂ 2 (spaceSpinMeasure S))
    (hf : sectorMemH2 S (oneElectron S f)) (hg : sectorMemH2 S (oneElectron S g))
    (unit : ‖g‖ = 1)
    (sf : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∈ radialCoreBall S c (2 * a) → f t = 0)
    (sg : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∈ radialCoreBall S c (2 * a) → g t = 0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let u : Ferm := ⟨columnSlice z k σ, hres.opDomain.fermion k σ⟩
    let R : Ferm := ⟨columnSlice Rz k σ, oneHoleNuclear_fibre_source hres k σ⟩
    let G := physicalShell S N χ.val j
    let A := taggedReplacement S f g N
    let v := G u
    let w := A v
    let gate := shellGateKineticKet χ j u (hres.opDomain.memH2 k σ)
    ∃ C : Ferm,
      (∀ x : Ferm, sectorMemH2 S x.val → inner ℂ x C =
        replacementKernel S f g (oneHoleNuclear_fibrePotential E c) x v) ∧
      lam ^ 2 * ‖w‖ ^ 2 ≤
        ‖taggedReplacement S f (probeKinOp S g hg) N v -
          taggedReplacement S (probeKinOp S f hf) g N v + (lam : ℂ) • w +
          A gate + C + A (G R) + (D : ℂ) • w‖ ^ 2 := by
  intro u R G A v w gate
  have hu : sectorMemH2 S u.val := hres.opDomain.memH2 k σ
  have hv : sectorMemH2 S v.val :=
    (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) u hu).choose
  obtain ⟨hd, hkin⟩ := taggedReplacement_graph S f g hf hg v hv
  change sectorMemH2 S w.val at hd
  change fermionKin S w hd - A (fermionKin S v hv) = _ at hkin
  let Vv := G (R - fermionKin S u hu)
  have hp : Vv.val =ᵐ[fermionConfigMeasure S N] fun q =>
      (oneHoleNuclear_fibrePotential E c q : ℂ) * v.val q :=
    shell_action E c χ j u R hu (hres.slice_residual k σ)
  obtain ⟨C, hC, test⟩ := oneHoleNuclear_fibre_commutator E c f g unit v Vv hp hd
  refine ⟨C, test, ?_⟩
  let H := fermionKin S w hd + (C + A Vv)
  have action : ∀ᵐ q ∂fermionConfigMeasure S N, H.val q =
      sectorKinOp S w.val hd q + (oneHoleNuclear_fibrePotential E c q : ℂ) * w.val q := by
    filter_upwards [hC, Lp.coeFn_add (fermionKin S w hd).val (C + A Vv).val] with q hc hh
    exact (show H.val q = _ from hh).trans (congrArg (sectorKinOp S w.val hd q + ·) hc)
  have hvac : ∀ᵐ q ∂fermionConfigMeasure S N,
      u.val q ≠ 0 → taggedCount (radialCoreBall S c (2 * a)) q = 0 := by
    filter_upwards [ae_columnMeasure_iff.mp vac k σ, columnSlice_ae z k σ] with q hq h
    change columnSlice z k σ q ≠ 0 → _
    rw [h]
    exact hq
  have hw := oneHoleNuclear_replacement_vacant c ha fit f g sf sg v
    (shell_vacancy χ.val j u hvac)
  have bound : lam * ‖w‖ ≤ ‖H + ((lam + D : ℝ) : ℂ) • w‖ :=
    oneHoleNuclear_sector_hole_shift E c floor w.val H.val w.prop hd hw action lam
  have id : H + ((lam + D : ℝ) : ℂ) • w =
      taggedReplacement S f (probeKinOp S g hg) N v -
        taggedReplacement S (probeKinOp S f hf) g N v + (lam : ℂ) • w +
        A gate + C + A (G R) + (D : ℂ) • w := by
    have hg' : gate = fermionKin S v hv - G (fermionKin S u hu) := rfl
    rw [← hkin, hg', Complex.ofReal_add, add_smul]
    simp only [H, Vv, map_sub]
    abel
  rw [id] at bound
  rw [← mul_pow]
  exact (sq_le_sq₀ (mul_nonneg hlam (norm_nonneg _)) (norm_nonneg _)).mpr bound

end ThermalCrystals.Ground
