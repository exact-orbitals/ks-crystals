import ThermalCrystals.Ground.OneHoleNuclearVacancyTransfer
import ThermalCrystals.Ground.OneHoleNuclearOffCentreGeometry
import ThermalCrystals.Ground.AuxiliaryHoleRemovalStatements
import ThermalCrystals.SharedWardPeriodicProfile

/-! # The actual off-centre Fourier probe and a single shell bank

All anchors are in the observation patch. The separate protected vacancy
is at the old tag. No auxiliary hole at the observation nucleus is used.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate Transport

/-- The profile used by the replacement has exactly the requested value. -/
def oneHoleNuclear_original_profile (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (y : Phys)
    (fit : ChartFits S (2 * r₀)) : WardPilot.Profile S :=
  SharedWard.periodicProfile S (f := s3aNuclearCutoff S hr₀ y)
    (s3aNuclearCutoff_toCell_contDiff S hr₀ y fit)

private theorem vacancy_average {L : Lattice} {n J : ℕ} (hJ : 0 < J)
    (v : FermionSpace L n) (f : Lp ℂ 2 (spaceSpinMeasure L))
    (g : Fin J → Lp ℂ 2 (spaceSpinMeasure L)) (lam : ℝ) (P : Fin J → ℝ)
    (vac : annihilatorSquare L f v.val / 2 ≤
      (J : ℝ)⁻¹ * ∑ k, ‖taggedReplacement L f (g k) n v‖ ^ 2)
    (per : ∀ k, lam ^ 2 * ‖taggedReplacement L f (g k) n v‖ ^ 2 ≤ P k) :
    lam ^ 2 * annihilatorSquare L f v.val ≤ 2 * ((J : ℝ)⁻¹ * ∑ k, P k) := by
  calc
    _ ≤ lam ^ 2 * (2 * ((J : ℝ)⁻¹ * ∑ k, ‖taggedReplacement L f (g k) n v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [vac]) (sq_nonneg _)
    _ = 2 * ((J : ℝ)⁻¹ * ∑ k, lam ^ 2 * ‖taggedReplacement L f (g k) n v‖ ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => per k) (by positivity)) (by norm_num)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => spectators M l
local notation "Ferm" => FermionSpace S N

/-- A physical kinetic square for a spin and Fourier mode of the original
cutoff, reduced to an anchor average. The bank is fixed before the mode.
The particle multiplicity is already inside annihilatorSquare. -/
theorem oneHoleNuclear_original_probe_cost (E : GroundCell M l hl) (c : Phys)
    {ρ_c Z δ r₀ b D : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (hr₀ : 0 < r₀) (hρ : 2 * r₀ ≤ ρ_c) (hole : 2 * r₀ ≤ oneHolePhysRadius Λ δ)
    (hb : 0 < b) (wide : 2 * r₀ ≤ b) (fit : 2 * b < greenInjectivityRadius S)
    (chart : ChartFits S (2 * r₀)) (floor : OneHoleLowerAt E c r₀ D) (hN : 2 ≤ N)
    (k : ℕ) (a : Fin (2 * k + 1))
    {Rz : ColumnSpace S N} (hres : IsOneHoleSpectatorResidual E c (oneHoleMaskedTrace E c Z δ k a) Rz)
    (p : (_ : M.Site) × (Fin 3 → ℤ))
    (hne : greenProjection S c ≠ greenProjection S (crystalNucleus M p))
    (j : ℕ) {J : ℕ} (hJ : 0 < J) (enough : 8 * (2 : ℝ) ^ j ≤ J)
    (g : Fin J → Lp ℂ 2 (spaceSpinMeasure S)) (unit : ∀ t, ‖g t‖ = 1)
    (hg : ∀ t, sectorMemH2 S (oneElectron S (g t)))
    (U : Fin J → Set Cell) (hm : ∀ t, MeasurableSet (U t))
    (supp : ∀ t, ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ U t → g t x = 0)
    (inside : ∀ t, U t ⊆ radialCoreBall S (crystalNucleus M p) (2 * r₀))
    (distinct : Pairwise fun i t => Disjoint (U i) (U t))
    (r : ℕ) (σ s : Fin 2) (i : Fin 3 → ℤ) :
    let y := crystalNucleus M p
    let χ := physicalCountProfile S y hb
    let P := oneHoleNuclear_original_profile S hr₀ y chart
    let f := cutoffPlaneWave S P.val s i
    let lam : ℝ := Lattice.kin S 0 i
    let z := oneHoleMaskedTrace E c Z δ k a
    let u : Ferm := ⟨columnSlice z r σ, hres.opDomain.fermion r σ⟩
    let R : Ferm := ⟨columnSlice Rz r σ, oneHoleNuclear_fibre_source hres r σ⟩
    let G := physicalShell S N χ.val j
    let v := G u
    let T := shellGateKineticKet χ j u (hres.opDomain.memH2 r σ)
    let A t := taggedReplacement S f (g t) N
    ∃ C : Fin J → Ferm,
      (∀ (t : Fin J) (x : Ferm), sectorMemH2 S x.val → inner ℂ x (C t) =
        replacementKernel S f (g t) (oneHoleNuclear_fibrePotential E c) x v) ∧
      lam ^ 2 * annihilatorSquare S f v.val ≤
        2 * ((J : ℝ)⁻¹ * ∑ t, ‖taggedReplacement S f (probeKinOp S (g t) (hg t)) N v -
          taggedReplacement S (probeKinOp S f (clipped_mode_graph S P s i)) (g t) N v +
          (lam : ℂ) • A t v + A t T + C t + A t (G R) + (D : ℂ) • A t v‖ ^ 2) := by
  intro y χ P f lam z u R G v T A
  have dis : Disjoint (radialCoreBall S c (2 * r₀)) (radialCoreBall S y (2 * r₀)) :=
    oneHoleNuclear_packet_patch_disjoint M hl hc p hne.symm (by linarith only [hr₀, hρ])
  have sf : ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∈ radialCoreBall S c (2 * r₀) → f x = 0 := by
    filter_upwards [cutoffPlaneWave_ae S P.val s i] with x hx hx'
    have hoff : x.1 ∉ radialCoreBall S y (2 * r₀) := Set.disjoint_left.mp dis hx'
    have hzero : P.val x.1 = 0 := s3aNuclearCutoff_eq_zero_of_notMem S hr₀ y hoff
    change f x = (P.val x.1 : ℂ) * planeWaveMode S s i x at hx
    rw [hx, hzero, Complex.ofReal_zero, zero_mul]
  have sg (t : Fin J) : ∀ᵐ x ∂spaceSpinMeasure S,
      x.1 ∈ radialCoreBall S c (2 * r₀) → g t x = 0 := by
    filter_upwards [supp t] with x hx hx'
    exact hx (fun h => Set.disjoint_left.mp dis hx' (inside t h))
  have vac : HasHole S c (2 * r₀) z :=
    holeLower_hasHole_mono (hasHole_oneHoleMaskedTrace E c Z hδ k a) hole
  have inside' (t : Fin J) : U t ⊆ countWindow S y (b / 2) :=
    (inside t).trans (image_mono (closedBall_subset_closedBall
      (by linarith only [wide] : 2 * r₀ ≤ 2 * (b / 2))))
  have avg : annihilatorSquare S f v.val / 2 ≤ (J : ℝ)⁻¹ * ∑ t, ‖A t v‖ ^ 2 :=
    shell_replacement_vacancy S hN χ.val (profile_nonneg S y hb fit) j f g unit
      U hm supp (countWindow S y (b / 2)) (countProfile_plateau S y hb fit) inside' distinct enough hJ u
  have hlam : 0 ≤ lam := kin_nonneg S 0 i
  have small : 2 * r₀ < greenInjectivityRadius S := by linarith only [wide, hb, fit]
  let price (t : Fin J) (d : Ferm) : ℝ :=
    ‖taggedReplacement S f (probeKinOp S (g t) (hg t)) N v -
      taggedReplacement S (probeKinOp S f (clipped_mode_graph S P s i)) (g t) N v +
      (lam : ℂ) • A t v + A t T + d + A t (G R) + (D : ℂ) • A t v‖ ^ 2
  have each (t : Fin J) : ∃ d : Ferm,
      (∀ x : Ferm, sectorMemH2 S x.val → inner ℂ x d =
        replacementKernel S f (g t) (oneHoleNuclear_fibrePotential E c) x v) ∧
      lam ^ 2 * ‖A t v‖ ^ 2 ≤ price t d :=
    oneHoleNuclear_selected_shell_transfer hres hr₀ small vac floor r σ χ j f (g t)
      (clipped_mode_graph S P s i) (hg t) (unit t) sf (sg t) hlam
  choose C test cost using each
  exact ⟨C, test, vacancy_average hJ v f g lam (fun t => price t (C t)) avg cost⟩

end ThermalCrystals.Ground
