import ThermalCrystals.Ground.OneHoleNuclearFieldColumn

/-! # Read both signed prices on the unshelled column -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic Transport

def oneHoleNuclear_hardy_row {S : Lattice} {n : ℕ} (hn : 1 ≤ n)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (y : Phys) (u : SpaceSpinL2 S n) : ℝ≥0∞ :=
  (n : ℝ≥0∞) * ∫⁻ q, oneHoleNuclear_cut_energy S ⟨0,hn⟩ (centredChart S y)
    (fun t => s3aChartBump hr₀ (t-y)) u q ∂fermionConfigMeasure S n

def oneHoleNuclear_pole_row (a Z K : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (K+Z)^2) * (2 * poleMass a)

def oneHoleNuclear_field_row {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c y : Phys) (a : ℝ) (η : NeutralSmear) (A Z : ℝ)
    (j : ℕ) (σ : Fin 2) (u : SpaceSpinL2 (Λ.supercell l hl) (spectators M l)) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let U := countWindow S y (a/2)
  let μ := spaceSpinMeasure S (Prod.fst ⁻¹' U)
  let K := weightedShellCap j
  let F := fun q => WardShell.fieldEnergy (closedBall (y-c) (2*a))
    (smearChart S E.cell.green η
      (chargeList M hl (tagJoin (particles_succ M hl) ((cellPoint S c,σ),q))) (toCoord S c))
  let T := oneHoleNuclear_pole_row a Z K
  ∫⁻ q, (ENNReal.ofReal (K^2) * (2 * (μ * ENNReal.ofReal
      (8*a^2*WardShell.smearMass η.profile * F q + 32*A^2*a^4))) +
      ENNReal.ofReal (K * taggedCount U q) * (2 * (2*T))) * ‖u q‖ₑ^2
    ∂fermionConfigMeasure S (spectators M l)

def oneHoleNuclear_hardy_factor {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (y : Phys) (a K : ℝ) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let μ := spaceSpinMeasure S (Prod.fst ⁻¹' countWindow S y (a/2))
  let B := windowNuclearCharge M l hl (countWindow S y a)
  (4 * μ) * (4 * ENNReal.ofReal (K * (K+B)^2))

/-- There is no factor n left on the field term. The factor on the
Hardy term is already included in oneHoleNuclear_hardy_row. -/
theorem oneHoleNuclear_signed_slice {Λ : Lattice} (M : NeutralMotif Λ)
    {a r₀ ρ : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀) (wide : 2*r₀ ≤ a/2)
    {η : NeutralSmear} (hη : GreenSmear ρ η.profile) (hρ : 8 * ρ ≤ a) :
    ∃ A Z : ℝ, 0 ≤ A ∧ 0 ≤ Z ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l)
      (E : GroundCell M l hl) (c y : Phys) (σ : Fin 2) (hn : 1 ≤ spectators M l)
      (fit : ChartFits (Λ.supercell l hl) (2*r₀)) (j : ℕ) (s : Fin 2),
      let S := Λ.supercell l hl
      let n := spectators M l
      let θ := (oneHoleNuclear_original_profile S hr₀ y fit).val
      let χ := (physicalCountProfile S y (mul_pos two_pos ha)).val
      ∀ (u : FermionSpace S n), sectorMemH1 S u.val →
      let v := physicalShell S n χ j u
      ∀ {J : ℕ}, 0 < J → ∀ (g : Fin J → Lp ℂ 2 (spaceSpinMeasure S)),
      (∀ k, ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ radialCoreBall S y (2*r₀) → g k t = 0) →
      ∀ {P : ℝ}, 0 ≤ P →
      (∀ᵐ t ∂spaceSpinMeasure S, (J : ℝ)⁻¹ * ∑ k, ‖g k t‖^2 ≤ P) →
      ∀ (C : Fin J → (Fin 3 → ℤ) → FermionSpace S n),
      (∀ k f (x : FermionSpace S n), sectorMemH2 S x.val → inner ℂ x (C k f) =
        replacementKernel S (cutoffPlaneWave S θ s f) (g k) (oneHoleNuclear_fibrePotential E c) x v) →
      ∀ I : Finset (Fin 3 → ℤ),
        ENNReal.ofReal ((J : ℝ)⁻¹ * ∑ k, ∑ f ∈ I, ‖C k f‖^2) ≤
          ENNReal.ofReal P * (oneHoleNuclear_field_row E c y a η A Z j σ u.val +
            oneHoleNuclear_hardy_factor M hl y a (weightedShellCap j) *
              oneHoleNuclear_hardy_row hn hr₀ y u.val) := by
  obtain ⟨A,Z,hA,hZ,price⟩ := oneHoleNuclear_signed_bank M ha hr₀ wide hη hρ
  refine ⟨A,Z,hA,hZ,?_⟩
  filter_upwards [price,eventually_windowFit Λ ha] with l pay hw hl E c y σ hn fit j s
  intro S n θ χ u hu v J hJ g supp P hP density C test I
  have sup (k) : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ countWindow S y (a/2) → g k t = 0 := by
    filter_upwards [supp k] with t ht
    exact fun off => ht fun h => off (image_mono
      (closedBall_subset_closedBall (by linarith : 2*r₀ ≤ 2*(a/2))) h)
  have label := oneHoleNuclear_signed_labels E c y σ hn ha (hw hl) hr₀ fit wide η A j
    (oneHoleNuclear_pole_row a Z (weightedShellCap j)) u
  refine (pay hl E c y σ hn fit j s u hu hJ g sup hP density C test I).trans ?_
  rw [mul_comm (n : ℝ≥0∞) (ENNReal.ofReal P),mul_assoc, mul_add (n : ℝ≥0∞)]
  refine mul_le_mul' le_rfl (add_le_add label (le_of_eq ?_))
  have hN : (n : ℝ≥0∞) = (spectators M l : ℝ≥0∞) := rfl
  have regroup (mass rate energy : ℝ≥0∞) :
      (n : ℝ≥0∞) * (mass * (rate * energy)) =
        (mass * rate) * ((spectators M l : ℝ≥0∞) * energy) := by
    rw [hN, ← mul_assoc mass rate energy]
    exact mul_left_comm (spectators M l : ℝ≥0∞) (mass * rate) energy
  dsimp only [oneHoleNuclear_hardy_factor, oneHoleNuclear_hardy_row]
  exact regroup _ _ _

end ThermalCrystals.Ground
