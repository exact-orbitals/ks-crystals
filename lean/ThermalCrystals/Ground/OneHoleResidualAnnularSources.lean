import ThermalCrystals.Ground.OneHoleResidualAnnularAction
import ThermalCrystals.Ground.OneHoleResidualAnnularGraph
import ThermalCrystals.Ground.OneHoleResidualAnnularStress

/-! # The two physical sources under a compact test

Use the level gradients for the commutator. Recover the tested increment
by subtracting the actual integrable graph action from the tested equation.
-/

noncomputable section

open MeasureTheory Filter Metric Set

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary Transport GateKinetic GibbsNonvacuity
open private oneHole_ext_slices from ThermalCrystals.Ground.OneHoleFrozenForm

private theorem tested_map {L : Lattice} {m : ℕ}
    (P : ColumnSpace L m →L[ℂ] ColumnSpace L m) {φ : Phys → ℝ}
    {u : Phys → ColumnSpace L m} (hu : Integrable (fun x => φ x • u x) volume) :
    Integrable (fun x => φ x • P (u x)) volume :=
  (P.integrable_comp hu).congr (ae_of_all _ fun x => P.map_smul_of_tower _ _)

private theorem tested_mult {L : Lattice} {m : ℕ} (g : GateKinetic.Rep m)
    {φ : Phys → ℝ} {u : Phys → ColumnSpace L m}
    (hu : Integrable (fun x => φ x • u x) volume) :
    Integrable (fun x => φ x • columnMult L g (u x)) volume := by
  obtain ⟨P, hp⟩ := lift_slices (GateKinetic.mult L g)
  have eq (v : ColumnSpace L m) : P v = columnMult L g v := by
    apply oneHole_ext_slices
    intro a σ
    rw [hp, columnSlice_columnMult_eq]
  exact (tested_map P hu).congr (ae_of_all _ fun x => congrArg (φ x • ·) (eq (u x)))

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

private theorem tested_level (c : Phys) {φ : Phys → ℝ} (hp : Continuous φ)
    (cp : HasCompactSupport φ) (h : ℕ → SpaceSpinL2 S (M.q * l ^ 3)) :
    Integrable (fun x => φ x • E.levelColumn h (cellPoint S (c+x))) volume := by
  have hc : HasCompactSupport (fun y : Phys => φ (y - c)) :=
    cp.comp_homeomorph (Homeomorph.subRight c)
  have hcont : Continuous (fun y : Phys => φ (y - c)) :=
    hp.comp (continuous_id.sub continuous_const)
  have loc := locallyIntegrable_lift_of_memLp S (E.levelColumn_memLp h)
  have hi : Integrable (fun x => φ (c+x-c) • Lattice.lift S (E.levelColumn h) (c+x)) volume :=
    (loc.integrable_smul_left_of_hasCompactSupport hcont hc).comp_add_left c
  simp only [add_sub_cancel_left] at hi
  exact hi

theorem tested_commutator (c : Phys) (δ : ℝ) {φ : Phys → ℝ}
    (hp : Continuous φ) (cp : HasCompactSupport φ) :
    Integrable (fun x => φ x • oneHoleResidualCommutatorColumn E c δ x) volume := by
  let D := oneHoleSmoothDerivatives S n (cellPoint S c) (δ / (l : ℝ))
  let G (i : Fin n) (j : Fin 3) := fun k =>
    hardySectorGradient S (E.cell.ψ k) (Fin.cast (particles_succ M hl).symm i.succ) j
  simp only [oneHoleResidualCommutatorColumn, Finset.smul_sum, smul_add]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  refine (tested_mult (D.d i j) (tested_level E c hp cp (G i j))).add ?_
  have h := tested_mult (D.dd i j) (chart_integrable E c hp cp)
  exact (h.smul (1/2 : ℝ)).congr (ae_of_all _ fun x => smul_comm (1/2 : ℝ) (φ x) _)

theorem tested_sources (g : GreenLocalRepresentative S E.cell.green)
    (c : Phys) {ρ_c Z : ℝ} (hc : OneHoleCentre M c ρ_c Z) (δ : ℝ)
    (K : KatoQuarter S n (holeCoulomb M l hl E.cell.green (cellPoint S c)))
    {φ : Phys → ℝ} (hp : Continuous φ) (cp : HasCompactSupport φ)
    (supp : tsupport φ ⊆ ball 0 (greenInjectivityRadius S)) (away : (0 : Phys) ∉ tsupport φ)
    (hf : Integrable (fun x => φ x • forcing E c Z δ
      (oneHoleNuclearPart M l hl g (cellPoint S c) 0) x) volume) :
    let B := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
    let F := forcing E c Z δ (oneHoleNuclearPart M l hl g (cellPoint S c) 0)
    let I := oneHoleResidualIncrementColumn E g c δ
    let C := oneHoleResidualCommutatorColumn E c δ
    Integrable (fun x => φ x • I x) volume ∧
    Integrable (fun x => φ x • C x) volume ∧
    ∀ᵐ x, φ x ≠ 0 → (B (E.chartColumn c x), F x - I x - C x) ∈
      oneHoleSpectatorColumnGraph K E.groundEnergy := by
  intro B F I C
  let u := fun x => B (E.chartColumn c x)
  let v := fun x => B (E.restKinColumn (cellPoint S (c+x))) - C x
  let w := fun x => F x - I x - C x
  have hC : Integrable (fun x => φ x • C x) volume := tested_commutator E c δ hp cp
  have hu : Integrable (fun x => φ x • u x) volume := tested_map B (chart_integrable E c hp cp)
  have hT : Integrable (fun x => φ x • E.restKinColumn (cellPoint S (c+x))) volume :=
    tested_level E c hp cp (fun k => restKinOp S (tagSlot (particles_succ M hl)) (E.cell.ψ k))
  have hv : Integrable (fun x => φ x • v x) volume :=
    ((tested_map B hT).sub hC).congr (ae_of_all _ fun x => (smul_sub _ _ _).symm)
  have kin : ∀ᵐ x, ∀ a σ, ∃ h : sectorMemH2 S (columnSlice (u x) a σ),
      sectorKinOp S (columnSlice (u x) a σ) h = columnSlice (v x) a σ := by
    filter_upwards [ae_oneHoleResidual_masked_kinetic E c δ] with x hx a σ
    obtain ⟨h, he⟩ := hx a σ
    exact ⟨h, he.trans ((oneHoleSliceCLM S n a σ).map_sub
      (B (E.restKinColumn (cellPoint S (c+x)))) (C x)).symm⟩
  have graph : ∀ᵐ x, φ x ≠ 0 → (u x, w x) ∈ oneHoleSpectatorColumnGraph K E.groundEnergy := by
    filter_upwards [ae_oneHoleResidual_physical_graph E g c hc δ K] with x hx hn
    have inside : x ∈ tsupport φ := subset_tsupport φ hn
    exact hx (supp inside) (fun eq => away (eq ▸ inside))
  have hw := integrable_action K E.groundEnergy φ u v w hu hv kin graph
  refine ⟨?_, hC, graph⟩
  refine ((hf.sub hC).sub hw).congr (ae_of_all _ fun x => ?_)
  change φ x • F x - φ x • C x - φ x • (F x - I x - C x) = φ x • I x
  rw [smul_sub, smul_sub]
  abel

end ThermalCrystals.Ground.AnnularResidual
