import ThermalCrystals.Ground.G1PhysicalCartesianTaylorStatements
import ThermalCrystals.Ground.G1PhysicalCollar
import ThermalCrystals.Ground.TheoremJBSourceVolume

/-! # Separate the receiver variable in a positive-order Cartesian coefficient -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology Nat

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q * l ^ 3 - 2

/-- The one-tag coefficient already contains its factorial. -/
def g2LowerTagCoeff (η : NeutralSmear) (c : Phys) (j : ℕ) (ι : Fin j → Fin 3)
    (p : ColumnIndex' ncol) : ℝ :=
  normingTaylorSymbol M l hl E.cell.green η (greenProjection S c) j (unitVecs ι)
    (fun i => (p.2.2.2 i).1)

theorem g2_top_lower_tag_bdd (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (j : ℕ) (ι : Fin j → Fin 3) :
    BddSymbol (E.g2LowerTagCoeff η c j ι) := by
  let N := normingTaylorSymbol M l hl E.cell.green η (greenProjection S c) j (unitVecs ι)
    (n := ncol)
  let T := rep S N (normingTaylorSymbol_smooth M l hl E.cell.green_eq η hη c j (unitVecs ι) ncol)
  change BddSymbol (fun p : ColumnIndex' ncol => T p.2.2.2)
  exact ⟨T.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)),
    ‖T‖, fun p => T.norm_coe_le_norm p.2.2.2⟩

/-- Only the scalar pair coefficient varies with the receiver. The sharp
support stays at the exclusion radius used in the first-tag source. -/
theorem g2_top_lower_coeff_eq (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R y : Phys) {δ t D : ℝ}
    (ht : 0 < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * (δ / 2))
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖)
    (clear : t + ρ ≤ D) (inj : max t ρ < greenInjectivityRadius S)
    (j : ℕ) (hj : 0 < j) (ι : Fin j → Fin 3)
    (hPair : ContDiffAt ℝ j ((Λ.supercell l hl).lift g.value) (R - c + y)) :
    let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ / 2) / (l : ℝ)) ncol
    let P := fun z => pairTaylorFn ((Λ.supercell l hl).lift g.value) (R - c + z)
    g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ / 2) x y) j ι =
      A.indicator (fun p => E.g2LowerTagCoeff η c j ι p + pairCoeffs P j ι y / j.factorial) := by
  intro A P
  let X := greenProjection S c
  let b := fun x => E.firstTagSymbol hN g c R (δ / 2) x y
  let W (p : ColumnIndex' ncol) := normingRegularTag M l hl E.cell.green η X (fun i => (p.2.2.2 i).1)
  have hN' : M.q * l ^ 3 = ncol + 2 := (Nat.sub_add_cancel hN).symm
  have hP : ContDiffAt ℝ j (P y) 0 :=
    contDiffAt_pairTaylorFn (L := (Λ.supercell l hl).lift g.value) (v := R - c + y)
      (x := 0) (m := j) (by simpa only [sub_zero] using hPair)
  funext p
  by_cases hp : p ∈ A
  · have hW : ContDiff ℝ ∞ (W p) :=
      normingRegularTag_smooth M l hl E.cell.green_eq η hη X p.2.2.2
    have coll := g1_oneTag_eq_regular_on_support_holds M l hl E.cell.green_eq g η hη hN' c R ht
      fit sep clear inj p hp
    have onA : (fun x => b x p) =ᶠ[𝓝 0] fun x => W p x - W p 0 + P y x := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self ht : (0 : Phys) ∈ ball 0 t)] with x hx
      change A.indicator (fun p => E.twoHoleFirstTagIncrement hN g c R x y p.2.2.2) p = _
      have he : twoHoleOneTagIncrement M l hl g (cellPoint S c) x p.2.2.2 = W p x - W p 0 :=
        coll hx
      rw [indicator_of_mem hp, E.twoHoleFirstTagIncrement_eq_bSource, firstTag_pair_eq, he]
    rw [indicator_of_mem hp]
    change g1CartesianCoeff b j ι p = _
    unfold g1CartesianCoeff
    rw [(onA.iteratedFDeriv ℝ j).eq_of_nhds, fun_iteratedFDeriv_add_apply
      (hW.contDiffAt.sub contDiffAt_const |>.of_le (by simp)) hP,
      fun_iteratedFDeriv_sub_apply (hW.contDiffAt.of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_of_ne hj.ne', Pi.zero_apply, sub_zero]
    exact add_div _ _ _
  · have off : (fun x => b x p) = fun _ => 0 := funext fun _ => indicator_of_notMem hp _
    rw [indicator_of_notMem hp]
    change g1CartesianCoeff b j ι p = 0
    simp [g1CartesianCoeff, off, iteratedFDeriv_const_of_ne hj.ne']

end ThermalCrystals.Ground.GroundCell
