module

public import ThermalCrystals.ForceBalanceSmoothField
public import ThermalCrystals.SmearedSelfEnergy
public import ThermalCrystals.CubePartition
public import ThermalCrystals.TaggedCoulombIncrement

/-!
# The change of the potential in a small ball, bounded by the field energy

The potential is that of all smeared charges of a configuration. When one electron moves inside a
small ball, the change of its potential is corrected for the field of the electron itself and
bounded by the energy of the smeared field near the ball. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Interacting

/-- The charges of a configuration with their positions: the nuclei with charges `Z_a`, and the
electrons with charge `-1`. -/
def chargeList {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (x : Fin (M.q*l^3) → Cell × Fin 2) : List (ℝ × Cell) := by
  classical
  letI := M.fintypeSite
  exact ((Finset.univ : Finset ((Fin 3 → Fin l) × M.Site)).toList.map fun ja =>
    (M.charge ja.2, toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l ja.1 ja.2)))) ++
    List.ofFn (fun i => (-1, (x i).1))

/-- The smeared potential of a configuration, read in `ℝ³` with the origin at the point with
reduced coordinates `a`. -/
def fullSmearChart {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (x : Fin (M.q*l^3) → Cell × Fin 2)
    (a : Fin 3 → ℝ) (v : Phys) : ℝ :=
  smearedPotential (Λ.supercell l hl) B.green η (chargeList M hl x)
    (toCell (a + toCoord (Λ.supercell l hl) v))

/-- The square of the corrected change of the potential between two points of a ball of radius
`4h` is at most a multiple of `h²` times the energy of the smeared field near the ball, plus a
multiple of `h⁴`. -/
theorem uniform_restored_force_square (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0 : ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (x : Fin (M.q*l^3) → Cell × Fin 2) (a : Fin 3 → ℝ) {O : Set Phys},
      IsCompact O → ∀ {h : ℝ}, 0 < h → ∀ (c : FourierMode) {y z : Phys},
      y ∈ Metric.closedBall (CubePartition.center h c) (4*h) →
      z ∈ Metric.closedBall (CubePartition.center h c) (4*h) →
      (∀ v ∈ Metric.closedBall (CubePartition.center h c) (4*h), ∀ t ∈ tsupport η.profile, v-t ∈ O) →
      let φ := fullSmearChart B η x a
      (CubePartition.restoredMove η.profile φ (selfInteraction (Λ.supercell l hl) B.green η) y z)^2 ≤
        128*h^2*CubePartition.smearMass η.profile*CubePartition.fieldEnergy O φ + C*h^4 := by
  obtain ⟨A, hA, self⟩ := uniform_restoredSelf_drop Λ η
  refine ⟨8192*A^2, by positivity, fun M l hl β B x a O hO h hh c y z hy hz collar => ?_⟩
  intro φ
  let S := Λ.supercell l hl
  let Q := smearedPotential S B.green η (chargeList M hl x)
  have hs : ContDiff ℝ ∞ (Q ∘ toCell) := smearedPotential_contDiff S B.green_eq η _
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have hφ : ContDiff ℝ ∞ φ := hs.comp (contDiff_const.add T.contDiff)
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  have he : MemLp (gradient φ) 2 (volume.restrict O) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 ((hg.norm.pow 2).continuousOn.integrableOn_compact hO)
  have hd := CubePartition.dipole_square η.smooth η.compact η.even hφ he hh hy hz collar
  have dist : ‖z-y‖ ≤ 8*h := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right z y (CubePartition.center h c)).trans (by
      change dist y _ ≤ 4*h at hy; change dist z _ ≤ 4*h at hz; linarith)
  have hself := (self l hl B.green B.green_eq (z-y)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dist 2) hA)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hself 2
  rw [sq_abs] at hsq
  unfold CubePartition.restoredMove
  nlinarith only [hd, hsq, sq_nonneg (CubePartition.dipole η.profile φ y z -
    (selfInteraction S B.green η 0 - selfInteraction S B.green η (z-y)))]

/-- The gradient of the smeared potential is minus the smeared electric field. -/
theorem fullSmearChart_field {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (x : SectorConfig (M.q*l^3))
    (a : Fin 3 → ℝ) (v : Phys) :
    gradient (fullSmearChart B η x a) v =
      -neutralField (Λ.supercell l hl) B.green η (chargeList M hl x)
        (toCell (a + toCoord (Λ.supercell l hl) v)) := by
  exact smeared_chart_gradient _ B.green_eq η (chargeList M hl x) a v

theorem fullSmearChart_energy {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (x : SectorConfig (M.q*l^3))
    (a : Fin 3 → ℝ) (O : Set Phys) :
    CubePartition.fieldEnergy O (fullSmearChart B η x a) =
      ∫ v in O, ‖neutralField (Λ.supercell l hl) B.green η (chargeList M hl x)
        (toCell (a + toCoord (Λ.supercell l hl) v))‖^2 := by
  simp only [CubePartition.fieldEnergy, fullSmearChart_field, norm_neg]

end ThermalCrystals.Interacting
