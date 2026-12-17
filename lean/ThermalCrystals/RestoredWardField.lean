import ThermalCrystals.SharedWardSmoothField
import ThermalCrystals.UniformSelfSource
import ThermalCrystals.WardShellField
import ThermalCrystals.TaggedCoulombMove

/-! # Restored shell work for the physical configuration field -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.PhysicalBoundary

/-- Positive clamped nuclei and negative electrons in one complete
configuration, in the charge convention of the periodic Poisson equation. -/
def chargeList {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (x : Fin (M.q*l^3) → Cell × Fin 2) : List (ℝ × Cell) := by
  classical
  letI := M.fintypeSite
  exact ((Finset.univ : Finset ((Fin 3 → Fin l) × M.Site)).toList.map fun ja =>
    (M.charge ja.2, toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l ja.1 ja.2)))) ++
    List.ofFn (fun i => (-1, (x i).1))

theorem chargeList_neutral {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (x : Fin (M.q*l^3) → Cell × Fin 2) :
    ((chargeList M hl x).map Prod.fst).sum = 0 := by
  classical
  let _ := M.fintypeSite
  simp [chargeList, List.map_ofFn, Finset.sum_map_toList, Fintype.sum_prod_type,
    Function.comp_def, ← M.charge_sum, nsmul_eq_mul]
  ring

/-- The physical chart has a free reduced center, so the estimate also
applies to shell charts crossing a supercell seam. -/
def fullSmearChart {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (x : Fin (M.q*l^3) → Cell × Fin 2)
    (a : Fin 3 → ℝ) (v : Phys) : ℝ :=
  smearedPotential (Λ.supercell l hl) B.green η (chargeList M hl x)
    (toCell (a + toCoord (Λ.supercell l hl) v))

/-- On the pilot's padded balls the actual singleton restoration costs
O(h⁴) in squared work. The remaining O(h²) term contains the full configuration
field. Its local energy is finite on every compact physical collar. -/
theorem uniform_restored_ward_square (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0 : ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (x : Fin (M.q*l^3) → Cell × Fin 2) (a : Fin 3 → ℝ) {O : Set Phys},
      IsCompact O → ∀ {h : ℝ}, 0 < h → ∀ (c : WardShell.Index) {y z : Phys},
      y ∈ Metric.closedBall (WardShell.center h c) (4*h) →
      z ∈ Metric.closedBall (WardShell.center h c) (4*h) →
      (∀ v ∈ Metric.closedBall (WardShell.center h c) (4*h), ∀ t ∈ tsupport η.profile, v-t ∈ O) →
      let φ := fullSmearChart B η x a
      (WardShell.restoredMove η.profile φ (restoredSelf (Λ.supercell l hl) B.green η) y z)^2 ≤
        128*h^2*WardShell.smearMass η.profile*WardShell.fieldEnergy O φ + C*h^4 := by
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
  have hd := WardShell.dipole_square η.smooth η.compact η.even η.mass hφ he hh hy hz collar
  have dist : ‖z-y‖ ≤ 8*h := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right z y (WardShell.center h c)).trans (by
      change dist y _ ≤ 4*h at hy; change dist z _ ≤ 4*h at hz; linarith)
  have hself := (self l hl B.green B.green_eq (z-y)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dist 2) hA)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hself 2
  rw [sq_abs] at hsq
  unfold WardShell.restoredMove
  nlinarith only [hd, hsq, sq_nonneg (WardShell.dipole η.profile φ y z -
    (restoredSelf S B.green η 0 - restoredSelf S B.green η (z-y)))]

open WardShell in
/-- Sum the restored work over the pilot's actual padded chart and all tags in
the first J Gibbs levels. The bound retains the joint local count and energy
on the same full Gibbs configuration, with no assumption on their expectation. -/
theorem truncated_restored_ward_work (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0 : ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (J : ℕ) (a : Fin 3 → ℝ) (R h h₀ : ℝ) (O : Set Phys)
      (A : Set (SectorConfig (M.q*l^3))) (z : Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys),
      let S := Λ.supercell l hl
      let b := toCell a
      let φ := fun x => fullSmearChart B η x a
      let w := fun c (x : SectorConfig (M.q*l^3)) i => theta S b h c (x i).1
      let work := fun c (x : SectorConfig (M.q*l^3)) i => restoredMove η.profile (φ x)
        (restoredSelf S B.green η) (inputPoint S b (x i).1) (z c x i)
      IsCompact O → MeasurableSet A → 0 < h → h ≤ h₀ →
      (∀ c ∈ labels R h, ∀ v ∈ Metric.closedBall (center h c) (4*h), ∀ t ∈ tsupport η.profile, v-t ∈ O) →
      (∀ x ∈ A, ∀ c ∈ labels R h, ∀ i, w c x i ≠ 0 → z c x i ∈ Metric.closedBall (center h c) (4*h)) →
      (∫⁻ x in A, ENNReal.ofReal (∑ c ∈ labels R h, ∑ i, (w c x i)^2 * (work c x i)^2)
        ∂B.truncatedConfigurationLaw J) ≤
      ∫⁻ x in A, ENNReal.ofReal (125 * WardPilot.patchN (patch S b R h₀) x *
        (128*h^2*smearMass η.profile*fieldEnergy O (φ x) + C*h^4)) ∂B.configurationLaw := by
  obtain ⟨C, hC, bound⟩ := uniform_restored_ward_square Λ η
  refine ⟨C, hC, ?_⟩
  intro M l hl β B J a R h h₀ O A z S b φ w work hO hA hh hh₀ collar anchors
  apply le_trans _ (lintegral_mono' (Measure.restrict_mono (Subset.rfl) (B.truncatedConfigurationLaw_le J)) le_rfl)
  apply setLIntegral_mono' hA
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  let E := 128*h^2*smearMass η.profile*fieldEnergy O (φ x) + C*h^4
  have hE : 0 ≤ E := by
    have hm : 0 ≤ smearMass η.profile := integral_nonneg fun _ => sq_nonneg _
    have he : 0 ≤ fieldEnergy O (φ x) := integral_nonneg fun _ => sq_nonneg _
    dsimp only [E]
    positivity
  calc
    _ ≤ ∑ c ∈ labels R h, ∑ i, (w c x i)^2 * E := by
      apply Finset.sum_le_sum
      intro c hc
      apply Finset.sum_le_sum
      intro i _
      by_cases hw : w c x i = 0
      · simp [hw]
      · exact mul_le_mul_of_nonneg_left (bound M l hl β B x a hO hh c (input_in_ball hh hw)
          (anchors x hx c hc i hw) (collar c hc)) (sq_nonneg _)
    _ = (∑ c ∈ labels R h, tagWeight S b h c x) * E := by simp only [tagWeight, Finset.sum_mul, w]
    _ ≤ _ := mul_le_mul_of_nonneg_right (tags_overlap S b R h h₀ hh hh₀ x) hE

/-- The local energy in the Ward chart is the energy of the physical Poisson
field. Translation of the chart across a seam leaves the chain rule unchanged. -/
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
    WardShell.fieldEnergy O (fullSmearChart B η x a) =
      ∫ v in O, ‖neutralField (Λ.supercell l hl) B.green η (chargeList M hl x)
        (toCell (a + toCoord (Λ.supercell l hl) v))‖^2 := by
  simp only [WardShell.fieldEnergy, fullSmearChart_field, norm_neg]

end ThermalCrystals.PhysicalBoundary
