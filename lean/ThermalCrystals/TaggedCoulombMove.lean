import ThermalCrystals.GibbsCountMoment
import ThermalCrystals.WardAbsorptionPilot
import ThermalCrystals.NeutralFieldMove
import ThermalCrystals.MollifierFloor

/-! # Frozen-spectator Coulomb increments in the physical Gibbs state -/

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal ContDiff Convolution

namespace ThermalCrystals.PhysicalBoundary

variable {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
local notation "N" => M.q * l ^ 3

/-- Move one physical electron to a new cell point while preserving its spin. -/
def moveTag {n : ℕ} (x : Fin n → Cell × Fin 2) (t : Fin n) (y : Cell) :=
  Function.update x t (y, (x t).2)

/-- Energy of the moving tag with all other electrons and all fixed nuclei.
The oriented pair convention agrees pointwise with the physical Hamiltonian
even for a representative of the periodic Green function defined only a.e. -/
def tagPotential (G : Cell → ℝ) (x : Fin N → Cell × Fin 2) (t : Fin N) (y : Cell) : ℝ := by
  classical
  letI := M.fintypeSite
  exact (∑ i : Fin N, ∑ j ∈ Finset.Iio i,
      if i = t then G (y - (x j).1) else if j = t then G ((x i).1 - y) else 0) -
    ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * G (y - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a)))

/-- Exact subtraction of the periodic Coulomb Hamiltonian at two tagged
positions. Every spectator-spectator and spectator-nuclear term cancels. -/
theorem coulomb_move_difference (G : Cell → ℝ) (x : Fin N → Cell × Fin 2)
    (t : Fin N) (y z : Cell) :
    coulomb M l hl G (moveTag x t y) - coulomb M l hl G (moveTag x t z) =
      tagPotential M hl G x t y - tagPotential M hl G x t z := by
  classical
  let _ := M.fintypeSite
  unfold coulomb tagPotential
  conv_lhs => rw [sub_sub_sub_comm]
  conv_rhs => rw [sub_sub_sub_comm]
  apply congrArg₂ (fun a b : ℝ => a-b)
  · simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_Iio.mp hj).ne
    by_cases hi : i = t
    · subst i
      simp [moveTag, hji]
    · by_cases hjt : j = t <;> simp [moveTag, hi, hjt]
  · rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single t]
    · simp [moveTag]
    · intro i _ hi
      simp [moveTag, hi]
    · simp

/-- The full signed field potential seen by a negative unit probe, including
the charge at the old tagged position. -/
def snapshotPotential (G : Cell → ℝ) (x : Fin N → Cell × Fin 2) (y : Cell) : ℝ := by
  letI := M.fintypeSite
  exact (∑ i, G (y - (x i).1)) -
    ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * G (y - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a)))

/-- For an even interaction the frozen potential is the actual full signed
potential minus exactly one self-source, with the same configuration and tag. -/
theorem tagPotential_eq_snapshot_sub_self (G : Cell → ℝ) (even : ∀ y, G (-y) = G y)
    (x : Fin N → Cell × Fin 2) (t : Fin N) (y : Cell) :
    tagPotential M hl G x t y = snapshotPotential M hl G x y - G (y - (x t).1) := by
  classical
  let _ := M.fintypeSite
  let f := fun i : Fin N => G (y - (x i).1)
  have split (i : Fin N) :
      (∑ j ∈ Finset.Iio i, if i = t then G (y - (x j).1)
        else if j = t then G ((x i).1 - y) else 0) =
      (if i = t then ∑ j ∈ Finset.Iio t, f j else 0) + (if t < i then f i else 0) := by
    by_cases hi : i = t
    · subst i; simp [f]
    · have he : G ((x i).1 - y) = f i := by rw [← neg_sub y, even]
      simp [hi, he, Finset.mem_Iio]
  have all : (∑ i : Fin N, if i < t then f i else 0) + f t +
      (∑ i : Fin N, if t < i then f i else 0) = ∑ i : Fin N, f i := by
    rw [← show (∑ i : Fin N, if i = t then f i else 0) = f t by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i t with h|rfl|h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  have low : (∑ j ∈ Finset.Iio t, f j) = ∑ i : Fin N, if i < t then f i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i; simp
  unfold tagPotential snapshotPotential
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, low]
  dsimp [f] at all ⊢
  linarith

end ThermalCrystals.PhysicalBoundary

namespace ThermalCrystals.PhysicalBoundary

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
local notation "N" => M.q * l ^ 3

/-- One physical smearing of the frozen interacting Hamiltonian. -/
def GibbsCell.taggedGreenPotential (B : GibbsCell M β l hl) (σ : Phys → ℝ)
    (x : Fin N → Cell × Fin 2) (t : Fin N) : Phys → ℝ :=
  σ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
    (Λ.supercell l hl).lift (tagPotential M hl B.green x t)

theorem GibbsCell.locallyIntegrable_tagPotential (B : GibbsCell M β l hl)
    (x : Fin N → Cell × Fin 2) (t : Fin N) :
    LocallyIntegrable ((Λ.supercell l hl).lift (tagPotential M hl B.green x t)) volume := by
  classical
  let _ := M.fintypeSite
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let _ : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  have hG := B.green_eq.1
  let P := fun (i j : Fin N) (y : Cell) => if i = t then B.green (y - (x j).1)
    else if j = t then B.green ((x i).1 - y) else 0
  have hP (i j) : Integrable (P i j) μcell := by
    by_cases hi : i = t
    · simpa [P, hi] using hG.comp_sub_right (x j).1
    · by_cases hj : j = t
      · simpa [P, hi, hj] using hG.comp_sub_left (x i).1
      · simp [P, hi, hj]
  have hQ := integrable_finsetSum Finset.univ fun (i : Fin N) _ =>
    integrable_finsetSum (Finset.Iio i) fun j _ => hP i j
  have hn := integrable_finsetSum Finset.univ fun (j : Fin 3 → Fin l) _ =>
    integrable_finsetSum Finset.univ fun (a : M.Site) _ =>
      (hG.comp_sub_right (toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a)))).const_mul (M.charge a)
  have hi : Integrable (tagPotential M hl B.green x t) μcell := hQ.sub hn
  exact locallyIntegrable_lift_of_cell _ (hi.smul_measure ENNReal.ofReal_ne_top)

theorem GibbsCell.smooth_taggedGreenPotential (B : GibbsCell M β l hl) {σ : Phys → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) (x : Fin N → Cell × Fin 2) (t : Fin N) :
    ContDiff ℝ ∞ (B.taggedGreenPotential σ x t) :=
  hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hσ (B.locallyIntegrable_tagPotential x t)

/-- Smearing the full frozen Hamiltonian or only the tagged source yields
the same increment between any two physical points. -/
theorem GibbsCell.smeared_hamiltonian_increment (B : GibbsCell M β l hl) {σ : Phys → ℝ}
    (hσ : Continuous σ) (hc : HasCompactSupport σ) (x : Fin N → Cell × Fin 2) (t : Fin N)
    (y z : Phys) :
    let S := Λ.supercell l hl
    let H := fun r => coulomb M l hl B.green (moveTag x t (toCell (toCoord S r)))
    let V := σ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] H
    V y - V z = B.taggedGreenPotential σ x t y - B.taggedGreenPotential σ x t z := by
  intro S H V
  let Φ := S.lift (tagPotential M hl B.green x t)
  let C := H 0 - Φ 0
  have eqn (r : Phys) : H r = Φ r + C := by
    have e := coulomb_move_difference M hl B.green x t (toCell (toCoord S r)) (toCell (toCoord S 0))
    change H r - H 0 = Φ r - Φ 0 at e
    dsimp only [C]; linarith
  have hσi : Integrable σ volume := hσ.integrable_of_hasCompactSupport hc
  have hv (a : Phys) : V a = B.taggedGreenPotential σ x t a + (∫ b, σ b)*C := by
    change (∫ b, σ b * H (a-b)) = (∫ b, σ b * Φ (a-b)) + _
    simp_rw [eqn, mul_add]
    have hi : Integrable (fun b => σ b * Φ (a-b)) volume :=
      hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hσ (B.locallyIntegrable_tagPotential x t) a
    rw [integral_add hi (hσi.mul_const C), integral_mul_const]
  rw [hv, hv]
  ring

/-- The unrenormalized first J levels of the same joint canonical law. -/
def GibbsCell.truncatedConfigurationLaw (B : GibbsCell M β l hl) (J : ℕ) :
    Measure (Fin N → Cell × Fin 2) :=
  Measure.sum fun n : Fin J => ENNReal.ofReal (canonicalGibbs B.levels n) •
    (fermionConfigMeasure (Λ.supercell l hl) N).withDensity (fun x => ENNReal.ofReal (‖B.ψ n x‖^2))

theorem GibbsCell.truncatedConfigurationLaw_le (B : GibbsCell M β l hl) (J : ℕ) :
    B.truncatedConfigurationLaw J ≤ B.configurationLaw := by
  apply Measure.le_iff.2
  intro A hA
  rw [truncatedConfigurationLaw, configurationLaw, Measure.sum_apply _ hA, Measure.sum_apply _ hA,
    tsum_fintype]
  let F := fun n : ℕ => (ENNReal.ofReal (canonicalGibbs B.levels n) •
    (fermionConfigMeasure (Λ.supercell l hl) N).withDensity (fun x => ENNReal.ofReal (‖B.ψ n x‖^2))) A
  change (∑ n : Fin J, F n) ≤ ∑' n, F n
  rw [Fin.sum_univ_eq_sum_range]
  exact CompleteLattice.summable.sum_le_tsum _ (fun _ _ => bot_le)

/-- Recover the full Gibbs shell expectation by exhausting the physical
spectral levels. This also applies when the field observable is unbounded. -/
theorem GibbsCell.truncated_shell_tendsto (B : GibbsCell M β l hl)
    {A : Set (Fin N → Cell × Fin 2)} (hA : MeasurableSet A) (F : (Fin N → Cell × Fin 2) → ℝ≥0∞) :
    Tendsto (fun J => ∫⁻ x in A, F x ∂B.truncatedConfigurationLaw J) atTop
      (nhds (∫⁻ x in A, F x ∂B.configurationLaw)) := by
  let V := fun n : ℕ => ∫⁻ x, A.indicator F x ∂(ENNReal.ofReal (canonicalGibbs B.levels n) •
    (fermionConfigMeasure (Λ.supercell l hl) N).withDensity (fun q => ENNReal.ofReal (‖B.ψ n q‖^2)))
  have cutoff (J : ℕ) : (∫⁻ x in A, F x ∂B.truncatedConfigurationLaw J) = ∑ n ∈ Finset.range J, V n := by
    rw [← lintegral_indicator hA, truncatedConfigurationLaw, lintegral_sum_measure, tsum_fintype]
    exact Fin.sum_univ_eq_sum_range V J
  have full : (∫⁻ x in A, F x ∂B.configurationLaw) = ∑' n, V n := by
    rw [← lintegral_indicator hA, configurationLaw, lintegral_sum_measure]
  simp only [cutoff, full]
  exact CompleteLattice.summable.hasSum.tendsto_sum_nat

end ThermalCrystals.PhysicalBoundary
