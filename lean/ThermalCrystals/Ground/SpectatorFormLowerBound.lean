module

public import ThermalCrystals.Ground.TransportHoleLower
public import ThermalCrystals.CellCoordinates

/-! # A form bound for the spectators at almost every position of the tag

The form bound near a separated centre holds with one constant at almost every point of the
crystal. If the tag is close to a nucleus, use the chart centred at that nucleus; otherwise use the
chart centred at the tag. The pole of the chart differs from the nuclear potential by a bounded
function.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

open Interacting Spectator Transport


variable {Λ : Lattice}

/-- Distinct nuclei of the crystal have a positive minimal distance. -/
theorem exists_nuclei_separated (M : NeutralMotif Λ) :
    ∃ a > (0 : ℝ), ∀ p, ChartSeparated M (crystalNucleus M p) a := by
  classical
  let _ := M.fintypeSite
  choose r hr sep using fun s : M.Site => exists_chartSeparated M (crystalNucleus M ⟨s, 0⟩)
  obtain ⟨a, ha, le⟩ : ∃ a > (0 : ℝ), ∀ s, a ≤ r s := by
    rcases isEmpty_or_nonempty M.Site with h | h
    · exact ⟨1, one_pos, fun s => h.elim s⟩
    · obtain ⟨s, hs⟩ := Finite.exists_min r
      exact ⟨r s, hr s, hs⟩
  refine ⟨a, ha, ?_⟩
  rintro ⟨s, n⟩ ⟨t, m⟩
  have shift (t : M.Site) (m : Fin 3 → ℤ) : crystalNucleus M ⟨t, m⟩ =
      crystalNucleus M ⟨t, m - n⟩ + fromCoord Λ (fun i => (n i : ℝ)) := by
    unfold crystalNucleus
    rw [add_assoc, ← fromCoord_add]
    congr 2
    funext i
    simp
  rw [shift t m, shift s n, sub_self, add_sub_add_right_eq_sub, add_left_inj]
  exact ((sep s).mono (le s)) ⟨t, m - n⟩

/-- A form bound on columns with a constant shift holds for one sector vector. -/
private theorem sector_lower_of_shift {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) {z : Cell} {U : Set Cell} (hU : MeasurableSet U) {C V : ℝ}
    (h : ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l), SpectatorFormDomain E z v →
      -C * countForm U v ≤ E.spectatorForm z v + V * ‖v‖ ^ 2)
    (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hf : w ∈ FermionSpace (Λ.supercell l hl) (spectators M l))
    (hw : sectorMemH2 (Λ.supercell l hl) w) :
    -C * ∫ q, (1 + electronCount U q) ^ 2 * ‖w q‖ ^ 2
        ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l) ≤
      (inner ℂ w (sectorKinOp (Λ.supercell l hl) w hw)).re +
        (∫ q, coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), q)) *
          ‖w q‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) -
        E.groundEnergy * ‖w‖ ^ 2 + V * ‖w‖ ^ 2 := by
  have dom := (GroundCell.singleSlice_operatorDomain E z hf hw).toSpectatorFormDomain
  have count := (hasSum_countForm hU (singleSliceColumn w)).unique
    (hasSum_singleSlice w (fun u => ∫ q, (1 + electronCount U q) ^ 2 * ‖u q‖ ^ 2
      ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) (integral_weight_mul_zero_vector _))
  have norm := (hasSum_norm_sq_columnSlice (singleSliceColumn w)).unique
    (hasSum_singleSlice w (fun u => ‖u‖ ^ 2) (by simp))
  have form := (E.hasSum_spectatorForm dom).unique (hasSum_singleSlice w
    (fun u => (sectorKin (Λ.supercell l hl) u u).re +
      (∫ q, coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), q)) *
        ‖u q‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) -
      E.groundEnergy * ‖u‖ ^ 2) (by
        rw [sectorKin_zero_vector, integral_weight_mul_zero_vector, norm_zero]
        simp))
  have key := h _ dom
  rwa [count, form, norm, re_sectorKin_eq w hw] at key

/-- **Form bound at almost every point.** After the attraction of the tag by the
nuclei has been removed, the form of the other electrons is bounded below by minus a constant times
the squared count on a ball of fixed radius about the tag. -/
theorem spectatorForm_lower (M : NeutralMotif Λ) :
    ∃ C ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ E : GroundCell M l hl, let S := Λ.supercell l hl
      ∀ᵐ y : Phys, ∀ (w : SpaceSpinL2 S (spectators M l)),
        w ∈ FermionSpace S (spectators M l) → ∀ hw : sectorMemH2 S w,
        -C * ∫ q, (1 + electronCount (torusBall S y R) q) ^ 2 * ‖w q‖ ^ 2
            ∂fermionConfigMeasure S (spectators M l) ≤
          (inner ℂ w (sectorKinOp S w hw)).re +
            (∫ q, coulomb M l hl E.cell.green
                (tagJoin (particles_succ M hl) ((greenProjection S y, 0), q)) * ‖w q‖ ^ 2
              ∂fermionConfigMeasure S (spectators M l)) - E.groundEnergy * ‖w‖ ^ 2 +
            nuclearPotential M l hl E.cell.green (greenProjection S y) * ‖w‖ ^ 2 := by
  obtain ⟨a, ha, sep⟩ := exists_nuclei_separated M
  let b := a / 24
  have hb : 0 < b := by positivity
  obtain ⟨D, hD, bound⟩ := nuclear_form_lower
  obtain ⟨L₁, h₁⟩ := bound (Λ := Λ) ha
  obtain ⟨L₂, h₂⟩ := bound (Λ := Λ) hb
  obtain ⟨B₁, hB₁, V₁⟩ := nuclearPotential_near_centre M ha
  obtain ⟨B₂, hB₂, V₂⟩ := nuclearPotential_near_centre M hb
  refine ⟨D / b ^ 2 + (B₁ + B₂), by positivity, 3 * a, by positivity, max L₁ L₂,
    fun l hl large E => ?_⟩
  intro S
  obtain ⟨g, hg⟩ := E.exists_greenLocalRepresentative
  filter_upwards [h₁ l hl ((le_max_left _ _).trans large) E,
    h₂ l hl ((le_max_right _ _).trans large) E, E.ae_greenRep_nucleus,
    ae_not_nucleus M] with y b₁ b₂ rep off
  intro w hf hw
  have value : nuclearPotential M l hl E.cell.green (greenProjection S y) =
      nuclearPotential M l hl g.value (reducePosition S y) := by
    unfold nuclearPotential
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
    change _ = M.charge s * g.value (greenProjection S y - nucleusCell M l hl j s)
    rw [hg, rep j s]
  -- A chart of scale `t` about `c` that contains `y` gives the bound.
  have chart (c : Phys) (t B : ℝ) (ht : 0 < t) (hB : 0 ≤ B) (hta : t ≤ a) (hbt : b ≤ t)
      (hyc : ‖y - c‖ < t / 24)
      (form : ∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E (greenProjection S y) v →
        -(D / t ^ 2) * countForm (torusBall S c (2 * t)) v ≤
          E.spectatorForm (greenProjection S y) v + centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2)
      (pole : |nuclearPotential M l hl g.value (reducePosition S y) -
        centreCharge M c / ‖y - c‖| ≤ B) (hBB : B ≤ B₁ + B₂) :
      -(D / b ^ 2 + (B₁ + B₂)) * ∫ q, (1 + electronCount (torusBall S y (3 * a)) q) ^ 2 *
          ‖w q‖ ^ 2 ∂fermionConfigMeasure S (spectators M l) ≤
        (inner ℂ w (sectorKinOp S w hw)).re +
          (∫ q, coulomb M l hl E.cell.green
              (tagJoin (particles_succ M hl) ((greenProjection S y, 0), q)) * ‖w q‖ ^ 2
            ∂fermionConfigMeasure S (spectators M l)) - E.groundEnergy * ‖w‖ ^ 2 +
          nuclearPotential M l hl E.cell.green (greenProjection S y) * ‖w‖ ^ 2 := by
    have sub : torusBall S c (2 * t) ⊆ torusBall S y (3 * a) :=
      Set.image_mono (closedBall_subset_closedBall' (by
        rw [dist_comm, dist_eq_norm]
        linarith))
    have low := sector_lower_of_shift E (z := greenProjection S y) (C := D / t ^ 2 + B)
      (V := nuclearPotential M l hl E.cell.green (greenProjection S y))
      (measurableSet_radialCoreBall S y (3 * a)) (fun v hv => ?_) w hf hw
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun q =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))) low
      have : D / t ^ 2 ≤ D / b ^ 2 :=
        div_le_div_of_nonneg_left hD (by positivity) (pow_le_pow_left₀ hb.le hbt 2)
      linarith
    · have mono := countForm_mono (measurableSet_radialCoreBall S c (2 * t))
        (measurableSet_radialCoreBall S y (3 * a)) sub v
      have mass := norm_sq_le_countForm (measurableSet_radialCoreBall S y (3 * a)) v
      have hm := mul_le_mul_of_nonneg_right (abs_le.1 pole).1 (sq_nonneg ‖v‖)
      have hc := mul_le_mul_of_nonneg_left mono (show 0 ≤ D / t ^ 2 by positivity)
      have hB' := mul_le_mul_of_nonneg_left mass hB
      rw [value]
      linarith [form v hv]
  by_cases near : ∃ p, ‖y - crystalNucleus M p‖ < a / 24
  · obtain ⟨p, hp⟩ := near
    exact chart _ a B₁ ha hB₁ le_rfl (by simp only [b]; linarith) hp
      (b₁ _ (sep p) hp).1 (V₁ (sep p) l hl E.cell.green_eq g y off (by linarith)) (by linarith)
  · push Not at near
    have own : ChartSeparated M y b := fun p => Or.inr (near p)
    have h0 : ‖y - y‖ < b / 24 := by rw [sub_self, norm_zero]; positivity
    exact chart y b B₂ hb hB₂ (by simp only [b]; linarith) le_rfl h0
      (b₂ _ own h0).1 (V₂ own l hl E.cell.green_eq g y off (by linarith)) (by linarith)

end ThermalCrystals.Ground
