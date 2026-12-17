import ThermalCrystals.Ground.ShellFamilyBuild
import ThermalCrystals.Ground.SpectatorForm
import ThermalCrystals.Ground.GaussianGreen
import ThermalCrystals.SharedTaggedHessianRelocProfile

/-! # The empty-shell estimate on a fixed spectator count patch

A receiver in the chart annulus uses packet radius `a/8`. Its doubled count ball lies
in the fixed ball of radius `2*a` about the chart centre. The finite-cell sector estimate
then sums over the slices of each operator-domain column. The physical ground column gives
the corresponding lower bound for the Rellich stress on the same full-measure receiver set.
-/

noncomputable section

open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

/-- Both count patches are projections of physical balls, including at a periodic seam. -/
theorem receiver_count_patch_subset (S : Lattice) {a : ℝ} (ha : 0 < a)
    {c y : Phys} (hy : ‖y - c‖ ≤ 19*a/24) :
    radialCoreBall S y (2*(a/8)) ⊆ radialCoreBall S c (2*a) := by
  apply Set.image_mono
  intro x hx
  rw [Metric.mem_closedBall] at hx ⊢
  have hc : dist y c ≤ 19*a/24 := by simpa only [dist_eq_norm] using hy
  linarith [dist_triangle x y c]

/-- The inner edge of the chart clears a nucleus at its centre. The outer edge preserves
clearance from every other nucleus and lattice image separated from the centre by `a`. -/
theorem nucleusFreeReceiver_of_chart_separation {Λ : Lattice} (M : NeutralMotif Λ)
    (l : ℕ) (hl : 1 ≤ l) {a : ℝ} (ha : 0 < a) {c y : Phys}
    (hin : 5*a/24 ≤ ‖y - c‖) (hout : ‖y - c‖ ≤ 19*a/24)
    (sep : ∀ s n, crystalNucleus M ⟨s, n⟩ = c ∨ a ≤ ‖c - crystalNucleus M ⟨s, n⟩‖) :
    NucleusFreeReceiver M l hl (a/8) (greenProjection (Λ.supercell l hl) y) := by
  apply nucleusFreeReceiver_of_crystalNucleus
  intro s n
  rcases sep s n with he | hh
  · rw [he]
    linarith
  · have h := dist_triangle c y (crystalNucleus M ⟨s, n⟩)
    rw [dist_comm c y] at h
    simp only [dist_eq_norm] at h
    linarith

/-- Enlarging a measurable spectator count region increases the column count form. -/
theorem countForm_mono {S : Lattice} {n : ℕ} {U V : Set Cell} (hU : MeasurableSet U)
    (hV : MeasurableSet V) (h : U ⊆ V) (v : ColumnSpace S n) :
    countForm U v ≤ countForm V v := by
  apply integral_mono (integrable_countForm hU v) (integrable_countForm hV v)
  intro p
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ _ (add_le_add_right (taggedCount_mono h p.2.2) 1)
  exact add_nonneg zero_le_one (taggedCount_le U p.2.2).1

/-- A single full-measure receiver set works for every radius, lift, centre, and
operator-domain vector. Substitution of the physical column yields the Rellich estimate. -/
theorem GroundCell.ae_emptyShell_column_lower :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl), let S := Λ.supercell l hl
      ∀ᵐ z ∂cellMeasure S, ∀ {a : ℝ}, 0 < a → 2*(a/8) < greenInjectivityRadius S →
        ∀ (c y : Phys), greenProjection S y = z → ‖y - c‖ ≤ 19*a/24 →
          NucleusFreeReceiver M l hl (a/8) z →
          (∀ v : ColumnSpace S (spectators M l), SpectatorOperatorDomain E z v →
            -(D/a^2) * countForm (radialCoreBall S c (2*a)) v ≤ E.spectatorForm z v) ∧
          -(D/a^2) * countForm (radialCoreBall S c (2*a)) (E.column z) ≤ E.rellichStress z := by
  obtain ⟨K, hK, low⟩ := GroundCell.ae_radialShell_form_lower
  refine ⟨128*K, by positivity, ?_⟩
  intro Λ M l hl E S
  filter_upwards [low E, E.column_mem_operatorDomain, E.spectatorForm_column] with z hz hzop hzform
  intro a ha fit c y hproj hdist clear
  have hscale : 128*K/a^2 = 2*(K/(a/8)^2) := by ring
  have op (v : ColumnSpace S (spectators M l)) (hv : SpectatorOperatorDomain E z v) :
      -(128*K/a^2) * countForm (radialCoreBall S c (2*a)) v ≤ E.spectatorForm z v := by
    have hlocal := E.spectatorForm_lower_of_sector hv (measurableSet_radialCoreBall S y (2*(a/8)))
      (hz y hproj (by positivity : 0 < a/8) fit clear)
    rw [hscale]
    apply le_trans _ hlocal
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
    exact countForm_mono (measurableSet_radialCoreBall ..) (measurableSet_radialCoreBall ..)
      (receiver_count_patch_subset S ha hdist) v
  exact ⟨op, (op (E.column z) hzop).trans_eq hzform⟩

/-- A full-measure receiver set in the cell lifts to a full-measure set in physical space. -/
theorem ae_greenProjection_of_ae_cellMeasure (S : Lattice) {P : Cell → Prop}
    (hP : ∀ᵐ z ∂cellMeasure S, P z) : ∀ᵐ y : Phys, P (greenProjection S y) := by
  have h : P =ᵐ[μcell] (fun _ => True) :=
    ((Ground.ae_cellMeasure_iff S).mp hP).mono fun _ hx => eq_true hx
  filter_upwards [ae_lift_congr S h] with y hy
  exact of_eq_true hy

/-- The physical-space version on a nucleus-cleared chart annulus. The exceptional set is
independent of the chart centre and radius, of all lifts, and of the column being tested. -/
theorem GroundCell.ae_physical_emptyShell_column_lower :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl), let S := Λ.supercell l hl
      ∀ᵐ y : Phys, ∀ {a : ℝ}, 0 < a → 2*(a/8) < greenInjectivityRadius S →
        ∀ c : Phys, 5*a/24 ≤ ‖y - c‖ → ‖y - c‖ ≤ 19*a/24 →
          (∀ s n, crystalNucleus M ⟨s, n⟩ = c ∨ a ≤ ‖c - crystalNucleus M ⟨s, n⟩‖) →
          let z := greenProjection S y
          (∀ v : ColumnSpace S (spectators M l), SpectatorOperatorDomain E z v →
            -(D/a^2) * countForm (radialCoreBall S c (2*a)) v ≤ E.spectatorForm z v) ∧
          -(D/a^2) * countForm (radialCoreBall S c (2*a)) (E.column z) ≤ E.rellichStress z := by
  obtain ⟨D, hD, lower⟩ := GroundCell.ae_emptyShell_column_lower
  refine ⟨D, hD, ?_⟩
  intro Λ M l hl E S
  filter_upwards [ae_greenProjection_of_ae_cellMeasure S (lower E)] with y hy
  intro a ha fit c hin hout sep
  exact hy ha fit c y rfl hout (nucleusFreeReceiver_of_chart_separation M l hl ha hin hout sep)

end ThermalCrystals.Ground
