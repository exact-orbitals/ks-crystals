module

public import ThermalCrystals.Ground.NucleiInBall
public import ThermalCrystals.Ground.TransportedField
public import ThermalCrystals.Ground.NuclearFormBound
public import ThermalCrystals.Ground.SmearPotentialAverage

/-! # Coulomb majorant of the combined potential on the shifted annulus -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport


/-- In the chart, the periodic Green function of the supercell is bounded by a multiple of the
Coulomb kernel plus a constant that depends only on the primitive lattice. -/
theorem supercellGreen_abs_le_chart {Λ : Lattice} {G₁ : Cell → ℝ}
    (hG₁ : IsPeriodicGreen Λ G₁) (g₁ : GreenLocalRepresentative Λ G₁) :
    ∃ C ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (y : Phys), 0 < ‖y‖ →
      ‖y‖ ≤ (l : ℝ) * (greenInjectivityRadius Λ / 2) →
        |g.value (reducePosition (Λ.supercell l hl) y)| ≤ ‖y‖⁻¹ + C / (l : ℝ) := by
  let δ := greenInjectivityRadius Λ / 2
  have hr := (greenInjectivityRadius_spec Λ).1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ < greenInjectivityRadius Λ := by dsimp [δ]; linarith
  obtain ⟨C, hC, _, hbase⟩ := g₁.base_bounds hδ hδr
  refine ⟨C, hC, fun l hl G hG g y hy hychart => ?_⟩
  have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl₀ : (0 : ℝ) < l := zero_lt_one.trans_le hl₁
  let w : Phys := (l : ℝ)⁻¹ • y
  have hnorm : ‖w‖ = (l : ℝ)⁻¹ * ‖y‖ := by
    simp [w, norm_smul]
  have hw : 0 < ‖w‖ := by rw [hnorm]; positivity
  have hwδ : ‖w‖ ≤ δ := by
    rw [hnorm, ← div_eq_inv_mul]
    exact (div_le_iff₀ hl₀).mpr (by simpa only [mul_comm] using hychart)
  have hwp : w ∈ greenOffPole Λ :=
    green_ball_offPole Λ (mem_ball_zero_iff.mpr (hwδ.trans_lt hδr)) (norm_pos_iff.mp hw)
  have hyp : y ∈ greenOffPole (Λ.supercell l hl) := by
    change greenProjection (Λ.supercell l hl) y ≠ 0
    rw [greenProjection_supercell]
    exact hwp
  have hscale := GreenLocalRepresentative.pointwise_scale hG₁ g₁ l hl hG g hyp
  have hbase' : |Λ.lift g₁.value w| ≤ ‖w‖⁻¹ + C := by
    calc
      _ = |(Λ.lift g₁.value w - ‖w‖⁻¹) + ‖w‖⁻¹| := by rw [sub_add_cancel]
      _ ≤ |Λ.lift g₁.value w - ‖w‖⁻¹| + |‖w‖⁻¹| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (by positivity : 0 ≤ ‖w‖⁻¹)]
        exact (add_le_add (hbase w hw hwδ) (le_refl ‖w‖⁻¹)).trans_eq
          (add_comm C ‖w‖⁻¹)
  have hsing : (l : ℝ)⁻¹ * ‖w‖⁻¹ = ‖y‖⁻¹ := by
    rw [hnorm]
    field_simp [hl₀.ne', hy.ne']
  change |(Λ.supercell l hl).lift g.value y| ≤ _
  rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr hl₀)]
  change (l : ℝ)⁻¹ * |Λ.lift g₁.value w| ≤ _
  calc
    _ ≤ (l : ℝ)⁻¹ * (‖w‖⁻¹ + C) := mul_le_mul_of_nonneg_left hbase' (by positivity)
    _ = _ := by rw [mul_add, hsing, div_eq_inv_mul]

/-- The sum of the cut-off Coulomb kernels over the primitive nuclei and their images equals the
sum over the nuclei of a ball. -/
theorem nuclearCutoffSum_eq_nucleiBall {Λ : Lattice} (M : NeutralMotif Λ)
    {χ : Phys → ℝ} {b r : ℝ} (hχb : ∀ y, b ≤ ‖y‖ → χ y = 0) (c x : Phys)
    (hx : ‖x - c‖ + b ≤ r) :
    nuclearCutoffSum M χ x =
      ∑ p ∈ nucleiBall M c r, M.charge p.1 * cutoffCoulomb χ (x - crystalNucleus M p) := by
  classical
  let := M.fintypeSite
  let f := fun p : (_ : M.Site) × (Fin 3 → ℤ) =>
    M.charge p.1 * cutoffCoulomb χ (x - crystalNucleus M p)
  have hzero (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : p ∉ nucleiBall M c r) : f p = 0 := by
    have hfar : r < ‖crystalNucleus M p - c‖ := lt_of_not_ge (fun h => hp (mem_nucleiBall.mpr h))
    have htriangle := norm_sub_le_norm_sub_add_norm_sub (crystalNucleus M p) x c
    have hdist : b ≤ ‖x - crystalNucleus M p‖ := by
      rw [norm_sub_rev (crystalNucleus M p) x] at htriangle
      linarith
    simp [f, cutoffCoulomb, hχb _ hdist]
  have hs : Summable f := summable_of_ne_finset_zero hzero
  calc
    nuclearCutoffSum M χ x = ∑ σ : M.Site, ∑' n : Fin 3 → ℤ, f ⟨σ, n⟩ := by
      unfold nuclearCutoffSum
      apply Finset.sum_congr rfl
      intro σ _
      simp only [f, tsum_mul_left]
    _ = ∑' σ : M.Site, ∑' n : Fin 3 → ℤ, f ⟨σ, n⟩ := (tsum_fintype _).symm
    _ = ∑' p, f p := hs.tsum_sigma.symm
    _ = _ := tsum_eq_sum hzero

/-- The combined potential of the nuclei and the held electron is measurable in physical
coordinates. -/
theorem combinedPotential_measurable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Phys) :
    Measurable fun y : Phys => nuclearPotential M l hl g.value (reducePosition (Λ.supercell l hl) y) -
      g.value (reducePosition (Λ.supercell l hl) y - reducePosition (Λ.supercell l hl) c) :=
  (measurable_nuclearPotential_reducePosition M l hl g).sub
    ((measurable_greenRepresentative g).comp ((measurable_reducePosition _).sub_const _))

/-- On the shifted annulus the combined potential is at most a constant plus the truncated Coulomb
poles of the nuclei of a ball. The constant does not depend on the supercell, the centre, the scale
`D` or the shift. -/
theorem combinedPotential_shiftedAnnulus_majorant {Λ : Lattice} (M : NeutralMotif Λ)
    {G₁ : Cell → ℝ} (hG₁ : IsPeriodicGreen Λ G₁) (g₁ : GreenLocalRepresentative Λ G₁)
    {b : ℝ} (hb : 0 < b) :
    ∃ B ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Phys) {D : ℝ},
      1 ≤ D → b ≤ D → 2 * D ≤ (l : ℝ) * (greenInjectivityRadius Λ / 2) →
      ∀ (v : Phys), ‖v‖ ≤ D / 8 →
      ∀ᵐ x ∂(volume : Measure Phys), D / 4 < ‖x - c‖ → ‖x - c‖ < 3 * D / 2 →
        |nuclearPotential M l hl g.value (reducePosition (Λ.supercell l hl) (x + v)) -
          g.value (reducePosition (Λ.supercell l hl) (x + v) - reducePosition (Λ.supercell l hl) c)| ≤ B +
          ∑ p ∈ nucleiBall M c (3 * D), M.charge p.1 *
            (if ‖x + v - crystalNucleus M p‖ ≤ b then ‖x + v - crystalNucleus M p‖⁻¹ else 0) := by
  classical
  obtain ⟨χ, hχ, hχ₁, hχb, hχrange⟩ := exists_nuclearCutoff hb
  obtain ⟨B, hB, hreg⟩ := nuclearPotential_regular_bounded_uniform M
    (hχ.of_le (by simp)) (show 0 < b / 2 by positivity) hχ₁ hχb
  obtain ⟨C, hC, hgreen⟩ := supercellGreen_abs_le_chart hG₁ g₁
  refine ⟨B + (8 + C), by positivity, fun l hl G hG g c D hD hbD hchart v hv => ?_⟩
  have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast hl
  filter_upwards [(measurePreserving_add_right (volume : Measure Phys) v).quasiMeasurePreserving.ae
    (ae_not_nucleus M)] with x hnx hlo hhi
  let y := x + v - c
  have he : y = (x - c) + v := by dsimp [y]; abel
  have hupper : ‖y‖ ≤ 2 * D := by
    rw [he]
    linarith [norm_add_le (x - c) v]
  have hlower : D / 8 ≤ ‖y‖ := by
    have hh := norm_sub_le y v
    rw [he, add_sub_cancel_right, ← he] at hh
    linarith
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hy : 0 < ‖y‖ := (by positivity : 0 < D / 8).trans_le hlower
  have hterm : |g.value (reducePosition (Λ.supercell l hl) (x + v) -
      reducePosition (Λ.supercell l hl) c)| ≤ 8 + C := by
    rw [← reducePosition_sub]
    refine (hgreen l hl hG g y hy (hupper.trans hchart)).trans ?_
    have hi : ‖y‖⁻¹ ≤ 8 := by
      calc
        _ ≤ (1 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = 8 := by norm_num
    linarith [div_le_self hC hl₁]
  have hnuc := nuclearPotential_eq_regular_add M l hl hG hG₁ g g₁ χ hnx
  have hregx := hreg hG₁ g₁ (x + v) hnx
  have hball : ‖(x + v) - c‖ + b ≤ 3 * D := by
    change ‖y‖ + b ≤ _
    exact (add_le_add hupper hbD).trans_eq (by ring)
  have hfinite := nuclearCutoffSum_eq_nucleiBall M hχb c (x + v) hball
  have hnonneg : 0 ≤ nuclearCutoffSum M χ (x + v) := by
    rw [hfinite]
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (M.charge_pos p.1).le (mul_nonneg (hχrange _).1 (by positivity))
  have hcut_le : nuclearCutoffSum M χ (x + v) ≤
      ∑ p ∈ nucleiBall M c (3 * D), M.charge p.1 *
        (if ‖x + v - crystalNucleus M p‖ ≤ b then ‖x + v - crystalNucleus M p‖⁻¹ else 0) := by
    rw [hfinite]
    apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ (M.charge_pos p.1).le
    by_cases hp : ‖x + v - crystalNucleus M p‖ ≤ b
    · rw [ite_eq_left hp]
      exact mul_le_of_le_one_left (by positivity) (hχrange _).2
    · simp [ite_eq_right hp, cutoffCoulomb, hχb _ (le_of_not_ge hp)]
  rw [hnuc]
  calc
    _ ≤ |nuclearRegular M g₁.value χ (x + v) + nuclearCutoffSum M χ (x + v)| +
        |g.value (reducePosition (Λ.supercell l hl) (x + v) - reducePosition (Λ.supercell l hl) c)| := abs_sub _ _
    _ ≤ (B + nuclearCutoffSum M χ (x + v)) + (8 + C) := by
      refine add_le_add ((abs_add_le _ _).trans ?_) hterm
      rw [abs_of_nonneg hnonneg]
      exact add_le_add hregx le_rfl
    _ ≤ _ := by linarith

end ThermalCrystals.Ground.AveragedRotation
