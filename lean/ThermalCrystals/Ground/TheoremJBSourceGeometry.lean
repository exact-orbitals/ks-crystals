import ThermalCrystals.Ground.TheoremJBSourceLiftAE
import ThermalCrystals.Ground.TheoremJTestsGlue
import ThermalCrystals.LocalBlobGatedWindow

/-!
# Theorem J (R-inst-B): chart geometry for the lifted-source identity

* `toCoord_eq_toCoordCLM`, `norm_greenProjection_le`: reduced coordinates and the size of a
  projected displacement.
* `exists_far_config`: a spectator configuration at reduced distance `1/2` from a given cell point.
* `twoHole_lift_geometry`: for two distinct chart centres, a separation radius `a > 0` and `δ > 0`,
  there are a chart radius `L₁ > 0` and a volume threshold `L₀` such that on every supercell with
  `l ≥ L₀` and every chart radius `L ≤ L₁` the chart geometry of the lifted-source identity
  holds.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

theorem toCoord_eq_toCoordCLM (S : Lattice) (y : Phys) : toCoord S y = toCoordCLM S y := rfl

theorem cellPoint_zero_phys (S : Lattice) : cellPoint S 0 = 0 := by
  have h := cellPoint_sub_phys S 0 0
  rwa [sub_self, sub_self] at h

theorem norm_greenProjection_le (S : Lattice) (x : Phys) :
    ‖greenProjection S x‖ ≤ ‖toCoordCLM S‖ * ‖x‖ := by
  have h := dist_twoHoleProjection_le S x 0
  have h0 : greenProjection S 0 = 0 := cellPoint_zero_phys S
  rwa [h0, dist_zero_right, dist_zero_right] at h

theorem abs_toCoord_le (S : Lattice) (y : Phys) (j : Fin 3) :
    |toCoord S y j| ≤ ‖toCoordCLM S‖ * ‖y‖ := by
  rw [toCoord_eq_toCoordCLM, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (toCoordCLM S y) j).trans ((toCoordCLM S).le_opNorm y)

/-- A spectator configuration whose spectators all sit at reduced distance `1/2` from `X`. -/
theorem exists_far_config (X : Cell) (n : ℕ) :
    ∃ q₀ : SectorConfig n, ∀ i, dist X (q₀ i).1 = 1 / 2 := by
  let w : Cell := fun _ => (((1 : ℝ) / 2 : ℝ) : UnitAddCircle)
  have hw : ‖w‖ = 1 / 2 := by
    have h1 : ‖((((1 : ℝ) / 2 : ℝ)) : UnitAddCircle)‖ = 1 / 2 := by
      have := AddCircle.norm_half_period_eq (p := (1 : ℝ))
      simpa using this
    simp only [w]
    rw [pi_norm_const, h1]
  refine ⟨fun _ => (X + w, 0), fun i => ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hw]

/-- **Chart geometry for the lifted-source identity.** -/
theorem twoHole_lift_geometry (Λ : Lattice) {c R : Phys} (hRc : R ≠ c) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ L : ℝ, L ≤ L₁ →
      let S := Λ.supercell l hl
      ‖toCoordCLM S‖ * L < 1 / 2 ∧
      (∀ x y : Phys, x ≠ 0 → ‖x‖ < L → ‖y‖ < L → ‖x‖ < a ∧
        x ∈ ball (0 : Phys) (greenInjectivityRadius S) ∧
        ‖greenProjection S x‖ ≤ δ / 2 / (l : ℝ) ∧ cellPoint S (R - c + y - x) ≠ 0) ∧
      cellPoint S (R - c) ≠ 0 ∧
      (∀ y : Phys, ‖y‖ < L → cellPoint S (R - c + y - 0) ≠ 0) ∧
      2 * (δ / (l : ℝ)) ≤ 1 / 2 := by
  obtain ⟨L₂, hL₂⟩ := twoHoleCentres_eventually Λ hRc
  obtain ⟨L₃, hL₃⟩ := exists_nat_ge (4 * δ)
  let K := ‖toCoordCLM Λ‖
  have hK : 0 ≤ K := norm_nonneg _
  have hinj : 0 < greenInjectivityRadius Λ := (greenInjectivityRadius_spec Λ).1
  have hRc' : 0 < ‖R - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hRc)
  let L₁ := min (a / 2) (min (greenInjectivityRadius Λ / 2)
    (min (δ / (4 * (K + 1))) (min (1 / (16 * (K + 1))) (‖R - c‖ / 4))))
  have hL₁a : L₁ ≤ a / 2 := min_le_left _ _
  have hL₁i : L₁ ≤ greenInjectivityRadius Λ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hL₁δ : L₁ ≤ δ / (4 * (K + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL₁K : L₁ ≤ 1 / (16 * (K + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hL₁R : L₁ ≤ ‖R - c‖ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hL₁0 : 0 < L₁ := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  -- `K L ≤ δ / 4` and `K L ≤ 1 / 16` for `L ≤ L₁`
  have hKδ : ∀ L, L ≤ L₁ → K * L ≤ δ / 4 := by
    intro L hL
    by_cases hL0 : L ≤ 0
    · nlinarith
    have h1 : K * L ≤ (K + 1) * (δ / (4 * (K + 1))) :=
      mul_le_mul (by linarith) (hL.trans hL₁δ) (by linarith) (by positivity)
    have h2 : (K + 1) * (δ / (4 * (K + 1))) = δ / 4 := by field_simp
    linarith
  have hK16 : ∀ L, L ≤ L₁ → K * L ≤ 1 / 16 := by
    intro L hL
    by_cases hL0 : L ≤ 0
    · nlinarith
    have h1 : K * L ≤ (K + 1) * (1 / (16 * (K + 1))) :=
      mul_le_mul (by linarith) (hL.trans hL₁K) (by linarith) (by positivity)
    have h2 : (K + 1) * (1 / (16 * (K + 1))) = 1 / 16 := by field_simp
    linarith
  refine ⟨L₁, hL₁0, max L₂ (max L₃ 1), fun l hl hlL L hL => ?_⟩
  intro S
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlL₂ : L₂ ≤ l := (le_max_left _ _).trans hlL
  have hlL₃ : (L₃ : ℝ) ≤ l := by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hlL)
  obtain ⟨hcR, hne⟩ := hL₂ l hl hlL₂
  have hKS : ‖toCoordCLM S‖ = K / l := toCoordCLM_supercell_norm Λ l hl
  have hKSle : ‖toCoordCLM S‖ ≤ K := by
    rw [hKS]; exact div_le_self hK hl1
  have hinjS : greenInjectivityRadius S = (l : ℝ) * greenInjectivityRadius Λ :=
    BlobBudget.window_supercell_injectivity Λ l hl
  -- reduced coordinates of `R - c + v` for a small `v`
  have hcoord : ∀ v : Phys, ‖v‖ < 2 * L → ∀ j, |toCoord S (R - c + v) j| < 1 := by
    intro v hv j
    have e : toCoord S (R - c + v) j = -toCoord S (c - R) j + toCoord S v j := by
      simp only [toCoord_eq_toCoordCLM, map_add, map_sub, Pi.add_apply, Pi.sub_apply]
      ring
    rw [e]
    have h1 := hcR j
    have h2 := abs_toCoord_le S v j
    have h3 : ‖toCoordCLM S‖ * ‖v‖ ≤ K * (2 * L) :=
      mul_le_mul hKSle hv.le (norm_nonneg _) hK
    have h4 : K * (2 * L) ≤ 1 / 8 := by nlinarith [hK16 L hL]
    calc |-toCoord S (c - R) j + toCoord S v j|
        ≤ |-toCoord S (c - R) j| + |toCoord S v j| := abs_add_le _ _
      _ = |toCoord S (c - R) j| + |toCoord S v j| := by rw [abs_neg]
      _ < 1 := by linarith
  have hnz : ∀ v : Phys, ‖v‖ < 2 * L → R - c + v ≠ 0 := by
    intro v hv h
    have : ‖R - c‖ = ‖v‖ := by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    linarith [hL.trans hL₁R]
  refine ⟨?_, fun x y hx0 hx hy => ⟨?_, ?_, ?_, ?_⟩, ?_, fun y hy => ?_, ?_⟩
  · -- fit
    by_cases hL0 : L ≤ 0
    · have : ‖toCoordCLM S‖ * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hL0
      linarith
    · have : ‖toCoordCLM S‖ * L ≤ K * L := mul_le_mul_of_nonneg_right hKSle (by linarith)
      linarith [hK16 L hL]
  · linarith [hL.trans hL₁a]
  · rw [mem_ball_zero_iff, hinjS]
    have : greenInjectivityRadius Λ ≤ (l : ℝ) * greenInjectivityRadius Λ := by nlinarith
    linarith [hL.trans hL₁i]
  · refine (norm_greenProjection_le S x).trans ?_
    rw [hKS, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl0]
    have : K * ‖x‖ ≤ K * L := mul_le_mul_of_nonneg_left hx.le hK
    linarith [hKδ L hL]
  · have hv : ‖y - x‖ < 2 * L := by
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ < 2 * L := by linarith
    have e : R - c + y - x = R - c + (y - x) := by abel
    rw [e]
    exact cellPoint_ne_zero_of_toCoord S (hnz _ hv) (hcoord _ hv)
  · rw [cellPoint_sub_phys]
    exact hne
  · have hL0 : 0 < L := lt_of_le_of_lt (norm_nonneg _) hy
    have hv : ‖y‖ < 2 * L := by linarith
    rw [sub_zero]
    exact cellPoint_ne_zero_of_toCoord S (hnz _ hv) (hcoord _ hv)
  · rw [mul_div_assoc', div_le_div_iff₀ hl0 (by norm_num)]
    linarith

end ThermalCrystals.Ground
