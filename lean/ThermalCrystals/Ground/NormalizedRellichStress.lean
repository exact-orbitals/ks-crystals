module

public import ThermalCrystals.Ground.FrequencyBounds

/-!
# A one-sided bound for the normalized stress

The normalized stress is bounded below by minus a constant times the radius.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open Interacting

private theorem normalized_stress_algebra
    {m t N Z J K Q Tl τ e₇ e₉ Sg En C₅ Cq L Bl C₁ Yb : ℝ}
    (hm : 0 < m) (ht : 0 < t) (hZ : 0 ≤ Z) (hK : 0 ≤ K)
    (hCq : 0 ≤ Cq) (hC₁ : 0 ≤ C₁)
    (hJ : t * J ≤ C₅ * m) (hQ : Q / m ≤ Cq * L) (hY : e₉ * τ / m ≤ Yb)
    (hlog : t * L ≤ Bl) (hTl : Tl ≤ C₁ * e₇ * τ) (he : e₇ ≤ e₉) (hτ : 0 ≤ τ)
    (hEn : En ≤ m * (N + 3 / 2) / (2 * t ^ 2) + 2 * Z * J + 2 * K * Q + 2 * Tl)
    (hEid : En = m * (N + 3 / 2) / (2 * t ^ 2) - 2 * Sg) :
    -(2 * t ^ 2 / m) * Sg ≤ (2 * Z * C₅ + 2 * K * Cq * Bl + 2 * t * C₁ * Yb) * t := by
  set X := 2 * Z * t * C₅ + 2 * K * Cq * t * Bl + 2 * t ^ 2 * C₁ * Yb with hX
  have a1 : t ^ 2 * J ≤ t * C₅ * m := by
    calc t ^ 2 * J = t * (t * J) := by ring
      _ ≤ t * (C₅ * m) := mul_le_mul_of_nonneg_left hJ ht.le
      _ = t * C₅ * m := by ring
  have hQ' : Q ≤ Cq * L * m := by rwa [div_le_iff₀ hm] at hQ
  have a2 : t ^ 2 * Q ≤ Cq * t * Bl * m := by
    calc t ^ 2 * Q ≤ t ^ 2 * (Cq * L * m) := mul_le_mul_of_nonneg_left hQ' (by positivity)
      _ = Cq * (t * L) * (t * m) := by ring
      _ ≤ Cq * Bl * (t * m) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog hCq) (by positivity)
      _ = Cq * t * Bl * m := by ring
  have hY' : e₉ * τ ≤ Yb * m := by rwa [div_le_iff₀ hm] at hY
  have hTl' : Tl ≤ C₁ * (Yb * m) := by
    calc Tl ≤ C₁ * e₇ * τ := hTl
      _ ≤ C₁ * e₉ * τ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC₁) hτ
      _ = C₁ * (e₉ * τ) := by ring
      _ ≤ C₁ * (Yb * m) := mul_le_mul_of_nonneg_left hY' hC₁
  have a3 : t ^ 2 * Tl ≤ t ^ 2 * C₁ * Yb * m := by
    calc t ^ 2 * Tl ≤ t ^ 2 * (C₁ * (Yb * m)) := mul_le_mul_of_nonneg_left hTl' (by positivity)
      _ = t ^ 2 * C₁ * Yb * m := by ring
  have hS : -2 * Sg ≤ 2 * Z * J + 2 * K * Q + 2 * Tl := by linarith
  have hW : t ^ 2 * (-2 * Sg) ≤ X * m := by
    have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 2 * Z)
    have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ 2 * K)
    calc t ^ 2 * (-2 * Sg) ≤ t ^ 2 * (2 * Z * J + 2 * K * Q + 2 * Tl) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 2 * Z * (t ^ 2 * J) + 2 * K * (t ^ 2 * Q) + 2 * (t ^ 2 * Tl) := by ring
      _ ≤ X * m := by rw [hX]; linarith
  rw [show -(2 * t ^ 2 / m) * Sg = (t ^ 2 * (-2 * Sg)) / m by ring,
    div_le_iff₀ hm]
  convert hW using 1
  rw [hX]
  ring

/-- The negative part of the normalized stress is at most linear in the radius, uniformly along a
ground sequence with mass near `c` bounded below. -/
theorem GroundSequence.normalized_rellichStress_le_linear {Λ : Lattice}
    {M : NeutralMotif Λ}
    (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∃ C ≥ (0 : ℝ), ∃ r₁ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₁ →
      -(2 * t ^ 2 / G.mass c j t) *
        (∫ x : Phys, gaussKernel t x *
          (Λ.supercell (G.size j) (G.size_pos j)).lift (G.ensemble j).rellichStress (c + x)) ≤
        C * t := by
  obtain ⟨χ₀, hχ₀⟩ := exists_chartCutoff 1 one_pos
  have hχc : Continuous χ₀ := hχ₀.smooth.continuous
  have hχ0 : ∀ x, 0 ≤ χ₀ x := hχ₀.nonneg
  have hχ1 : ∀ x, χ₀ x ≤ 1 := hχ₀.le_one zero_le_one
  obtain ⟨D, hD, h5⟩ := gaussEnergy_le_frequency
  obtain ⟨L₅, hL₅⟩ := h5 (Λ := Λ) ha
  obtain ⟨C₁, hC₁, L₄, hL₄⟩ := frequency_stress_tail χ₀ hχ₀ (Λ := Λ) ha
  obtain ⟨Nstar, hNstar, r₀, hr₀, m, hm, hev⟩ :=
    frequency_bounded M c a ha hsep G hanc
  obtain ⟨C₅, hC₅, r₅, hr₅, hev5⟩ := pole_moment M c a ha hsep G hanc
  obtain ⟨Cq, hCq, Yb, hYb, hbd⟩ := exists_sequence_bounds c ha G hanc hNstar hm
    (hev.mono fun j h => ⟨h.1, h.2.2⟩)
  set r₁ := min (min r₀ r₅) (a / 48) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (lt_min hr₀ hr₅) (by positivity)
  obtain ⟨Bl, hBl, hlog⟩ := mul_log_rpow_le r₁
  have hZ := centreCharge_nonneg M c
  have hK : 0 ≤ D / a ^ 2 := by positivity
  let C : ℝ := 2 * centreCharge M c * C₅ + 2 * (D / a ^ 2) * Cq * Bl +
    2 * r₁ * C₁ * Yb
  refine ⟨C, by dsimp [C]; positivity, r₁, hr₁0, ?_⟩
  filter_upwards [hbd, hev5, G.size_tendsto.eventually_ge_atTop (max L₅ L₄)]
    with j hb hJ hsz t ht htr
  have hle5 : L₅ ≤ G.size j := le_trans (le_max_left _ _) hsz
  have hle4 : L₄ ≤ G.size j := le_trans (le_max_right _ _) hsz
  have htr0 : t ≤ r₀ := htr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htr5 : t ≤ r₅ := htr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htra : t ≤ a / 48 := htr.trans (min_le_right _ _)
  have hmt := G.mass_pos c j ht
  set E := G.ensemble j with hEdef
  obtain ⟨hfr, hQ, hY⟩ := hb t ht htr0
  have hJt := hJ t ht htr5
  have hE5 := hL₅ (G.size j) (G.size_pos j) hle5 E c hsep χ₀ hχc hχ0 hχ1 hχ₀.zero t ht
  have hid := (E.gauss_rellich_identities c ht).2
  have hTl := hL₄ (G.size j) (G.size_pos j) hle4 E c t ht (by linarith)
  dsimp only at hTl
  have he : Real.exp (-(a / 48) ^ 2 / 4 / t ^ 2) ≤ Real.exp (-((a / 96) ^ 2 / 2) / t ^ 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) (by positivity))
  have hτ : (0 : ℝ) ≤ M.q + E.cellKinetic := by have := E.cellKinetic_nonneg; positivity
  have hs := normalized_stress_algebra hmt ht hZ hK hCq hC₁ hJt hQ hY
    (hlog t ht htr) hTl he hτ hE5 hid
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hC₁Yb : 0 ≤ C₁ * Yb := mul_nonneg hC₁ hYb
  have hc : 2 * t * C₁ * Yb ≤ 2 * r₁ * C₁ * Yb := by
    calc
      2 * t * C₁ * Yb = (2 * t) * (C₁ * Yb) := by ring
      _ ≤ (2 * r₁) * (C₁ * Yb) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr htwo) hC₁Yb
      _ = 2 * r₁ * C₁ * Yb := by ring
  have hcoeff : 2 * centreCharge M c * C₅ + 2 * (D / a ^ 2) * Cq * Bl +
      2 * t * C₁ * Yb ≤ C :=
    add_le_add_right hc (2 * centreCharge M c * C₅ + 2 * (D / a ^ 2) * Cq * Bl)
  exact hs.trans (mul_le_mul_of_nonneg_right hcoeff ht.le)

end ThermalCrystals.Ground
