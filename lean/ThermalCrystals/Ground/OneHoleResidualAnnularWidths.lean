module

public import ThermalCrystals.Ground.OneHoleResidualAnnularPatch

/-! The equation on the exterior of a smaller collar holds over the support of the target mask and
its derivatives. -/

@[expose] public noncomputable section

namespace ThermalCrystals.Ground.AnnularResidual

open Interacting Spectator SmoothMultiplier Transport

/-- The equation outside the smaller collar applies on the entire support
of the target mask and its derivatives. The field patch may be chosen
after the smaller width is fixed. -/
theorem interior_width (Λ : Lattice) {d : ℝ} (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ 2 * e ≤ d ∧
      nuclearBoxConst Λ * (2 * e) < oneHolePhysRadius Λ d ∧
      oneHolePhysRadius Λ e ≤ oneHolePhysRadius Λ d := by
  let R := oneHolePhysRadius Λ d
  let A := nuclearBoxConst Λ
  have hr : 0 < R := oneHolePhysRadius_pos Λ hd
  have ha : 0 < A := nuclearBoxConst_pos Λ
  let e := min (R / 2) (R / (4 * A))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have left : e ≤ R / 2 := min_le_left _ _
  have right : e * (4 * A) ≤ R :=
    (le_div_iff₀ (by positivity : 0 < 4 * A)).mp (min_le_right _ _)
  refine ⟨e, he, ?_, ?_, (oneHolePhysRadius_le Λ he.le).trans ?_⟩
  · have h : R ≤ d := oneHolePhysRadius_le Λ hd.le
    linarith
  · change A * (2 * e) < R
    linarith
  · change e ≤ R
    linarith

end ThermalCrystals.Ground.AnnularResidual
