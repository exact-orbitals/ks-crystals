import ThermalCrystals.Ground.AuxiliaryHoleRemoval
import ThermalCrystals.Ground.CFinalGDMask

/-!
# The retained trace as a masked point value

`twoHoleRetainedTrace` is the point trace at `R` of the Fourier coefficients of
`θ ↦ χ_R(θ) · J_ρ (𝒮 v (θ))`. The mask `J_ρ` acts on the remaining spectators only, so it commutes
with the cutoff and with the Fourier coefficients. When the coefficients `z_full` of the unmasked
`θ ↦ χ_R(θ) · 𝒮 v (θ)` are absolutely summable (for instance from weighted summability at
`t = 7/4 > 3/2`), the retained trace is the squared norm of `J_ρ` applied to the unmasked Fourier
point value `P = spectatorPointValue z_full R`:

* `twoHoleRetainedTrace_eq_norm_mask_pointValue`;

Without summability the point value is a `tsum` that need not be determined by local values; this
is why the summability hypothesis is needed.
-/

noncomputable section

open MeasureTheory Filter

namespace ThermalCrystals.Ground

local notation "Modes" => Fin 3 → ℤ

/-- Point values commute with a continuous linear map on absolutely summable coefficients. -/
theorem spectatorPointValue_map {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) (z : Modes → H₁) (hz : Summable fun k => ‖z k‖) (θ : Cell) :
    spectatorPointValue (fun k => T (z k)) θ = T (spectatorPointValue z θ) := by
  unfold spectatorPointValue
  have hs : Summable fun k => UnitAddTorus.mFourier k θ • z k :=
    Summable.of_norm (by simpa only [norm_smul, norm_mFourier_apply, one_mul] using hz)
  rw [T.map_tsum hs]
  exact tsum_congr fun k => (T.map_smul _ _).symm

/-- **The retained trace as a masked point value.** -/
theorem twoHoleRetainedTrace_eq_norm_mask_pointValue (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (c R : Phys) (ρ : ℝ) (l : ℕ) (v : ColumnSpace S n)
    (hsum : Summable fun k => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k‖) :
    twoHoleRetainedTrace S hn hr₀ c R ρ l v =
      ‖twoHoleSmoothMask S m (Transport.cellPoint S c) (Transport.cellPoint S R) (ρ / (l : ℝ))
        (spectatorPointValue (UnitAddTorus.mFourierCoeff
          (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ))
          (Transport.cellPoint S R))‖ ^ 2 := by
  set T := twoHoleSmoothMask S m (Transport.cellPoint S c) (Transport.cellPoint S R) (ρ / (l : ℝ))
  set f := fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ
  have hf : Integrable f μcell :=
    (Ground.memLp_s3aCutoff_singleSelection_μcell S hn hr₀ R v).integrable one_le_two
  have hTf : (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • T (singleSelection S hn v θ)) =
      fun θ => T (f θ) := by
    funext θ; simp only [f, T.map_smul]
  unfold twoHoleRetainedTrace spectatorPointTrace
  rw [hTf]
  have hco : UnitAddTorus.mFourierCoeff (fun θ => T (f θ)) =
      fun k => T (UnitAddTorus.mFourierCoeff f k) :=
    funext fun k => Ground.mFourierCoeff_comp_clm T hf k
  rw [hco, spectatorPointValue_map T _ hsum]

end ThermalCrystals.Ground
