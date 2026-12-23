module

public import ThermalCrystals.Ground.MaskedTraceHole
public import ThermalCrystals.Ground.NucleiInBall
public import ThermalCrystals.Ground.OneHoleSelectedSpectatorRegularity
public import ThermalCrystals.Ground.NucleusCutoffDensity
public import ThermalCrystals.Ground.ColumnWithHoleForm
public import ThermalCrystals.Ground.HoleCentreContact

/-! # The contact density at a nucleus in a ball -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open Interacting FieldWeightedJets

variable {Λ : Lattice}

/-- The contact density at a nucleus in the ball of radius `r` about `c` is not changed when the
cutoffs of the nuclei outside the ball are set to zero. Absolute summability is needed only for
the nuclei in the ball. -/
theorem gluedDensity_near_contact (M : NeutralMotif Λ) (S : Lattice)
    {n m : ℕ} (hn : n = m + 1) (v : ColumnSpace S n)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hfit : Transport.ChartFits S r₀)
    (c : Phys) (r : ℝ)
    (hzs : ∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
      Summable fun k => ‖Transport.columnSpectatorCoeff S hn
        (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) v k‖)
    (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : ‖crystalNucleus M p - c‖ ≤ r) :
    Transport.gluedColumnDensity S hn
        (fun q => if ‖crystalNucleus M q - c‖ ≤ r then
          Transport.nucleusCutoff S hr₀ (crystalNucleus M q) else fun _ => 0) v
        (reducePosition S (crystalNucleus M p)) =
      secondElectronDensity S hn hr₀ (crystalNucleus M p) v := by
  let χ (q : (_ : M.Site) × (Fin 3 → ℤ)) : Cell → ℝ :=
    if ‖crystalNucleus M q - c‖ ≤ r then
      Transport.nucleusCutoff S hr₀ (crystalNucleus M q) else fun _ => 0
  have hm (q) : Measurable (χ q) := by
    unfold χ
    split_ifs
    exacts [Transport.measurable_nucleusCutoff hr₀ S _, measurable_const]
  have hb (q) : ∃ B, ∀ θ, |χ q θ| ≤ B := by
    unfold χ
    split_ifs
    exacts [⟨1, Transport.abs_nucleusCutoff_le_one hr₀ S _⟩, ⟨0, fun _ => by simp⟩]
  have hz (q) : Summable fun k => ‖Transport.columnSpectatorCoeff S hn (χ q) v k‖ := by
    unfold χ
    split_ifs with hq
    · exact hzs q hq
    · simp only [Transport.columnSpectatorCoeff, Complex.ofReal_zero, zero_smul, smul_zero,
        integral_zero, norm_zero, summable_zero]
  have hmem : reducePosition S (crystalNucleus M p) ∈
      interior {θ | Transport.nucleusCutoff S hr₀ (crystalNucleus M p) θ = 1} := by
    have h := Transport.columnDensity_chartBall_mem_interior S
      (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) (crystalNucleus M p) r₀
      (Transport.isOpen_reducePosition_image_ball S (crystalNucleus M p) (3 * r₀ / 2))
      (Transport.nucleusCutoff_eq_one_on_ball hr₀ hfit (crystalNucleus M p)) (fun y hy =>
        Transport.reducePosition_image_closedBall_subset_ball hr₀ S (crystalNucleus M p)
          ⟨crystalNucleus M p + y, by
            rw [mem_closedBall_iff_norm, add_sub_cancel_left]; exact hy, rfl⟩) 0
      (by simp [hr₀.le])
    simpa using h
  have he : χ p = Transport.nucleusCutoff S hr₀ (crystalNucleus M p) := ite_eq_left hp
  have hmem' : reducePosition S (crystalNucleus M p) ∈ interior {θ | χ p θ = 1} := by
    rw [he]
    exact hmem
  have hglue := Transport.gluedColumnDensity_eq S hn χ v hm hb hz p hmem'
  rw [he] at hglue
  refine hglue.trans ?_
  have h1 : Transport.nucleusCutoff S hr₀ (crystalNucleus M p)
      (reducePosition S (crystalNucleus M p)) = 1 :=
    interior_subset hmem
  unfold Transport.columnPointDensity
  rw [Set.piecewise_eq_of_mem _ _ _ h1]
  unfold secondElectronDensity
  have hcoef : UnitAddTorus.mFourierCoeff
      (fun θ => (nuclearChartCutoff S hr₀ (crystalNucleus M p) θ : ℂ) • holdOneMoreL2 S hn v θ) =
      fun k => ((Real.sqrt n : ℝ) : ℂ) •
        Transport.columnSpectatorCoeff S hn
          (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) v k :=
    funext fun k => mFourierCoeff_nuclearChartCutoff_holdOneMoreL2_eq S hn hr₀ _ v k
  rw [hcoef, Transport.columnDensity_pointTrace_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)]

end ThermalCrystals.Ground
