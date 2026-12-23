module

public import ThermalCrystals.Ground.RestoredFieldHalfMass
public import ThermalCrystals.Ground.SurvivingTraceCount
public import ThermalCrystals.Ground.CutoffTrialCount
public import ThermalCrystals.Ground.SurvivingCoefficientLimit
public import ThermalCrystals.Ground.OneHoleHarmonicTrace
public import ThermalCrystals.SmearRadius

/-! # Surviving traces

The trace that survives along a sequence whose density vanishes at a point, with a hole radius and
a smear adapted to it, and the bounds satisfied by its cut-off. -/

@[expose] public noncomputable section
open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology

namespace ThermalCrystals.Ground.Transport
open Interacting Spectator SmoothMultiplier FieldWeightedJets LocalEnergy

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}

/-- A trace of positive degree that survives along a ground sequence, with a hole radius and a
smear adapted to it. The traces of lower degree tend to zero at every mask width. -/
structure SurvivingTrace (M : NeutralMotif Λ) (c : Phys) where
  G : GroundSequence M
  hn : ∀ j, spectators M (G.size j) = (spectators M (G.size j) - 1) + 1
  ρc : ℝ
  centre : OneHoleCentre M c ρc (centreCharge M c)
  m : ℕ
  hm : 1 ≤ m
  δ : ℝ
  hδ : 0 < δ
  i : ℕ → Fin (2 * m + 1)
  κ : ℝ
  hκ : 0 < κ
  floor : ∀ j, κ ≤ ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m (i j)‖
  lower : ∀ σ > (0 : ℝ), ∀ d < m, ∀ b : Fin (2 * d + 1),
    Tendsto (fun j => ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) σ d b‖)
      atTop (𝓝 0)
  r : ℝ
  hr : 0 < r
  hr1 : r ≤ 1
  hrρ : 2 * r ≤ ρc
  hrδ : 2 * r ≤ oneHolePhysRadius Λ δ
  s : ℝ
  a : ℝ
  η : NeutralSmear
  hη : GreenSmear a η.profile
  hs : 0 < s
  sep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * s < ‖fromCoord Λ (fun i => (n i : ℝ))‖
  ha_s : 2 * a ≤ s
  har : 4 * a < r

/-- If the ground-state densities tend to zero at a point, then after passing to a subsequence a
masked trace of some positive degree stays bounded below there, while all traces of lower degree
tend to zero. -/
theorem exists_survivingTrace (M : NeutralMotif Λ) (c : Phys)
    (G : GroundSequence M)
    (hbad : Tendsto (fun j => G.density j (greenProjection Λ c)) atTop (𝓝 0)) :
    Nonempty (SurvivingTrace M c) := by
  obtain ⟨ρ, hρ, hc, G', hsize, m, hm, δ, hδ, κ, hκ, i, hf, hlo⟩ :=
    surviving_coefficient_all_masks
      M c G hbad
  have hn (j : ℕ) : spectators M (G'.size j) = (spectators M (G'.size j) - 1) + 1 := by
    have h8 : 8 ≤ G'.size j ^ 3 := Nat.pow_le_pow_left (hsize j) 3
    have h2 : 2 ≤ M.q * G'.size j ^ 3 :=
      (show 2 ≤ G'.size j ^ 3 by omega).trans (Nat.le_mul_of_pos_left _ M.q_pos)
    unfold spectators
    omega
  let b := oneHolePhysRadius Λ δ
  let r := min 1 (min ρ b / 2)
  have hb : 0 < b := oneHolePhysRadius_pos Λ hδ
  have hr : 0 < r := lt_min one_pos (half_pos (lt_min hρ hb))
  have rfit : r ≤ min ρ b / 2 := min_le_right _ _
  have hrρ : 2 * r ≤ ρ := by linarith [min_le_left ρ b]
  have hrδ : 2 * r ≤ b := by linarith [min_le_right ρ b]
  obtain ⟨s, a, η, hη, hs, sep, ha, har⟩ := exists_smear_radius Λ hr
  exact ⟨⟨G', hn, ρ, hc, m, hm, δ, hδ, i, κ, hκ, hf, hlo, r, hr,
    min_le_left _ _, hrρ, hrδ, s, a, η, hη, hs, sep, ha, har⟩⟩

/-- The column before normalization is determined by the normalized one, since its norm is bounded
below. -/
theorem trialColumn_eq_spectatorMul {S : Lattice} {n : ℕ} {u w : ColumnSpace S n}
    {b : ColumnIndex n → ℝ} (hb : Measurable b) (h1 : ∀ p, |b p| ≤ 1)
    (hu : 1 / 2 ≤ ‖u‖ ^ 2)
    (h : ∀ᵐ p ∂columnMeasure S n, normalizeColumn u p = (b p / ‖u‖) • w p) :
    u = spectatorMul S n b w := by
  have hn : ‖u‖ ≠ 0 := by intro h0; rw [h0] at hu; norm_num at hu
  apply Lp.ext
  filter_upwards [h, Lp.coeFn_smul (‖u‖⁻¹ : ℝ) u, spectatorMul_coe hb h1 w]
    with p hp hsm hm
  change (‖u‖⁻¹ • u : ColumnSpace S n) p = (b p / ‖u‖) • w p at hp
  change (‖u‖⁻¹ • u : ColumnSpace S n) p = (‖u‖⁻¹ : ℝ) • u p at hsm
  change spectatorMul S n b w p = (b p : ℂ) * w p at hm
  rw [hsm] at hp
  rw [hm, ← Complex.real_smul]
  have he := congrArg (fun x : ℂ => ‖u‖ • x) hp
  simpa only [smul_smul, mul_inv_cancel₀ hn, one_smul, div_eq_inv_mul,
    ← mul_assoc, one_mul] using he

/-- The count and neutrality bounds of a trial column at scale `D`. -/
structure TrialColumnBounds {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (c : Phys) (ψ : Phys → ℝ) (D B C : ℝ)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : Prop where
  fit : ChartFits (Λ.supercell l hl) (2 * D)
  count_le : (∫⁻ q, ENNReal.ofReal (electronCount (torusBall (Λ.supercell l hl) c (2 * D)) q)
    ∂columnLaw (Λ.supercell l hl) v) ≤ ENNReal.ofReal (B * D ^ 3)
  neutral : ∀ ρ : Cell → ℝ, IsColumnDensity (Λ.supercell l hl) v ρ →
    |(∫ x, ψ (D⁻¹ • (x - c)) * ρ (reducePosition (Λ.supercell l hl) x)) -
      ((supercellCharge M l - 1) / (Λ.supercell l hl).vol) * (D ^ 3 * ∫ u, ψ u)| ≤ C * D ^ 2

end ThermalCrystals.Ground.Transport
