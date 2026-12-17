import ThermalCrystals.Ground.TheoremJBSourceLiftAE
import ThermalCrystals.Ground.TwoHoleTheoremMCommonChartMask

/-! # Theorem M: the physical lifted source tested on the true `J₀` plateau

The angular comparison in Theorem J only needs support outside the cuts being compared.
For M3 the larger actual cut is `δ`. The fixed `8δ` smooth mask supplies that sharp
support even though its plateau is not contained in the sharp `16δ` support.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace

namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- The unmasked source pairing under the sharp `δ/l` support needed by the actual cuts. -/
theorem m3_inner_liftedSource_unmasked_eq_of_support (hN : 2 ≤ M.q * l ^ 3)
    (g g' : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) {a : ℝ}
    (hsep : ChartSeparated M c a) {δ : ℝ} (hδ : 0 < δ) (Z ζ : ℝ) (d : ℕ)
    (a' : Fin (2 * d + 1)) (Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (hΘ : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2), Θ p ≠ 0 →
      p ∈ twoHoleSupport (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
        (δ / (l : ℝ)) (M.q * l ^ 3 - 2))
    (z : Chart d) (hz0 : 0 < ‖z.1‖)
    (hU : ∀ x ∈ sphere (0 : Phys) ‖z.1‖, ‖x‖ < a ∧
      x ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)) ∧
      ‖greenProjection (Λ.supercell l hl) x‖ ≤ δ / 2 / (l : ℝ) ∧
      cellPoint (Λ.supercell l hl) (R - c + z.2 - x) ≠ 0)
    (hp0 : cellPoint (Λ.supercell l hl) (R - c) ≠ 0)
    (hpy : cellPoint (Λ.supercell l hl) (R - c + z.2 - 0) ≠ 0)
    (q₀ : SectorConfig (M.q * l ^ 3 - 2))
    (hq₀ : ∀ i, 2 * (δ / (l : ℝ)) ≤ dist (cellPoint (Λ.supercell l hl) c) (q₀ i).1)
    (hF : Integrable (fun ω : sphere (0 : Phys) 1 =>
      E.twoHoleChartColumn hN c R (‖z.1‖ • (ω : Phys), z.2)) sphMeasure) :
    inner ℂ Θ (E.twoHoleLiftedSource hN g' c R Z ζ (δ / 2) d a' z) =
      -(Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) *
        E.twoHoleTestedBSource hN g c R δ d a' Θ z := by
  let S := Λ.supercell l hl
  let n := M.q * l ^ 3 - 2
  let r := ‖z.1‖
  let y := z.2
  let F : Phys → ColumnSpace' S n := fun x => E.twoHoleChartColumn hN c R (x, y)
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hδl : 0 < δ / (l : ℝ) := div_pos hδ hl0
  have hx0 : ∀ x ∈ sphere (0 : Phys) r, x ≠ 0 := fun x hx h => by
    rw [h, mem_sphere, dist_self] at hx; exact hz0.ne' hx.symm
  -- continuity of both multipliers on the sphere
  have hq' : ∀ x ∈ sphere (0 : Phys) r, ∀ i, (q₀ i).1 - cellPoint S (c + x) ≠ 0 := by
    intro x hx i h
    have hd := hq₀ i
    rw [sub_eq_zero, cellPoint_add_phys] at h
    rw [h, dist_eq_norm, sub_add_cancel_left, norm_neg] at hd
    have := (hU x hx).2.2.1
    have : δ / 2 / (l : ℝ) < 2 * (δ / l) := by
      have e : δ / 2 / (l : ℝ) = (δ / l) / 2 := by ring
      rw [e]; linarith
    exact absurd hd (by change ¬ (2 * (δ / (l : ℝ)) ≤ ‖greenProjection S x‖); linarith)
  have hpair : ∀ x ∈ sphere (0 : Phys) r,
      (cellPoint S R + greenProjection S y) - (cellPoint S c + greenProjection S x) ≠ 0 := by
    intro x hx h
    apply (hU x hx).2.2.2
    rw [cellPoint_sub_phys, cellPoint_add_phys, cellPoint_sub_phys]
    rw [← h]
    change cellPoint S R - cellPoint S c + cellPoint S y - cellPoint S x =
      cellPoint S R + cellPoint S y - (cellPoint S c + cellPoint S x)
    abel
  have hUa : ∀ x ∈ sphere (0 : Phys) r, x ≠ 0 ∧ ‖x‖ < a ∧
      x ∈ ball (0 : Phys) (greenInjectivityRadius S) := fun x hx =>
    ⟨hx0 x hx, (hU x hx).1, (hU x hx).2.1⟩
  have hcont : ∀ (g₀ : GreenLocalRepresentative S E.cell.green) (δ₀ : ℝ), 0 < δ₀ → δ₀ ≤ δ →
      δ / 2 ≤ δ₀ →
      Continuous fun ω : sphere (0 : Phys) 1 =>
        spectatorMul' S n (E.firstTagSymbol hN g₀ c R δ₀ (r • (ω : Phys)) y) := by
    intro g₀ δ₀ h0 h1 h2
    have hq₀' : ∀ i, 2 * (δ₀ / (l : ℝ)) ≤ dist (cellPoint S c) (q₀ i).1 := fun i =>
      le_trans (by have := div_le_div_of_nonneg_right h1 hl0.le; linarith) (hq₀ i)
    have hρ : ∀ x ∈ sphere (0 : Phys) r, ‖greenProjection S x‖ ≤ δ₀ / (l : ℝ) := fun x hx =>
      (hU x hx).2.2.1.trans (div_le_div_of_nonneg_right h2 hl0.le)
    have hon := E.continuousOn_twoHoleBMultiplier_set hN g₀ c R h0 q₀ hq₀' hρ y
      (continuousOn_oneTagIncrement M l hl g₀ hsep q₀ hUa hq')
      (continuousOn_selectedPair g₀ (cellPoint S c) (cellPoint S R) y hpair)
    refine hon.comp_continuous ((continuous_const_smul r).comp continuous_subtype_val) fun ω => ?_
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    have : ‖(ω : Phys)‖ = 1 := by simp
    rw [this, mul_one]
  have hbdd : ∀ (g₀ : GreenLocalRepresentative S E.cell.green) (δ₀ : ℝ), 0 < δ₀ →
      δ / 2 ≤ δ₀ → ∀ ω : sphere (0 : Phys) 1,
        BddSymbol (E.firstTagSymbol hN g₀ c R δ₀ (r • (ω : Phys)) y) := by
    intro g₀ δ₀ h0 h2 ω
    have hmem : r • (ω : Phys) ∈ sphere (0 : Phys) r := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      have : ‖(ω : Phys)‖ = 1 := by simp
      rw [this, mul_one]
    exact E.firstTagSymbol_bdd hN g₀ c R h0 q₀
      ((hU _ hmem).2.2.1.trans (div_le_div_of_nonneg_right h2 hl0.le)) y
  -- the congruence of tested angular coefficients
  have hcongr : inner ℂ Θ (angCoeff ⟨d, a'⟩
        (fun x => spectatorMul' S n (E.firstTagSymbol hN g' c R (δ / 2) x y) (F x)) r) =
      inner ℂ Θ (angCoeff ⟨d, a'⟩
        (fun x => spectatorMul' S n (E.firstTagSymbol hN g c R δ x y) (F x)) r) := by
    refine tested_angCoeff_congr ⟨d, a'⟩ F hF (hbdd g' (δ / 2) (by positivity) le_rfl)
      (hbdd g δ hδ (by linarith)) (hcont g' (δ / 2) (by positivity) (by linarith) le_rfl)
      (hcont g δ hδ le_rfl (by linarith)) (measurableSet_twoHoleSupport _ _ _ _) hΘ ?_
    intro ω p hp
    have hmem : r • (ω : Phys) ∈ sphere (0 : Phys) r := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      have : ‖(ω : Phys)‖ = 1 := by simp
      rw [this, mul_one]
    have hθ : ‖greenProjection S (r • (ω : Phys))‖ < 2 * (δ / (l : ℝ)) := by
      refine (hU _ hmem).2.2.1.trans_lt ?_
      have e : δ / 2 / (l : ℝ) = (δ / l) / 2 := by ring
      rw [e]
      linarith
    -- The comparison's scale only describes the common sharp support.
    -- Its actual pair of first-tag cuts is still `δ / 2` and `δ`.
    have hscale : 16 * (δ / 16) = δ := by ring
    have hc₁ : δ / 2 ≤ 16 * (δ / 16) := by rw [hscale]; linarith
    have hc₂ : δ ≤ 16 * (δ / 16) := hscale.ge
    exact E.firstTagSymbol_eq_of_mem hN g' g c R hsep (δ := δ / 16)
      (by positivity) hc₁ hc₂ y (hx0 _ hmem) (hU _ hmem).1 (hU _ hmem).2.1
      (by rwa [hscale]) (hU _ hmem).2.2.2 hp0 hpy (by rwa [hscale])
  -- assemble
  unfold twoHoleLiftedSource twoHoleTestedBSource
  have hgauge : (fun x => E.twoHoleBMultiplier hN g' c R (δ / 2) x z.2
      (E.twoHoleGaugedColumn hN c R ζ (x, z.2))) = fun x =>
        ((Real.exp (ζ * ‖z.2‖) : ℝ) : ℂ) •
          spectatorMul' S n (E.firstTagSymbol hN g' c R (δ / 2) x y) (F x) := by
    funext x
    unfold twoHoleGaugedColumn
    rw [twoHoleBMultiplier_eq, ContinuousLinearMap.map_smul_of_tower, Complex.coe_smul]
    rfl
  have hs : ∀ (w v : ColumnSpace' S n) (t : ℝ), inner ℂ w (t • v) = (t : ℂ) * inner ℂ w v :=
    fun w v t => by exact inner_real_smul_right w v t
  rw [hgauge, angCoeff_smul, hs, inner_smul_right, hs]
  change _ = _ * ((r⁻¹ ^ d : ℝ) * inner ℂ Θ (angCoeff ⟨d, a'⟩
    (fun x => spectatorMul' S n (E.firstTagSymbol hN g c R δ x y) (F x)) r))
  rw [hcongr, Real.exp_add]
  push_cast
  ring

/-- The unmasked comparison on a common full-measure set of the chart.
The exceptional set does not depend on the test column. -/
theorem m3_ae_inner_liftedSource_unmasked_eq_of_support (hN : 2 ≤ M.q * l ^ 3)
    (g g' : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) {a : ℝ}
    (hsep : ChartSeparated M c a) {δ : ℝ} (hδ : 0 < δ) (Z ζ : ℝ) (d : ℕ)
    (a' : Fin (2 * d + 1))
    {L : ℝ} (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * L < 1 / 2)
    (hgeo : ∀ x y : Phys, x ≠ 0 → ‖x‖ < L → ‖y‖ < L → ‖x‖ < a ∧
      x ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)) ∧
      ‖greenProjection (Λ.supercell l hl) x‖ ≤ δ / 2 / (l : ℝ) ∧
      cellPoint (Λ.supercell l hl) (R - c + y - x) ≠ 0)
    (hp0 : cellPoint (Λ.supercell l hl) (R - c) ≠ 0)
    (hpy : ∀ y : Phys, ‖y‖ < L → cellPoint (Λ.supercell l hl) (R - c + y - 0) ≠ 0)
    (q₀ : SectorConfig (M.q * l ^ 3 - 2))
    (hq₀ : ∀ i, 2 * (δ / (l : ℝ)) ≤ dist (cellPoint (Λ.supercell l hl) c) (q₀ i).1) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : Chart d) L)),
      ∀ (Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)),
      (∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2), Θ p ≠ 0 →
        p ∈ twoHoleSupport (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
          (δ / (l : ℝ)) (M.q * l ^ 3 - 2)) →
      inner ℂ Θ (E.twoHoleLiftedSource hN g' c R Z ζ (δ / 2) d a' z) =
        -(Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) *
          E.twoHoleTestedBSource hN g c R δ d a' Θ z := by
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [E.ae_integrable_sphere_chartColumn hN c R d hfit] with z hz hzb
  intro Θ hΘ
  have h1 : ‖z.1‖ < L := (norm_fst_le z).trans_lt (mem_ball_zero_iff.1 hzb)
  have h2 : ‖z.2‖ < L := (norm_snd_le z).trans_lt (mem_ball_zero_iff.1 hzb)
  obtain ⟨hz0, hF⟩ := hz h1 h2
  refine E.m3_inner_liftedSource_unmasked_eq_of_support hN g g' c R hsep hδ Z ζ d a' Θ hΘ z hz0 (fun x hx => ?_)
    hp0 (hpy z.2 h2) q₀ hq₀ hF
  have hxn : ‖x‖ = ‖z.1‖ := by simpa using hx
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hxn; exact hz0.ne hxn
  exact hgeo x z.2 hx0 (hxn ▸ h1) h2

/-- The same comparison almost everywhere on a chart ball. -/
theorem m3_ae_inner_liftedSource_eq_of_support (hN : 2 ≤ M.q * l ^ 3)
    (g g' : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) {a : ℝ}
    (hsep : ChartSeparated M c a) {δ : ℝ} (hδ : 0 < δ) (Z ζ : ℝ) (d : ℕ)
    (a' : Fin (2 * d + 1)) (Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (hΘ : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2), Θ p ≠ 0 →
      p ∈ twoHoleSupport (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
        (δ / (l : ℝ)) (M.q * l ^ 3 - 2))
    (hmask : ∀ v, inner ℂ Θ (E.twoHoleDepthSmoothMask c R δ 0 v) = inner ℂ Θ v)
    {L : ℝ} (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * L < 1 / 2)
    (hgeo : ∀ x y : Phys, x ≠ 0 → ‖x‖ < L → ‖y‖ < L → ‖x‖ < a ∧
      x ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)) ∧
      ‖greenProjection (Λ.supercell l hl) x‖ ≤ δ / 2 / (l : ℝ) ∧
      cellPoint (Λ.supercell l hl) (R - c + y - x) ≠ 0)
    (hp0 : cellPoint (Λ.supercell l hl) (R - c) ≠ 0)
    (hpy : ∀ y : Phys, ‖y‖ < L → cellPoint (Λ.supercell l hl) (R - c + y - 0) ≠ 0)
    (q₀ : SectorConfig (M.q * l ^ 3 - 2))
    (hq₀ : ∀ i, 2 * (δ / (l : ℝ)) ≤ dist (cellPoint (Λ.supercell l hl) c) (q₀ i).1) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : Chart d) L)),
      inner ℂ Θ (E.twoHoleDepthSmoothMask c R δ 0
          (E.twoHoleLiftedSource hN g' c R Z ζ (δ / 2) d a' z)) =
        -(Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) *
          E.twoHoleTestedBSource hN g c R δ d a' Θ z := by
  filter_upwards [E.m3_ae_inner_liftedSource_unmasked_eq_of_support hN g g' c R hsep hδ
    Z ζ d a' hfit hgeo hp0 hpy q₀ hq₀] with z hz
  rw [hmask]
  exact hz Θ hΘ

/-- The frozen receiver test supplies both sharp support and the inner mask law. -/
theorem m3_ae_inner_liftedSource_eq_of_fixed (hN : 2 ≤ M.q * l ^ 3)
    (g g' : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) {a : ℝ}
    (hsep : ChartSeparated M c a) {δ : ℝ} (hδ : 0 < δ) (Z ζ : ℝ) (d : ℕ)
    (a' : Fin (2 * d + 1)) (Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (hfix : E.twoHolePhysicalSmoothMask c R (8 * δ) Θ = Θ)
    {L : ℝ} (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * L < 1 / 2)
    (hgeo : ∀ x y : Phys, x ≠ 0 → ‖x‖ < L → ‖y‖ < L → ‖x‖ < a ∧
      x ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)) ∧
      ‖greenProjection (Λ.supercell l hl) x‖ ≤ δ / 2 / (l : ℝ) ∧
      cellPoint (Λ.supercell l hl) (R - c + y - x) ≠ 0)
    (hp0 : cellPoint (Λ.supercell l hl) (R - c) ≠ 0)
    (hpy : ∀ y : Phys, ‖y‖ < L → cellPoint (Λ.supercell l hl) (R - c + y - 0) ≠ 0)
    (q₀ : SectorConfig (M.q * l ^ 3 - 2))
    (hq₀ : ∀ i, 2 * (δ / (l : ℝ)) ≤ dist (cellPoint (Λ.supercell l hl) c) (q₀ i).1) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : Chart d) L)),
      inner ℂ Θ (E.twoHoleDepthSmoothMask c R δ 0
          (E.twoHoleLiftedSource hN g' c R Z ζ (δ / 2) d a' z)) =
        -(Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) *
          E.twoHoleTestedBSource hN g c R δ d a' Θ z := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hbound : δ / (l : ℝ) ≤ 8 * δ / (l : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hl0.le
  have hfix' : twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2)
      (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
      (8 * δ / (l : ℝ)) Θ = Θ := hfix
  obtain ⟨hsupp, hinner⟩ := m3_fixed_receiver_support (by positivity) hbound hfix'
  have hmask : ∀ v, inner ℂ Θ (E.twoHoleDepthSmoothMask c R δ 0 v) = inner ℂ Θ v := by
    simpa [twoHoleDepthSmoothMask, twoHolePhysicalSmoothMask] using hinner
  exact E.m3_ae_inner_liftedSource_eq_of_support hN g g' c R hsep hδ Z ζ d a' Θ
    hsupp hmask hfit hgeo hp0 hpy q₀ hq₀

end GroundCell

end ThermalCrystals.Ground
