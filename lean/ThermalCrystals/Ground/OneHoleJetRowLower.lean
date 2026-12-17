import ThermalCrystals.Ground.OneHoleExteriorForm
import ThermalCrystals.Ground.TheoremJTagMultNuclear

/-! # Uniform lower bound for the one-hole regular form on a chart (row step R1)

Prop N bounds the hole form from below at almost every tag point of a fixed ball about a
separated centre, with one constant. Continuity of the hole form in the tag point passes the
bound to every point of a smaller ball, so the constant is uniform in the displacement of the
receiver. The regular form at displacement `x` is the hole form at the displaced receiver
minus the nuclear part at `x`, which is bounded uniformly on a fixed ball.
-/

noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport
open private oneHoleFormDomain_hasHole from ThermalCrystals.Ground.OneHoleExteriorForm

variable {Λ : Lattice}

/-- A function continuous at `y` that is at least `m` at almost every point of a ball about
`y` is at least `m` at `y`. -/
private theorem le_of_ae_near {f : Phys → ℝ} {y : Phys} {m ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousAt f y) (h : ∀ᵐ z : Phys, ‖z - y‖ < ε → m ≤ f z) : m ≤ f y := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hf.eventually_lt continuousAt_const hlt)
  have hpos : (volume : Measure Phys) (ball y (min ε δ)) ≠ 0 :=
    (measure_ball_pos volume y (lt_min hε hδ)).ne'
  apply hpos
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h] with z hz hmem
  rw [mem_ball, dist_eq_norm] at hmem
  have h1 := hz (hmem.trans_le (min_le_left _ _))
  have h2 := hball (show dist z y < δ by
    rw [dist_eq_norm]; exact hmem.trans_le (min_le_right _ _))
  linarith

/-- A hole of radius `r` about `c` is a hole of radius `r/2` about every point within `r/2`. -/
theorem hasHole_shift {S : Lattice} {n : ℕ} {c y : Phys} {r : ℝ} {v : ColumnSpace S n}
    (h : HasHole S c r v) (hy : ‖y - c‖ ≤ r / 2) : HasHole S y (r / 2) v := by
  filter_upwards [h] with p hp hv
  have hsub : radialCoreBall S y (r / 2) ⊆ radialCoreBall S c r := by
    refine image_mono fun z hz => ?_
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖z - c‖ = ‖(z - y) + (y - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - y‖ + ‖y - c‖ := norm_add_le _ _
      _ ≤ r := by linarith
  have h1 := taggedCount_mono hsub p.2.2
  have h0 : 0 ≤ taggedCount (radialCoreBall S y (r / 2)) p.2.2 := by
    unfold taggedCount regionTagCount
    exact Nat.cast_nonneg _
  linarith [hp hv]

/-- **Uniform hole lower bound near a centre.** One constant bounds the hole form from below
at every receiver within a fixed distance of the centre, for every column with a hole about
the centre. -/
theorem oneHoleLower_near (M : NeutralMotif Λ) (c : Phys) {r : ℝ} (hr : 0 < r) :
    ∃ ε > (0 : ℝ), ∃ Cb ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (y : Phys), ‖y - c‖ ≤ ε →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) v →
        HasHole (Λ.supercell l hl) c r v →
        -Cb * ‖v‖ ^ 2 ≤ holeForm E (greenProjection (Λ.supercell l hl) y) v := by
  obtain ⟨D, hD, hN⟩ := holeLower_nuclear_form_lower_form
  obtain ⟨a₀, ha₀, hsep₀⟩ := exists_chartSeparated M c
  set a := min a₀ (r / 4) with ha_def
  have ha : 0 < a := lt_min ha₀ (by positivity)
  have hsep : ChartSeparated M c a := hsep₀.mono (min_le_left _ _)
  have har : 2 * a ≤ r := by linarith [min_le_right a₀ (r / 4)]
  have har' : a ≤ r / 4 := min_le_right _ _
  obtain ⟨B, hB0, hB⟩ := holeLower_nuclearPotential_near_centre M ha hsep
  obtain ⟨L₀, hL⟩ := hN (Λ := Λ) ha
  refine ⟨a / 48, by positivity, D / a ^ 2 + B, by positivity, L₀,
    fun l hl hle E y hy v hv hhole => ?_⟩
  obtain ⟨Ĝ, hĜ⟩ := E.exists_greenLocalRepresentative
  have hcount := countForm_eq_norm_sq_of_no_spectator _ v (holeLower_hasHole_mono hhole har)
  have hae : ∀ᵐ z : Phys, ‖z - c‖ < a / 24 →
      -(D / a ^ 2 + B) * ‖v‖ ^ 2 ≤ holeForm E (greenProjection (Λ.supercell l hl) z) v := by
    filter_upwards [hL l hl hle E, E.nuclearForm_ae_greenRep_nucleus,
      nuclearForm_ae_not_nucleus M] with z hz hrep hnuc hzc
    have hvz := spectatorFormDomain_receiver E _ (greenProjection (Λ.supercell l hl) z) v hv
    have hP := hz c hsep hzc v hvz
    rw [hcount] at hP
    have hVeq : nuclearPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) z) =
        nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) z) := by
      unfold nuclearPotential
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
      change _ = M.charge s *
        Ĝ.value (greenProjection (Λ.supercell l hl) z - nucleusCell M l hl j s)
      rw [hĜ, hrep j s]
    have hV := (abs_le.1 (hB l hl E.cell.green_eq Ĝ z hnuc (by linarith))).1
    rw [holeForm_eq_spectatorForm_add E _ v hvz, hVeq]
    have hm := mul_le_mul_of_nonneg_right (show centreCharge M c / ‖z - c‖ - B ≤
      nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) z) by linarith)
      (sq_nonneg ‖v‖)
    linarith
  have hyr : ‖y - c‖ ≤ r / 2 := by linarith
  have hvy := spectatorFormDomain_receiver E _ (cellPoint (Λ.supercell l hl) y) v hv
  have hcont := holeLower_holeForm_continuousAt E (half_pos hr) hvy (hasHole_shift hhole hyr)
  refine le_of_ae_near (ε := a / 48) (by positivity) hcont ?_
  filter_upwards [hae] with z hz hzy
  apply hz
  calc ‖z - c‖ = ‖(z - y) + (y - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖z - y‖ + ‖y - c‖ := norm_add_le _ _
    _ < a / 24 := by linarith

namespace GroundCell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n_spec" => spectators M l

/-- The regular form at displacement `x` is the hole form at the displaced receiver minus the
nuclear part at `x`. -/
theorem oneHoleRegularForm_eq_holeForm (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (δ_red : ℝ) (x : Phys) {v : ColumnSpace S n_spec}
    (hv : OneHoleFormDomain c_cell δ_red v) :
    E.oneHoleRegularForm g c_cell (twoHoleSiteCharge M l hl c_cell) x v =
      Transport.holeForm E (c_cell + greenProjection S x) v -
        oneHoleNuclearPart M l hl g c_cell x * ‖v‖ ^ 2 := by
  have hint_reg := E.integrable_oneHoleRegularPotential g c_cell δ_red
    (twoHoleSiteCharge M l hl c_cell) x hv
  have hsq : Integrable (fun p : ColumnIndex n_spec => ‖v p‖ ^ 2) (columnMeasure S n_spec) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hnorm : ‖v‖ ^ 2 = ∫ p : ColumnIndex n_spec, ‖v p‖ ^ 2 ∂columnMeasure S n_spec := by
    have h := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h
  have hae : (fun p : ColumnIndex n_spec =>
        Transport.holeCoulomb M l hl E.cell.green (c_cell + greenProjection S x) p.2.2 *
          ‖v p‖ ^ 2) =ᵐ[columnMeasure S n_spec]
      fun p : ColumnIndex n_spec =>
        E.oneHoleRegularPotential g c_cell (twoHoleSiteCharge M l hl c_cell) x p.2.2 * ‖v p‖ ^ 2 +
          (oneHoleNuclearPart M l hl g c_cell x + E.groundEnergy) * ‖v p‖ ^ 2 := by
    filter_upwards [E.ae_oneHoleRegularPotential_eq_holeCoulomb g c_cell x] with p hp
    rw [hp]
    ring
  unfold Transport.holeForm oneHoleRegularForm
  rw [integral_congr_ae hae, integral_add hint_reg (hsq.const_mul _), integral_const_mul, ← hnorm]
  ring

end GroundCell

/-- The one-hole nuclear part is the one-tag nuclear part of Theorem J. -/
theorem oneHoleNuclearPart_eq_oneTag (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}
    (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c x : Phys) :
    oneHoleNuclearPart M l hl g (cellPoint (Λ.supercell l hl) c) x =
      oneTagNuclearPart M l hl g c x := by
  rw [oneHoleNuclearPart_eq]
  unfold oneTagNuclearPart Transport.nuclearPotential
  rfl

/-- **Uniform coercivity of the one-hole regular form (R1).** On a fixed ball of
displacements and above a fixed size, one constant bounds the one-hole regular form from below
on the one-hole form domain, for every ensemble and Green representative. The nuclear part is
bounded on the same ball. -/
theorem exists_oneHole_coercive_chart (M : NeutralMotif Λ) (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (x : Phys), ‖x‖ ≤ a →
        |oneHoleNuclearPart M l hl g (cellPoint (Λ.supercell l hl) c) x| ≤ B ∧
        ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
          OneHoleFormDomain (cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) v →
          ‖v‖ ^ 2 ≤ E.oneHoleRegularForm g (cellPoint (Λ.supercell l hl) c)
            (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c)) x v + C * ‖v‖ ^ 2 := by
  obtain ⟨ε, hε, Cb, hCb, L₀, hlow⟩ := oneHoleLower_near M c (oneHolePhysRadius_pos Λ hδ)
  obtain ⟨aN, haN, -, hNb⟩ := oneTagNuclearPart_bounds M c
  obtain ⟨B, hB, hBb⟩ := hNb 0 (half_lt_self haN)
  refine ⟨min ε (aN / 4), lt_min hε (by positivity), Cb + B + 1, by positivity, B, hB, L₀,
    fun l hl hle E g x hx => ?_⟩
  have hxN : x ∈ ball (0 : Phys) (aN / 2) :=
    mem_ball_zero_iff.mpr (hx.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  have hnuc : |oneHoleNuclearPart M l hl g (cellPoint (Λ.supercell l hl) c) x| ≤ B := by
    have h := hBb l hl E.cell.green_eq g x hxN
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rwa [oneHoleNuclearPart_eq_oneTag]
  refine ⟨hnuc, fun v hv => ?_⟩
  have hdom := hv.toSpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) _ _
  have hhole := oneHoleFormDomain_hasHole hl c hδ hv
  have hy : ‖(c + x) - c‖ ≤ ε := by
    rw [add_sub_cancel_left]; exact hx.trans (min_le_left _ _)
  have hh := hlow l hl hle E (c + x) hy v hdom hhole
  rw [oneHole_greenProjection_add] at hh
  rw [E.oneHoleRegularForm_eq_holeForm g _ _ x hv]
  have hn := mul_le_mul_of_nonneg_right (le_abs_self
    (oneHoleNuclearPart M l hl g (cellPoint (Λ.supercell l hl) c) x)) (sq_nonneg ‖v‖)
  have hn' := mul_le_mul_of_nonneg_right hnuc (sq_nonneg ‖v‖)
  change -Cb * ‖v‖ ^ 2 ≤ holeForm E (cellPoint (Λ.supercell l hl) c + greenProjection _ x) v at hh
  nlinarith [sq_nonneg ‖v‖]

end ThermalCrystals.Ground
