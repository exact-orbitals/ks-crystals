module

public import ThermalCrystals.Ground.ColumnTransport
public import ThermalCrystals.Ground.NuclearFormBound

/-!
# The one-hole lower bound at a fixed tag point

`OneHoleLowerAt E c r Cb` says that every form-domain column with no spectator in the projected
closed ball of radius `r` about `c` has `holeForm ≥ -Cb ‖v‖²` with the tag at `reducePosition S c`.
The nuclear form bound `nuclear_form_lower` holds for almost every tag point `y` near a separated
centre. By continuity in the tag point it holds at the centre `c` itself.

* `holeForm_lower`: the lower bound of the spectator form in `nuclear_form_lower`.
* `nuclearPotential_near_centre`: with canonical representatives,
  `|V(y) - Z_c/‖y - c‖| ≤ B` for `‖y - c‖ < a/4` off the nuclei, with `B` depending only on the
  motif and the separation scale `a`.
* `holeForm_continuousAt`: for a form-domain column with a hole of radius `r > 0`
  about `c`, `y ↦ holeForm E (greenProjection S y) v` is continuous at `c`. The tag–spectator
  kernel is the canonical representative at spectator minus tag for almost every configuration,
  it is continuous off the pole and bounded away from it, and every spectator of the support is
  at distance more than `r` from `c`; dominated convergence.
* `oneHoleLowerAt`: the nuclear form bound implies the one-hole lower bound at every centre and
  hole radius for all large sizes; `exists_oneHoleLowerAt` is the resulting bound.

Proof of `oneHoleLowerAt`. Choose `a ≤ r/4` with `ChartSeparated M c a`. For a hole column
`countForm = ‖v‖²` on the ball of radius `2a ≤ r`. The form domain does not depend on the
tag point. For almost every `y` with `‖y - c‖ < a/24`,
`holeForm(y) = spectatorForm(y) + V(y) ‖v‖²` (`holeForm_eq_spectatorForm_add`) and
`V(y) ≥ Z_c/‖y - c‖ - B`; with the nuclear form bound this gives
`holeForm(y) ≥ -(D/a² + B) ‖v‖²`. Continuity at `c` and positivity of the measure of balls
pass the bound to `c`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Spectator SmoothMultiplier

namespace Transport

variable {Λ : Lattice}

section Statement

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **One-hole lower bound at the tag point `c`.** Every form-domain column with no
spectator in the ball of radius `r` about `c` has `holeForm ≥ -Cb ‖v‖²`. -/
def OneHoleLowerAt (E : GroundCell M l hl) (c : Phys) (r Cb : ℝ) : Prop :=
  ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
    SpectatorFormDomain E (reducePosition (Λ.supercell l hl) c) v →
    HasHole (Λ.supercell l hl) c r v →
    -Cb * ‖v‖ ^ 2 ≤ holeForm E (reducePosition (Λ.supercell l hl) c) v

end Statement

/-! ## Holes and the projected balls -/

section Geometry

/-- A hole of radius `r` is a hole of every smaller radius. -/
theorem hasHole_mono {S : Lattice} {n : ℕ} {c : Phys} {r r' : ℝ}
    {v : ColumnSpace S n} (h : HasHole S c r v) (hrr : r' ≤ r) : HasHole S c r' v := by
  filter_upwards [h] with p hp hv
  have hsub : torusBall S c r' ⊆ torusBall S c r :=
    image_mono (closedBall_subset_closedBall hrr)
  have h1 := electronCount_mono hsub p.2.2
  have h0 : 0 ≤ electronCount (torusBall S c r') p.2.2 := by
    unfold electronCount
    exact Nat.cast_nonneg _
  linarith [hp hv]

/-- A point outside the projected closed ball of radius `r` about `c`, seen from the projection
of a point `y` with `‖y - c‖ < r/2`, lies outside the projection of the open ball of radius
`r/2` about the origin. -/
theorem sub_reducePosition_not_mem_ball {S : Lattice} {c y : Phys} {r : ℝ} {θ : Cell}
    (hθ : θ ∉ torusBall S c r) (hy : ‖y - c‖ < r / 2) :
    θ - greenProjection S y ∉ greenProjection S '' ball 0 (r / 2) := by
  rintro ⟨w, hw, hwθ⟩
  apply hθ
  refine ⟨y + w, ?_, ?_⟩
  · rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall, dist_eq_norm]
    have he : y + w - c = (y - c) + w := by abel
    rw [he]
    linarith [norm_add_le (y - c) w]
  · change greenProjection S (y + w) = θ
    rw [greenProjection_add, hwθ]
    abel

end Geometry

/-! ## The nuclear potential near a separated centre -/

section Potential

/-- Near a separated centre the cut-off Coulomb sum is the centre term alone. -/
private theorem nuclearCutoffSum_eq_near_centre {M : NeutralMotif Λ} {c : Phys} {a b : ℝ}
    (hsep : ChartSeparated M c a) {χ : Phys → ℝ} (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) {y : Phys}
    (hy : ‖y - c‖ + b ≤ a) :
    nuclearCutoffSum M χ y = centreCharge M c * cutoffCoulomb χ (y - c) := by
  classical
  let _ := M.fintypeSite
  have hK : ∀ w : Phys, b ≤ ‖w‖ → cutoffCoulomb χ w = 0 := fun w hw => by
    simp [cutoffCoulomb, hχb w hw]
  have hcy : c + (y - c) = y := add_sub_cancel c y
  unfold nuclearCutoffSum centreCharge
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · obtain ⟨n₀, hn₀⟩ := hs
    have hz : ∀ n, n ≠ n₀ → cutoffCoulomb χ (y - crystalNucleus M ⟨s, n⟩) = 0 := by
      intro n hn
      have h := hsep.kernel_eq_zero hK (x := y - c) hy (p := ⟨s, n⟩)
        fun h => hn (crystalNucleus_shift_eq M (h.trans hn₀.symm))
      rwa [hcy] at h
    rw [tsum_eq_single n₀ hz, hn₀]
  · have hz : ∀ n, cutoffCoulomb χ (y - crystalNucleus M ⟨s, n⟩) = 0 := by
      intro n
      have h := hsep.kernel_eq_zero hK (x := y - c) hy (p := ⟨s, n⟩) fun h => hs ⟨n, h⟩
      rwa [hcy] at h
    simp only [hz, tsum_zero, mul_zero, zero_mul]

/-- **The nuclear potential near a separated centre.** Near a separated centre the nuclear potential
is the pole of the centre up to a bound that depends only on the motif and the scale. -/
theorem nuclearPotential_near_centre (M : NeutralMotif Λ) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {c : Phys}, ChartSeparated M c a → ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (y : Phys),
        (∀ p, crystalNucleus M p ≠ y) → ‖y - c‖ < a / 4 →
        |nuclearPotential M l hl Ĝ.value (reducePosition (Λ.supercell l hl) y) -
          centreCharge M c / ‖y - c‖| ≤ B := by
  obtain ⟨χ, hχ, hχ1, hχ0, -⟩ := exists_nuclearCutoff (r := a / 2) (by positivity)
  have hχ1' : ∀ u : Phys, ‖u‖ < a / 4 → χ u = 1 := fun u hu => hχ1 u (by linarith)
  obtain ⟨G₁, hG₁, -, -⟩ := periodicGreen_exists Λ
  obtain ⟨g⟩ := green_local_regular hG₁
  obtain ⟨B, hB0, hB⟩ :=
    nuclearPotential_regular_bounded M g (hχ.of_le (by simp)) (by positivity : 0 < a / 4)
      hχ1' hχ0
  refine ⟨B, hB0, fun hsep l hl G hG Ĝ y hy hyc => ?_⟩
  rw [nuclearPotential_eq_regular_add M l hl hG hG₁ Ĝ g χ hy,
    nuclearCutoffSum_eq_near_centre hsep hχ0 (by linarith), cutoffCoulomb,
    hχ1' _ hyc, one_mul, div_eq_mul_inv, add_sub_cancel_right]
  exact hB y hy

end Potential

/-! ## Continuity of the hole energy in the tag point -/

section Continuity

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- On the form domain at `z`, the hole Coulomb integrand with the tag at `z` is integrable: it
is the Coulomb integrand of the domain plus the constant `V(z) ‖v‖²`. -/
theorem integrable_holeCoulomb (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)} (hv : SpectatorFormDomain E z v) :
    Integrable (fun p => holeCoulomb M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
  have hsq : Integrable (fun p => ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    (Lp.memLp v).integrable_norm_pow (p := 2) two_ne_zero
  refine (hv.coulomb_integrable.add
    (hsq.const_mul (nuclearPotential M l hl E.cell.green z))).congr (ae_of_all _ fun p => ?_)
  have ht : coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), p.2.2)) =
      taggedCoulomb M l hl E.cell.green z p.2.2 := rfl
  simp only [Pi.add_apply]
  rw [coulomb_tagJoin_spin, ht, taggedCoulomb_eq_holeCoulomb_sub]
  ring

/-- For every tag point `z`, almost every configuration has the raw tag–spectator kernel equal to
the canonical one, so the hole Coulomb energy is the spectator energy plus the canonical
tag–spectator sum. -/
private theorem ae_holeCoulomb (E : GroundCell M l hl) (z : Cell) :
    ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      holeCoulomb M l hl E.cell.green z p.2.2 =
        spectatorCoulomb M l hl E.cell.green p.2.2 +
          ∑ k, E.greenRep ((p.2.2 k).1 - z) := by
  filter_upwards [E.ae_spectatorPoint_ne z] with p hp
  unfold holeCoulomb
  rw [Finset.sum_congr rfl fun k _ => (hp k).2]

/-- **Continuity of the hole energy at the centre of a hole.** For a column in the form domain
with no spectator in the projected closed ball of radius `r > 0` about `c`, the hole energy
`y ↦ holeForm E (greenProjection S y) v` is continuous at `c`. Only the tag–spectator term
depends on the tag point; for almost every configuration it is the canonical kernel
(`GroundCell.greenRep`) at spectator minus tag, which is continuous off the pole and bounded
outside a neighbourhood of it. Every spectator of the support of `v` is more than `r` from `c`,
so dominated convergence applies on the ball of radius `r/2` about `c`. -/
theorem holeForm_continuousAt (E : GroundCell M l hl) {c : Phys} {r : ℝ} (hr : 0 < r)
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (reducePosition (Λ.supercell l hl) c) v)
    (hhole : HasHole (Λ.supercell l hl) c r v) :
    ContinuousAt (fun y => holeForm E (greenProjection (Λ.supercell l hl) y) v) c := by
  obtain ⟨Ĝ, hĜ⟩ := E.exists_greenLocalRepresentative
  let S := Λ.supercell l hl
  let z₀ : Cell := greenProjection S c
  have hgp : Continuous (greenProjection S) := (greenProjection_openQuotient S).continuous
  have hint : ∀ z : Cell, Integrable (fun p => holeCoulomb M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure S (spectators M l)) := fun z =>
    integrable_holeCoulomb E (spectatorFormDomain_of_tag E _ z v hv)
  have hsq : Integrable (fun p => ‖v p‖ ^ 2) (columnMeasure S (spectators M l)) :=
    (Lp.memLp v).integrable_norm_pow (p := 2) two_ne_zero
  -- The tag-dependent integrand, with the canonical kernel.
  let F : Phys → ColumnIndex (spectators M l) → ℝ := fun y p =>
    (∑ k, (E.greenRep ((p.2.2 k).1 - greenProjection S y) - E.greenRep ((p.2.2 k).1 - z₀))) *
      ‖v p‖ ^ 2
  have hFae : ∀ y : Phys, F y =ᵐ[columnMeasure S (spectators M l)] fun p =>
      holeCoulomb M l hl E.cell.green (greenProjection S y) p.2.2 * ‖v p‖ ^ 2 -
        holeCoulomb M l hl E.cell.green z₀ p.2.2 * ‖v p‖ ^ 2 := by
    intro y
    filter_upwards [ae_holeCoulomb E (greenProjection S y), ae_holeCoulomb E z₀]
      with p h1 h2
    simp only [F]
    rw [h1, h2, Finset.sum_sub_distrib]
    ring
  have hdiff : ∀ y : Phys,
      holeForm E (greenProjection S y) v = holeForm E z₀ v + ∫ p, F y p ∂columnMeasure S _ := by
    intro y
    rw [integral_congr_ae (hFae y), integral_sub (hint _) (hint _)]
    unfold holeForm
    ring
  -- The bound of the canonical kernel away from the pole.
  let U : Set Cell := greenProjection S '' ball 0 (r / 2)
  have hU : IsOpen U := (greenProjection_openQuotient S).isOpenMap _ isOpen_ball
  have hU0 : (0 : Cell) ∈ U := ⟨0, mem_ball_self (half_pos hr), greenProjection_zero S⟩
  obtain ⟨B, hB⟩ := hU.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (Ĝ.continuous.mono (fun θ hθ hz => hθ (hz ▸ hU0) : Uᶜ ⊆ ({0}ᶜ : Set Cell)))
  rw [hĜ] at hB
  have hc0 : ‖c - c‖ < r / 2 := by rw [sub_self, norm_zero]; exact half_pos hr
  have hcont : ContinuousAt (fun y => ∫ p, F y p ∂columnMeasure S _) c := by
    refine continuousAt_of_dominated (bound := fun p => 2 * (spectators M l : ℝ) * B * ‖v p‖ ^ 2)
      (Eventually.of_forall fun y => ((hint _).sub (hint _)).aestronglyMeasurable.congr
        (hFae y).symm) ?_ (hsq.const_mul _) ?_
    · filter_upwards [ball_mem_nhds c (half_pos hr)] with y hy
      rw [mem_ball, dist_eq_norm] at hy
      filter_upwards [hhole] with p hp
      by_cases h0 : v p = 0
      · simp [F, h0]
      have hk := notMem_of_electronCount_eq_zero (hp h0)
      have hterm : ∀ k, |E.greenRep ((p.2.2 k).1 - greenProjection S y) -
          E.greenRep ((p.2.2 k).1 - z₀)| ≤ 2 * B := by
        intro k
        have h1 := hB _ (sub_reducePosition_not_mem_ball (hk k) hy)
        have h2 := hB _ (sub_reducePosition_not_mem_ball (hk k) hc0)
        rw [Real.norm_eq_abs] at h1 h2
        calc _ ≤ |E.greenRep ((p.2.2 k).1 - greenProjection S y)| +
              |E.greenRep ((p.2.2 k).1 - z₀)| := abs_sub _ _
          _ ≤ 2 * B := by linarith
      have hsum : |∑ k, (E.greenRep ((p.2.2 k).1 - greenProjection S y) -
          E.greenRep ((p.2.2 k).1 - z₀))| ≤ (spectators M l : ℝ) * (2 * B) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
      calc _ ≤ (spectators M l : ℝ) * (2 * B) * ‖v p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
        _ = _ := by ring
    · filter_upwards [hhole] with p hp
      by_cases h0 : v p = 0
      · have he : (fun y => F y p) = fun _ => 0 := by
          funext y
          simp [F, h0]
        rw [he]
        exact continuousAt_const
      have hk := notMem_of_electronCount_eq_zero (hp h0)
      have hterm : ∀ k, ContinuousAt (fun y => E.greenRep ((p.2.2 k).1 - greenProjection S y) -
          E.greenRep ((p.2.2 k).1 - z₀)) c := by
        intro k
        have hne : (p.2.2 k).1 - greenProjection S c ≠ 0 := fun h =>
          sub_reducePosition_not_mem_ball (hk k) hc0 (h ▸ hU0)
        have hG : ContinuousAt E.greenRep ((p.2.2 k).1 - greenProjection S c) := by
          rw [← hĜ]
          exact Ĝ.continuous.continuousAt (isOpen_compl_singleton.mem_nhds hne)
        have hin : ContinuousAt (fun y => (p.2.2 k).1 - greenProjection S y) c :=
          continuousAt_const.sub hgp.continuousAt
        exact (ContinuousAt.comp (f := fun y => (p.2.2 k).1 - greenProjection S y) hG hin).sub
          continuousAt_const
      have hsum : ContinuousAt (fun y => ∑ k, (E.greenRep ((p.2.2 k).1 - greenProjection S y) -
          E.greenRep ((p.2.2 k).1 - z₀))) c :=
        tendsto_finsetSum (f := fun k y => E.greenRep ((p.2.2 k).1 - greenProjection S y) -
          E.greenRep ((p.2.2 k).1 - z₀)) Finset.univ fun k _ => hterm k
      exact hsum.mul continuousAt_const
  exact (continuousAt_const.add hcont).congr (Eventually.of_forall fun y => (hdiff y).symm)

end Continuity

/-! ## From almost every tag point to the centre -/

/-- A function continuous at `c` that is at least `m` at almost every point of a ball about `c`
is at least `m` at `c`. -/
theorem le_of_ae_near {f : Phys → ℝ} {c : Phys} {m ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousAt f c) (h : ∀ᵐ y : Phys, ‖y - c‖ < ε → m ≤ f y) : m ≤ f c := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hf.eventually_lt continuousAt_const hlt)
  have hpos : (volume : Measure Phys) (ball c (min ε δ)) ≠ 0 :=
    (measure_ball_pos volume c (lt_min hε hδ)).ne'
  apply hpos
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h] with y hy hmem
  rw [mem_ball, dist_eq_norm] at hmem
  have h1 := hy (hmem.trans_le (min_le_left _ _))
  have h2 := hball (show dist y c < δ by
    rw [dist_eq_norm]; exact hmem.trans_le (min_le_right _ _))
  linarith

/-! ## The one-hole lower bound -/

/-- **The nuclear form bound**, for almost every tag point near a separated centre. -/
theorem holeForm_lower :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
      ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
        ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
          SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
          -(D / a ^ 2) * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v ≤
            E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
              centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2 := by
  obtain ⟨D, hD, h⟩ := nuclear_form_lower
  refine ⟨D, hD, fun {Λ a} ha => ?_⟩
  obtain ⟨L₀, hL⟩ := h ha
  refine ⟨L₀, fun l hl hle M E => ?_⟩
  filter_upwards [hL l hl hle E] with y hy c hc hr
  exact (hy c hc hr).1

/-- **One-hole lower bound at every centre.** At every point `c` and hole radius `r > 0` the nuclear
form bound gives the one-hole lower bound at `c` for all large sizes, with a constant `Cb` that
depends only on the motif, `c` and `r`. -/
theorem oneHoleLowerAt
    (hN : ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
      ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
        ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
          SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
          -(D / a ^ 2) * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v ≤
            E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
              centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2) :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (r : ℝ), 0 < r →
    ∃ Cb : ℝ, ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      OneHoleLowerAt E c r Cb := by
  intro Λ M c r hr
  obtain ⟨D, -, hN⟩ := hN
  obtain ⟨a₀, ha₀, hsep₀⟩ := exists_chartSeparated M c
  have ha : 0 < min a₀ (r / 4) := lt_min ha₀ (by positivity)
  have hsep : ChartSeparated M c (min a₀ (r / 4)) := hsep₀.mono (min_le_left _ _)
  have har : 2 * min a₀ (r / 4) ≤ r := by linarith [min_le_right a₀ (r / 4)]
  obtain ⟨B, -, near⟩ := nuclearPotential_near_centre M ha
  have hB := near hsep
  obtain ⟨L₀, hL⟩ := hN (Λ := Λ) ha
  refine ⟨D / min a₀ (r / 4) ^ 2 + B, L₀, fun l hl hle E v hv hhole => ?_⟩
  obtain ⟨Ĝ, hĜ⟩ := E.exists_greenLocalRepresentative
  have hcount := countForm_eq_norm_sq_of_no_spectator _ v (hasHole_mono hhole har)
  have hae : ∀ᵐ y : Phys, ‖y - c‖ < min a₀ (r / 4) / 24 →
      -(D / min a₀ (r / 4) ^ 2 + B) * ‖v‖ ^ 2 ≤
        holeForm E (greenProjection (Λ.supercell l hl) y) v := by
    filter_upwards [hL l hl hle E, E.ae_greenRep_nucleus,
      ae_not_nucleus M] with y hy hrep hnuc hyc
    have hvy := spectatorFormDomain_of_tag E _ (greenProjection (Λ.supercell l hl) y) v hv
    have hP := hy c hsep hyc v hvy
    rw [hcount] at hP
    have hVeq : nuclearPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) =
        nuclearPotential M l hl Ĝ.value (reducePosition (Λ.supercell l hl) y) := by
      unfold nuclearPotential
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
      change _ = M.charge s *
        Ĝ.value (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s)
      rw [hĜ, hrep j s]
    have hV := (abs_le.1 (hB l hl E.cell.green_eq Ĝ y hnuc (by linarith))).1
    rw [holeForm_eq_spectatorForm_add E _ v hvy, hVeq]
    have hm := mul_le_mul_of_nonneg_right (show centreCharge M c / ‖y - c‖ - B ≤
      nuclearPotential M l hl Ĝ.value (reducePosition (Λ.supercell l hl) y) by linarith)
      (sq_nonneg ‖v‖)
    linarith
  exact le_of_ae_near (by positivity) (holeForm_continuousAt E hr hv hhole) hae

/-- **The one-hole lower bound.** At every point `c` and hole radius `r > 0` there are `Cb` and `L₀`
such that for every size `l ≥ L₀` and every ensemble, every form-domain column with no spectator in
the projected closed ball of radius `r` about `c` has `holeForm ≥ -Cb ‖v‖²` at the tag point
`reducePosition S c`. -/
theorem exists_oneHoleLowerAt {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (r : ℝ)
    (hr : 0 < r) :
    ∃ Cb : ℝ, ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      OneHoleLowerAt E c r Cb :=
  oneHoleLowerAt holeForm_lower M c r hr

end Transport

end ThermalCrystals.Ground
