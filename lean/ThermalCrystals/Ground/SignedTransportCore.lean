import ThermalCrystals.Ground.TransportColumn
import ThermalCrystals.Ground.TransportColumnTag
import ThermalCrystals.Ground.TransportHoleLower
import ThermalCrystals.Ground.TransportRadialAverage

/-!
# Signed transport (tools)

Tools for `SignedTransport.lean`. Every declaration carries the prefix
`signedTransport_`; those used by the assembly are public, the others private.

1. Real and extended integrals.
2. One-body densities: a column density is nonnegative almost everywhere, and the density
   identity holds in `lintegral` form for every nonnegative measurable function.
3. Transported columns: change of variables, survival of a hole under a small transport.
4. The hole energy of a transported column: kinetic plus pair change, tag change and nuclear
   increment (`signedTransport_holeForm_sub`).
5. The nuclear potential of the canonical kernel: lower bound off the nuclei, the
   one-coefficient energy bound (`signedTransport_coeff_bound`), finiteness of the nuclear energy
   of a hole column (`signedTransport_integrable_nuclear`).
6. Budgets: the count budgets of `TransportBudgets` bound those of `tag_transport` and
   `endpoint_comparison`.
7. The crystal nuclei near the centre: the supercell index, the charge count, localization and
   integrability of the contact kernel, the contact sum against the density.
8. The radial average at a point (`radial_nuclear_increment` in `lintegral` form), Tonelli.
9. Constants: positive second moment, positive cutoff mass, ion density, supercell size.
10. The extended-real core inequality (`signedTransport_lintegral_core`).
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator GateKinetic

open private greenPeriodize_integrable from ThermalCrystals.GreenSmearing
open private measurable_taggedCount_center from ThermalCrystals.Ground.MovingSmearField
open private greenProjection_openQuotient greenProjection_zero from
  ThermalCrystals.GreenLocalRepresentative
open private holeLower_sub_not_mem from ThermalCrystals.Ground.TransportHoleLower

namespace Transport

variable {Λ : Lattice}

/-! ## 1. Real and extended integrals -/

/-- `ofReal ∫ f ≤ ∫⁻ ofReal f` for an integrable real function. -/
theorem signedTransport_ofReal_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hp := hf.pos_part
  calc ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hp fun x => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun x => le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := lintegral_congr fun x => by
        rcases le_total 0 (f x) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-! ## 2. One-body densities -/

section Density

variable {S : Lattice} {n : ℕ}

private theorem signedTransport_integrable_sq (v : ColumnSpace S n) :
    Integrable (fun p => ‖v p‖ ^ 2) (columnMeasure S n) :=
  (Lp.memLp v).integrable_norm_pow two_ne_zero

private theorem signedTransport_measurable_sq (v : ColumnSpace S n) :
    Measurable fun p => ‖v p‖ₑ ^ 2 :=
  (Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2

private theorem signedTransport_enorm_sq (v : ColumnSpace S n) (p : ColumnIndex n) :
    ‖v p‖ₑ ^ 2 = ENNReal.ofReal (‖v p‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem signedTransport_measurable_spectator {f : Cell → ℝ} (hf : Measurable f) :
    Measurable fun p : ColumnIndex n => ∑ k, f (p.2.2 k).1 :=
  Finset.measurable_sum _ fun k _ =>
    hf.comp (measurable_fst.comp ((measurable_pi_apply k).comp
      (measurable_snd.comp measurable_snd)))

/-- A one-body density of a column is nonnegative almost everywhere. -/
private theorem signedTransport_density_nonneg {v : ColumnSpace S n} {ρ : Cell → ℝ}
    (hρ : IsColumnDensity S v ρ) : 0 ≤ᵐ[cellMeasure S] ρ := by
  set ρ' := hρ.1.aestronglyMeasurable.mk ρ with hρ'_def
  have hρ'm : Measurable ρ' := hρ.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hρρ' : ρ =ᵐ[cellMeasure S] ρ' := hρ.1.aestronglyMeasurable.ae_eq_mk
  set f : Cell → ℝ := {θ | ρ' θ < 0}.indicator fun _ => 1 with hf_def
  have hfm : Measurable f := measurable_const.indicator (measurableSet_lt hρ'm measurable_const)
  have hf0 : ∀ θ, 0 ≤ f θ := fun θ => indicator_nonneg (fun _ _ => zero_le_one) θ
  have hf1 : ∀ θ, |f θ| ≤ 1 := fun θ => by
    rw [abs_of_nonneg (hf0 θ), hf_def]
    by_cases h : θ ∈ {θ | ρ' θ < 0}
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; exact zero_le_one
  have hid := hρ.2 f hfm ⟨1, hf1⟩
  have hR : 0 ≤ ∫ p, (∑ k, f (p.2.2 k).1) * ‖v p‖ ^ 2 ∂columnMeasure S n :=
    integral_nonneg fun p => mul_nonneg (Finset.sum_nonneg fun k _ => hf0 _) (sq_nonneg _)
  have hmin : (fun θ => f θ * ρ θ) =ᵐ[cellMeasure S] fun θ => -max (-ρ' θ) 0 := by
    filter_upwards [hρρ'] with θ hθ
    rw [hθ]
    by_cases h : ρ' θ < 0
    · rw [hf_def, indicator_of_mem (show θ ∈ {θ | ρ' θ < 0} from h), max_eq_left (by linarith)]
      ring
    · rw [hf_def, indicator_of_notMem (show θ ∉ {θ | ρ' θ < 0} from h),
        max_eq_right (by linarith [not_lt.mp h])]
      ring
  have hint : Integrable (fun θ => max (-ρ' θ) 0) (cellMeasure S) :=
    (hρ.1.congr hρρ').neg.pos_part
  have hle : ∫ θ, max (-ρ' θ) 0 ∂cellMeasure S ≤ 0 := by
    have h1 := integral_congr_ae hmin
    rw [hid, integral_neg] at h1
    linarith
  have hzero : (fun θ => max (-ρ' θ) 0) =ᵐ[cellMeasure S] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun θ => le_max_right _ _) hint).mp
      (le_antisymm hle (integral_nonneg fun θ => le_max_right _ _))
  filter_upwards [hzero, hρρ'] with θ h1 h2
  rw [h2]
  have h3 : max (-ρ' θ) 0 = 0 := h1
  have h4 := le_max_left (-ρ' θ) 0
  change 0 ≤ ρ' θ
  linarith

/-- The density identity for a bounded nonnegative measurable function, in `lintegral` form. -/
private theorem signedTransport_density_lintegral_bdd {v : ColumnSpace S n} {ρ : Cell → ℝ}
    (hρ : IsColumnDensity S v ρ) {f : Cell → ℝ} (hfm : Measurable f) (hf0 : ∀ θ, 0 ≤ f θ)
    {B : ℝ} (hfB : ∀ θ, f θ ≤ B) :
    ∫⁻ p, ENNReal.ofReal (∑ k, f (p.2.2 k).1) * ‖v p‖ₑ ^ 2 ∂columnMeasure S n =
      ∫⁻ θ, ENNReal.ofReal (f θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S := by
  have hfa : ∀ θ, |f θ| ≤ B := fun θ => by rw [abs_of_nonneg (hf0 θ)]; exact hfB θ
  have hid := hρ.2 f hfm ⟨B, hfa⟩
  have hsum0 : ∀ p : ColumnIndex n, 0 ≤ ∑ k, f (p.2.2 k).1 :=
    fun p => Finset.sum_nonneg fun k _ => hf0 _
  have hL : Integrable (fun p : ColumnIndex n => (∑ k, f (p.2.2 k).1) * ‖v p‖ ^ 2)
      (columnMeasure S n) := by
    refine (signedTransport_integrable_sq v).bdd_mul (c := n * B)
      (signedTransport_measurable_spectator hfm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hsum0 p)]
    calc ∑ k, f (p.2.2 k).1 ≤ ∑ _k : Fin n, B := Finset.sum_le_sum fun k _ => hfB _
      _ = n * B := by simp
  have hR : Integrable (fun θ => f θ * ρ θ) (cellMeasure S) :=
    hρ.1.bdd_mul (c := B) hfm.aestronglyMeasurable
      (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hfa θ)
  have hR0 : 0 ≤ᵐ[cellMeasure S] fun θ => f θ * ρ θ := by
    filter_upwards [signedTransport_density_nonneg hρ] with θ hθ
    exact mul_nonneg (hf0 θ) hθ
  calc ∫⁻ p, ENNReal.ofReal (∑ k, f (p.2.2 k).1) * ‖v p‖ₑ ^ 2 ∂columnMeasure S n
      = ∫⁻ p, ENNReal.ofReal ((∑ k, f (p.2.2 k).1) * ‖v p‖ ^ 2) ∂columnMeasure S n := by
        refine lintegral_congr fun p => ?_
        rw [signedTransport_enorm_sq, ENNReal.ofReal_mul (hsum0 p)]
    _ = ENNReal.ofReal (∫ p, (∑ k, f (p.2.2 k).1) * ‖v p‖ ^ 2 ∂columnMeasure S n) :=
        (ofReal_integral_eq_lintegral_ofReal hL
          (ae_of_all _ fun p => mul_nonneg (hsum0 p) (sq_nonneg _))).symm
    _ = ENNReal.ofReal (∫ θ, f θ * ρ θ ∂cellMeasure S) := by rw [hid]
    _ = ∫⁻ θ, ENNReal.ofReal (f θ * ρ θ) ∂cellMeasure S :=
        ofReal_integral_eq_lintegral_ofReal hR hR0
    _ = ∫⁻ θ, ENNReal.ofReal (f θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S :=
        lintegral_congr fun θ => ENNReal.ofReal_mul (hf0 θ)

/-- **The density identity for nonnegative measurable functions**, in `lintegral` form: by
monotone convergence from the bounded truncations. -/
private theorem signedTransport_density_lintegral {v : ColumnSpace S n} {ρ : Cell → ℝ}
    (hρ : IsColumnDensity S v ρ) {f : Cell → ℝ} (hfm : Measurable f) (hf0 : ∀ θ, 0 ≤ f θ) :
    ∫⁻ p, ENNReal.ofReal (∑ k, f (p.2.2 k).1) * ‖v p‖ₑ ^ 2 ∂columnMeasure S n =
      ∫⁻ θ, ENNReal.ofReal (f θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S := by
  let g : ℕ → Cell → ℝ := fun m θ => min (f θ) m
  have hgm : ∀ m, Measurable (g m) := fun m => hfm.min measurable_const
  have hg0 : ∀ m θ, 0 ≤ g m θ := fun m θ => le_min (hf0 θ) (Nat.cast_nonneg m)
  have hgB : ∀ m θ, g m θ ≤ m := fun m θ => min_le_right _ _
  have hgmono : ∀ θ, Monotone fun m => g m θ := fun θ i j hij =>
    min_le_min_left _ (Nat.cast_le.mpr hij)
  have hgev : ∀ θ, ∀ᶠ m in atTop, g m θ = f θ := fun θ => by
    filter_upwards [eventually_ge_atTop ⌈f θ⌉₊] with m hm
    exact min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  have hL := lintegral_tendsto_of_tendsto_of_monotone (μ := columnMeasure S n)
    (f := fun m p => ENNReal.ofReal (∑ k, g m (p.2.2 k).1) * ‖v p‖ₑ ^ 2)
    (F := fun p => ENNReal.ofReal (∑ k, f (p.2.2 k).1) * ‖v p‖ₑ ^ 2)
    (fun m => (((signedTransport_measurable_spectator (hgm m)).ennreal_ofReal).mul
      (signedTransport_measurable_sq v)).aemeasurable)
    (ae_of_all _ fun p i j hij => mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum fun k _ => hgmono _ hij)) _)
    (ae_of_all _ fun p => by
      refine tendsto_nhds_of_eventually_eq ?_
      have hall : ∀ᶠ m in atTop, ∀ k, g m (p.2.2 k).1 = f (p.2.2 k).1 :=
        eventually_all.mpr fun k => hgev _
      filter_upwards [hall] with m hm
      simp only [hm])
  have hR := lintegral_tendsto_of_tendsto_of_monotone (μ := cellMeasure S)
    (f := fun m θ => ENNReal.ofReal (g m θ) * ENNReal.ofReal (ρ θ))
    (F := fun θ => ENNReal.ofReal (f θ) * ENNReal.ofReal (ρ θ))
    (fun m => ((hgm m).ennreal_ofReal.aemeasurable).mul
      hρ.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun θ i j hij => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hgmono θ hij)) _)
    (ae_of_all _ fun θ => by
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hgev θ] with m hm
      rw [hm])
  have heq : ∀ m, ∫⁻ p, ENNReal.ofReal (∑ k, g m (p.2.2 k).1) * ‖v p‖ₑ ^ 2 ∂columnMeasure S n =
      ∫⁻ θ, ENNReal.ofReal (g m θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S := fun m =>
    signedTransport_density_lintegral_bdd hρ (hgm m) (hg0 m) (hgB m)
  simp only [heq] at hL
  exact tendsto_nhds_unique hL hR

end Density

/-! ## 3. Transported columns -/

section Push

variable {S : Lattice} {n : ℕ}

theorem signedTransport_columnPull_ae {c : Phys} {f : Phys → Phys}
    (h : MeasurePreserving (columnPush S c f (n := n)) (columnMeasure S n) (columnMeasure S n))
    (v : ColumnSpace S n) :
    (fun p => columnPull S c f h v p) =ᵐ[columnMeasure S n] fun p => v (columnPush S c f p) :=
  Lp.coeFn_compMeasurePreserving v h

/-- **Change of variables for transported columns.** If `g` is a measure-preserving column
transport with `f ∘ g = id`, the weighted integral of `u` against `|U_f v|²` is the integral of
`u ∘ g` against `|v|²`. -/
private theorem signedTransport_pull_integral {c : Phys} {f g : Phys → Phys}
    (hf : MeasurePreserving (columnPush S c f (n := n)) (columnMeasure S n) (columnMeasure S n))
    (hg : MeasurePreserving (columnPush S c g (n := n)) (columnMeasure S n) (columnMeasure S n))
    (hfg : ∀ p : ColumnIndex n, columnPush S c f (columnPush S c g p) = p) (v : ColumnSpace S n)
    {u : ColumnIndex n → ℝ}
    (hu : Integrable (fun p => u p * ‖columnPull S c f hf v p‖ ^ 2) (columnMeasure S n)) :
    Integrable (fun p => u (columnPush S c g p) * ‖v p‖ ^ 2) (columnMeasure S n) ∧
      ∫ p, u (columnPush S c g p) * ‖v p‖ ^ 2 ∂columnMeasure S n =
        ∫ p, u p * ‖columnPull S c f hf v p‖ ^ 2 ∂columnMeasure S n := by
  set G : ColumnIndex n → ℝ := fun p => u p * ‖v (columnPush S c f p)‖ ^ 2 with hG_def
  have hGae : (fun p => u p * ‖columnPull S c f hf v p‖ ^ 2) =ᵐ[columnMeasure S n] G := by
    filter_upwards [signedTransport_columnPull_ae hf v] with p hp
    simp only [G, hp]
  have hG : Integrable G (columnMeasure S n) := hu.congr hGae
  have hcomp : (fun p => u (columnPush S c g p) * ‖v p‖ ^ 2) = G ∘ columnPush S c g := by
    funext p
    simp only [G, Function.comp, hfg]
  rw [hcomp]
  refine ⟨hg.integrable_comp_of_integrable hG, ?_⟩
  rw [integral_congr_ae hGae]
  have hm : AEStronglyMeasurable G
      (Measure.map (columnPush S c g (n := n)) (columnMeasure S n)) := by
    rw [hg.map_eq]
    exact hG.aestronglyMeasurable
  have h := integral_map hg.measurable.aemeasurable hm
  rw [hg.map_eq] at h
  exact h.symm

/-- A tagged count that vanishes has no position in the region. -/
private theorem signedTransport_not_mem_of_count {N : ℕ} {U : Set Cell}
    {q : Fin N → Cell × Fin 2} (h : taggedCount U q = 0) (k : Fin N) : (q k).1 ∉ U := by
  intro hk
  rw [LocalBudget.taggedCount_eq_sum] at h
  have h1 : U.indicator (fun _ => (1 : ℝ)) (q k).1 ≤ ∑ i, U.indicator (fun _ => (1 : ℝ)) (q i).1 :=
    Finset.single_le_sum (f := fun i => U.indicator (fun _ => (1 : ℝ)) (q i).1)
      (fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ k)
  rw [indicator_of_mem hk, h] at h1
  linarith

/-- A tagged count with no position in the region vanishes. -/
private theorem signedTransport_count_eq_zero {N : ℕ} {U : Set Cell}
    {q : Fin N → Cell × Fin 2} (h : ∀ k, (q k).1 ∉ U) : taggedCount U q = 0 := by
  rw [LocalBudget.taggedCount_eq_sum]
  exact Finset.sum_eq_zero fun k _ => indicator_of_notMem (h k) _

/-- A map that moves every point by at most `b/2` carries the projected ball of radius `b/2`
about `c` into the projected ball of radius `b`. -/
private theorem signedTransport_cellPush_mem {c : Phys} {f : Phys → Phys} {b : ℝ}
    (hdisp : ∀ x, ‖f x - x‖ ≤ b / 2) {θ : Cell} (hθ : θ ∈ radialCoreBall S c (b / 2)) :
    cellPush S c f θ ∈ radialCoreBall S c b := by
  obtain ⟨y, hy, rfl⟩ := hθ
  set x := chartPoint S c (cellPoint S y)
  have hx : cellPoint S x = cellPoint S y := cellPoint_chartPoint S c _
  refine ⟨y + (f x - x), ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hy ⊢
    have he : y + (f x - x) - c = (y - c) + (f x - x) := by abel
    rw [he]
    linarith [norm_add_le (y - c) (f x - x), hdisp x]
  · change cellPoint S (y + (f x - x)) = cellPoint S (f x)
    have h1 : f x = x + (f x - x) := by abel
    rw [cellPoint_add, h1, cellPoint_add, hx, add_sub_cancel_left]

/-- **The hole survives a small transport.** If every point moves by at most `b/2`, the
transported column has a hole of radius `b/2`. -/
theorem signedTransport_hasHole_pull {c : Phys} {f : Phys → Phys} {b : ℝ}
    (hf : MeasurePreserving (columnPush S c f (n := n)) (columnMeasure S n) (columnMeasure S n))
    (hdisp : ∀ x, ‖f x - x‖ ≤ b / 2) {v : ColumnSpace S n} (hv : HasHole S c b v) :
    HasHole S c (b / 2) (columnPull S c f hf v) := by
  filter_upwards [signedTransport_columnPull_ae hf v, hf.quasiMeasurePreserving.ae hv]
    with p hp hvp hw
  have hw' : v (columnPush S c f p) ≠ 0 := by rwa [← hp]
  have h0 := hvp hw'
  refine signedTransport_count_eq_zero fun k hk => ?_
  exact signedTransport_not_mem_of_count h0 k (signedTransport_cellPush_mem hdisp hk)

/-- The column transport of a map that fixes every point is the identity. -/
theorem signedTransport_columnPush_id (S : Lattice) (c : Phys) {f : Phys → Phys}
    (hf : ∀ x, f x = x) (p : ColumnIndex n) : columnPush S c f p = p := by
  have h : configPush S c f p.2.2 = p.2.2 := by
    funext i
    change (cellPoint S (f (chartPoint S c (p.2.2 i).1)), (p.2.2 i).2) = p.2.2 i
    rw [hf, cellPoint_chartPoint]
  change (p.1, p.2.1, configPush S c f p.2.2) = p
  rw [h]

/-- A flow map with inverse `f ∘ g = id` that preserves the ball of radius `2D` and fixes its
complement gives column transports with `columnPush f ∘ columnPush g = id`, when the ball fits
the chart. -/
theorem signedTransport_columnPush_inv {c : Phys} {D : ℝ} {f g : Phys → Phys}
    (hfit : ChartFits S (2 * D)) (hfg : ∀ x, f (g x) = x)
    (hg : ∀ x, ‖x - c‖ ≤ 2 * D → ‖g x - c‖ ≤ 2 * D) (hg' : ∀ x, 2 * D ≤ ‖x - c‖ → g x = x)
    (hf' : ∀ x, 2 * D ≤ ‖x - c‖ → f x = x) (p : ColumnIndex n) :
    columnPush S c f (columnPush S c g p) = p := by
  have hcell : ∀ θ, cellPush S c f (cellPush S c g θ) = θ := by
    intro θ
    set x := chartPoint S c θ
    have hx : cellPoint S x = θ := cellPoint_chartPoint S c θ
    change cellPoint S (f (chartPoint S c (cellPoint S (g x)))) = θ
    rcases le_or_gt (‖x - c‖) (2 * D) with h | h
    · rw [chartPoint_cellPoint S c (2 * D) hfit _ (hg x h), hfg, hx]
    · rw [hg' x h.le, hx, hf' x h.le, hx]
  have h : configPush S c f (configPush S c g p.2.2) = p.2.2 := by
    funext i
    change (cellPush S c f (cellPush S c g (p.2.2 i).1), (p.2.2 i).2) = p.2.2 i
    rw [hcell]
  change (p.1, p.2.1, configPush S c f (configPush S c g p.2.2)) = p
  rw [h]

end Push

/-! ## 4. The hole energy of a transported column -/

section Energy

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- On the form domain the hole Coulomb integrand is integrable: it is the Coulomb integrand of
the domain plus the constant `V(z) ‖v‖²`. -/
private theorem signedTransport_integrable_holeCoulomb (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)} (hv : SpectatorFormDomain E z v) :
    Integrable (fun p => holeCoulomb M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
  refine (hv.coulomb_integrable.add
    ((signedTransport_integrable_sq v).const_mul
      (nuclearPotential M l hl E.cell.green z))).congr (ae_of_all _ fun p => ?_)
  have ht : coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), p.2.2)) =
      taggedCoulomb M l hl E.cell.green z p.2.2 := rfl
  simp only [Pi.add_apply]
  rw [coulomb_tagJoin_spin, ht, taggedCoulomb_eq_holeCoulomb_sub]
  ring

/-- **Splitting the hole energy change.** For a column `v` and its transport `w = U_f v` along a
measure-preserving transport with inverse transport `g`, both in the form domain, with
integrable pair energies and an integrable tag change: the change of `holeForm` is the change of
kinetic plus pair energy, plus the tag change, plus the nuclear increment
`∫ Σ_k (V(y_k) - V(g y_k)) |v|²` (raw kernel), which is integrable. -/
private theorem signedTransport_holeForm_sub (E : GroundCell M l hl) (c : Phys)
    {f g : Phys → Phys}
    (hf : MeasurePreserving (columnPush (Λ.supercell l hl) c f (n := spectators M l))
      (columnMeasure (Λ.supercell l hl) (spectators M l))
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (hg : MeasurePreserving (columnPush (Λ.supercell l hl) c g (n := spectators M l))
      (columnMeasure (Λ.supercell l hl) (spectators M l))
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (hfg : ∀ p : ColumnIndex (spectators M l),
      columnPush (Λ.supercell l hl) c f (columnPush (Λ.supercell l hl) c g p) = p)
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) v)
    (hw : SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c)
      (columnPull (Λ.supercell l hl) c f hf v))
    (hvpair : Integrable (fun p => pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (hwpair : Integrable (fun p => pairEnergy E.cell.green p.2.2 *
      ‖columnPull (Λ.supercell l hl) c f hf v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (htag : Integrable (fun p => (∑ k, (E.cell.green (cellPush (Λ.supercell l hl) c g
        (p.2.2 k).1 - cellPoint (Λ.supercell l hl) c) -
        E.cell.green ((p.2.2 k).1 - cellPoint (Λ.supercell l hl) c))) * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l))) :
    Integrable (fun p => (∑ k, (nuclearPotential M l hl E.cell.green (p.2.2 k).1 -
        nuclearPotential M l hl E.cell.green (cellPush (Λ.supercell l hl) c g (p.2.2 k).1))) *
        ‖v p‖ ^ 2) (columnMeasure (Λ.supercell l hl) (spectators M l)) ∧
    holeForm E (cellPoint (Λ.supercell l hl) c) (columnPull (Λ.supercell l hl) c f hf v) -
        holeForm E (cellPoint (Λ.supercell l hl) c) v =
      ((columnKinForm (columnPull (Λ.supercell l hl) c f hf v) +
          ∫ p, pairEnergy E.cell.green p.2.2 * ‖columnPull (Λ.supercell l hl) c f hf v p‖ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
        (columnKinForm v + ∫ p, pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l))) +
      (∫ p, (∑ k, (E.cell.green (cellPush (Λ.supercell l hl) c g (p.2.2 k).1 -
          cellPoint (Λ.supercell l hl) c) -
          E.cell.green ((p.2.2 k).1 - cellPoint (Λ.supercell l hl) c))) * ‖v p‖ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l)) +
      ∫ p, (∑ k, (nuclearPotential M l hl E.cell.green (p.2.2 k).1 -
          nuclearPotential M l hl E.cell.green (cellPush (Λ.supercell l hl) c g (p.2.2 k).1))) *
          ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
  let H : (Fin (spectators M l) → Cell × Fin 2) → ℝ := fun q =>
    holeCoulomb M l hl E.cell.green (cellPoint (Λ.supercell l hl) c) q
  let P : (Fin (spectators M l) → Cell × Fin 2) → ℝ := fun q => pairEnergy E.cell.green q
  let T : (Fin (spectators M l) → Cell × Fin 2) → ℝ := fun q =>
    ∑ k, (E.cell.green (cellPush (Λ.supercell l hl) c g (q k).1 - cellPoint (Λ.supercell l hl) c) -
      E.cell.green ((q k).1 - cellPoint (Λ.supercell l hl) c))
  let N : (Fin (spectators M l) → Cell × Fin 2) → ℝ := fun q =>
    ∑ k, (nuclearPotential M l hl E.cell.green (q k).1 -
      nuclearPotential M l hl E.cell.green (cellPush (Λ.supercell l hl) c g (q k).1))
  have hid : ∀ q, H (configPush (Λ.supercell l hl) c g q) - H q =
      (P (configPush (Λ.supercell l hl) c g q) - P q) + T q + N q := by
    intro q
    simp only [H, P, T, N, holeCoulomb, spectatorCoulomb_eq_pairEnergy_sub, Finset.sum_sub_distrib]
    simp only [configPush]
    ring
  obtain ⟨hHi, hHe⟩ := signedTransport_pull_integral hf hg hfg v (u := fun p => H p.2.2)
    (signedTransport_integrable_holeCoulomb E hw)
  obtain ⟨hPi, hPe⟩ := signedTransport_pull_integral hf hg hfg v (u := fun p => P p.2.2) hwpair
  have hHv : Integrable (fun p => H p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    signedTransport_integrable_holeCoulomb E hv
  have hpt : ∀ p : ColumnIndex (spectators M l), N p.2.2 * ‖v p‖ ^ 2 =
      (H (columnPush (Λ.supercell l hl) c g p).2.2 * ‖v p‖ ^ 2 - H p.2.2 * ‖v p‖ ^ 2) -
        (P (columnPush (Λ.supercell l hl) c g p).2.2 * ‖v p‖ ^ 2 - P p.2.2 * ‖v p‖ ^ 2) -
        T p.2.2 * ‖v p‖ ^ 2 := by
    intro p
    have h := hid p.2.2
    have e : (columnPush (Λ.supercell l hl) c g p).2.2 = configPush (Λ.supercell l hl) c g p.2.2 :=
      rfl
    rw [e, eq_comm, ← sub_mul, ← sub_mul, ← sub_mul, ← sub_mul, h]
    ring
  have hNi : Integrable (fun p => N p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
    rw [funext hpt]
    exact ((hHi.sub hHv).sub (hPi.sub hvpair)).sub htag
  refine ⟨hNi, ?_⟩
  have hnorm : ‖columnPull (Λ.supercell l hl) c f hf v‖ = ‖v‖ := LinearIsometry.norm_map _ v
  have hint : ∫ p, N p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) =
      ((∫ p, H (columnPush (Λ.supercell l hl) c g p).2.2 * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
        ∫ p, H p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
      ((∫ p, P (columnPush (Λ.supercell l hl) c g p).2.2 * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
        ∫ p, P p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
      ∫ p, T p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_sub ?_ htag, integral_sub ?_ ?_,
      integral_sub hHi hHv, integral_sub hPi hvpair]
    · exact hHi.sub hHv
    · exact hPi.sub hvpair
    · exact (hHi.sub hHv).sub (hPi.sub hvpair)
  have hT : (∫ p, (∑ k, (E.cell.green (cellPush (Λ.supercell l hl) c g (p.2.2 k).1 -
          cellPoint (Λ.supercell l hl) c) -
          E.cell.green ((p.2.2 k).1 - cellPoint (Λ.supercell l hl) c))) * ‖v p‖ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l)) =
      ∫ p, T p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := rfl
  have hN : (∫ p, (∑ k, (nuclearPotential M l hl E.cell.green (p.2.2 k).1 -
          nuclearPotential M l hl E.cell.green (cellPush (Λ.supercell l hl) c g (p.2.2 k).1))) *
          ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) =
      ∫ p, N p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := rfl
  rw [hT, hN, hint]
  unfold holeForm
  rw [← hHe, ← hPe, hnorm]
  ring

end Energy

/-! ## 5. The nuclear potential of the canonical kernel -/

section Nuclear

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

theorem signedTransport_measurable_nuclearPotential {g : Cell → ℝ} (hg : Measurable g) :
    Measurable (nuclearPotential M l hl g) := by
  let _ := M.fintypeSite
  unfold nuclearPotential
  exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s _ =>
    (hg.comp (measurable_id.sub_const _)).const_mul _

private theorem signedTransport_nuclearPotential_congr {g g' : Cell → ℝ} {θ : Cell}
    (h : ∀ j s, g (θ - nucleusCell M l hl j s) = g' (θ - nucleusCell M l hl j s)) :
    nuclearPotential M l hl g θ = nuclearPotential M l hl g' θ := by
  let _ := M.fintypeSite
  unfold nuclearPotential
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by rw [h j s]

/-- Off the nuclei, the nuclear potential of a local representative is bounded below. -/
theorem signedTransport_nuclearPotential_lower {G : Cell → ℝ}
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) :
    ∃ B : ℝ, ∀ θ : Cell, (∀ j s, θ ≠ nucleusCell M l hl j s) →
      0 ≤ nuclearPotential M l hl Ĝ.value θ + B := by
  let _ := M.fintypeSite
  have hR := (greenInjectivityRadius_spec (Λ.supercell l hl)).1
  obtain ⟨C, hC, hlow, -⟩ := Ĝ.base_bounds (half_pos hR) (half_lt_self hR)
  refine ⟨C * supercellCharge M l, fun θ hθ => ?_⟩
  have h : ∀ j s, -(C * M.charge s) ≤ M.charge s * Ĝ.value (θ - nucleusCell M l hl j s) :=
    fun j s => by
      have h1 := hlow _ (sub_ne_zero.mpr (hθ j s))
      have h2 := (M.charge_pos s).le
      nlinarith
  have hsum : -(C * supercellCharge M l) ≤ nuclearPotential M l hl Ĝ.value θ := by
    unfold nuclearPotential supercellCharge
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun s _ => h j s
  linarith

/-- Almost every torus point is not a supercell nucleus. -/
theorem signedTransport_ae_not_nucleus (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    ∀ᵐ θ ∂cellMeasure (Λ.supercell l hl), ∀ j s, θ ≠ nucleusCell M l hl j s := by
  let _ := M.fintypeSite
  unfold cellMeasure
  refine Measure.ae_smul_measure ?_ _
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun s => ?_
  have h : MeasurePreserving (fun θ : Cell => θ + -nucleusCell M l hl j s) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_right _ _
  have h0 : ∀ᵐ θ ∂μcell, θ ≠ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 cell_singleton_zero] with θ hθ
    simpa using hθ
  filter_upwards [h.quasiMeasurePreserving.ae h0] with θ hθ
  intro he
  rw [he, add_neg_cancel] at hθ
  exact hθ rfl

/-- Almost every column configuration has no spectator at a nucleus, and at every spectator the
nuclear potentials of the raw kernel and of the canonical representative agree. -/
private theorem signedTransport_ae_spectator (E : GroundCell M l hl)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (hĜ : Ĝ.value = E.greenRep) :
    ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l), ∀ k,
      (∀ j s, (p.2.2 k).1 ≠ nucleusCell M l hl j s) ∧
      nuclearPotential M l hl Ĝ.value (p.2.2 k).1 =
        nuclearPotential M l hl E.cell.green (p.2.2 k).1 := by
  let _ := M.fintypeSite
  have h := ae_all_iff.2 fun j => ae_all_iff.2 fun s =>
    E.nuclearForm_ae_spectator (nucleusCell M l hl j s)
  filter_upwards [h] with p hp k
  refine ⟨fun j s => (hp j s k).1, signedTransport_nuclearPotential_congr fun j s => ?_⟩
  rw [hĜ]
  exact (hp j s k).2

theorem signedTransport_ofReal_max (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-- **The nuclear energy against a density.** For a column with one-body density `ρ`, if the
spectator sum of `V + B` (with `V + B ≥ 0` off the nuclei) is integrable against `|v|²`, then
`∫⁻ (V + B) ρ` is its integral. -/
theorem signedTransport_nuclear_density (E : GroundCell M l hl)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (hĜ : Ĝ.value = E.greenRep)
    {B : ℝ} (hB : ∀ θ : Cell, (∀ j s, θ ≠ nucleusCell M l hl j s) →
      0 ≤ nuclearPotential M l hl Ĝ.value θ + B)
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)} {ρ : Cell → ℝ}
    (hρ : IsColumnDensity (Λ.supercell l hl) v ρ)
    (hA : Integrable (fun p => (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
      ‖v p‖ ^ 2) (columnMeasure (Λ.supercell l hl) (spectators M l))) :
    ∫⁻ θ, ENNReal.ofReal (nuclearPotential M l hl Ĝ.value θ + B) * ENNReal.ofReal (ρ θ)
        ∂cellMeasure (Λ.supercell l hl) =
      ENNReal.ofReal (∫ p, (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
        ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) := by
  have hVm := signedTransport_measurable_nuclearPotential (M := M) (hl := hl)
    (Ground.Transport.radialAverage_measurable_value Ĝ)
  have hfm : Measurable fun θ => max (nuclearPotential M l hl Ĝ.value θ + B) 0 :=
    (hVm.add_const B).max measurable_const
  have hD := signedTransport_density_lintegral hρ hfm (fun θ => le_max_right _ _)
  have hae : ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      ∑ k, max (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B) 0 =
        ∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B) := by
    filter_upwards [signedTransport_ae_spectator E Ĝ hĜ] with p hp
    exact Finset.sum_congr rfl fun k _ => max_eq_left (hB _ (hp k).1)
  have hnn : ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      0 ≤ ∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B) := by
    filter_upwards [signedTransport_ae_spectator E Ĝ hĜ] with p hp
    exact Finset.sum_nonneg fun k _ => hB _ (hp k).1
  calc ∫⁻ θ, ENNReal.ofReal (nuclearPotential M l hl Ĝ.value θ + B) * ENNReal.ofReal (ρ θ)
        ∂cellMeasure (Λ.supercell l hl)
      = ∫⁻ θ, ENNReal.ofReal (max (nuclearPotential M l hl Ĝ.value θ + B) 0) *
          ENNReal.ofReal (ρ θ) ∂cellMeasure (Λ.supercell l hl) :=
        lintegral_congr fun θ => by rw [signedTransport_ofReal_max]
    _ = ∫⁻ p, ENNReal.ofReal (∑ k, max (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B) 0) *
          ‖v p‖ₑ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := hD.symm
    _ = ∫⁻ p, ENNReal.ofReal ((∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
          ‖v p‖ ^ 2) ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae, hnn] with p h1 h2
        rw [h1, signedTransport_enorm_sq, ENNReal.ofReal_mul h2]
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hA (by
          filter_upwards [hnn] with p hp
          exact mul_nonneg hp (sq_nonneg _))).symm

/-- **The transported nuclear energy for one coefficient.** Let `w = U_f v` be the transport of
`v` along a measure-preserving column transport with inverse transport `g`, both columns in the
form domain with integrable pair energies and integrable tag change. If the hole energy of `w` is
at least `-Cb`, that of `v` at most `CH`, the kinetic-plus-pair change at most `X₁` and the tag
change at most `X₂`, then `∫⁻ (V ∘ g + B) ρ` exceeds the integral of `Σ_k (V(y_k) + B) |v|²` by at
most `Cb + CH + X₁ + X₂`. -/
theorem signedTransport_coeff_bound (E : GroundCell M l hl) (c : Phys) {f g : Phys → Phys}
    (hf : MeasurePreserving (columnPush (Λ.supercell l hl) c f (n := spectators M l))
      (columnMeasure (Λ.supercell l hl) (spectators M l))
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (hg : MeasurePreserving (columnPush (Λ.supercell l hl) c g (n := spectators M l))
      (columnMeasure (Λ.supercell l hl) (spectators M l))
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (hfg : ∀ p : ColumnIndex (spectators M l),
      columnPush (Λ.supercell l hl) c f (columnPush (Λ.supercell l hl) c g p) = p)
    (hgm : Measurable (cellPush (Λ.supercell l hl) c g))
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) v)
    (hw : SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c)
      (columnPull (Λ.supercell l hl) c f hf v))
    (hvpair : Integrable (fun p => pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (hwpair : Integrable (fun p => pairEnergy E.cell.green p.2.2 *
      ‖columnPull (Λ.supercell l hl) c f hf v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (htag : Integrable (fun p => (∑ k, (E.cell.green (cellPush (Λ.supercell l hl) c g
        (p.2.2 k).1 - cellPoint (Λ.supercell l hl) c) -
        E.cell.green ((p.2.2 k).1 - cellPoint (Λ.supercell l hl) c))) * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    {Cb CH X₁ X₂ : ℝ}
    (hlow : -Cb ≤ holeForm E (cellPoint (Λ.supercell l hl) c)
      (columnPull (Λ.supercell l hl) c f hf v))
    (hup : holeForm E (cellPoint (Λ.supercell l hl) c) v ≤ CH)
    (hkp : (columnKinForm (columnPull (Λ.supercell l hl) c f hf v) +
          ∫ p, pairEnergy E.cell.green p.2.2 * ‖columnPull (Λ.supercell l hl) c f hf v p‖ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
        (columnKinForm v + ∫ p, pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l)) ≤ X₁)
    (htb : ∫ p, (∑ k, (E.cell.green (cellPush (Λ.supercell l hl) c g (p.2.2 k).1 -
          cellPoint (Λ.supercell l hl) c) -
          E.cell.green ((p.2.2 k).1 - cellPoint (Λ.supercell l hl) c))) * ‖v p‖ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤ X₂)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (hĜ : Ĝ.value = E.greenRep)
    {B : ℝ} (hB : ∀ θ : Cell, (∀ j s, θ ≠ nucleusCell M l hl j s) →
      0 ≤ nuclearPotential M l hl Ĝ.value θ + B)
    {ρ : Cell → ℝ} (hρ : IsColumnDensity (Λ.supercell l hl) v ρ)
    (hA : Integrable (fun p => (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
      ‖v p‖ ^ 2) (columnMeasure (Λ.supercell l hl) (spectators M l))) :
    ∫⁻ θ, ENNReal.ofReal (nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c g θ) + B) *
        ENNReal.ofReal (ρ θ) ∂cellMeasure (Λ.supercell l hl) ≤
      ENNReal.ofReal ((∫ p, (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
        ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) + (Cb + CH + X₁ + X₂)) := by
  obtain ⟨hNi, heq⟩ := signedTransport_holeForm_sub E c hf hg hfg hv hw hvpair hwpair htag
  have hNlow : -(Cb + CH + X₁ + X₂) ≤
      ∫ p, (∑ k, (nuclearPotential M l hl E.cell.green (p.2.2 k).1 -
          nuclearPotential M l hl E.cell.green (cellPush (Λ.supercell l hl) c g (p.2.2 k).1))) *
          ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
    linarith
  have hae1 := signedTransport_ae_spectator E Ĝ hĜ
  have hae2 := hg.quasiMeasurePreserving.ae hae1
  have hVm := signedTransport_measurable_nuclearPotential (M := M) (hl := hl)
    (Ground.Transport.radialAverage_measurable_value Ĝ)
  have hpt : ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      (∑ k, (nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c g (p.2.2 k).1) + B)) *
          ‖v p‖ ^ 2 =
        (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) * ‖v p‖ ^ 2 -
          (∑ k, (nuclearPotential M l hl E.cell.green (p.2.2 k).1 -
            nuclearPotential M l hl E.cell.green (cellPush (Λ.supercell l hl) c g (p.2.2 k).1))) *
            ‖v p‖ ^ 2 := by
    filter_upwards [hae1, hae2] with p h1 h2
    have e1 : ∀ k, nuclearPotential M l hl E.cell.green (p.2.2 k).1 =
        nuclearPotential M l hl Ĝ.value (p.2.2 k).1 := fun k => (h1 k).2.symm
    have e2 : ∀ k, nuclearPotential M l hl E.cell.green
        (cellPush (Λ.supercell l hl) c g (p.2.2 k).1) =
        nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c g (p.2.2 k).1) :=
      fun k => (h2 k).2.symm
    simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hΦi : Integrable (fun p => (∑ k, (nuclearPotential M l hl Ĝ.value
      (cellPush (Λ.supercell l hl) c g (p.2.2 k).1) + B)) * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    (hA.sub hNi).congr (hpt.mono fun p h => h.symm)
  have hΦint : ∫ p, (∑ k, (nuclearPotential M l hl Ĝ.value
      (cellPush (Λ.supercell l hl) c g (p.2.2 k).1) + B)) * ‖v p‖ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤
      (∫ p, (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
        ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) + (Cb + CH + X₁ + X₂) := by
    rw [integral_congr_ae hpt, integral_sub hA hNi]
    linarith
  have hnn : ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l), ∀ k,
      0 ≤ nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c g (p.2.2 k).1) + B := by
    filter_upwards [hae2] with p hp k
    exact hB _ (hp k).1
  have hfm : Measurable fun θ =>
      max (nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c g θ) + B) 0 :=
    ((hVm.comp hgm).add_const B).max measurable_const
  have hD := signedTransport_density_lintegral hρ hfm (fun θ => le_max_right _ _)
  calc ∫⁻ θ, ENNReal.ofReal (nuclearPotential M l hl Ĝ.value
          (cellPush (Λ.supercell l hl) c g θ) + B) * ENNReal.ofReal (ρ θ)
          ∂cellMeasure (Λ.supercell l hl)
      = ∫⁻ θ, ENNReal.ofReal (max (nuclearPotential M l hl Ĝ.value
          (cellPush (Λ.supercell l hl) c g θ) + B) 0) * ENNReal.ofReal (ρ θ)
          ∂cellMeasure (Λ.supercell l hl) :=
        lintegral_congr fun θ => by rw [signedTransport_ofReal_max]
    _ = ∫⁻ p, ENNReal.ofReal (∑ k, max (nuclearPotential M l hl Ĝ.value
          (cellPush (Λ.supercell l hl) c g (p.2.2 k).1) + B) 0) * ‖v p‖ₑ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l) := hD.symm
    _ = ∫⁻ p, ENNReal.ofReal ((∑ k, (nuclearPotential M l hl Ĝ.value
          (cellPush (Λ.supercell l hl) c g (p.2.2 k).1) + B)) * ‖v p‖ ^ 2)
          ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hnn] with p hp
        rw [Finset.sum_congr rfl fun k _ => max_eq_left (hp k), signedTransport_enorm_sq,
          ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ => hp k)]
    _ = ENNReal.ofReal (∫ p, (∑ k, (nuclearPotential M l hl Ĝ.value
          (cellPush (Λ.supercell l hl) c g (p.2.2 k).1) + B)) * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l)) :=
        (ofReal_integral_eq_lintegral_ofReal hΦi (by
          filter_upwards [hnn] with p hp
          exact mul_nonneg (Finset.sum_nonneg fun k _ => hp k) (sq_nonneg _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hΦint

/-- **The nuclear energy of a hole column is finite.** On the form domain, with integrable pair
energy and a hole of positive radius, the spectator sum of `V + B` is integrable against `|v|²`:
it is the pair energy minus the hole Coulomb energy plus the tag potential (bounded on the
column's support, the spectators avoiding the hole) plus a constant. -/
theorem signedTransport_integrable_nuclear (E : GroundCell M l hl) (c : Phys)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (hĜ : Ĝ.value = E.greenRep)
    (B : ℝ) {b : ℝ} (hb : 0 < b) {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) v)
    (hhole : HasHole (Λ.supercell l hl) c b v)
    (hvpair : Integrable (fun p => pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l))) :
    Integrable (fun p => (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
      ‖v p‖ ^ 2) (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
  let S := Λ.supercell l hl
  let z : Cell := cellPoint S c
  have hz : z = greenProjection S c := rfl
  -- the bound of the canonical kernel away from the pole
  let U : Set Cell := greenProjection S '' ball 0 (b / 2)
  have hU : IsOpen U := (greenProjection_openQuotient S).isOpenMap _ isOpen_ball
  have hU0 : (0 : Cell) ∈ U := ⟨0, mem_ball_self (half_pos hb), greenProjection_zero S⟩
  obtain ⟨Bt, hBt⟩ := hU.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (Ĝ.continuous.mono (fun θ hθ hz => hθ (hz ▸ hU0) : Uᶜ ⊆ ({0}ᶜ : Set Cell)))
  have hc0 : ‖c - c‖ < b / 2 := by rw [sub_self, norm_zero]; exact half_pos hb
  have hsq := signedTransport_integrable_sq v
  have hGm := Ground.Transport.radialAverage_measurable_value Ĝ
  -- the tag potential with the canonical kernel
  have htagm : Measurable fun p : ColumnIndex (spectators M l) => ∑ k, Ĝ.value ((p.2.2 k).1 - z) :=
    signedTransport_measurable_spectator (hGm.comp (measurable_id.sub_const _))
  have htag : Integrable (fun p => (∑ k, Ĝ.value ((p.2.2 k).1 - z)) * ‖v p‖ ^ 2)
      (columnMeasure S (spectators M l)) := by
    refine Integrable.mono' (hsq.const_mul ((spectators M l : ℝ) * Bt))
      (htagm.aestronglyMeasurable.mul hsq.aestronglyMeasurable) ?_
    filter_upwards [hhole] with p hp
    by_cases h0 : v p = 0
    · simp [h0]
    have hk := fun k => signedTransport_not_mem_of_count (hp h0) k
    have hterm : ∀ k, |Ĝ.value ((p.2.2 k).1 - z)| ≤ Bt := by
      intro k
      have h1 := hBt _ (holeLower_sub_not_mem (hk k) hc0)
      rwa [Real.norm_eq_abs] at h1
    have hsum : |∑ k, Ĝ.value ((p.2.2 k).1 - z)| ≤ (spectators M l : ℝ) * Bt := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v p‖)]
    exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
  have hae : ∀ᵐ p ∂columnMeasure S (spectators M l),
      (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) * ‖v p‖ ^ 2 =
        pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2 -
          holeCoulomb M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2 +
          (∑ k, Ĝ.value ((p.2.2 k).1 - z)) * ‖v p‖ ^ 2 +
          ((spectators M l : ℝ) * B) * ‖v p‖ ^ 2 := by
    filter_upwards [signedTransport_ae_spectator E Ĝ hĜ, E.nuclearForm_ae_spectator z] with p h1 h2
    have e1 : ∀ k, nuclearPotential M l hl Ĝ.value (p.2.2 k).1 =
        nuclearPotential M l hl E.cell.green (p.2.2 k).1 := fun k => (h1 k).2
    have e2 : ∀ k, Ĝ.value ((p.2.2 k).1 - z) = E.cell.green ((p.2.2 k).1 - z) := fun k => by
      rw [hĜ]; exact (h2 k).2
    simp only [e1, e2, holeCoulomb, spectatorCoulomb_eq_pairEnergy_sub, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact ((((hvpair.sub (signedTransport_integrable_holeCoulomb E hv)).add htag).add
    (hsq.const_mul _))).congr (hae.mono fun p h => h.symm)

end Nuclear

/-! ## 6. Budgets -/

section Budget

variable {S : Lattice} {n : ℕ}

private theorem signedTransport_lintegral_columnLaw (v : ColumnSpace S n)
    {f : (Fin n → Cell × Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂columnLaw S v = ∫⁻ p, ‖v p‖ₑ ^ 2 * f p.2.2 ∂columnMeasure S n := by
  have hproj : Measurable fun p : ColumnIndex n => p.2.2 := measurable_snd.comp measurable_snd
  rw [columnLaw, lintegral_map hf hproj]
  exact lintegral_withDensity_eq_lintegral_mul _ (signedTransport_measurable_sq v) (hf.comp hproj)

private theorem signedTransport_lintegral_tagConfigLaw {N : ℕ} (hN : N = n + 1) (z : Cell)
    (v : ColumnSpace S n) {g : (Fin N → Cell × Fin 2) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂tagConfigLaw S hN z v =
      ∫⁻ p, ‖v p‖ₑ ^ 2 * g (tagJoin hN ((z, p.2.1), p.2.2)) ∂columnMeasure S n := by
  have hj : Measurable fun p : ColumnIndex n => tagJoin hN ((z, p.2.1), p.2.2) :=
    (tagJoin hN).measurable.comp
      ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  rw [tagConfigLaw, lintegral_map hg hj]
  exact lintegral_withDensity_eq_lintegral_mul _ (signedTransport_measurable_sq v) (hg.comp hj)

/-- The spectator count in a region is at most the count of the joined configuration in a larger
region. -/
private theorem signedTransport_count_le_join {N : ℕ} (hN : N = n + 1) {U U' : Set Cell}
    (hUU : U ⊆ U') (y : Cell × Fin 2) (q : Fin n → Cell × Fin 2) :
    taggedCount U q ≤ taggedCount U' (tagJoin hN (y, q)) := by
  subst hN
  rw [LocalBudget.taggedCount_eq_sum, LocalBudget.taggedCount_eq_sum]
  have hj : ∀ i, (tagJoin rfl (y, q) i) = (Fin.cons y q : Fin (n + 1) → Cell × Fin 2) i := by
    intro i
    rw [tagJoin_apply]
    rfl
  simp only [hj, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h1 : 0 ≤ U'.indicator (fun _ => (1 : ℝ)) y.1 := indicator_nonneg (fun _ _ => zero_le_one) _
  have h2 : ∑ i, U.indicator (fun _ => (1 : ℝ)) (q i).1 ≤
      ∑ i, U'.indicator (fun _ => (1 : ℝ)) (q i).1 :=
    Finset.sum_le_sum fun i _ => indicator_le_indicator_of_subset hUU (fun _ => zero_le_one) _
  linarith

/-- The expected spectator count under the column law is at most the expected count of the
joined configuration under the tagged configuration law, in a larger region. -/
theorem signedTransport_columnLaw_count_le {N : ℕ} (hN : N = n + 1) (z : Cell)
    (v : ColumnSpace S n) {U U' : Set Cell} (hU : MeasurableSet U) (hU' : MeasurableSet U')
    (hUU : U ⊆ U') :
    ∫⁻ q, ENNReal.ofReal (taggedCount U q) ∂columnLaw S v ≤
      ∫⁻ x, ENNReal.ofReal (taggedCount U' x) ∂tagConfigLaw S hN z v := by
  rw [signedTransport_lintegral_columnLaw v (measurable_taggedCount hU).ennreal_ofReal,
    signedTransport_lintegral_tagConfigLaw hN z v (measurable_taggedCount hU').ennreal_ofReal]
  exact lintegral_mono fun p => mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (signedTransport_count_le_join hN hUU _ _)) _

/-- The count budget is monotone in the ball of centres. -/
private theorem signedTransport_countBudget_mono (c : Phys) {R R' : ℝ} (hRR : R ≤ R') (r : ℝ)
    (q : Fin n → Cell × Fin 2) :
    countBudget S c (closedBall 0 R) r q ≤ countBudget S c (closedBall 0 R') r q := by
  unfold countBudget
  have hm : Measurable fun u : Phys => taggedCount (radialCoreBall S (c + u) r) q ^ 2 :=
    ((measurable_taggedCount_center S r q).comp (measurable_const_add c)).pow_const 2
  refine setIntegral_mono_set ?_ (ae_of_all _ fun u => sq_nonneg _)
    (Eventually.of_forall fun u hu => closedBall_subset_closedBall hRR hu)
  refine Measure.integrableOn_of_bounded (M := (n : ℝ) ^ 2) measure_closedBall_lt_top.ne
    hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (LocalBudget.taggedCount_nonneg _ q)
    (LocalBudget.taggedCount_le_card _ q) 2

/-- The count budget of `tag_transport` (centres in `B_{2D}`, radius `5a`) is at most the local
budget of `TransportBudgets`. -/
theorem signedTransport_countBudget_le_localBudget (G : Cell → ℝ) (η : NeutralSmear)
    (c : Phys) (D : ℝ) {a : ℝ} (ha : 0 ≤ a) (q : Fin n → Cell × Fin 2) :
    countBudget S c (closedBall 0 (2 * D)) (5 * a) q ≤ localBudget S G η c (2 * D) a q := by
  have h1 := signedTransport_countBudget_mono (S := S) c (show 2 * D ≤ 2 * D + a by linarith)
    (5 * a) q
  have h2 : 0 ≤ fieldBudget S G η c (closedBall 0 (2 * D + a)) q := by
    rw [fieldBudget_eq]
    exact integral_nonneg fun _ => sq_nonneg _
  have h3 := pairBudget_nonneg S η (radialCoreBall S c (2 * D)) q
  unfold localBudget
  linarith

/-- The one-body mass of a projected ball is the expected spectator count there. -/
theorem signedTransport_ball_mass {v : ColumnSpace S n} {ρ : Cell → ℝ}
    (hρ : IsColumnDensity S v ρ) (c : Phys) (R : ℝ) :
    ∫⁻ θ in radialCoreBall S c R, ENNReal.ofReal (ρ θ) ∂cellMeasure S =
      ∫⁻ q, ENNReal.ofReal (taggedCount (radialCoreBall S c R) q) ∂columnLaw S v := by
  have hU := measurableSet_radialCoreBall S c R
  have hfm : Measurable ((radialCoreBall S c R).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator hU
  have hD := signedTransport_density_lintegral hρ hfm
    (fun θ => indicator_nonneg (fun _ _ => zero_le_one) θ)
  rw [signedTransport_lintegral_columnLaw v (measurable_taggedCount hU).ennreal_ofReal,
    ← lintegral_indicator hU]
  have e1 : (radialCoreBall S c R).indicator (fun θ => ENNReal.ofReal (ρ θ)) = fun θ =>
      ENNReal.ofReal ((radialCoreBall S c R).indicator (fun _ => (1 : ℝ)) θ) *
        ENNReal.ofReal (ρ θ) := by
    funext θ
    by_cases h : θ ∈ radialCoreBall S c R
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  rw [e1, ← hD]
  refine lintegral_congr fun p => ?_
  rw [LocalBudget.taggedCount_eq_sum, mul_comm]

end Budget

/-! ## 7. The crystal nuclei near the centre -/

/-- The supercell cell of a lattice index: its remainder modulo `l`. -/
def signedTransport_cellIndex (L : ℕ) (hL : 1 ≤ L) (n : Fin 3 → ℤ) : Fin 3 → Fin L :=
  fun i => ⟨(n i % (L : ℤ)).toNat, by
    have hl0 : (0 : ℤ) < L := by exact_mod_cast hL
    have h1 := Int.emod_lt_of_pos (n i) hl0
    have h2 := Int.emod_nonneg (n i) hl0.ne'
    omega⟩

private theorem signedTransport_cellIndex_split {L : ℕ} (hL : 1 ≤ L) (n : Fin 3 → ℤ) :
    (fun i => ((signedTransport_cellIndex L hL n i : ℕ) : ℤ) - (L : ℤ) * (-(n i / (L : ℤ)))) =
      n := by
  funext i
  have hl0 : (0 : ℤ) < L := by exact_mod_cast hL
  have h0 := Int.emod_nonneg (n i) hl0.ne'
  have h3 := Int.emod_add_mul_ediv (n i) (L : ℤ)
  simp only [signedTransport_cellIndex, Int.toNat_of_nonneg h0]
  linarith


section Nuclei

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- A physical point projects to the supercell nucleus `(j, s)` exactly when it is the crystal
nucleus of site `s` with lattice index `j - l m` for some `m`. -/
theorem signedTransport_cellPoint_eq_nucleusCell (y : Phys) (j : Fin 3 → Fin l)
    (s : M.Site) :
    cellPoint (Λ.supercell l hl) y = nucleusCell M l hl j s ↔
      ∃ m : Fin 3 → ℤ, crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩ = y := by
  rw [← greenProjection_sub_nucleusCell_eq_zero_iff M l hl y j s, sub_eq_zero]
  exact Iff.rfl

theorem signedTransport_cellIndex_eq (j : Fin 3 → Fin l) (m : Fin 3 → ℤ) :
    signedTransport_cellIndex l hl (fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i) = j := by
  funext i
  apply Fin.ext
  have hj : (((j i : ℕ) : ℤ) - (l : ℤ) * m i) % (l : ℤ) = ((j i : ℕ) : ℤ) := by
    rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (j i).isLt)
  simp only [signedTransport_cellIndex, hj, Int.toNat_natCast]

theorem signedTransport_cellPoint_crystalNucleus (p : (_ : M.Site) × (Fin 3 → ℤ)) :
    cellPoint (Λ.supercell l hl) (crystalNucleus M p) =
      nucleusCell M l hl (signedTransport_cellIndex l hl p.2) p.1 := by
  refine (signedTransport_cellPoint_eq_nucleusCell _ _ _).2 ⟨fun i => -(p.2 i / (l : ℤ)), ?_⟩
  beta_reduce
  rw [signedTransport_cellIndex_split hl p.2]

open Classical in
/-- The charge count of the clamped nuclei in a projected ball, as a sum over supercell nuclei. -/
theorem signedTransport_chargeCount_eq (c : Phys) (r : ℝ) :
    letI := M.fintypeSite
    chargeCount (Λ.supercell l hl) c r (clampedCharges M l hl) =
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
          M.charge s else 0 := by
  let _ := M.fintypeSite
  classical
  unfold chargeCount clampedCharges
  rw [List.map_map, Finset.sum_map_toList, ← Fintype.sum_prod_type' (fun j s =>
    if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then M.charge s else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hN : toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l x.1 x.2)) =
      nucleusCell M l hl x.1 x.2 := rfl
  simp only [Function.comp_apply, hN, abs_of_pos (M.charge_pos x.2)]
  by_cases h : nucleusCell M l hl x.1 x.2 ∈ radialCoreBall (Λ.supercell l hl) c r
  · rw [indicator_of_mem h, ite_eq_left h, mul_one]
  · rw [indicator_of_notMem h, ite_eq_right h, mul_zero]

/-- **Localization of the contact sum.** At a point within `2D` of the centre, the periodized
contact kernel of radius `t` about a supercell nucleus vanishes unless that nucleus lies in the
projected ball of radius `r ≥ 2D + t`. -/
private theorem signedTransport_contact_eq_zero {c x : Phys} {D t r : ℝ} (ht : 0 < t)
    (hx : ‖x - c‖ < 2 * D) (hr : 2 * D + t ≤ r) (j : Fin 3 → Fin l) (s : M.Site)
    (hN : nucleusCell M l hl j s ∉ radialCoreBall (Λ.supercell l hl) c r) :
    greenPeriodize (Λ.supercell l hl) (contactKernel t)
      (cellPoint (Λ.supercell l hl) x - nucleusCell M l hl j s) = 0 := by
  have e : cellPoint (Λ.supercell l hl) x = greenProjection (Λ.supercell l hl) x := rfl
  rw [e, greenPeriodize_sub_nucleusCell]
  have hz : ∀ m : Fin 3 → ℤ, contactKernel t
      (x - crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩) = 0 := by
    intro m
    refine contactKernel_eq_zero ht (not_lt.mp fun hlt => hN ?_)
    refine ⟨crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩, ?_,
      (signedTransport_cellPoint_eq_nucleusCell _ j s).2 ⟨m, rfl⟩⟩
    rw [mem_closedBall, dist_eq_norm]
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      (crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩) x c
    have h2 := norm_sub_rev (crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩) x
    linarith
  simp only [hz, tsum_zero]

/-- The periodized contact kernel about a supercell nucleus is integrable. -/
theorem signedTransport_integrable_periodic_contact {t : ℝ} (ht : 0 < t) (N : Cell) :
    Integrable (fun θ => greenPeriodize (Λ.supercell l hl) (contactKernel t) (θ - N))
      (cellMeasure (Λ.supercell l hl)) :=
  ((greenPeriodize_integrable (Λ.supercell l hl) (hasCompactSupport_contactKernel ht)
    (integrable_contactKernel ht)).comp_sub_right N).smul_measure ENNReal.ofReal_ne_top

private theorem signedTransport_periodic_contact_nonneg (t : ℝ) (θ : Cell) :
    0 ≤ greenPeriodize (Λ.supercell l hl) (contactKernel t) θ :=
  tsum_nonneg fun _ => contactKernel_nonneg t _

/-- **The density against a contact kernel is integrable.** On the support of the periodized
contact kernel about a supercell nucleus in the ball, the density is bounded by `NuclearSup`. -/
private theorem signedTransport_integrable_contact {c : Phys} {r t C₂ r₀ : ℝ} (ht : 0 < t)
    (htr : t ≤ r₀) {ρ : Cell → ℝ} (hρ : Integrable ρ (cellMeasure (Λ.supercell l hl)))
    (hsup : NuclearSup M (Λ.supercell l hl) c r ρ C₂ r₀) {j : Fin 3 → Fin l} {s : M.Site}
    (hN : nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r) :
    Integrable (fun θ => ρ θ * greenPeriodize (Λ.supercell l hl) (contactKernel t)
      (θ - nucleusCell M l hl j s)) (cellMeasure (Λ.supercell l hl)) := by
  have hK := signedTransport_integrable_periodic_contact (Λ := Λ) (hl := hl) ht
    (nucleusCell M l hl j s)
  obtain ⟨x₀, hx₀, hx₀N⟩ := hN
  obtain ⟨m₀, hm₀⟩ := (signedTransport_cellPoint_eq_nucleusCell x₀ j s).1 hx₀N
  rw [mem_closedBall, dist_eq_norm, ← hm₀] at hx₀
  refine Integrable.mono' (hK.const_mul C₂) (hρ.aestronglyMeasurable.mul hK.aestronglyMeasurable)
    (ae_of_all _ fun θ => ?_)
  have hK0 := signedTransport_periodic_contact_nonneg (Λ := Λ) (hl := hl) t
    (θ - nucleusCell M l hl j s)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
  by_cases hz : greenPeriodize (Λ.supercell l hl) (contactKernel t)
      (θ - nucleusCell M l hl j s) = 0
  · rw [hz, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ hK0
  set y := chartPoint (Λ.supercell l hl) c θ
  have hy : cellPoint (Λ.supercell l hl) y = θ := cellPoint_chartPoint _ c θ
  have e : θ = greenProjection (Λ.supercell l hl) y := hy.symm
  rw [e, greenPeriodize_sub_nucleusCell] at hz
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ℤ, contactKernel t
      (y - crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (by simp only [hall, tsum_zero])
  have hlt : ‖y - crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩‖ < t :=
    not_le.mp fun hle => hm (contactKernel_eq_zero ht hle)
  have hb := hsup _ hx₀ (y - crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩)
    (hlt.le.trans htr)
  have hc1 : cellPoint (Λ.supercell l hl)
      (crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m₀ i⟩) =
      cellPoint (Λ.supercell l hl)
        (crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩) := by
    rw [(signedTransport_cellPoint_eq_nucleusCell _ j s).2 ⟨m₀, rfl⟩,
      (signedTransport_cellPoint_eq_nucleusCell _ j s).2 ⟨m, rfl⟩]
  have hθ : θ = cellPoint (Λ.supercell l hl)
      (crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m₀ i⟩ +
        (y - crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩)) := by
    rw [cellPoint_add, hc1, ← cellPoint_add, add_sub_cancel, hy]
  rw [hθ]
  exact hb

/-- One contact term: the density against the periodized contact kernel about a supercell
nucleus in the ball, bounded by `contact_density`. -/
theorem signedTransport_contact_term {c : Phys} {r t C₂ β r₀ : ℝ} (ht : 0 < t)
    (htr : t ≤ r₀) (hβ : 0 < β) {n : ℕ} {v : ColumnSpace (Λ.supercell l hl) n} {ρ : Cell → ℝ}
    (hρ : IsColumnDensity (Λ.supercell l hl) v ρ)
    (hH : NuclearHolder M (Λ.supercell l hl) c r ρ C₂ β r₀) {j : Fin 3 → Fin l} {s : M.Site}
    (hN : nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r) :
    0 ≤ M.charge s * (2 * Real.pi / 3 * t ^ 2 * ρ (nucleusCell M l hl j s) +
        C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3)))) ∧
    ∫⁻ θ, ENNReal.ofReal (M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
        (θ - nucleusCell M l hl j s)) * ENNReal.ofReal (ρ θ) ∂cellMeasure (Λ.supercell l hl) ≤
      ENNReal.ofReal (M.charge s * (2 * Real.pi / 3 * t ^ 2 * ρ (nucleusCell M l hl j s) +
        C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3))))) := by
  have hi := signedTransport_integrable_contact ht htr hρ.1 hH.1 hN
  obtain ⟨x₀, hx₀, hx₀N⟩ := hN
  obtain ⟨m₀, hm₀⟩ := (signedTransport_cellPoint_eq_nucleusCell x₀ j s).1 hx₀N
  rw [mem_closedBall, dist_eq_norm, ← hm₀] at hx₀
  have hc := contact_density M l hl c r t C₂ β r₀ ρ ht htr hβ hρ.1.aestronglyMeasurable hH _ hx₀
  have hcp : cellPoint (Λ.supercell l hl)
      (crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m₀ i⟩) =
      nucleusCell M l hl j s := (signedTransport_cellPoint_eq_nucleusCell _ j s).2 ⟨m₀, rfl⟩
  rw [hcp] at hc
  have hZ := (M.charge_pos s).le
  have hnn : 0 ≤ᵐ[cellMeasure (Λ.supercell l hl)] fun θ => ρ θ *
      greenPeriodize (Λ.supercell l hl) (contactKernel t) (θ - nucleusCell M l hl j s) := by
    filter_upwards [signedTransport_density_nonneg hρ] with θ hθ
    exact mul_nonneg hθ (signedTransport_periodic_contact_nonneg t _)
  have h0 := integral_nonneg_of_ae hnn
  refine ⟨mul_nonneg hZ (h0.trans hc), ?_⟩
  calc ∫⁻ θ, ENNReal.ofReal (M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
        (θ - nucleusCell M l hl j s)) * ENNReal.ofReal (ρ θ) ∂cellMeasure (Λ.supercell l hl)
      = ∫⁻ θ, ENNReal.ofReal (M.charge s * (ρ θ * greenPeriodize (Λ.supercell l hl)
          (contactKernel t) (θ - nucleusCell M l hl j s))) ∂cellMeasure (Λ.supercell l hl) := by
        refine lintegral_congr_ae ?_
        filter_upwards [signedTransport_density_nonneg hρ] with θ hθ
        rw [← ENNReal.ofReal_mul (mul_nonneg hZ (signedTransport_periodic_contact_nonneg t _))]
        ring_nf
    _ = ENNReal.ofReal (∫ θ, M.charge s * (ρ θ * greenPeriodize (Λ.supercell l hl)
          (contactKernel t) (θ - nucleusCell M l hl j s)) ∂cellMeasure (Λ.supercell l hl)) :=
        (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (by
          filter_upwards [hnn] with θ hθ
          exact mul_nonneg hZ hθ)).symm
    _ ≤ _ := by
        rw [integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc hZ)

open Classical in
/-- **The contact sum against the density.** -/
theorem signedTransport_contact_sum {c : Phys} {r t C₂ β r₀ : ℝ} (ht : 0 < t)
    (htr : t ≤ r₀) (hβ : 0 < β) {n : ℕ} {v : ColumnSpace (Λ.supercell l hl) n} {ρ : Cell → ℝ}
    (hρ : IsColumnDensity (Λ.supercell l hl) v ρ)
    (hH : NuclearHolder M (Λ.supercell l hl) c r ρ C₂ β r₀) :
    letI := M.fintypeSite
    ∫⁻ θ, ENNReal.ofReal (∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
          M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
            (θ - nucleusCell M l hl j s) else 0) *
        ENNReal.ofReal (ρ θ) ∂cellMeasure (Λ.supercell l hl) ≤
      ENNReal.ofReal (∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
          M.charge s * (2 * Real.pi / 3 * t ^ 2 * ρ (nucleusCell M l hl j s) +
            C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3)))) else 0) := by
  let _ := M.fintypeSite
  have hf0 : ∀ (j : Fin 3 → Fin l) (s : M.Site) (θ : Cell), 0 ≤
      (if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
        M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
          (θ - nucleusCell M l hl j s) else 0) := by
    intro j s θ
    split_ifs
    · exact mul_nonneg (M.charge_pos s).le (signedTransport_periodic_contact_nonneg t _)
    · exact le_rfl
  have hg0 : ∀ (j : Fin 3 → Fin l) (s : M.Site), 0 ≤
      (if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
        M.charge s * (2 * Real.pi / 3 * t ^ 2 * ρ (nucleusCell M l hl j s) +
          C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3)))) else 0) := by
    intro j s
    split_ifs with hB
    · exact (signedTransport_contact_term ht htr hβ hρ hH hB).1
    · exact le_rfl
  have hm : ∀ (j : Fin 3 → Fin l) (s : M.Site), AEMeasurable (fun θ => ENNReal.ofReal
      (if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
        M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
          (θ - nucleusCell M l hl j s) else 0) * ENNReal.ofReal (ρ θ))
      (cellMeasure (Λ.supercell l hl)) := by
    intro j s
    by_cases hB : nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r
    · simp only [hB, ↓reduceIte]
      exact (((signedTransport_integrable_periodic_contact (Λ := Λ) (hl := hl) ht
        (nucleusCell M l hl j s)).aemeasurable.const_mul _).ennreal_ofReal).mul
        hρ.1.aemeasurable.ennreal_ofReal
    · simp only [hB, ↓reduceIte, ENNReal.ofReal_zero, zero_mul]
      exact aemeasurable_const
  calc _ = ∫⁻ θ, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, ENNReal.ofReal
          (if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
            M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
              (θ - nucleusCell M l hl j s) else 0) * ENNReal.ofReal (ρ θ)
          ∂cellMeasure (Λ.supercell l hl) := by
        refine lintegral_congr fun θ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun s _ => hf0 j s θ,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun s _ => hf0 j s θ, Finset.sum_mul]
    _ = ∑ j : Fin 3 → Fin l, ∑ s : M.Site, ∫⁻ θ, ENNReal.ofReal
          (if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
            M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
              (θ - nucleusCell M l hl j s) else 0) * ENNReal.ofReal (ρ θ)
          ∂cellMeasure (Λ.supercell l hl) := by
        rw [lintegral_finsetSum' _ fun j _ =>
          Finset.aemeasurable_fun_sum _ fun s _ => hm j s]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact lintegral_finsetSum' _ fun s _ => hm j s
    _ ≤ ∑ j : Fin 3 → Fin l, ∑ s : M.Site, ENNReal.ofReal
          (if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
            M.charge s * (2 * Real.pi / 3 * t ^ 2 * ρ (nucleusCell M l hl j s) +
              C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3)))) else 0) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun s _ => ?_
        by_cases hB : nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r
        · simp only [hB, ↓reduceIte]
          exact (signedTransport_contact_term ht htr hβ hρ hH hB).2
        · simp only [hB, ↓reduceIte, ENNReal.ofReal_zero, zero_mul, lintegral_zero, le_refl]
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun s _ => hg0 j s]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun s _ => hg0 j s]

end Nuclei

/-! ## 8. The radial average at a point -/

section Radial

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

open Classical in
/-- **The radial increment at one torus point**, in `lintegral` form. Off the nuclei the
coefficient average of `V + B` along the reference maps, plus the localized contact sum, bounds
`V + B` plus the radial quadratic gain. Inside the flow ball this is `radial_nuclear_increment`
with the contact sum localized to the projected ball of radius `r ≥ 2D + t`; outside it the
reference maps are the identity and the gain vanishes. -/
theorem signedTransport_radial_point {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ)
    (E : GroundCell M l hl) (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c : Phys) {D ℓ t r : ℝ} (B : ℝ) (hD : 0 < D) (ht : 0 < t) (hr : 2 * D + t ≤ r) {θ : Cell}
    (hθ : ∀ j s, θ ≠ nucleusCell M l hl j s) :
    letI := M.fintypeSite
    ENNReal.ofReal (nuclearPotential M l hl Ĝ.value θ + B +
        supercellCharge M l / (Λ.supercell l hl).vol * (2 * Real.pi / 3) *
          smearSecondMoment (radialLaw ζ) *
            (t * cutoffAt c D (chartPoint (Λ.supercell l hl) c θ)) ^ 2) ≤
      (∫⁻ a, ENNReal.ofReal (nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
          (referenceMap c D ℓ t a (chartPoint (Λ.supercell l hl) c θ))) + B) ∂coeffMeasure ζ) +
        ENNReal.ofReal (∑ j : Fin 3 → Fin l, ∑ s : M.Site,
          if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
            M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
              (θ - nucleusCell M l hl j s) else 0) := by
  let _ := M.fintypeSite
  have := coeffMeasure_isProbability hζ
  have hx : cellPoint (Λ.supercell l hl) (chartPoint (Λ.supercell l hl) c θ) = θ :=
    cellPoint_chartPoint _ c θ
  by_cases hxc : ‖chartPoint (Λ.supercell l hl) c θ - c‖ < 2 * D
  · obtain ⟨hI, hle⟩ := radial_nuclear_increment M ζ hζ l hl E.cell.green E.cell.green_eq Ĝ c D ℓ t
      (chartPoint (Λ.supercell l hl) c θ) ht (by rw [hx]; exact hθ)
    have hloc : (∑ j : Fin 3 → Fin l, ∑ σ : M.Site, M.charge σ *
        greenPeriodize (Λ.supercell l hl) (contactKernel t)
          (cellPoint (Λ.supercell l hl) (chartPoint (Λ.supercell l hl) c θ) -
            nucleusCell M l hl j σ)) =
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
          if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
            M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
              (θ - nucleusCell M l hl j s) else 0 := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases hB : nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r
      · rw [ite_eq_left hB, hx]
      · rw [ite_eq_right hB, signedTransport_contact_eq_zero ht hxc hr j s hB, mul_zero]
    rw [hloc, integral_sub (integrable_const _) hI, integral_const, probReal_univ, one_smul,
      hx] at hle
    have hI' := hI.add (integrable_const B)
    have hint : ∫ a, (nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
        (referenceMap c D ℓ t a (chartPoint (Λ.supercell l hl) c θ))) + B) ∂coeffMeasure ζ =
        (∫ a, nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
          (referenceMap c D ℓ t a (chartPoint (Λ.supercell l hl) c θ))) ∂coeffMeasure ζ) + B := by
      rw [integral_add hI (integrable_const B), integral_const, probReal_univ, one_smul]
    calc _ ≤ ENNReal.ofReal ((∫ a, (nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
            (referenceMap c D ℓ t a (chartPoint (Λ.supercell l hl) c θ))) + B) ∂coeffMeasure ζ) +
            ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
              if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
                M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
                  (θ - nucleusCell M l hl j s) else 0) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint]
          linarith
      _ ≤ _ := (ENNReal.ofReal_add_le).trans
          (add_le_add_left (signedTransport_ofReal_integral_le hI') _)
  · push Not at hxc
    have href : ∀ a, referenceMap c D ℓ t a (chartPoint (Λ.supercell l hl) c θ) =
        chartPoint (Λ.supercell l hl) c θ := fun a => referenceMap_eq_self hD ℓ t a hxc
    simp only [href, hx, cutoffAt_eq_zero hD hxc, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, lintegral_const, measure_univ, mul_one]
    exact le_self_add

/-- **Tonelli for the coefficient average against a density.** -/
private theorem signedTransport_swap {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) {S : Lattice}
    {F : Coeff → Cell → ℝ} (hF : Measurable fun z : Coeff × Cell => F z.1 z.2) {ρ : Cell → ℝ}
    (hρ : AEMeasurable ρ (cellMeasure S)) :
    ∫⁻ a, ∫⁻ θ, ENNReal.ofReal (F a θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S ∂coeffMeasure ζ =
      ∫⁻ θ, ENNReal.ofReal (ρ θ) * ∫⁻ a, ENNReal.ofReal (F a θ) ∂coeffMeasure ζ
        ∂cellMeasure S := by
  have := coeffMeasure_isProbability hζ
  rw [lintegral_lintegral_swap (hF.ennreal_ofReal.aemeasurable.mul
    (hρ.ennreal_ofReal.comp_snd))]
  refine lintegral_congr fun θ => ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-- The reference-map nuclear potential is jointly measurable in the coefficient and the
torus point. -/
theorem signedTransport_measurable_reference {G : Cell → ℝ}
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Phys) (D ℓ t B : ℝ) :
    Measurable fun z : Coeff × Cell => nuclearPotential M l hl Ĝ.value
      (cellPoint (Λ.supercell l hl) (referenceMap c D ℓ t z.1
        (chartPoint (Λ.supercell l hl) c z.2))) + B := by
  have hχ : Continuous (cutoffAt c D) := (cutoffAt_contDiff c D).continuous
  have href : Continuous fun z : Coeff × Phys => referenceMap c D ℓ t z.1 z.2 := by
    unfold referenceMap lead trig
    fun_prop
  have hV := signedTransport_measurable_nuclearPotential (M := M) (hl := hl)
    (Ground.Transport.radialAverage_measurable_value Ĝ)
  exact ((hV.comp ((measurable_cellPoint _).comp (href.measurable.comp
    (measurable_fst.prodMk ((measurable_chartPoint _ c).comp measurable_snd))))).add_const B)

end Radial

/-! ## 9. Constants -/

section Constants

/-- The second moment of the radial law of a coefficient law is positive. -/
theorem signedTransport_secondMoment_pos {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) :
    0 < smearSecondMoment (radialLaw ζ) := by
  rw [radialLaw_secondMoment ζ hζ]
  have hcont : Continuous ζ := hζ.smooth.continuous
  have hle : ∀ a : Coeff, ‖a‖ ^ 2 * ζ a ≤ ζ a := by
    intro a
    by_cases h0 : ζ a = 0
    · rw [h0, mul_zero]
    have ha : ‖a‖ < 1 := by
      have := hζ.support_ball (Function.mem_support.mpr h0)
      rwa [mem_ball_zero_iff] at this
    have h1 : ‖a‖ ^ 2 ≤ 1 := by
      have := norm_nonneg a
      nlinarith
    nlinarith [hζ.nonneg a]
  have hnn : ∀ a : Coeff, 0 ≤ ‖a‖ ^ 2 * ζ a := fun a => mul_nonneg (sq_nonneg _) (hζ.nonneg a)
  have hint : Integrable (fun a : Coeff => ‖a‖ ^ 2 * ζ a) := by
    refine Integrable.mono' hζ.integrable
      ((continuous_norm.pow 2).mul hcont).aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (hnn a)]
    exact hle a
  have hpos : 0 < ∫ a : Coeff, ‖a‖ ^ 2 * ζ a := by
    refine lt_of_le_of_ne (integral_nonneg hnn) fun h => ?_
    have hz := (integral_eq_zero_iff_of_nonneg hnn hint).mp h.symm
    have hζ0 : ζ =ᵐ[volume] 0 := by
      have h0 : ∀ᵐ a : Coeff ∂volume, a ≠ 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : Coeff))] with a ha
        simpa using ha
      filter_upwards [hz, h0] with a h1 h2
      have h3 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h2)
      exact (mul_eq_zero.mp h1).resolve_left h3
    have := hζ.mass_one
    rw [integral_congr_ae hζ0] at this
    simp at this
  linarith

/-- The squared cutoff has positive integral. -/
theorem signedTransport_cutoff_sq_pos : 0 < ∫ u : Phys, cutoff u ^ 2 := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    (cutoff_contDiff.continuous.pow 2) (by
      have h : (fun u : Phys => cutoff u ^ 2) = cutoff * cutoff := by
        funext u
        simp [sq]
      rw [h]
      exact cutoff_hasCompactSupport.mul_right)
    (fun u => sq_nonneg _) ?_
  rw [cutoff_eq_one (by rw [norm_zero]; exact zero_le_one)]
  norm_num

/-- The ion density of the supercell is that of the primitive cell. -/
theorem signedTransport_ionDensity (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    supercellCharge M l / (Λ.supercell l hl).vol = M.q / Λ.vol := by
  let _ := M.fintypeSite
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hv : 0 < Λ.vol := abs_pos.mpr Λ.det_ne_zero
  have hs : supercellCharge M l = (l : ℝ) ^ 3 * M.q := by
    unfold supercellCharge
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, M.charge_sum]
    push_cast
    rfl
  rw [hs, supercell_volume]
  field_simp

/-- A chart that fits a ball of radius `ρ` forces a supercell of size at least `κ ρ`. -/
theorem signedTransport_supercell_size (Λ : Lattice) :
    ∃ κ > (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (ρ : ℝ), 0 ≤ ρ → ChartFits (Λ.supercell l hl) ρ →
      κ * ρ ≤ l := by
  let e : Phys := fromCoord Λ (Pi.single 0 1)
  have he : toCoord Λ e = Pi.single 0 1 := toCoord_fromCoord Λ _
  have he0 : e ≠ 0 := by
    intro h
    have h1 := congrFun he 0
    rw [h] at h1
    have h2 : toCoord Λ 0 = 0 := by
      simp only [toCoord]
      exact Matrix.mulVec_zero _
    rw [h2] at h1
    simp at h1
  have hne : 0 < ‖e‖ := norm_pos_iff.mpr he0
  refine ⟨4 / ‖e‖, by positivity, fun l hl ρ hρ hfit => ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set v : Phys := (ρ / ‖e‖) • e
  have hv : ‖v‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hne.ne']
  have h1 := hfit v hv.le 0
  have hsup : toCoord Λ v = (l : ℝ) • toCoord (Λ.supercell l hl) v := by
    rw [← toCoord_supercell_fromCoord Λ l hl, fromCoord_toCoord]
  have hlin : toCoord Λ v = (ρ / ‖e‖) • toCoord Λ e := by
    simp only [toCoord, v]
    rw [← Matrix.mulVec_smul]
    rfl
  have h0 : (l : ℝ) * toCoord (Λ.supercell l hl) v 0 = ρ / ‖e‖ := by
    have := congrFun (hsup.symm.trans hlin) 0
    simpa [he] using this
  have h2 : toCoord (Λ.supercell l hl) v 0 < 1 / 4 := (abs_lt.mp h1).2
  have h3 : ρ / ‖e‖ ≤ l * (1 / 4) := by
    rw [← h0]
    exact mul_le_mul_of_nonneg_left h2.le hl0.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hne]
  rw [div_le_iff₀ hne] at h3
  linarith

end Constants

/-! ## 10. The extended-real core of the transport inequality -/

/-- **The core inequality, abstractly.** `V` is the nuclear potential, `W a` its pullback along
the flow of the coefficient `a`, `T a` its pullback along the reference map, `g₂` the radial gain
and `g₁` the localized contact sum. From the energy bound for almost every coefficient, the
endpoint comparison, and the radial increment at almost every point, the gain against the
density is bounded by `K + EP` plus the contact sum against the density. The finite nuclear
energy `A` cancels. -/
theorem signedTransport_lintegral_core {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) {S : Lattice}
    {V g₁ g₂ ρ : Cell → ℝ} {W T : Coeff → Cell → ℝ} {B A K EP : ℝ} (hVm : Measurable V)
    (hWm : ∀ a, Measurable (W a)) (hTm : Measurable fun z : Coeff × Cell => T z.1 z.2 + B)
    (hρm : AEMeasurable ρ (cellMeasure S))
    (hG₁ : AEMeasurable (fun θ => ENNReal.ofReal (g₁ θ) * ENNReal.ofReal (ρ θ)) (cellMeasure S))
    (hVB : ∀ᵐ θ ∂cellMeasure S, 0 ≤ V θ + B) (hg₂ : ∀ θ, 0 ≤ g₂ θ)
    (hrad : ∀ᵐ θ ∂cellMeasure S, ENNReal.ofReal (V θ + B + g₂ θ) ≤
      (∫⁻ a, ENNReal.ofReal (T a θ + B) ∂coeffMeasure ζ) + ENNReal.ofReal (g₁ θ))
    (hA : ∫⁻ θ, ENNReal.ofReal (V θ + B) * ENNReal.ofReal (ρ θ) ∂cellMeasure S =
      ENNReal.ofReal A)
    (hcoef : ∀ᵐ a ∂coeffMeasure ζ,
      ∫⁻ θ, ENNReal.ofReal (W a θ + B) * ENNReal.ofReal (ρ θ) ∂cellMeasure S ≤
        ENNReal.ofReal (A + K))
    (hEP : ∫⁻ a, ∫⁻ θ, ENNReal.ofReal (ρ θ) * ‖W a θ - T a θ‖ₑ ∂cellMeasure S ∂coeffMeasure ζ ≤
      ENNReal.ofReal EP) :
    ∫⁻ θ, ENNReal.ofReal (g₂ θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S ≤
      ENNReal.ofReal K + ENNReal.ofReal EP +
        ∫⁻ θ, ENNReal.ofReal (g₁ θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S := by
  have hP := coeffMeasure_isProbability hζ
  -- one coefficient
  have hstep : ∀ᵐ a ∂coeffMeasure ζ,
      ∫⁻ θ, ENNReal.ofReal (T a θ + B) * ENNReal.ofReal (ρ θ) ∂cellMeasure S ≤
        ENNReal.ofReal (A + K) +
          ∫⁻ θ, ENNReal.ofReal (ρ θ) * ‖W a θ - T a θ‖ₑ ∂cellMeasure S := by
    filter_upwards [hcoef] with a ha
    have hpt : ∀ θ, ENNReal.ofReal (T a θ + B) * ENNReal.ofReal (ρ θ) ≤
        ENNReal.ofReal (W a θ + B) * ENNReal.ofReal (ρ θ) +
          ENNReal.ofReal (ρ θ) * ‖W a θ - T a θ‖ₑ := by
      intro θ
      have h1 : ENNReal.ofReal (T a θ + B) ≤ ENNReal.ofReal (W a θ + B) + ‖W a θ - T a θ‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        have := neg_abs_le (W a θ - T a θ)
        linarith
      calc ENNReal.ofReal (T a θ + B) * ENNReal.ofReal (ρ θ)
          ≤ (ENNReal.ofReal (W a θ + B) + ‖W a θ - T a θ‖ₑ) * ENNReal.ofReal (ρ θ) :=
            mul_le_mul_left h1 _
        _ = _ := by rw [add_mul, mul_comm ‖W a θ - T a θ‖ₑ]
    calc ∫⁻ θ, ENNReal.ofReal (T a θ + B) * ENNReal.ofReal (ρ θ) ∂cellMeasure S
        ≤ ∫⁻ θ, (ENNReal.ofReal (W a θ + B) * ENNReal.ofReal (ρ θ) +
            ENNReal.ofReal (ρ θ) * ‖W a θ - T a θ‖ₑ) ∂cellMeasure S := lintegral_mono hpt
      _ = (∫⁻ θ, ENNReal.ofReal (W a θ + B) * ENNReal.ofReal (ρ θ) ∂cellMeasure S) +
            ∫⁻ θ, ENNReal.ofReal (ρ θ) * ‖W a θ - T a θ‖ₑ ∂cellMeasure S :=
          lintegral_add_left' ((((hWm a).add_const B).ennreal_ofReal.aemeasurable).mul
            hρm.ennreal_ofReal) _
      _ ≤ _ := add_le_add ha le_rfl
  -- the coefficient average
  have havg : ∫⁻ a, ∫⁻ θ, ENNReal.ofReal (T a θ + B) * ENNReal.ofReal (ρ θ) ∂cellMeasure S
      ∂coeffMeasure ζ ≤ ENNReal.ofReal (A + K) + ENNReal.ofReal EP := by
    calc _ ≤ ∫⁻ a, (ENNReal.ofReal (A + K) +
          ∫⁻ θ, ENNReal.ofReal (ρ θ) * ‖W a θ - T a θ‖ₑ ∂cellMeasure S) ∂coeffMeasure ζ :=
          lintegral_mono_ae hstep
      _ = ENNReal.ofReal (A + K) + ∫⁻ a, ∫⁻ θ, ENNReal.ofReal (ρ θ) * ‖W a θ - T a θ‖ₑ
            ∂cellMeasure S ∂coeffMeasure ζ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := add_le_add le_rfl hEP
  rw [signedTransport_swap hζ hTm hρm] at havg
  -- the radial increment at almost every point
  have hpoint : ∫⁻ θ, ENNReal.ofReal (ρ θ) * ENNReal.ofReal (V θ + B + g₂ θ) ∂cellMeasure S ≤
      (∫⁻ θ, ENNReal.ofReal (ρ θ) * ∫⁻ a, ENNReal.ofReal (T a θ + B) ∂coeffMeasure ζ
        ∂cellMeasure S) + ∫⁻ θ, ENNReal.ofReal (g₁ θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S := by
    rw [← lintegral_add_right' _ hG₁]
    refine lintegral_mono_ae ?_
    filter_upwards [hrad] with θ hθ
    calc ENNReal.ofReal (ρ θ) * ENNReal.ofReal (V θ + B + g₂ θ)
        ≤ ENNReal.ofReal (ρ θ) * ((∫⁻ a, ENNReal.ofReal (T a θ + B) ∂coeffMeasure ζ) +
            ENNReal.ofReal (g₁ θ)) := mul_le_mul_right hθ _
      _ = _ := by rw [mul_add, mul_comm (ENNReal.ofReal (ρ θ)) (ENNReal.ofReal (g₁ θ))]
  have hsplit : ∫⁻ θ, ENNReal.ofReal (ρ θ) * ENNReal.ofReal (V θ + B + g₂ θ) ∂cellMeasure S =
      ENNReal.ofReal A + ∫⁻ θ, ENNReal.ofReal (g₂ θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S := by
    rw [← hA, ← lintegral_add_left' (f := fun θ => ENNReal.ofReal (V θ + B) * ENNReal.ofReal (ρ θ))
      (((hVm.add_const B).ennreal_ofReal.aemeasurable).mul hρm.ennreal_ofReal)]
    refine lintegral_congr_ae ?_
    filter_upwards [hVB] with θ hθ
    rw [ENNReal.ofReal_add hθ (hg₂ θ), mul_add, mul_comm, mul_comm (ENNReal.ofReal (ρ θ))]
  have hfin : ENNReal.ofReal A + ∫⁻ θ, ENNReal.ofReal (g₂ θ) * ENNReal.ofReal (ρ θ)
      ∂cellMeasure S ≤ ENNReal.ofReal A + (ENNReal.ofReal K + ENNReal.ofReal EP +
        ∫⁻ θ, ENNReal.ofReal (g₁ θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S) := by
    rw [← hsplit]
    refine hpoint.trans ?_
    calc _ ≤ ENNReal.ofReal (A + K) + ENNReal.ofReal EP +
          ∫⁻ θ, ENNReal.ofReal (g₁ θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S :=
          add_le_add havg le_rfl
      _ ≤ ENNReal.ofReal A + ENNReal.ofReal K + ENNReal.ofReal EP +
          ∫⁻ θ, ENNReal.ofReal (g₁ θ) * ENNReal.ofReal (ρ θ) ∂cellMeasure S :=
          add_le_add (add_le_add ENNReal.ofReal_add_le le_rfl) le_rfl
      _ = _ := by ring
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hfin

end Transport

end ThermalCrystals.Ground
