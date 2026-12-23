module

public import ThermalCrystals.Ground.ColumnTransportEnergy
public import ThermalCrystals.Ground.ColumnLaw
public import ThermalCrystals.Ground.TransportHoleLower
public import ThermalCrystals.Ground.SmearPotentialAverage

/-!
# The density of a column and the transport of a column

* A column density is nonnegative almost everywhere, and the density identity holds in `lintegral`
  form for every nonnegative measurable function.
* Change of variables for transported columns.
* The nuclear potential of the canonical kernel is bounded below off the nuclei.
* The mass of the density in a ball is the expected number of spectators there.
* The ion density of a supercell is that of the primitive cell.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Spectator SmoothMultiplier


namespace Transport

variable {Λ : Lattice}

/-! ## One-body densities -/

section Density

variable {S : Lattice} {n : ℕ}

theorem enorm_sq_column (v : ColumnSpace S n) (p : ColumnIndex n) :
    ‖v p‖ₑ ^ 2 = ENNReal.ofReal (‖v p‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem measurable_sum_spectators {f : Cell → ℝ} (hf : Measurable f) :
    Measurable fun p : ColumnIndex n => ∑ k, f (p.2.2 k).1 :=
  Finset.measurable_sum _ fun k _ =>
    hf.comp (measurable_fst.comp ((measurable_pi_apply k).comp
      (measurable_snd.comp measurable_snd)))

/-- A one-body density of a column is nonnegative almost everywhere. -/
theorem columnDensity_ae_nonneg {v : ColumnSpace S n} {ρ : Cell → ℝ}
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
private theorem columnDensity_lintegral_lt_top {v : ColumnSpace S n} {ρ : Cell → ℝ}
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
    refine (integrable_norm_sq_Lp v).bdd_mul (c := n * B)
      (measurable_sum_spectators hfm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hsum0 p)]
    calc ∑ k, f (p.2.2 k).1 ≤ ∑ _k : Fin n, B := Finset.sum_le_sum fun k _ => hfB _
      _ = n * B := by simp
  have hR : Integrable (fun θ => f θ * ρ θ) (cellMeasure S) :=
    hρ.1.bdd_mul (c := B) hfm.aestronglyMeasurable
      (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hfa θ)
  have hR0 : 0 ≤ᵐ[cellMeasure S] fun θ => f θ * ρ θ := by
    filter_upwards [columnDensity_ae_nonneg hρ] with θ hθ
    exact mul_nonneg (hf0 θ) hθ
  calc ∫⁻ p, ENNReal.ofReal (∑ k, f (p.2.2 k).1) * ‖v p‖ₑ ^ 2 ∂columnMeasure S n
      = ∫⁻ p, ENNReal.ofReal ((∑ k, f (p.2.2 k).1) * ‖v p‖ ^ 2) ∂columnMeasure S n := by
        refine lintegral_congr fun p => ?_
        rw [enorm_sq_column, ENNReal.ofReal_mul (hsum0 p)]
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
theorem columnDensity_lintegral_eq {v : ColumnSpace S n} {ρ : Cell → ℝ}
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
    (fun m => (((measurable_sum_spectators (hgm m)).ennreal_ofReal).mul
      (measurable_columnDensity S v)).aemeasurable)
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
    columnDensity_lintegral_lt_top hρ (hgm m) (hg0 m) (hgB m)
  simp only [heq] at hL
  exact tendsto_nhds_unique hL hR

end Density

/-! ## Transported columns -/

section Push

variable {S : Lattice} {n : ℕ}

theorem columnPull_ae {c : Phys} {f : Phys → Phys}
    (h : MeasurePreserving (columnPush S c f (n := n)) (columnMeasure S n) (columnMeasure S n))
    (v : ColumnSpace S n) :
    (fun p => columnPull S c f h v p) =ᵐ[columnMeasure S n] fun p => v (columnPush S c f p) :=
  Lp.coeFn_compMeasurePreserving v h

/-- **Change of variables for transported columns.** If `g` is a measure-preserving column
transport with `f ∘ g = id`, the weighted integral of `u` against `|U_f v|²` is the integral of
`u ∘ g` against `|v|²`. -/
theorem integral_columnPull {c : Phys} {f g : Phys → Phys}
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
    filter_upwards [columnPull_ae hf v] with p hp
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

end Push

/-! ## The nuclear potential of the canonical kernel -/

section Nuclear

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

theorem measurable_nuclearPotential {g : Cell → ℝ} (hg : Measurable g) :
    Measurable (nuclearPotential M l hl g) := by
  let _ := M.fintypeSite
  unfold nuclearPotential
  exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s _ =>
    (hg.comp (measurable_id.sub_const _)).const_mul _

private theorem nuclearPotential_congr {g g' : Cell → ℝ} {θ : Cell}
    (h : ∀ j s, g (θ - nucleusCell M l hl j s) = g' (θ - nucleusCell M l hl j s)) :
    nuclearPotential M l hl g θ = nuclearPotential M l hl g' θ := by
  let _ := M.fintypeSite
  unfold nuclearPotential
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by rw [h j s]

/-- Off the nuclei, the nuclear potential of a local representative is bounded below. -/
theorem nuclearPotential_lower {G : Cell → ℝ}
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

/-- Almost every column configuration has no spectator at a nucleus, and at every spectator the
nuclear potentials of the raw kernel and of the canonical representative agree. -/
theorem ae_spectators_off_nuclei (E : GroundCell M l hl)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (hĜ : Ĝ.value = E.greenRep) :
    ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l), ∀ k,
      (∀ j s, (p.2.2 k).1 ≠ nucleusCell M l hl j s) ∧
      nuclearPotential M l hl Ĝ.value (p.2.2 k).1 =
        nuclearPotential M l hl E.cell.green (p.2.2 k).1 := by
  let _ := M.fintypeSite
  have h := ae_all_iff.2 fun j => ae_all_iff.2 fun s =>
    E.ae_spectatorPoint_ne (nucleusCell M l hl j s)
  filter_upwards [h] with p hp k
  refine ⟨fun j s => (hp j s k).1, nuclearPotential_congr fun j s => ?_⟩
  rw [hĜ]
  exact (hp j s k).2

end Nuclear

/-! ## Counts in balls -/

section Count

variable {S : Lattice} {n : ℕ}

/-- The integral of the squared counts is monotone in the ball of centres. -/
theorem localCountSq_mono (c : Phys) {R R' : ℝ} (hRR : R ≤ R') (r : ℝ)
    (q : Fin n → Cell × Fin 2) :
    localCountSq S c (closedBall 0 R) r q ≤ localCountSq S c (closedBall 0 R') r q := by
  unfold localCountSq
  have hm : Measurable fun u : Phys => electronCount (torusBall S (c + u) r) q ^ 2 :=
    ((measurable_electronCount_center S r q).comp (measurable_const_add c)).pow_const 2
  refine setIntegral_mono_set ?_ (ae_of_all _ fun u => sq_nonneg _)
    (Eventually.of_forall fun u hu => closedBall_subset_closedBall hRR hu)
  refine Measure.integrableOn_of_bounded (M := (n : ℝ) ^ 2) measure_closedBall_lt_top.ne
    hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (electronCount_nonneg _ q)
    (electronCount_le_card _ q) 2

/-- The one-body mass of a projected ball is the expected spectator count there. -/
theorem columnDensity_ball_mass {v : ColumnSpace S n} {ρ : Cell → ℝ}
    (hρ : IsColumnDensity S v ρ) (c : Phys) (R : ℝ) :
    ∫⁻ θ in torusBall S c R, ENNReal.ofReal (ρ θ) ∂cellMeasure S =
      ∫⁻ q, ENNReal.ofReal (electronCount (torusBall S c R) q) ∂columnLaw S v := by
  have hU := measurableSet_radialCoreBall S c R
  have hfm : Measurable ((torusBall S c R).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator hU
  have hD := columnDensity_lintegral_eq hρ hfm
    (fun θ => indicator_nonneg (fun _ _ => zero_le_one) θ)
  rw [lintegral_columnLaw v (measurable_electronCount hU).ennreal_ofReal,
    ← lintegral_indicator hU]
  have e1 : (torusBall S c R).indicator (fun θ => ENNReal.ofReal (ρ θ)) = fun θ =>
      ENNReal.ofReal ((torusBall S c R).indicator (fun _ => (1 : ℝ)) θ) *
        ENNReal.ofReal (ρ θ) := by
    funext θ
    by_cases h : θ ∈ torusBall S c R
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  rw [e1, ← hD]
  refine lintegral_congr fun p => ?_
  rw [electronCount_eq_sum, mul_comm]

end Count

/-! ## The ion density -/

section Constants

/-- The ion density of the supercell is that of the primitive cell. -/
theorem supercell_ionDensity (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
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

end Constants

end Transport

end ThermalCrystals.Ground
