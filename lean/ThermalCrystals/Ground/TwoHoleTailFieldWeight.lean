import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.GenericMultiplierGroundMoments
import ThermalCrystals.Ground.RadialHardy

/-!
# Moments of the field amplitude `𝔐` from the field-component moments

`GroundCell.twoColumn_physical_field_moments` (main) bounds, uniformly in the cell, the ground
state, the smear (radius at most `a`), the observation displacement (`‖v‖ < a`) and the
Cartesian component, the moments `∫ ⟨m⟩^p 𝔖^b` of one restored field component `m` against
the masked two-column measure on rung `j` of a finite tag ladder, for `j + p ≤ depth`.

The amplitude of 2B (`twoHole_conormal_tail_2B_statement`) is `𝔐 = (1 + ∫_{B(c,r)} |F_t|² + ∫_{B(R,r)} |F_t|²)^{1/2}`
(`twoHoleFieldFn`). This file proves the corresponding moment bound for `𝔐^4 𝔖^b`
(`twoColumn_fieldAmplitude_moments`). Since `𝔐 ≥ 1` and `𝔖 ≥ 1`, this dominates every weight
`𝔐^{2p} 𝔖^{2q}` with `p ≤ 2` used by the 2B weights and their IMS gradients.

Proof: `𝔐^4 ≤ 3(1 + X² + Y²)`, Cauchy–Schwarz `X² ≤ |B| ∫_B |F_t|⁴`,
`|F_t|⁴ ≤ 3 Σ_k ⟨m_{t,k}⟩⁴`, then Tonelli in the observation point.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary ColumnEngine SpectatorSymbol
open private continuous_electron_field from ThermalCrystals.GibbsFieldProfile
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The squared field amplitude is one plus the two patch integrals of the summed squared
field components. -/
theorem twoHoleFieldFn_sq (E : GroundCell M l hl) (η : NeutralSmear) (c R : Phys)
    (Z ζ r_obs : ℝ) (y : Fin (M.q * l ^ 3 - 2) → Cell) :
    (E.twoHoleFieldFn η c R Z ζ r_obs y) ^ 2 =
      1 + ((∫ t in closedBall c r_obs, ∑ k : Fin 3,
              (fieldComponent (Λ.supercell l hl) E.cell.green η
                (twoHoleRestoredIonic M l hl E.cell.green η c Z) t k y) ^ 2) +
        ∫ t in closedBall R r_obs, ∑ k : Fin 3,
              (fieldComponent (Λ.supercell l hl) E.cell.green η
                (twoHoleRestoredIonic M l hl E.cell.green η R ζ) t k y) ^ 2) := by
  have hn (v : Phys) : ‖v‖ ^ 2 = ∑ k : Fin 3, (v k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  unfold twoHoleFieldFn patchAmplitude
  rw [Real.sq_sqrt (by positivity)]
  simp only [fieldComponent]
  congr 2 <;> exact integral_congr_ae (.of_forall fun t => hn _)

theorem fieldComponent_continuous_obs {S : Lattice} {n : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) {I : Phys → Phys} (hI : Continuous I)
    (k : Fin 3) (q : SectorConfig n) :
    Continuous fun t => fieldComponent S G η I t k (fun i => (q i).1) := by
  have hp : Continuous (greenProjection S) := (greenProjection_openQuotient S).continuous
  have e := (continuous_electron_field S hG η (List.ofFn id : List (Fin n))).comp
    (hp.prodMk (continuous_const (y := q)))
  simp only [List.map_ofFn, Function.comp_def, id_eq] at e
  exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Phys →L[ℝ] ℝ).continuous).comp (hI.add e)

theorem fieldComponent_continuous_cfg {S : Lattice} {n : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (I : Phys → Phys) (k : Fin 3) (t : Phys) :
    Continuous fun q : SectorConfig n => fieldComponent S G η I t k (fun i => (q i).1) := by
  have e := (continuous_electron_field S hG η (List.ofFn id : List (Fin n))).comp
    ((continuous_const (y := greenProjection S t)).prodMk (continuous_id (X := SectorConfig n)))
  simp only [List.map_ofFn, Function.comp_def, id_eq] at e
  exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : Phys →L[ℝ] ℝ).continuous).comp (continuous_const.add e)

theorem fieldComponent_measurable_obs {S : Lattice} {n : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) {I : Phys → Phys} (hI : Continuous I)
    (k : Fin 3) {Ω : Type*} [MeasurableSpace Ω] {cfg : Ω → SectorConfig n} (hc : Measurable cfg) :
    Measurable (Function.uncurry fun (t : Phys) (w : Ω) =>
      fieldComponent S G η I t k (fun i => (cfg w i).1)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun w => fieldComponent_continuous_obs hG η hI k (cfg w))
    (fun t => (fieldComponent_continuous_cfg hG η I k t).measurable.comp hc)

/-- Sum of three squares of squares against the field bracket. -/
private theorem sumsq_sq_le (h : Fin 3 → ℝ) :
    (∑ k, (h k) ^ 2) ^ 2 ≤ 3 * ∑ k, (fieldBracket (h k)) ^ 4 := by
  have b (v : ℝ) : v ^ 4 ≤ (fieldBracket v) ^ 4 := by
    have e : (fieldBracket v) ^ 4 = (1 + v ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, fieldBracket, Real.sq_sqrt (by positivity)]
    rw [e]; nlinarith [sq_nonneg v]
  simp only [Fin.sum_univ_three]
  nlinarith [b (h 0), b (h 1), b (h 2), sq_nonneg (h 0 ^ 2 - h 1 ^ 2),
    sq_nonneg (h 1 ^ 2 - h 2 ^ 2), sq_nonneg (h 0 ^ 2 - h 2 ^ 2)]

/-- One patch: `(∫_B Σ_k h_k²)² ≤ 3|B| Σ_k ∫_B ⟨h_k⟩⁴`, in `ℝ≥0∞`. -/
theorem patch_sq_le {B : Set Phys} (hB : IsCompact B) (h : Fin 3 → Phys → ℝ)
    (hh : ∀ k, Continuous (h k)) :
    ENNReal.ofReal ((∫ t in B, ∑ k, (h k t) ^ 2) ^ 2) ≤
      3 * volume B * ∑ k, ∫⁻ t in B, ENNReal.ofReal (fieldBracket (h k t)) ^ 4 := by
  let s : Phys → ℝ := fun t => ∑ k, (h k t) ^ 2
  have sc : Continuous s := by
    have := hh; dsimp [s]; fun_prop
  have s0 : ∀ t, 0 ≤ s t := fun t => Finset.sum_nonneg fun k _ => sq_nonneg _
  have int : Integrable s (volume.restrict B) := sc.continuousOn.integrableOn_compact hB
  have e : ENNReal.ofReal (∫ t in B, s t) = ∫⁻ t in B, ENNReal.ofReal (s t) :=
    ofReal_integral_eq_lintegral_ofReal int (.of_forall s0)
  have cs := lintegral_cauchySchwarz_sq (volume.restrict B) (f := fun _ => 1)
    (g := fun t => ENNReal.ofReal (s t)) aemeasurable_const sc.measurable.ennreal_ofReal.aemeasurable
  simp only [one_mul, one_pow, lintegral_const, Measure.restrict_apply_univ] at cs
  have pt (t : Phys) : ENNReal.ofReal (s t) ^ 2 ≤
      3 * ∑ k, ENNReal.ofReal (fieldBracket (h k t)) ^ 4 := by
    rw [← ENNReal.ofReal_pow (s0 t)]
    calc ENNReal.ofReal (s t ^ 2) ≤ ENNReal.ofReal (3 * ∑ k, (fieldBracket (h k t)) ^ 4) :=
          ENNReal.ofReal_le_ofReal (sumsq_sq_le fun k => h k t)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
            (fun k _ => by positivity)]
          simp only [ENNReal.ofReal_ofNat]
          congr 1
          exact Finset.sum_congr rfl fun k _ =>
            ENNReal.ofReal_pow ((Real.sqrt_nonneg _)) 4
  have meas (k : Fin 3) : Measurable fun t => ENNReal.ofReal (fieldBracket (h k t)) ^ 4 :=
    ((((hh k).pow 2).const_add 1).sqrt.measurable.ennreal_ofReal).pow_const 4
  calc ENNReal.ofReal ((∫ t in B, s t) ^ 2) = (∫⁻ t in B, ENNReal.ofReal (s t)) ^ 2 := by
        rw [ENNReal.ofReal_pow (integral_nonneg s0), e]
    _ ≤ volume B * ∫⁻ t in B, ENNReal.ofReal (s t) ^ 2 := cs
    _ ≤ volume B * ∫⁻ t in B, 3 * ∑ k, ENNReal.ofReal (fieldBracket (h k t)) ^ 4 :=
        by gcongr; exact pt _
    _ = 3 * volume B * ∑ k, ∫⁻ t in B, ENNReal.ofReal (fieldBracket (h k t)) ^ 4 := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => meas k),
          lintegral_finsetSum _ fun k _ => meas k]
        ring

/-- Pointwise: `𝔐⁴ ≤ 3 + 9|O| Σ_k ∫_O ⟨f_k⟩⁴ + 9|V| Σ_k ∫_V ⟨g_k⟩⁴` for continuous field
components on two compact patches. -/
theorem amplitude_four_le {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V)
    (f g : Fin 3 → Phys → ℝ) (hf : ∀ k, Continuous (f k)) (hg : ∀ k, Continuous (g k)) :
    ENNReal.ofReal (Real.sqrt (1 + ((∫ t in O, ∑ k, (f k t) ^ 2) + ∫ t in V, ∑ k, (g k t) ^ 2))) ^ 4 ≤
      3 + 9 * volume O * (∑ k, ∫⁻ t in O, ENNReal.ofReal (fieldBracket (f k t)) ^ 4) +
        9 * volume V * ∑ k, ∫⁻ t in V, ENNReal.ofReal (fieldBracket (g k t)) ^ 4 := by
  set X := ∫ t in O, ∑ k, (f k t) ^ 2
  set Y := ∫ t in V, ∑ k, (g k t) ^ 2
  have X0 : 0 ≤ X := integral_nonneg fun t => Finset.sum_nonneg fun k _ => sq_nonneg _
  have Y0 : 0 ≤ Y := integral_nonneg fun t => Finset.sum_nonneg fun k _ => sq_nonneg _
  have a4 : (Real.sqrt (1 + (X + Y))) ^ 4 ≤ 3 + 3 * X ^ 2 + 3 * Y ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (X - Y), sq_nonneg (X - 1), sq_nonneg (Y - 1)]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  calc ENNReal.ofReal ((Real.sqrt (1 + (X + Y))) ^ 4)
      ≤ ENNReal.ofReal (3 + 3 * X ^ 2 + 3 * Y ^ 2) := ENNReal.ofReal_le_ofReal a4
    _ = 3 + 3 * ENNReal.ofReal (X ^ 2) + 3 * ENNReal.ofReal (Y ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        simp
    _ ≤ 3 + 3 * (3 * volume O * (∑ k, ∫⁻ t in O, ENNReal.ofReal (fieldBracket (f k t)) ^ 4)) +
          3 * (3 * volume V * ∑ k, ∫⁻ t in V, ENNReal.ofReal (fieldBracket (g k t)) ^ 4) := by
        gcongr
        · exact patch_sq_le hO f hf
        · exact patch_sq_le hV g hg
    _ = _ := by ring

/-- Tonelli over one observation patch, with a bound uniform in the observation point. -/
theorem patch_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {B : Set Phys} (hB : MeasurableSet B) (G : Ω × Phys → ℝ≥0∞) (hG : Measurable G)
    (C : ℝ≥0∞) (bound : ∀ t ∈ B, ∫⁻ w, G (w, t) ∂μ ≤ C) :
    ∫⁻ w, (∫⁻ t in B, G (w, t)) ∂μ ≤ C * volume B := by
  rw [lintegral_lintegral_swap (f := fun w t => G (w, t)) hG.aemeasurable]
  calc ∫⁻ t in B, (∫⁻ w, G (w, t) ∂μ) ≤ ∫⁻ _ in B, C :=
        lintegral_mono_ae ((ae_restrict_mem hB).mono fun t ht => bound t ht)
    _ = C * volume B := by rw [setLIntegral_const]

/-- Abstract form of the `𝔐⁴ 𝔖^b` moment bound: the amplitude of two families of field
components, each with a uniform fourth bracket moment at every observation point of its
patch, has a bounded fourth moment. -/
theorem amplitude_moment_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V)
    (f g : Fin 3 → Phys → Ω → ℝ)
    (fc : ∀ k w, Continuous fun t => f k t w) (gc : ∀ k w, Continuous fun t => g k t w)
    (s : Ω → ℝ≥0∞) (ms : Measurable s)
    (fm' : ∀ k, Measurable (Function.uncurry (f k)))
    (gm' : ∀ k, Measurable (Function.uncurry (g k)))
    (C₀ C₄ : ℝ≥0∞) (h₀ : ∫⁻ w, s w ∂μ ≤ C₀)
    (hf : ∀ k, ∀ t ∈ O, ∫⁻ w, ENNReal.ofReal (fieldBracket (f k t w)) ^ 4 * s w ∂μ ≤ C₄)
    (hg : ∀ k, ∀ t ∈ V, ∫⁻ w, ENNReal.ofReal (fieldBracket (g k t w)) ^ 4 * s w ∂μ ≤ C₄) :
    ∫⁻ w, ENNReal.ofReal (Real.sqrt (1 + ((∫ t in O, ∑ k, (f k t w) ^ 2) +
        ∫ t in V, ∑ k, (g k t w) ^ 2))) ^ 4 * s w ∂μ ≤
      3 * C₀ + 9 * volume O * (3 * (C₄ * volume O)) + 9 * volume V * (3 * (C₄ * volume V)) := by
  have fm : ∀ k, Measurable fun p : Ω × Phys => f k p.2 p.1 := fun k => (fm' k).comp measurable_swap
  have gm : ∀ k, Measurable fun p : Ω × Phys => g k p.2 p.1 := fun k => (gm' k).comp measurable_swap
  let br := fun (h : Fin 3 → Phys → Ω → ℝ) k (p : Ω × Phys) =>
    ENNReal.ofReal (fieldBracket (h k p.2 p.1)) ^ 4
  have bm : ∀ {h : Fin 3 → Phys → Ω → ℝ}, (∀ k, Measurable fun p : Ω × Phys => h k p.2 p.1) →
      ∀ k, Measurable (br h k) := fun hm k =>
    ((((hm k).pow_const 2).const_add 1).sqrt.ennreal_ofReal).pow_const 4
  have bt : ∀ {h : Fin 3 → Phys → Ω → ℝ}, (∀ k w, Continuous fun t => h k t w) →
      ∀ k w, Measurable fun t => br h k (w, t) := fun hc k w =>
    ((((hc k w).pow 2).const_add 1).sqrt.measurable.ennreal_ofReal).pow_const 4
  -- the patch terms
  let P := fun (h : Fin 3 → Phys → Ω → ℝ) (B : Set Phys) k w => (∫⁻ t in B, br h k (w, t)) * s w
  have Pm : ∀ {h : Fin 3 → Phys → Ω → ℝ}, (∀ k, Measurable fun p : Ω × Phys => h k p.2 p.1) →
      ∀ B k, Measurable (P h B k) := fun hm B k =>
    ((bm hm k).lintegral_prod_right' (ν := volume.restrict B)).mul ms
  have Pb : ∀ {h : Fin 3 → Phys → Ω → ℝ} {B : Set Phys}, MeasurableSet B →
      (∀ k, Measurable fun p : Ω × Phys => h k p.2 p.1) → (∀ k w, Continuous fun t => h k t w) →
      (∀ k, ∀ t ∈ B, ∫⁻ w, ENNReal.ofReal (fieldBracket (h k t w)) ^ 4 * s w ∂μ ≤ C₄) →
      ∀ k, ∫⁻ w, P h B k w ∂μ ≤ C₄ * volume B := by
    intro h B hB hm hc hb k
    have e (w : Ω) : P h B k w = ∫⁻ t in B, br h k (w, t) * s w := by
      rw [lintegral_mul_const _ (bt hc k w)]
    simp_rw [e]
    exact patch_lintegral_le μ hB (fun p => br h k p * s p.1) ((bm hm k).mul (ms.comp measurable_fst))
      C₄ (hb k)
  have pt (w : Ω) : ENNReal.ofReal (Real.sqrt (1 + ((∫ t in O, ∑ k, (f k t w) ^ 2) +
        ∫ t in V, ∑ k, (g k t w) ^ 2))) ^ 4 * s w ≤
      3 * s w + 9 * volume O * (∑ k, P f O k w) + 9 * volume V * (∑ k, P g V k w) := by
    have a := amplitude_four_le hO hV (fun k t => f k t w) (fun k t => g k t w) (fun k => fc k w)
      (fun k => gc k w)
    calc _ ≤ (3 + 9 * volume O * (∑ k, ∫⁻ t in O, br f k (w, t)) +
          9 * volume V * ∑ k, ∫⁻ t in V, br g k (w, t)) * s w := by gcongr
      _ = _ := by simp only [P, add_mul, Finset.sum_mul, mul_assoc]
  calc _ ≤ ∫⁻ w, (3 * s w + 9 * volume O * (∑ k, P f O k w) + 9 * volume V * (∑ k, P g V k w)) ∂μ :=
        lintegral_mono pt
    _ = 3 * ∫⁻ w, s w ∂μ + 9 * volume O * (∑ k, ∫⁻ w, P f O k w ∂μ) +
          9 * volume V * (∑ k, ∫⁻ w, P g V k w ∂μ) := by
        have mO : Measurable fun w => ∑ k, P f O k w := Finset.measurable_sum _ fun k _ => Pm fm O k
        rw [lintegral_add_left (show Measurable fun w => 3 * s w + 9 * volume O * ∑ k, P f O k w from
            (ms.const_mul 3).add (mO.const_mul _)),
          lintegral_add_left (show Measurable fun w => 3 * s w from ms.const_mul 3), lintegral_const_mul _ ms,
          lintegral_const_mul _ mO, lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => Pm gm V k),
          lintegral_finsetSum _ fun k _ => Pm fm O k, lintegral_finsetSum _ fun k _ => Pm gm V k]
    _ ≤ 3 * C₀ + 9 * volume O * (∑ _k : Fin 3, C₄ * volume O) +
          9 * volume V * (∑ _k : Fin 3, C₄ * volume V) := by
        gcongr with k _ k _
        · exact Pb hO.measurableSet fm fc hf k
        · exact Pb hV.measurableSet gm gc hg k
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem fieldComponent_const_ionic (S : Lattice) {n : ℕ} (G : Cell → ℝ) (η : NeutralSmear)
    (I : Phys → Phys) (t : Phys) (k : Fin 3) (y : Fin n → Cell) :
    fieldComponent S G η (fun _ => I t) t k y = fieldComponent S G η I t k y := by
  unfold fieldComponent; rfl

/-- The restored field symbol at displacement `t - site` is the field component at `t`. -/
theorem restoredFieldSymbol_sub_apply (Γ : GroundCell M l hl) (η : NeutralSmear)
    (site t : Phys) (k : Fin 3) (q : SectorConfig (M.q * l ^ 3 - 2)) :
    Γ.restoredFieldSymbol η site (t - site) k q =
      fieldComponent (Λ.supercell l hl) Γ.cell.green η
        (twoHoleRestoredIonic M l hl Γ.cell.green η site
          (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) site))) t k
        (fun i => (q i).1) := by
  rw [← fieldComponent_const_ionic]
  unfold restoredFieldSymbol
  rw [SpectatorSymbol.rep, ContinuousMap.coe_mk, add_sub_cancel]

end GroundCell

open GroundCell in
/-- **`𝔐` moments.** Uniformly in the cell, the ground state, the smear (radius at
most `a`) and the observation radius `r_obs < a`, the masked two-column moments of
`𝔐⁴ 𝔖^b` are bounded on every ladder rung `j` with `j + 4 ≤ depth`. Here `𝔐` is the
amplitude `twoHoleFieldFn` of 2B with the two site charges, and `𝔖` the count majorant. -/
theorem twoColumn_fieldAmplitude_moments {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys}
    (hne : c ≠ R) (depth : ℕ) : ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ a > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ (η : NeutralSmear) {r : ℝ}, GreenSmear r η.profile → r ≤ a →
    ∃ L : ℕ, ∃ ladder : ∀ l, L ≤ l → ∀ hl : 1 ≤ l,
      FieldTagLadder (Λ.supercell l hl) depth c R (a/2) a A,
    ∀ (b : ℝ) (j : Fin (depth+1)), (j:ℕ) + 4 ≤ depth → ∀ r_obs : ℝ, r_obs < a →
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ l (large : L ≤ l) (hl : 1 ≤ l) (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
      (_green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
    ∫⁻ w, ENNReal.ofReal (Γ.twoHoleFieldFn η c R
          (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c))
          (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) R)) r_obs
          (fun i => (w.2.2.2.2 i).1)) ^ 4 *
        ENNReal.ofReal (twoHoleCountMajorant l (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) (fun i => (w.2.2.2.2 i).1)) ^ b
      ∂Γ.twoColumnFieldMeasure hn ((ladder l large hl).cut j) (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) (fieldLadderRadius δ j/l) ≤ C := by
  obtain ⟨δ₀, h₀, main⟩ := GroundCell.twoColumn_physical_field_moments M hne depth
  refine ⟨δ₀, h₀, ?_⟩
  intro δ hδ small
  obtain ⟨a, ha, A, hA, rest⟩ := main δ hδ small
  refine ⟨a, ha, A, hA, ?_⟩
  intro η r hr ra
  obtain ⟨L, lad, mom⟩ := rest η hr ra
  refine ⟨L, lad, ?_⟩
  intro b j hj r_obs hro
  obtain ⟨C₀, hC₀⟩ := mom 0 b j (by omega)
  obtain ⟨C₄, hC₄⟩ := mom 4 b j hj
  have fO : volume (closedBall c r_obs) < ⊤ := measure_closedBall_lt_top
  have fV : volume (closedBall R r_obs) < ⊤ := measure_closedBall_lt_top
  refine ⟨3 * (C₀ : ℝ≥0∞) + 9 * volume (closedBall c r_obs) *
      (3 * ((C₄ : ℝ≥0∞) * volume (closedBall c r_obs))) +
      9 * volume (closedBall R r_obs) * (3 * ((C₄ : ℝ≥0∞) * volume (closedBall R r_obs))), ?_, ?_⟩
  · have h0 : (C₀ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    have h4 : (C₄ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) h0, ?_⟩, ?_⟩
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) fO)
        (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top h4 fO))
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) fV)
        (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top h4 fV))
  intro l large hl Γ hn green
  let S := Λ.supercell l hl
  let n := M.q * l ^ 3 - 2
  have hG : IsPeriodicGreen S Γ.cell.green := Γ.cell.green_eq
  let μ := Γ.twoColumnFieldMeasure hn ((lad l large hl).cut j) (greenProjection S c)
    (greenProjection S R) (fieldLadderRadius δ j/l)
  have : SFinite μ := by
    dsimp only [μ, GroundCell.twoColumnFieldMeasure, maskedColumnMeasure]; infer_instance
  let Ω := ProductChartSpace 6 × ColumnIndex' n
  have mcfg : Measurable fun w : Ω => w.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  let sW := fun w : Ω => ENNReal.ofReal (twoHoleCountMajorant l (greenProjection S c)
    (greenProjection S R) (fun i => (w.2.2.2.2 i).1)) ^ b
  have msW : Measurable sW :=
    (((SpectatorSymbol.rep S _ (SpectatorSymbol.countSmooth S l (greenProjection S c)
      (greenProjection S R) n)).continuous.measurable.comp mcfg).ennreal_ofReal).pow_const b
  let ion := fun site : Phys => twoHoleRestoredIonic M l hl Γ.cell.green η site
    (twoHoleSiteCharge M l hl (greenProjection S site))
  have cion (site : Phys) : Continuous (ion site) :=
    (twoHoleRestoredIonic_smooth M hl hG η hr site _).continuous
  let F := fun (site : Phys) (k : Fin 3) (t : Phys) (w : Ω) =>
    fieldComponent S Γ.cell.green η (ion site) t k (fun i => (w.2.2.2.2 i).1)
  have Fc (site : Phys) (k : Fin 3) (w : Ω) : Continuous fun t => F site k t w :=
    fieldComponent_continuous_obs hG η (cion site) k w.2.2.2.2
  have Fm (site : Phys) (k : Fin 3) : Measurable (Function.uncurry (F site k)) :=
    fieldComponent_measurable_obs hG η (cion site) k mcfg
  have hF (site : Phys) (hs : site = c ∨ site = R) (k : Fin 3) :
      ∀ t ∈ closedBall site r_obs,
        ∫⁻ w, ENNReal.ofReal (fieldBracket (F site k t w)) ^ 4 * sW w ∂μ ≤ (C₄ : ℝ≥0∞) := by
    intro t ht
    have hv : ‖t - site‖ < a := by
      rw [← dist_eq_norm]; exact (mem_closedBall.mp ht).trans_lt hro
    have H := hC₄ l large hl Γ hn green site (t - site) hs hv k
    simp only [restoredFieldSymbol_sub_apply] at H
    exact H
  have h0 : ∫⁻ w, sW w ∂μ ≤ (C₀ : ℝ≥0∞) := by
    have H := hC₀ l large hl Γ hn green c 0 (Or.inl rfl) (by simpa using ha) 0
    simpa only [pow_zero, one_mul] using H
  have amp (w : Ω) : Γ.twoHoleFieldFn η c R
      (twoHoleSiteCharge M l hl (greenProjection S c))
      (twoHoleSiteCharge M l hl (greenProjection S R)) r_obs (fun i => (w.2.2.2.2 i).1) =
      Real.sqrt (1 + ((∫ t in closedBall c r_obs, ∑ k, (F c k t w) ^ 2) +
        ∫ t in closedBall R r_obs, ∑ k, (F R k t w) ^ 2)) := by
    rw [← twoHoleFieldFn_sq, Real.sqrt_sq ((zero_le_one).trans (Γ.one_le_twoHoleFieldFn ..))]
  have key := amplitude_moment_le μ (isCompact_closedBall c r_obs) (isCompact_closedBall R r_obs)
    (F c) (F R) (Fc c) (Fc R) sW msW (Fm c) (Fm R) C₀ C₄ h0 (hF c (Or.inl rfl)) (hF R (Or.inr rfl))
  simp only [← amp] at key
  exact key

end ThermalCrystals.Ground
