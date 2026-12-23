module

public import ThermalCrystals.Ground.ColumnTransport
public import ThermalCrystals.L2Norm

/-!
# The kinetic and pair comparison for transported columns

For a column vector `v` of the spectator form domain and a `LocalFlow` `φ`, the transported column
`w = columnPull S c (φ (-t)) h v` (each slice pulled back along the spectator transport
`configPush S c (φ (-t))`) is again in the form domain, its pair energy is integrable, and its
kinetic plus pair energy exceeds that of `v` by at most a constant times `ε = exp(K|t|) - 1` times
the local kinetic energy of the column plus the expected bound of the change of the pair energy
(`column_transport_localFlow`).

Proof.

* *Slices.* The slice `(k, σ)` of the pulled column is the pulled slice
  (`columnSlice_columnPull`); pulling back along a configuration transport keeps
  antisymmetry (`configPull_mem_fermionSpace`).
* *Kinetic part.* `kinetic_transport` on every slice; the bounds are summed over the slices.
* *Pair part.* The pair energy is form-bounded on `H¹` (`pairEnergy_form_bound`,
  from the Green split and `pairShort_form_real`), so it is integrable against `|v|²` and `|w|²`
  (`column_absWeight_form_bound`). The change of variables along the column transport turns the
  pair integral of `w` into the integral of the transported pair energy against `|v|²`. The
  pointwise comparison `pairEnergy_transport_of_greenSmear` is then integrated against `|v|²`
  through the spectator law `columnLaw` (`integral_column_le_of_ae_le`).
* *Coulomb form.* The tagged Coulomb potential is form-bounded on every slice
  (`GroundCell.taggedCoulomb_form_bound`), so the Coulomb integrand of `w` is integrable.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Spectator SmoothMultiplier

namespace Transport

section ColumnTools

variable {S : Lattice} {n : ℕ}

/-! ## The spectator law of a column -/

/-- The spectator law of a column is absolutely continuous with respect to the configuration
measure. -/
private theorem columnLaw_absolutelyContinuous (v : ColumnSpace S n) :
    columnLaw S v ≪ fermionConfigMeasure S n := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have hproj : Measurable fun p : ColumnIndex n => p.2.2 := measurable_snd.comp measurable_snd
  rw [columnLaw, Measure.map_apply hproj hs, withDensity_apply _ (hproj hs)]
  have hpre : (fun p : ColumnIndex n => p.2.2) ⁻¹' s = univ ×ˢ (univ ×ˢ s) := by
    ext p
    simp
  refine setLIntegral_measure_zero _ _ ?_
  rw [hpre, Measure.prod_prod, Measure.prod_prod, h0, mul_zero, mul_zero]

/-- The integral of a measurable function against the spectator law of a column is its integral
against `|v|²` on the column index. -/
theorem lintegral_columnLaw (v : ColumnSpace S n)
    {f : (Fin n → Cell × Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂columnLaw S v = ∫⁻ p, ‖v p‖ₑ ^ 2 * f p.2.2 ∂columnMeasure S n := by
  have hproj : Measurable fun p : ColumnIndex n => p.2.2 := measurable_snd.comp measurable_snd
  rw [columnLaw, lintegral_map hf hproj]
  exact lintegral_withDensity_eq_lintegral_mul _
    ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2) (hf.comp hproj)

/-- **Integration of a pointwise comparison against a column.** If `g ≤ κ L` almost everywhere
on the spectator configurations, `g` is almost everywhere strongly measurable and `g |v|²` is
integrable, then `∫ g |v|² ≤ κ B` whenever the expected value of `L` under the spectator law of
`v` is at most `B`. No measurability of `L` is needed. -/
private theorem integral_column_le_of_ae_le {v : ColumnSpace S n} {g L : (Fin n → Cell × Fin 2) → ℝ}
    (hg : AEStronglyMeasurable g (fermionConfigMeasure S n))
    (hint : Integrable (fun p : ColumnIndex n => g p.2.2 * ‖v p‖ ^ 2) (columnMeasure S n))
    {κ B : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hle : ∀ᵐ q ∂fermionConfigMeasure S n, g q ≤ κ * L q)
    (hL : ∫⁻ q, ENNReal.ofReal (L q) ∂columnLaw S v ≤ ENNReal.ofReal B) :
    ∫ p, g p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n ≤ κ * B := by
  have hg'm : Measurable (hg.mk g) := hg.stronglyMeasurable_mk.measurable
  have h1 : ∫ p, g p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n ≤
      (∫⁻ p, ENNReal.ofReal (g p.2.2 * ‖v p‖ ^ 2) ∂columnMeasure S n).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
    exact sub_le_self _ ENNReal.toReal_nonneg
  have h2 : ∫⁻ p, ENNReal.ofReal (g p.2.2 * ‖v p‖ ^ 2) ∂columnMeasure S n =
      ∫⁻ q, ENNReal.ofReal (hg.mk g q) ∂columnLaw S v := by
    rw [lintegral_columnLaw v hg'm.ennreal_ofReal]
    refine lintegral_congr_ae (ae_columnMeasure_iff.2 fun k σ => hg.ae_eq_mk.mono fun q hq => ?_)
    change ENNReal.ofReal (g q * ‖v (k, σ, q)‖ ^ 2) =
      ‖v (k, σ, q)‖ₑ ^ 2 * ENNReal.ofReal (hg.mk g q)
    rw [hq, ENNReal.ofReal_mul' (sq_nonneg _), mul_comm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  have hac := columnLaw_absolutelyContinuous v
  have h3 : ∫⁻ q, ENNReal.ofReal (hg.mk g q) ∂columnLaw S v ≤ ENNReal.ofReal (κ * B) := by
    calc ∫⁻ q, ENNReal.ofReal (hg.mk g q) ∂columnLaw S v
        ≤ ∫⁻ q, ENNReal.ofReal κ * ENNReal.ofReal (L q) ∂columnLaw S v := by
          refine lintegral_mono_ae (hac.ae_le ?_)
          filter_upwards [hle, hg.ae_eq_mk] with q e1 e2
          rw [← ENNReal.ofReal_mul hκ, ← e2]
          exact ENNReal.ofReal_le_ofReal e1
      _ = ENNReal.ofReal κ * ∫⁻ q, ENNReal.ofReal (L q) ∂columnLaw S v :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal κ * ENNReal.ofReal B := by gcongr
      _ = ENNReal.ofReal (κ * B) := (ENNReal.ofReal_mul hκ).symm
  calc ∫ p, g p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n
      ≤ (∫⁻ p, ENNReal.ofReal (g p.2.2 * ‖v p‖ ^ 2) ∂columnMeasure S n).toReal := h1
    _ ≤ κ * B := by
      rw [h2]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hκ hB) h3

/-! ## Slices of a transported column -/

/-- The slice `(k, σ)` of a pulled-back column is the pulled-back slice. -/
theorem columnSlice_columnPull {c : Phys} {f : Phys → Phys}
    (h' : MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n))
    (h : MeasurePreserving (columnPush S c f (n := n)) (columnMeasure S n) (columnMeasure S n))
    (v : ColumnSpace S n) (k : ℕ) (σ : Fin 2) :
    columnSlice (columnPull S c f h v) k σ = configPull S c f h' (columnSlice v k σ) := by
  have e1 : ⇑(columnPull S c f h v) =ᵐ[columnMeasure S n] fun p => v (columnPush S c f p) :=
    Lp.coeFn_compMeasurePreserving v h
  have e2 : ⇑(configPull S c f h' (columnSlice v k σ)) =ᵐ[fermionConfigMeasure S n]
      fun q => columnSlice v k σ (configPush S c f q) :=
    Lp.coeFn_compMeasurePreserving _ h'
  have e3 : (fun q => columnSlice v k σ (configPush S c f q)) =ᵐ[fermionConfigMeasure S n]
      fun q => v (k, σ, configPush S c f q) :=
    h'.quasiMeasurePreserving.ae_eq_comp (columnSlice_ae v k σ)
  refine Lp.ext ?_
  filter_upwards [columnSlice_congr e1 k σ, e2, e3] with q h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- Pulling back along a measure-preserving configuration transport keeps antisymmetry: the
transport acts in the same way on every particle, so it commutes with particle permutations. -/
theorem configPull_mem_fermionSpace {c : Phys} {f : Phys → Phys}
    (h : MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n)) {u : SpaceSpinL2 S n} (hu : u ∈ FermionSpace S n) :
    configPull S c f h u ∈ FermionSpace S n := by
  rw [mem_fermionSpace] at hu ⊢
  intro σ
  have hperm : MeasurePreserving (fun x : Fin n → Cell × Fin 2 => x ∘ σ)
      (fermionConfigMeasure S n) (fermionConfigMeasure S n) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  set u' : SpaceSpinL2 S n := configPull S c f h u with hu'
  set s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) with hs
  have hpull : ∀ᵐ x ∂fermionConfigMeasure S n, u' x = u (configPush S c f x) :=
    Lp.coeFn_compMeasurePreserving u h
  have e1 : ∀ᵐ x ∂fermionConfigMeasure S n, fermionPerm S σ u' x = u' (x ∘ σ) :=
    fermionPerm_apply_ae σ u'
  have e2 : ∀ᵐ x ∂fermionConfigMeasure S n, u' (x ∘ σ) = u (configPush S c f (x ∘ σ)) :=
    hperm.quasiMeasurePreserving.tendsto_ae.eventually hpull
  have e3' : ∀ᵐ x ∂fermionConfigMeasure S n, fermionPerm S σ u x = u (x ∘ σ) :=
    fermionPerm_apply_ae σ u
  have e3 : ∀ᵐ x ∂fermionConfigMeasure S n,
      fermionPerm S σ u (configPush S c f x) = u (configPush S c f x ∘ σ) :=
    h.quasiMeasurePreserving.tendsto_ae.eventually e3'
  have e4' : ∀ᵐ x ∂fermionConfigMeasure S n, (s • u) x = s * u x := by
    filter_upwards [Lp.coeFn_smul s u] with x hx
    rw [hx]
    rfl
  have e4 : ∀ᵐ x ∂fermionConfigMeasure S n, (s • u) (configPush S c f x) =
      s * u (configPush S c f x) :=
    h.quasiMeasurePreserving.tendsto_ae.eventually e4'
  have e5 : ∀ᵐ x ∂fermionConfigMeasure S n, (s • u') x = s * u' x := by
    filter_upwards [Lp.coeFn_smul s u'] with x hx
    rw [hx]
    rfl
  have hσ : fermionPerm S σ u = s • u := hu σ
  refine Lp.ext ?_
  filter_upwards [e1, e2, e3, e4, e5, hpull] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h5, h6]
  rw [hσ] at h3
  have hx : configPush S c f (x ∘ σ) = configPush S c f x ∘ σ := rfl
  rw [hx, ← h3, h4]

/-! ## The pair energy on the form domain -/

/-- **The pair energy is form-bounded on `H¹`.** For a periodic Green function and any smear,
`|W_ee| |u|²` is integrable and `∫ |W_ee| |u|² ≤ A Re T(u) + B ‖u‖²` for every `H¹` vector `u`
of `n` electrons. The constants depend on the cell and on `n`. -/
theorem pairEnergy_form_bound (S : Lattice) (n : ℕ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile) :
    ∃ A B : ℝ, ∀ u : SpaceSpinL2 S n, sectorMemH1 S u →
      Integrable (fun q => |pairEnergy G q| * ‖u q‖ ^ 2) (fermionConfigMeasure S n) ∧
      (∫ q, |pairEnergy G q| * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) ≤
        A * (sectorKin S u u).re + B * ‖u‖ ^ 2 := by
  have hKc : Continuous fun θ => |symmetricSmearPair S G η θ -
      shortKernelMass η.profile / S.vol| :=
    ((symmetricSmearPair_continuous S hG η).sub continuous_const).abs
  obtain ⟨θ₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hKc.continuousOn
  have hκ : ∀ θ, |symmetricSmearPair S G η θ - shortKernelMass η.profile / S.vol| ≤
      |symmetricSmearPair S G η θ₀ - shortKernelMass η.profile / S.vol| :=
    fun θ => hmax (mem_univ θ)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ,
      κ = |symmetricSmearPair S G η θ₀ - shortKernelMass η.profile / S.vol| := ⟨_, rfl⟩
  rw [← hκdef] at hκ
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = ∑ i : Fin n, ∑ _j ∈ Finset.Iio i, κ := ⟨_, rfl⟩
  have hw0 : ∀ θ, 0 ≤ positiveShort S η θ := fun θ => le_max_right _ _
  have hpt : ∀ q : Fin n → Cell × Fin 2,
      |pairEnergy (fun θ => symmetricSmearPair S G η θ + positiveShort S η θ -
        shortKernelMass η.profile / S.vol) q| ≤ c₀ + pairEnergy (positiveShort S η) q := by
    intro q
    rw [hc₀]
    unfold pairEnergy
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h1 := hκ ((q i).1 - (q j).1)
    have h2 := hw0 ((q i).1 - (q j).1)
    have h3 := abs_add_le (symmetricSmearPair S G η ((q i).1 - (q j).1) -
      shortKernelMass η.profile / S.vol) (positiveShort S η ((q i).1 - (q j).1))
    rw [abs_of_nonneg h2] at h3
    have e : symmetricSmearPair S G η ((q i).1 - (q j).1) +
        positiveShort S η ((q i).1 - (q j).1) - shortKernelMass η.profile / S.vol =
        (symmetricSmearPair S G η ((q i).1 - (q j).1) - shortKernelMass η.profile / S.vol) +
          positiveShort S η ((q i).1 - (q j).1) := by ring
    beta_reduce
    rw [e]
    linarith
  have hae : ∀ᵐ q ∂fermionConfigMeasure S n,
      |pairEnergy G q| ≤ c₀ + pairEnergy (positiveShort S η) q := by
    filter_upwards [pairEnergy_congr_ae S n (greenSplit_of_greenSmear hη hG)] with q hq
    rw [hq]
    exact hpt q
  obtain ⟨b, -, hpair⟩ := pairShort_form_real S n η hη
  refine ⟨(n : ℝ) / 2, c₀ + b, fun u hu => ?_⟩
  obtain ⟨hi, he⟩ := hpair u hu
  have hi' : Integrable (fun q => pairEnergy (positiveShort S η) q * ‖u q‖ ^ 2)
      (fermionConfigMeasure S n) := hi
  have he' : (∫ q, pairEnergy (positiveShort S η) q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) ≤
      (n : ℝ) / 2 * (sectorKin S u u).re + b * ‖u‖ ^ 2 := he
  have hρ : Integrable (fun q => ‖u q‖ ^ 2) (fermionConfigMeasure S n) := integrable_norm_sq_Lp u
  have hdom : Integrable (fun q => c₀ * ‖u q‖ ^ 2 +
      pairEnergy (positiveShort S η) q * ‖u q‖ ^ 2) (fermionConfigMeasure S n) :=
    (hρ.const_mul c₀).add hi'
  have hle : ∀ᵐ q ∂fermionConfigMeasure S n, |pairEnergy G q| * ‖u q‖ ^ 2 ≤
      c₀ * ‖u q‖ ^ 2 + pairEnergy (positiveShort S η) q * ‖u q‖ ^ 2 := by
    filter_upwards [hae] with q hq
    have h := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖u q‖)
    linarith
  have hmeas : AEStronglyMeasurable (fun q => |pairEnergy G q| * ‖u q‖ ^ 2)
      (fermionConfigMeasure S n) :=
    (aestronglyMeasurable_pairEnergy S n hG.1.aestronglyMeasurable).norm.mul
      ((Lp.aestronglyMeasurable u).norm.pow 2)
  have hint : Integrable (fun q => |pairEnergy G q| * ‖u q‖ ^ 2) (fermionConfigMeasure S n) := by
    refine hdom.mono' hmeas (hle.mono fun q hq => ?_)
    rwa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  refine ⟨hint, (integral_mono_ae hint hdom hle).trans ?_⟩
  rw [integral_add (hρ.const_mul c₀) hi', integral_const_mul, integral_norm_sq_Lp]
  linarith

end ColumnTools

/-! ## The column transport -/

section ColumnFlow

variable {S : Lattice} {n : ℕ}

/-- The time-`(-t)` configuration map of a fitting local flow undoes the time-`t` map. -/
private theorem configPush_neg {c : Phys} {R K K₂ : ℝ} {fv : Phys → Phys}
    {φ : ℝ → Phys → Phys} (hL : LocalFlow c R K K₂ fv φ) (hfit : ChartFits S R) (t : ℝ)
    (q : Fin n → Cell × Fin 2) :
    configPush S c (φ (-t)) (configPush S c (φ t) q) = q := by
  funext i
  exact Prod.ext ((cellPush_flow S c R K K₂ fv φ hL hfit t).2 (q i).1) rfl

/-- The time-`t` column transport of a fitting local flow as a measurable equivalence. -/
private def configPushEquiv {c : Phys} {R K K₂ : ℝ} {fv : Phys → Phys}
    {φ : ℝ → Phys → Phys} (hL : LocalFlow c R K K₂ fv φ) (hfit : ChartFits S R) (t : ℝ) :
    ColumnIndex n ≃ᵐ ColumnIndex n where
  toFun := columnPush S c (φ t)
  invFun := columnPush S c (φ (-t))
  left_inv p := by
    change (p.1, p.2.1, configPush S c (φ (-t)) (configPush S c (φ t) p.2.2)) = p
    rw [configPush_neg hL hfit t]
  right_inv p := by
    have h := configPush_neg (n := n) hL hfit (-t) p.2.2
    rw [neg_neg] at h
    change (p.1, p.2.1, configPush S c (φ t) (configPush S c (φ (-t)) p.2.2)) = p
    rw [h]
  measurable_toFun := (columnPush_measurePreserving S c _
    (configPush_flow_measurePreserving S c R K K₂ fv φ hL hfit t)).measurable
  measurable_invFun := (columnPush_measurePreserving S c _
    (configPush_flow_measurePreserving S c R K K₂ fv φ hL hfit (-t))).measurable

/-- **Kinetic and pair comparison for a column.** Let `v` have `H¹` slices
with summable kinetic form and local kinetic energy at most `TB` on the flow ball, and let the
pair energy grow along the time-`t` transport by at most `κ L` almost everywhere, with `L` of
expected value at most `LB` under the spectator law of `v`. Then the transported column `w` has
`H¹` slices with summable kinetic form, integrable pair energy, and its kinetic plus pair energy
exceeds that of `v` by at most `(ε + ε²/2) TB + κ LB`, `ε = exp(K|t|) - 1`. -/
theorem column_transport_localFlow {G : Cell → ℝ} (hG : IsPeriodicGreen S G) {η : NeutralSmear}
    {a : ℝ} (hη : GreenSmear a η.profile) {c : Phys} {R ρ K K₂ : ℝ} {fv : Phys → Phys}
    {φ : ℝ → Phys → Phys} (hL : LocalFlow c R K K₂ fv φ) (hRρ : R < ρ)
    (hfit : ChartFits S ρ) (t : ℝ)
    (h : MeasurePreserving (columnPush S c (φ (-t)) (n := n)) (columnMeasure S n)
      (columnMeasure S n))
    (v : ColumnSpace S n) (h1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice v k σ))
    (hK : Summable fun k =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re)
    {TB LB κ : ℝ} (hTB : 0 ≤ TB) (hLB : 0 ≤ LB) (hκ : 0 ≤ κ)
    (hTBv : columnKinetic S (torusBall S c R) v ≤ ENNReal.ofReal TB)
    {L : (Fin n → Cell × Fin 2) → ℝ}
    (hLBv : ∫⁻ q, ENNReal.ofReal (L q) ∂columnLaw S v ≤ ENNReal.ofReal LB)
    (hpt : ∀ᵐ q ∂fermionConfigMeasure S n,
      pairEnergy G (configPush S c (φ t) q) - pairEnergy G q ≤ κ * L q)
    (w : ColumnSpace S n) (hw : w = columnPull S c (φ (-t)) h v) :
    (∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice w k σ)) ∧
    (Summable fun k =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice w k σ) (columnSlice w k σ)).re) ∧
    Integrable (fun p => pairEnergy G p.2.2 * ‖w p‖ ^ 2) (columnMeasure S n) ∧
    (columnKinForm w + ∫ p, pairEnergy G p.2.2 * ‖w p‖ ^ 2 ∂columnMeasure S n) -
        (columnKinForm v + ∫ p, pairEnergy G p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n) ≤
      (distortion K t + distortion K t ^ 2 / 2) * TB + κ * LB := by
  have hfitR : ChartFits S R := chartFits_mono hfit hRρ.le
  have hmt : MeasurePreserving (configPush S c (φ (-t)) (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n) :=
    configPush_flow_measurePreserving S c R K K₂ fv φ hL hfitR (-t)
  have hmp : MeasurePreserving (configPush S c (φ t) (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n) :=
    configPush_flow_measurePreserving S c R K K₂ fv φ hL hfitR t
  have hslice : ∀ (k : ℕ) (σ : Fin 2),
      columnSlice w k σ = configPull S c (φ (-t)) hmt (columnSlice v k σ) := fun k σ => by
    rw [hw]
    exact columnSlice_columnPull hmt h v k σ
  have hkin := fun (k : ℕ) (σ : Fin 2) =>
    kinetic_transport S c R ρ K K₂ fv φ hL hRρ hfit t n hmt (columnSlice v k σ) (h1 k σ)
  -- `H¹` slices
  have hw1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice w k σ) := fun k σ => by
    rw [hslice]
    exact (hkin k σ).1
  -- the local kinetic energies of the slices
  have hsum_ne : (∑' k, ∑ σ : Fin 2,
      localKinetic S (torusBall S c R) (columnSlice v k σ)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTBv
  have hk_ne : ∀ k, (∑ σ : Fin 2,
      localKinetic S (torusBall S c R) (columnSlice v k σ)) ≠ ⊤ :=
    ne_top_of_tsum_ne_top hsum_ne
  have hkσ_ne : ∀ (k : ℕ) (σ : Fin 2),
      localKinetic S (torusBall S c R) (columnSlice v k σ) ≠ ⊤ := fun k σ =>
    ne_top_of_le_ne_top (hk_ne k) (Finset.single_le_sum
      (f := fun σ : Fin 2 => localKinetic S (torusBall S c R) (columnSlice v k σ))
      (fun _ _ => zero_le) (Finset.mem_univ σ))
  have hT_eq : ∀ k, (∑ σ : Fin 2,
      (localKinetic S (torusBall S c R) (columnSlice v k σ)).toReal) =
      (∑ σ : Fin 2, localKinetic S (torusBall S c R) (columnSlice v k σ)).toReal :=
    fun k => (ENNReal.toReal_sum fun σ _ => hkσ_ne k σ).symm
  have hTs : Summable fun k => ∑ σ : Fin 2,
      (localKinetic S (torusBall S c R) (columnSlice v k σ)).toReal := by
    simp_rw [hT_eq]
    exact ENNReal.summable_toReal hsum_ne
  have hTle : (∑' k, ∑ σ : Fin 2,
      (localKinetic S (torusBall S c R) (columnSlice v k σ)).toReal) ≤ TB := by
    rw [tsum_congr hT_eq, ← ENNReal.tsum_toReal_eq hk_ne]
    exact ENNReal.toReal_le_of_le_ofReal hTB hTBv
  -- the kinetic comparison, summed
  have hε0 : 0 ≤ distortion K t := by
    unfold distortion
    linarith [Real.one_le_exp (mul_nonneg hL.isField.nonneg (abs_nonneg t))]
  have hε'0 : 0 ≤ distortion K t + distortion K t ^ 2 / 2 := by positivity
  have hA_le : ∀ k, (∑ σ : Fin 2, (sectorKin S (columnSlice w k σ) (columnSlice w k σ)).re) ≤
      (∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re) +
        (distortion K t + distortion K t ^ 2 / 2) * ∑ σ : Fin 2,
          (localKinetic S (torusBall S c R) (columnSlice v k σ)).toReal := by
    intro k
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [hslice]
    linarith [(hkin k σ).2]
  have hA0 : ∀ k, 0 ≤ ∑ σ : Fin 2, (sectorKin S (columnSlice w k σ) (columnSlice w k σ)).re :=
    fun k => Finset.sum_nonneg fun σ _ => (sectorKin_self_nonneg S _).2
  have hBs := hK.add (hTs.mul_left (distortion K t + distortion K t ^ 2 / 2))
  have hAs : Summable fun k =>
      ∑ σ : Fin 2, (sectorKin S (columnSlice w k σ) (columnSlice w k σ)).re :=
    Summable.of_nonneg_of_le hA0 hA_le hBs
  have hkinle : columnKinForm w ≤
      columnKinForm v + (distortion K t + distortion K t ^ 2 / 2) * TB := by
    have e1 : columnKinForm w ≤ ∑' k, ((∑ σ : Fin 2,
        (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re) +
        (distortion K t + distortion K t ^ 2 / 2) * ∑ σ : Fin 2,
          (localKinetic S (torusBall S c R) (columnSlice v k σ)).toReal) :=
      hAs.tsum_le_tsum hA_le hBs
    rw [hK.tsum_add (hTs.mul_left _), tsum_mul_left] at e1
    have e2 := mul_le_mul_of_nonneg_left hTle hε'0
    unfold columnKinForm at e1 ⊢
    linarith
  -- the pair energy is integrable against both columns
  obtain ⟨A₀, B₀, hpf⟩ := pairEnergy_form_bound S n hG hη
  have hPm := aestronglyMeasurable_pairEnergy S n hG.1.aestronglyMeasurable
  have hPv : Integrable (fun p : ColumnIndex n => pairEnergy G p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure S n) :=
    (column_absWeight_form_bound hPm hpf h1 hK).1.mono'
      ((aestronglyMeasurable_spectatorWeight hPm).mul ((Lp.aestronglyMeasurable v).norm.pow 2))
      (ae_of_all _ fun p => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v p‖)])
  have hPw : Integrable (fun p : ColumnIndex n => pairEnergy G p.2.2 * ‖w p‖ ^ 2)
      (columnMeasure S n) :=
    (column_absWeight_form_bound hPm hpf hw1 hAs).1.mono'
      ((aestronglyMeasurable_spectatorWeight hPm).mul ((Lp.aestronglyMeasurable w).norm.pow 2))
      (ae_of_all _ fun p => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖w p‖)])
  -- change of variables along the column transport
  let e : ColumnIndex n ≃ᵐ ColumnIndex n := configPushEquiv hL hfitR t
  have emp : MeasurePreserving e (columnMeasure S n) (columnMeasure S n) :=
    columnPush_measurePreserving S c _ hmp
  have hpull : ⇑w =ᵐ[columnMeasure S n] fun p => v (columnPush S c (φ (-t)) p) := by
    rw [hw]
    exact Lp.coeFn_compMeasurePreserving v h
  let F : ColumnIndex n → ℝ := fun p =>
    pairEnergy G p.2.2 * ‖v (columnPush S c (φ (-t)) p)‖ ^ 2
  have hFw : (fun p : ColumnIndex n => pairEnergy G p.2.2 * ‖w p‖ ^ 2) =ᵐ[columnMeasure S n] F :=
    hpull.mono fun p hp => by
      change pairEnergy G p.2.2 * ‖w p‖ ^ 2 = pairEnergy G p.2.2 *
        ‖v (columnPush S c (φ (-t)) p)‖ ^ 2
      rw [hp]
  have hFe : ∀ p, F (e p) = pairEnergy G (configPush S c (φ t) p.2.2) * ‖v p‖ ^ 2 := by
    intro p
    have hinv : columnPush S c (φ (-t)) (e p) = p := e.left_inv p
    change pairEnergy G (e p).2.2 * ‖v (columnPush S c (φ (-t)) (e p))‖ ^ 2 = _
    rw [hinv]
    rfl
  have hpush : Integrable (fun p : ColumnIndex n =>
      pairEnergy G (configPush S c (φ t) p.2.2) * ‖v p‖ ^ 2) (columnMeasure S n) := by
    have hF : Integrable F (columnMeasure S n) := (integrable_congr hFw).1 hPw
    have hFc := (emp.integrable_comp_emb e.measurableEmbedding).2 hF
    exact hFc.congr (ae_of_all _ fun p => hFe p)
  have hPeq : ∫ p, pairEnergy G p.2.2 * ‖w p‖ ^ 2 ∂columnMeasure S n =
      ∫ p, pairEnergy G (configPush S c (φ t) p.2.2) * ‖v p‖ ^ 2 ∂columnMeasure S n := by
    rw [integral_congr_ae hFw, ← emp.integral_comp' F]
    exact integral_congr_ae (ae_of_all _ fun p => hFe p)
  -- the pair comparison, integrated against `|v|²`
  have hgm : AEStronglyMeasurable
      (fun q => pairEnergy G (configPush S c (φ t) q) - pairEnergy G q)
      (fermionConfigMeasure S n) :=
    (hPm.comp_measurePreserving hmp).sub hPm
  have hgint : Integrable (fun p : ColumnIndex n =>
      (pairEnergy G (configPush S c (φ t) p.2.2) - pairEnergy G p.2.2) * ‖v p‖ ^ 2)
      (columnMeasure S n) :=
    (hpush.sub hPv).congr (ae_of_all _ fun p => by
      change pairEnergy G (configPush S c (φ t) p.2.2) * ‖v p‖ ^ 2 -
        pairEnergy G p.2.2 * ‖v p‖ ^ 2 = _
      ring)
  have hpair := integral_column_le_of_ae_le hgm hgint hκ hLB hpt hLBv
  have hdiff : (∫ p, pairEnergy G p.2.2 * ‖w p‖ ^ 2 ∂columnMeasure S n) -
      ∫ p, pairEnergy G p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n =
      ∫ p, (pairEnergy G (configPush S c (φ t) p.2.2) - pairEnergy G p.2.2) * ‖v p‖ ^ 2
        ∂columnMeasure S n := by
    rw [hPeq, ← integral_sub hpush hPv]
    exact integral_congr_ae (ae_of_all _ fun p => by
      change pairEnergy G (configPush S c (φ t) p.2.2) * ‖v p‖ ^ 2 -
        pairEnergy G p.2.2 * ‖v p‖ ^ 2 = _
      ring)
  refine ⟨hw1, hAs, hPw, ?_⟩
  linarith

end ColumnFlow

end Transport

end ThermalCrystals.Ground
