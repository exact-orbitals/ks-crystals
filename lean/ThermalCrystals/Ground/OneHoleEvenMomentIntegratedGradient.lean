module

public import ThermalCrystals.Ground.OneHoleEvenMomentGradient
public import ThermalCrystals.Ground.OneHoleEvenMomentGradientBound
public import ThermalCrystals.Ground.OneHoleEvenMomentSignedSum

/-! # The summed localization loss against an occupied density -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting SmoothMultiplier OneHoleOccupiedField SpectatorSymbol Transport

/-- Fixed-cell Bochner integrability of the squared configuration gradient. -/
private theorem evenMoment_density_continuous {S : Lattice} {N : ℕ} (ψ : SpaceSpinL2 S N)
    {f : SectorConfig N → ℝ} (hf : Continuous f) :
    Integrable (fun q => f q * ‖ψ q‖^2) (fermionConfigMeasure S N) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_norm_sq_Lp ψ).bdd_mul hf.aestronglyMeasurable
    (ae_of_all _ fun q => hB q (mem_univ q))

private theorem evenMoment_density_count {S : Lattice} {N : ℕ} (ψ : SpaceSpinL2 S N)
    {U : Set Cell} (hU : MeasurableSet U) {f : SectorConfig N → ℝ} (hf : Continuous f) :
    Integrable (fun q => (1 + electronCount U q)^2 * (f q * ‖ψ q‖^2))
      (fermionConfigMeasure S N) := by
  have hm := ((measurable_electronCount (N := N) hU).const_add 1).pow_const 2
  refine (evenMoment_density_continuous ψ hf).bdd_mul (c := (1 + (N : ℝ))^2)
    hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (countWeight_bounds U q).2

/-- Sum the localization norm losses over both signs and all selected and differentiated particle
coordinates. -/
theorem evenMoment_integrated_all_particle_grad (pwr : ℕ) {S : Lattice} {N : ℕ}
    {χ : Cell → ℝ} {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (U : Set Cell) (hU : MeasurableSet U)
    (B : ℝ) (hB : 0 ≤ B)
    (hcut : ∀ θ : Cell, χ θ ^ 2 ≤ U.indicator (fun _ => (1 : ℝ)) θ)
    (hgrad : ∀ x : Phys, (∑ j : Fin 3, (fderiv ℝ (fun z => χ (greenProjection S z)) x
        (EuclideanSpace.single j (1 : ℝ)))^2) ≤
      B * U.indicator (fun _ => (1 : ℝ)) (greenProjection S x))
    (ψ : SpaceSpinL2 S N) :
    let μ := fermionConfigMeasure S N;
    let m := fun q : SectorConfig N => 1 + electronCount U q;
    let F := fun q : SectorConfig N => Y (fun k => (q k).1);
    let D := fun q : SectorConfig N => ∑ k, ∑ j : Fin 3, ((first hY).d k j q)^2;
    let g := fun (i k : Fin N) (j : Fin 3) σ => (evenMomentMultiplierFirst pwr hχ hY i σ).d k j;
    (∑ i, ∑ k, ∑ j, (‖mult S (g i k j 1) ψ‖^2 + ‖mult S (g i k j (-1)) ψ‖^2)) ≤
      ∫ q, (m q)^2 * (((8*B) * |F q|^(2*pwr+3) + (2*((pwr : ℝ)+3/2)^2) * D q * |F q|^(2*pwr+1)) * ‖ψ q‖^2) ∂μ := by
  classical
  intro μ m F D g
  let H (i k : Fin N) (j : Fin 3) (q : SectorConfig N) :=
    (g i k j 1 q)^2 + (g i k j (-1) q)^2
  have hc (i k : Fin N) (j : Fin 3) : Continuous (H i k j) :=
    ((g i k j 1).continuous.pow 2).add ((g i k j (-1)).continuous.pow 2)
  have hf (i k : Fin N) (j : Fin 3) :
      ‖mult S (g i k j 1) ψ‖^2 + ‖mult S (g i k j (-1)) ψ‖^2 =
      ∫ q, H i k j q * ‖ψ q‖^2 ∂μ := by
    have hi (s : ℝ) : Integrable (fun q => (g i k j s q)^2 * ‖ψ q‖^2) μ :=
      evenMoment_density_continuous ψ (show Continuous (fun q => (g i k j s q)^2) from
        (g i k j s).continuous.pow 2)
    rw [norm_sq_mult, norm_sq_mult, ← integral_add (hi 1) (hi (-1))]
    simp only [H, add_mul]
  have hleft : Continuous (fun q => ∑ k, ∑ j, ∑ i, H i k j q) :=
    continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun i _ => hc i k j
  have hright : Continuous (fun q => (8*B) * |F q|^(2*pwr+3) + (2*((pwr : ℝ)+3/2)^2) * D q * |F q|^(2*pwr+1)) := by
    have hf' : Continuous F := (rep S Y hY).continuous
    have hd : Continuous D := continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun j _ => ((first hY).d k j).continuous.pow 2
    exact (continuous_const.mul (hf'.abs.pow (2*pwr+3))).add ((continuous_const.mul hd).mul (hf'.abs.pow (2*pwr+1)))
  simp_rw [hf]
  have hI (i k : Fin N) (j : Fin 3) :
      Integrable (fun q => H i k j q * ‖ψ q‖^2) μ := evenMoment_density_continuous ψ (hc i k j)
  have horder :
      (∑ i, ∑ k, ∑ j, ∫ q, H i k j q * ‖ψ q‖^2 ∂μ) =
        ∑ k, ∑ j, ∑ i, ∫ q, H i k j q * ‖ψ q‖^2 ∂μ := by
    calc
      _ = (∑ k, ∑ i, ∑ j, ∫ q, H i k j q * ‖ψ q‖^2 ∂μ) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hsum :
      (∫ q, (∑ k, ∑ j, ∑ i, H i k j q) * ‖ψ q‖^2 ∂μ) =
        ∑ k, ∑ j, ∑ i, ∫ q, H i k j q * ‖ψ q‖^2 ∂μ := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun i _ => hI i k j)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hI i k j))]
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun i _ => hI i k j)
  rw [horder, ← hsum]
  refine integral_mono (evenMoment_density_continuous ψ hleft) (evenMoment_density_count ψ hU hright) fun q => ?_
  have h := evenMoment_multiplier_grad_sq_count pwr hχ hY U B hB hcut hgrad q
  change (∑ k, ∑ j, ∑ i, H i k j q) ≤ (8*B) * (m q)^2 * |F q|^(2*pwr+3) +
    (2*((pwr : ℝ)+3/2)^2) * (m q)^2 * D q * |F q|^(2*pwr+1) at h
  calc
    _ ≤ ((8*B) * (m q)^2 * |F q|^(2*pwr+3) + (2*((pwr : ℝ)+3/2)^2) * (m q)^2 * D q * |F q|^(2*pwr+1)) *
        ‖ψ q‖^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

/-- The sums of the Hardy mass terms and of the count terms are bounded by the fourth power of the
enlarged count times the cubic field power. -/
theorem evenMoment_integrated_all_cutoff_mass (pwr : ℕ) {S : Lattice} {N : ℕ}
    {χ : Cell → ℝ} {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (U : Set Cell) (hU : MeasurableSet U)
    (hcut : ∀ θ : Cell, χ θ ^ 2 ≤ U.indicator (fun _ => (1 : ℝ)) θ)
    (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) (ψ : SpaceSpinL2 S N) :
    let μ := fermionConfigMeasure S N;
    let m := fun q : SectorConfig N => 1 + electronCount U q;
    let F := fun q : SectorConfig N => Y (fun k => (q k).1);
    let w := fun i σ => mult S (evenMomentMultiplier pwr hχ hY i σ) ψ;
    let price := fun v : SpaceSpinL2 S N => C * ‖v‖^2 + K * ∫ q, (m q)^2 * ‖v q‖^2 ∂μ;
    (∑ i, (price (w i 1) + price (w i (-1)))) ≤
      ∫ q, (m q)^2 * (((C+K) * (m q)^2 * |F q|^(2*pwr+3)) * ‖ψ q‖^2) ∂μ := by
  classical
  intro μ m F w price
  let W (i : Fin N) (s : ℝ) (q : SectorConfig N) := (evenMomentMultiplier pwr hχ hY i s q)^2
  let T (i : Fin N) (s : ℝ) (q : SectorConfig N) := W i s q * ‖ψ q‖^2
  let M (q : SectorConfig N) := (m q)^2
  let H (q : SectorConfig N) := C + K * M q
  have hc (i : Fin N) (s : ℝ) : Continuous (W i s) :=
    (evenMomentMultiplier pwr hχ hY i s).continuous.pow 2
  have hI (i : Fin N) (s : ℝ) : Integrable (T i s) μ := evenMoment_density_continuous ψ (hc i s)
  have hMI (i : Fin N) (s : ℝ) : Integrable (fun q => M q * T i s q) μ :=
    evenMoment_density_count ψ hU (hc i s)
  have hPriceI (i : Fin N) (s : ℝ) : Integrable (fun q => H q * T i s q) μ := by
    rw [show (fun q => H q * T i s q) =
        (fun q => C * T i s q) + (fun q => K * (M q * T i s q)) by
      funext q
      simp only [H, add_mul, mul_assoc, Pi.add_apply]]
    exact ((hI i s).const_mul C).add ((hMI i s).const_mul K)
  have hprice (i : Fin N) (s : ℝ) : price (w i s) = ∫ q, H q * T i s q ∂μ := by
    change C * ‖mult S (evenMomentMultiplier pwr hχ hY i s) ψ‖^2 +
      K * (∫ q, M q * ‖mult S (evenMomentMultiplier pwr hχ hY i s) ψ q‖^2 ∂μ) = _
    have hread : (∫ q, M q * ‖mult S (evenMomentMultiplier pwr hχ hY i s) ψ q‖^2 ∂μ) =
        ∫ q, M q * T i s q ∂μ := by
      apply integral_congr_ae
      filter_upwards [mult_ae S (evenMomentMultiplier pwr hχ hY i s) ψ] with q hq
      rw [hq, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [norm_sq_mult, hread]
    change C * (∫ q, T i s q ∂μ) + K * (∫ q, M q * T i s q ∂μ) = _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hI i s).const_mul C) ((hMI i s).const_mul K)]
    simp only [H, add_mul, mul_assoc]
  have hmass (q : SectorConfig N) : (∑ i, (W i 1 q + W i (-1) q)) ≤ M q * |F q|^(2*pwr+3) := by
    let A := ∑ i, χ (q i).1 ^ 2
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hAq : A ≤ electronCount U q := by
      rw [electronCount_eq_sum]
      exact Finset.sum_le_sum fun i _ => hcut (q i).1
    have hAm : 1 + A ≤ m q := add_le_add le_rfl hAq
    have hAm' : A ≤ m q := le_trans (by linarith) hAm
    have hm : 0 ≤ m q := le_trans (by positivity : 0 ≤ 1 + A) hAm
    have HE : (∑ i, (W i 1 q + W i (-1) q)) = A*(1+A)*|F q|^(2*pwr+3) :=
      evenMoment_signed_multiplier_mass_sq pwr hχ hY q
    rw [HE]
    change _ ≤ (m q)^2 * |F q|^(2*pwr+3)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hAm' hAm (by positivity) hm) (by positivity)
  have hright : Integrable (fun q => M q * (((C+K) * M q * |F q|^(2*pwr+3)) * ‖ψ q‖^2)) μ := by
    have hfc : Continuous F := (rep S Y hY).continuous
    have h : Integrable (fun q => M q * (((C+K) * |F q|^(2*pwr+3)) * ‖ψ q‖^2)) μ :=
      evenMoment_density_count ψ hU (continuous_const.mul (hfc.abs.pow (2*pwr+3)))
    have hm := ((measurable_electronCount (N := N) hU).const_add 1).pow_const 2
    have h' := h.bdd_mul (c := (1 + (N : ℝ))^2) hm.aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (countWeight_bounds U q).2)
    refine h'.congr (ae_of_all _ fun q => ?_)
    change M q * (M q * (((C+K) * |F q|^(2*pwr+3)) * ‖ψ q‖^2)) = _
    ring
  let L (i : Fin N) (q : SectorConfig N) := H q * T i 1 q + H q * T i (-1) q
  have hL (i : Fin N) : Integrable (L i) μ := (hPriceI i 1).add (hPriceI i (-1))
  calc
    _ = ∑ i, ∫ q, L i q ∂μ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hprice, hprice]
      exact (integral_add (hPriceI i 1) (hPriceI i (-1))).symm
    _ = ∫ q, ∑ i, L i q ∂μ := (integral_finsetSum _ (fun i _ => hL i)).symm
    _ ≤ _ := by
      refine integral_mono (integrable_finsetSum _ fun i _ => hL i) hright fun q => ?_
      have he (i : Fin N) : L i q = H q * (W i 1 q + W i (-1) q) * ‖ψ q‖^2 := by
        dsimp only [L, T]
        ring
      have hM : 1 ≤ M q := one_le_pow₀ (by
        change 1 ≤ 1 + electronCount U q
        linarith [electronCount_nonneg U q])
      have hH : H q ≤ (C+K) * M q := by
        dsimp only [H]
        nlinarith [mul_le_mul_of_nonneg_left hM hC]
      have hH0 : 0 ≤ H q := by dsimp only [H, M]; positivity
      have hmul := mul_le_mul hH (hmass q) (Finset.sum_nonneg (by
        intro i _
        dsimp only [W]
        positivity)) (show 0 ≤ (C+K) * M q by dsimp only [M]; positivity)
      simp only [he, ← Finset.sum_mul, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖ψ q‖)).trans_eq (by ring)

/-- The componentwise occupied-level estimate for the sum of the terms of both signs over the
selected particle labels. -/
theorem evenMoment_occupied_component_ims (pwr : ℕ) {S : Lattice} {N : ℕ}
    {χ : Cell → ℝ} {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (U : Set Cell) (hU : MeasurableSet U)
    (a B C K : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcut : ∀ θ : Cell, χ θ ^ 2 ≤ U.indicator (fun _ => (1 : ℝ)) θ)
    (hgrad : ∀ x : Phys, (∑ j : Fin 3, (fderiv ℝ (fun z => χ (greenProjection S z)) x
        (EuclideanSpace.single j (1 : ℝ)))^2) ≤
      B * U.indicator (fun _ => (1 : ℝ)) (greenProjection S x))
    (ψ : SpaceSpinL2 S N) :
    let μ := fermionConfigMeasure S N;
    let m := fun q : SectorConfig N => 1 + electronCount U q;
    let F := fun q : SectorConfig N => Y (fun k => (q k).1);
    let A := fun q : SectorConfig N => ∑ j, χ (q j).1 ^ 2;
    let D := fun q : SectorConfig N => ∑ k, ∑ j : Fin 3, ((first hY).d k j q)^2;
    let w := fun i σ => mult S (evenMomentMultiplier pwr hχ hY i σ) ψ;
    let G := fun i σ => ∑ k, ∑ j, ‖mult S ((evenMomentMultiplierFirst pwr hχ hY i σ).d k j) ψ‖^2;
    let P := fun v : SpaceSpinL2 S N => C * ‖v‖^2 + K * ∫ q, (m q)^2 * ‖v q‖^2 ∂μ;
    (∀ i (s : ℝ), s = 1 ∨ s = -1 →
      a * (∫ q, s * F q * ‖w i s q‖^2 ∂μ) ≤ (1/2 : ℝ) * G i s + P (w i s)) →
    a * (∫ q, A q * (1 + A q) * F q^(2*pwr+4) * ‖ψ q‖^2 ∂μ) ≤
      (1/2 : ℝ) * (∫ q, (m q)^2 *
        (((8*B) * |F q|^(2*pwr+3) + (2*((pwr : ℝ)+3/2)^2) * D q * |F q|^(2*pwr+1)) * ‖ψ q‖^2) ∂μ) +
      ∫ q, (m q)^2 * (((C+K) * (m q)^2 * |F q|^(2*pwr+3)) * ‖ψ q‖^2) ∂μ := by
  intro μ m F A D w G P hslot
  let Z (i : Fin N) (s : ℝ) := ∫ q, s * F q * ‖w i s q‖^2 ∂μ
  have hleft : (∑ i, (Z i 1 + Z i (-1))) =
      ∫ q, A q * (1 + A q) * F q^(2*pwr+4) * ‖ψ q‖^2 ∂μ := by
    simpa only [Z, one_mul, neg_one_mul] using evenMoment_occupied_signed_sum pwr hχ hY ψ
  have hsum (i : Fin N) :
      a * (Z i 1 + Z i (-1)) ≤ (1/2 : ℝ) * (G i 1 + G i (-1)) +
        (P (w i 1) + P (w i (-1))) := by
    have h₁ := hslot i 1 (Or.inl rfl)
    have h₂ := hslot i (-1) (Or.inr rfl)
    change a * Z i 1 ≤ _ at h₁
    change a * Z i (-1) ≤ _ at h₂
    linarith only [h₁, h₂]
  have hgrad' := evenMoment_integrated_all_particle_grad pwr hχ hY U hU B hB hcut hgrad ψ
  have hmass := evenMoment_integrated_all_cutoff_mass pwr hχ hY U hU hcut C K hC hK ψ
  change (∑ i, (P (w i 1) + P (w i (-1)))) ≤ _ at hmass
  have he (i : Fin N) :
      G i 1 + G i (-1) = ∑ k, ∑ j,
        (‖mult S ((evenMomentMultiplierFirst pwr hχ hY i 1).d k j) ψ‖^2 +
         ‖mult S ((evenMomentMultiplierFirst pwr hχ hY i (-1)).d k j) ψ‖^2) := by
    simp only [G, Finset.sum_add_distrib]
  calc
    _ = ∑ i, a * (Z i 1 + Z i (-1)) := by rw [← hleft, Finset.mul_sum]
    _ ≤ ∑ i, ((1/2 : ℝ) * (G i 1 + G i (-1)) + (P (w i 1) + P (w i (-1)))) :=
      Finset.sum_le_sum fun i _ => hsum i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [he]
      exact add_le_add (mul_le_mul_of_nonneg_left hgrad' (show (0 : ℝ) ≤ 1/2 by norm_num)) hmass

private theorem evenMoment_count_price_mono {S : Lattice} {N : ℕ} {U V : Set Cell}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (v : SpaceSpinL2 S N) :
    (∫ q, (1+electronCount U q)^2 * ‖v q‖^2 ∂fermionConfigMeasure S N) ≤
      ∫ q, (1+electronCount V q)^2 * ‖v q‖^2 ∂fermionConfigMeasure S N := by
  have hI {W : Set Cell} (hW : MeasurableSet W) :
      Integrable (fun q => (1+electronCount W q)^2 * ‖v q‖^2) (fermionConfigMeasure S N) := by
    have hm := ((measurable_electronCount (N := N) hW).const_add 1).pow_const 2
    refine (integrable_norm_sq_Lp v).bdd_mul (c := (1 + (N : ℝ))^2)
      hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (countWeight_bounds W q).2
  refine integral_mono (hI hU) (hI hV) fun q => ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) (sq_nonneg _)
  · exact add_nonneg zero_le_one (electronCount_nonneg U q)
  · exact add_le_add le_rfl (electronCount_mono hUV q)

/-- The occupied-level estimate for the electronic field component, using its two opposite
directions. -/
theorem evenMoment_occupied_electron_component_ims (pwr : ℕ) {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {b : ℝ} (hη : GreenSmear b η.profile) (t : ℝ) (ht : 0 < t) :
    ∃ a > (0 : ℝ), ∃ R ≥ t, ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (k : ℕ), E.weight k ≠ 0 →
      ∀ (z u : Phys), ‖u‖ ≤ 1 →
      let S := Λ.supercell l hl;
      let N := M.q * l^3;
      let U := torusBall S z R;
      ∀ (χ : Cell → ℝ) (Y : (Fin N → Cell) → ℝ)
      (_hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
      (hY : ContDiff ℝ 1 (lift S Y)),
      (∀ q : Fin N → Cell, ∀ τ : Equiv.Perm (Fin N), Y (q ∘ τ) = Y q) →
      (∀ q : SectorConfig N,
        ⟪neutralField S E.cell.green η (List.ofFn fun j => ((-1 : ℝ), (q j).1))
          (greenProjection S z), u⟫_ℝ = Y (fun j => (q j).1)) →
      ChartFits S t →
      ∀ ε > (0 : ℝ),
      (∀ θ ∉ torusBall S z t, χ θ = 0) →
      (∃ O : Set Phys, IsOpen O ∧
        (∀ y : Phys, t ≤ ‖y-z‖ → ‖y-z‖ ≤ t+ε → y ∈ O) ∧
        (∀ y ∈ O, χ (greenProjection S y) = 0)) →
      ∀ B ≥ (0 : ℝ),
      (∀ θ : Cell, χ θ ^ 2 ≤ U.indicator (fun _ => (1 : ℝ)) θ) →
      (∀ x : Phys, (∑ j : Fin 3, (fderiv ℝ (fun z => χ (greenProjection S z)) x
        (EuclideanSpace.single j (1 : ℝ)))^2) ≤
        B * U.indicator (fun _ => (1 : ℝ)) (greenProjection S x)) →
      let μ := fermionConfigMeasure S N;
      let ψ := E.cell.ψ k;
      let m := fun q : SectorConfig N => 1 + electronCount U q;
      let F := fun q : SectorConfig N => Y (fun k => (q k).1);
      let A := fun q : SectorConfig N => ∑ j, χ (q j).1 ^ 2;
      let D := fun q : SectorConfig N => ∑ k, ∑ j : Fin 3, ((first hY).d k j q)^2;
      a * (∫ q, A q * (1 + A q) * F q^(2*pwr+4) * ‖ψ q‖^2 ∂μ) ≤
        (1/2 : ℝ) * (∫ q, (m q)^2 *
          (((8*B) * |F q|^(2*pwr+3) + (2*((pwr : ℝ)+3/2)^2) * D q * |F q|^(2*pwr+1)) * ‖ψ q‖^2) ∂μ) +
        ∫ q, (m q)^2 * (((C+K) * (m q)^2 * |F q|^(2*pwr+3)) * ‖ψ q‖^2) ∂μ := by
  obtain ⟨a, ha, R, L₀, K, hK, C, hC, hrow⟩ := evenMoment_relabelled_signed_ims pwr M η hη t ht
  refine ⟨a, ha, max R t, le_max_right R t, L₀, K, hK, C, hC, ?_⟩
  intro l hl hL E k hk z u hu S N U χ Y hχ hY hperm hread hfit ε hε hout hshell
    B hB hcut hgrad μ ψ m F A D
  refine evenMoment_occupied_component_ims pwr hχ hY U (measurableSet_radialCoreBall S z (max R t))
    a B C K hB hC hK hcut hgrad ψ (fun i s hs => ?_)
  let V := torusBall S z R
  have hVU : V ⊆ U := LocalEnergy.torusBall_mono S (by
    rw [dist_self, add_zero]
    exact le_max_left R t)
  have hpay := mul_le_mul_of_nonneg_left
    (evenMoment_count_price_mono (measurableSet_radialCoreBall S z R)
      (measurableSet_radialCoreBall S z (max R t)) hVU
      (mult S (evenMomentMultiplier pwr hχ hY i s) ψ)) hK
  have hsgn (d : Phys) (hd : ‖d‖ ≤ 1)
      (hread' : ∀ q : SectorConfig N,
        ⟪neutralField S E.cell.green η (List.ofFn fun j => ((-1 : ℝ), (q j).1))
          (greenProjection S z), d⟫_ℝ = s * Y (fun j => (q j).1)) :
      a * (∫ q, (s * F q) * ‖mult S (evenMomentMultiplier pwr hχ hY i s) ψ q‖^2 ∂μ) ≤
        (1/2 : ℝ) * (∑ k, ∑ j, ‖mult S ((evenMomentMultiplierFirst pwr hχ hY i s).d k j) ψ‖^2) +
        (C * ‖mult S (evenMomentMultiplier pwr hχ hY i s) ψ‖^2 +
          K * ∫ q, (m q)^2 * ‖mult S (evenMomentMultiplier pwr hχ hY i s) ψ q‖^2 ∂μ) := by
    have H := hrow l hl hL E k hk z d hd i s χ Y hχ hY hperm hread' hfit ε hε hout hshell
    exact H.trans (by
      rw [add_assoc]
      exact add_le_add le_rfl (add_le_add le_rfl hpay))
  rcases hs with rfl | rfl
  · exact hsgn u hu (fun q => by simpa only [one_mul] using hread q)
  · exact hsgn (-u) (by simpa only [norm_neg] using hu)
      (fun q => by rw [inner_neg_right, hread, neg_one_mul])

end ThermalCrystals.Ground
