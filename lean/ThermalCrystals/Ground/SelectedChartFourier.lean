module

public import ThermalCrystals.Ground.OneHoleNuclearOccupation
public import ThermalCrystals.Ground.SelectedChartSum
public import ThermalCrystals.TaggedHessianCutoff
public import ThermalCrystals.L2Norm

/-! # Fourier coefficients of a selected column on a chart

The Fourier coefficients in the selected coordinate are compared with the coefficients of the
whole vector. A weight that depends only on the other spectators commutes with the Fourier
transform in the selected coordinate. The weighted mean inequality then bounds the norm of
order `7 / 4` by second derivatives divided by the count and by a moment of the count.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator Transport SmoothMultiplier ForceBalance RadialCountCutoff
  FieldWeightedJets

variable {S : Lattice} {n m : ℕ}

private theorem insertMode_adjoint_coeff (w : SpaceSpinL2 S (m + 1))
    (s : Fin 2) (i : Fin 3 → ℤ) (b : SectorSpin m × SectorFreq m) :
    sectorCoeff S ((insertMode S m (planeWaveMode S s i)).adjoint w) b.1 b.2 =
      sectorCoeff S w (Fin.cons s b.1) (Fin.cons i b.2) := by
  rw [sectorCoeff, ContinuousLinearMap.adjoint_inner_right, sectorCoeff,
    sectorMode_eq_insert_planeWave S (Fin.cons s b.1) (Fin.cons i b.2)]
  rfl

private theorem annihilatorSquare_nonneg (S : Lattice) (f : OneMode S) (w : SpaceSpinL2 S n) :
    0 ≤ annihilatorSquare S f w := by
  cases n
  · exact le_rfl
  · unfold annihilatorSquare
    positivity

private theorem rpow_seven_quarters_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    a ^ (7 / 4 : ℝ) ≤ 7 / 8 * (a ^ 2 * t⁻¹) + 1 / 8 * t ^ 7 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 7 / 8)
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by positivity : 0 ≤ a ^ 2 * t⁻¹)
    (by positivity : 0 ≤ t ^ 7) (by norm_num)
  refine (le_of_eq ?_).trans h
  rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow ht.le, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_mul ht.le, mul_assoc]
  norm_num
  rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne', mul_one]

/-- The occupations of the cutoff plane waves are sums of squared coefficients of the vector
multiplied by the cutoff of the first spectator. -/
theorem sum_occupation_le (hn : n = m + 1) (θ : C(Cell, ℝ)) {W : (Fin 3 → ℤ) → ℝ}
    (w : SpaceSpinL2 S n) {C : ℝ}
    (h : ∀ T : Finset (SectorSpin n × SectorFreq n), n * ∑ a ∈ T, W (a.2 (tagIndex hn)) *
      ‖sectorCoeff S (mult S (tagCut (tagIndex hn) θ) w) a.1 a.2‖ ^ 2 ≤ C)
    (I : Finset (Fin 3 → ℤ)) :
    ∑ i ∈ I, W i * ∑ s : Fin 2, annihilatorSquare S (cutoffPlaneWave S θ s i) w ≤ C := by
  classical
  subst hn
  let v := mult S (tagCut 0 θ) w
  let e (p : (Fin 2 × (Fin 3 → ℤ)) × (SectorSpin m × SectorFreq m)) :
      SectorSpin (m + 1) × SectorFreq (m + 1) := (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2 p.2.2)
  have he : Function.Injective e := fun p q h => by
    have h₁ : (Fin.cons p.1.1 p.2.1 : SectorSpin (m + 1)) = Fin.cons q.1.1 q.2.1 :=
      congrArg Prod.fst h
    have h₂ : (Fin.cons p.1.2 p.2.2 : SectorFreq (m + 1)) = Fin.cons q.1.2 q.2.2 :=
      congrArg Prod.snd h
    exact Prod.ext (Prod.ext (Fin.cons_injective2 h₁).1 (Fin.cons_injective2 h₂).1)
      (Prod.ext (Fin.cons_injective2 h₁).2 (Fin.cons_injective2 h₂).2)
  let f (a : SectorSpin (m + 1) × SectorFreq (m + 1)) : ℝ :=
    W (a.2 0) * ‖sectorCoeff S v a.1 a.2‖ ^ 2
  have occ (s : Fin 2) (i : Fin 3 → ℤ) : HasSum (fun b => ((m + 1 : ℕ) : ℝ) * f (e ((s, i), b)))
      (W i * annihilatorSquare S (cutoffPlaneWave S θ s i) w) := by
    have h := (hasSum_norm_sectorCoeff_sq _ ((insertMode S m (planeWaveMode S s i)).adjoint v)).mul_left
      (W i * ((m + 1 : ℕ) : ℝ))
    rw [← remove_cutoff S θ s i w, mul_assoc] at h
    have : annihilatorSquare S (cutoffPlaneWave S θ s i) w = ((m + 1 : ℕ) : ℝ) *
        ‖(insertMode S m (cutoffPlaneWave S θ s i)).adjoint w‖ ^ 2 := by
      rw [annihilatorSquare]
      push_cast
      rfl
    rw [this]
    refine h.congr_fun fun b => ?_
    rw [remove_cutoff, insertMode_adjoint_coeff]
    simp only [f, e, Fin.cons_zero]
    ring
  have total := hasSum_sum (s := I ×ˢ (Finset.univ : Finset (Fin 2))) fun p _ => occ p.2 p.1
  have value : ∑ p ∈ I ×ˢ (Finset.univ : Finset (Fin 2)),
      W p.1 * annihilatorSquare S (cutoffPlaneWave S θ p.2 p.1) w =
      ∑ i ∈ I, W i * ∑ s : Fin 2, annihilatorSquare S (cutoffPlaneWave S θ s i) w := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum Finset.univ _ (W i)).symm
  rw [← value]
  refine hasSum_le_of_sum_le total fun T => ?_
  let T' := ((I ×ˢ (Finset.univ : Finset (Fin 2))) ×ˢ T).image fun p => e ((p.1.2, p.1.1), p.2)
  refine (le_of_eq ?_).trans (h T')
  rw [Finset.sum_image fun p _ q _ hpq => ?_, Finset.sum_product_right, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  · have h := he hpq
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2

/-- A weighted sum of squared Fourier coefficients of the selected column is bounded by bounds
on the slices of the column. -/
theorem weighted_fourier_sum_le (hn : n = m + 1) (θ : C(Cell, ℝ)) {W : (Fin 3 → ℤ) → ℝ}
    (hW : ∀ i, 0 ≤ W i) (u : ColumnSpace S n) {B : ℕ → Fin 2 → ℝ≥0∞}
    (h : ∀ k σ, ∀ T : Finset (SectorSpin n × SectorFreq n),
      ENNReal.ofReal (n * ∑ a ∈ T, W (a.2 (tagIndex hn)) *
        ‖sectorCoeff S (mult S (tagCut (tagIndex hn) θ) (columnSlice u k σ)) a.1 a.2‖ ^ 2) ≤ B k σ)
    (I : Finset (Fin 3 → ℤ)) :
    ENNReal.ofReal (∑ i ∈ I, W i * (S.vol * ‖UnitAddTorus.mFourierCoeff
      (fun x => (θ x : ℂ) • holdOneMoreL2 S hn u x) i‖ ^ 2)) ≤ ∑' k, ∑ σ, B k σ := by
  let O (k : ℕ) (σ : Fin 2) : ℝ :=
    ∑ i ∈ I, W i * ∑ s : Fin 2, annihilatorSquare S (cutoffPlaneWave S θ s i) (columnSlice u k σ)
  have pos (k : ℕ) (σ : Fin 2) : 0 ≤ O k σ := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hW i) (Finset.sum_nonneg fun s _ => annihilatorSquare_nonneg S _ _)
  have total : HasSum (fun k => ∑ σ, O k σ) (∑ i ∈ I, W i * (S.vol *
      ‖UnitAddTorus.mFourierCoeff (fun x => (θ x : ℂ) • holdOneMoreL2 S hn u x) i‖ ^ 2)) := by
    refine (hasSum_sum fun i _ =>
      (oneHoleNuclear_selected_occupation hn θ u i).mul_left (W i)).congr_fun fun k => ?_
    simp only [O]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [← total.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun k => Finset.sum_nonneg fun σ _ => pos k σ) total.summable]
  refine tsum_le_tsum fun k => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun σ _ => pos k σ]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hB : B k σ = ∞
  · exact hB ▸ le_top
  · refine ENNReal.ofReal_le_of_le_toReal (sum_occupation_le hn θ _ (fun T => ?_) I)
    exact (ENNReal.ofReal_le_iff_le_toReal hB).1 (h k σ T)

/-- A multiplier that depends only on the other spectators commutes with the Fourier transform
in the selected coordinate. -/
theorem fourierCoeff_columnMult (hn : n = m + 1) (θ : C(Cell, ℝ)) (g : Rep n)
    {G : SectorConfig m → ℝ} (hg : ∀ t q, g (tagJoin hn (t, q)) = G q) (u : ColumnSpace S n)
    (i : Fin 3 → ℤ) :
    ⇑(UnitAddTorus.mFourierCoeff (fun x => (θ x : ℂ) • holdOneMoreL2 S hn (columnMult S g u) x) i)
      =ᵐ[twoTagColumnMeasure S m] fun p => (G p.2.2.2 : ℂ) * UnitAddTorus.mFourierCoeff
        (fun x => (θ x : ℂ) • holdOneMoreL2 S hn u x) i p := by
  have meas : MeasurableSet {z : Cell × TwoColumnIndex m |
      columnMult S g u (holdOneMore hn z) =
        (g (holdOneMore hn z).2.2 : ℂ) * u (holdOneMore hn z)} :=
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Complex.measurable_ofReal.comp (g.continuous.measurable.comp
        (measurable_snd.comp measurable_snd))).mul (Lp.stronglyMeasurable u).measurable)).preimage
      (measurable_holdOneMore hn)
  have h' := (Measure.ae_ae_comm meas).1 (ae_holdOneMore (S := S) hn (columnMult_ae g u))
  filter_upwards [mFourierCoeff_holdOneMoreL2_ae hn (columnMult S g u) θ i,
    mFourierCoeff_holdOneMoreL2_ae hn u θ i, h']
    with p h₁ h₂ h₃
  have hv : (S.vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (vol_pos S).ne'
  refine mul_left_cancel₀ hv (h₁.trans ?_)
  rw [mul_left_comm, h₂, mul_left_comm]
  refine congrArg (fun z : ℂ => (√(n : ℝ) : ℂ) * z) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h₃] with x hx
  rw [hx]
  change _ * ((g (tagJoin hn ((x, p.2.2.1), p.2.2.2)) : ℂ) * _) = _
  rw [hg, mul_left_comm]

/-- The weighted mean inequality for the Fourier coefficients. Here `g` is at least one and
depends only on the other spectators. -/
theorem fourierCoeff_mean_le (hn : n = m + 1) (θ : C(Cell, ℝ)) {g : Rep n} (hg : ∀ q, 0 < g q)
    {G : SectorConfig m → ℝ} (h : ∀ t q, g (tagJoin hn (t, q)) = G q) (h₁ : ∀ q, 1 ≤ G q)
    (u : ColumnSpace S n) (i : Fin 3 → ℤ) {a : ℝ} (ha : 0 < a) :
    let c (v : ColumnSpace S n) :=
      ‖UnitAddTorus.mFourierCoeff (fun x => (θ x : ℂ) • holdOneMoreL2 S hn v x) i‖ ^ 2
    a ^ (7 / 4 : ℝ) * c u ≤ 7 / 8 * a ^ 2 * c (columnMult S (invSqrtRep g hg) u) +
      1 / 8 * c (columnMult S (sqrtRep g ^ 7) u) := by
  intro c
  let f := UnitAddTorus.mFourierCoeff (fun x => (θ x : ℂ) • holdOneMoreL2 S hn u x) i
  let f₁ := UnitAddTorus.mFourierCoeff
    (fun x => (θ x : ℂ) • holdOneMoreL2 S hn (columnMult S (invSqrtRep g hg) u) x) i
  let f₂ := UnitAddTorus.mFourierCoeff
    (fun x => (θ x : ℂ) • holdOneMoreL2 S hn (columnMult S (sqrtRep g ^ 7) u) x) i
  change a ^ (7 / 4 : ℝ) * ‖f‖ ^ 2 ≤ 7 / 8 * a ^ 2 * ‖f₁‖ ^ 2 + 1 / 8 * ‖f₂‖ ^ 2
  have int (v : ColumnSpace' S m) : Integrable (fun p => ‖v p‖ ^ 2) (twoTagColumnMeasure S m) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  rw [← integral_norm_sq_Lp f, ← integral_norm_sq_Lp f₁,
    ← integral_norm_sq_Lp f₂]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((int f₁).const_mul _) ((int f₂).const_mul _)]
  refine integral_mono_ae ((int f).const_mul _)
    (((int f₁).const_mul _).add ((int f₂).const_mul _)) ?_
  filter_upwards [fourierCoeff_columnMult hn θ (invSqrtRep g hg)
      (G := fun q => (√(G q))⁻¹) (fun t q => by rw [← h t q]; rfl) u i,
    fourierCoeff_columnMult hn θ (sqrtRep g ^ 7) (G := fun q => √(G q) ^ 7)
      (fun t q => by rw [← h t q]; rfl) u i] with p hp₁ hp₂
  change f₁ p = _ at hp₁
  change f₂ p = _ at hp₂
  have pos : 0 < G p.2.2.2 := zero_lt_one.trans_le (h₁ p.2.2.2)
  change a ^ (7 / 4 : ℝ) * ‖f p‖ ^ 2 ≤ 7 / 8 * a ^ 2 * ‖f₁ p‖ ^ 2 + 1 / 8 * ‖f₂ p‖ ^ 2
  rw [hp₁, hp₂, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inv_pow, pow_right_comm,
    Real.sq_sqrt pos.le]
  refine (mul_le_mul_of_nonneg_right (rpow_seven_quarters_le ha pos)
    (sq_nonneg ‖f p‖)).trans_eq ?_
  ring

end ThermalCrystals.Ground
