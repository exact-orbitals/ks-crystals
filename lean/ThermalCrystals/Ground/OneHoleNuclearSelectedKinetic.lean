import ThermalCrystals.Ground.OneHoleNuclearSelectedGradient
import ThermalCrystals.Ground.OneHoleNuclearChartMass
import ThermalCrystals.Ground.OneHoleResidualAssembly
import ThermalCrystals.Ground.TwoTagCount
import ThermalCrystals.SharedCountCalibratedGradientCount
import ThermalCrystals.SectorGradientH1

/-! # The exact kinetic cost of the count-weighted first jet

On the selected ball, the squared rest weight is the full local count.
Fermionic covariance moves the distinguished derivative with its slot.
This replaces the selection factor by a sum of gradients in the window.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private oneHoleNuclear_lp_eNorm_sq oneHoleNuclear_projected_chart_lintegral
  from ThermalCrystals.Ground.OneHoleNuclearChartMass

/-- One Cartesian component of the labelled first-derivative cost.
The full count multiplies the energy of the particles inside the ball. -/
def oneHoleNuclear_countKinetic (S : Lattice) {n : ℕ} (z : ColumnSpace S n)
    (y : Phys) (r : ℝ) (d : Fin 3) : ℝ≥0∞ :=
  let U := radialCoreBall S y r
  ∑ i : Fin n, ∫⁻ p : ColumnIndex n,
    U.indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2 i).1 *
      ENNReal.ofReal (taggedCount U p.2.2) *
      ‖hardySectorGradient S (columnSlice z p.1 p.2.1) i d p.2.2‖ₑ ^ 2 ∂columnMeasure S n

/-- Exact derivative energy on the original closed ball in physical volume.
Only the selected derivative column needs to be identified. -/
theorem oneHoleNuclear_selected_gradient_energy_eq
    {S : Lattice} {n m : ℕ} (hn : n = m + 1) (z : ColumnSpace S n)
    (hf : ∀ k σ, columnSlice z k σ ∈ FermionSpace S n)
    (hv : ∀ k σ, sectorMemH1 S (columnSlice z k σ))
    (y : Phys) {r : ℝ} (hr : 0 ≤ r) (hfit : Transport.ChartFits S r)
    (d : Fin 3) (D : ColumnSpace S n)
    (hD : ∀ k σ, columnSlice D k σ = hardySectorGradient S (columnSlice z k σ) (tagSlot hn) d) :
    (∫⁻ x in closedBall y r,
      ‖nuclearRestCountMul S m y r (singleSelection S hn D (Transport.cellPoint S x))‖ₑ ^ 2
      ∂(volume : Measure Phys)) = oneHoleNuclear_countKinetic S z y r d := by
  classical
  let U := radialCoreBall S y r
  let χ := U.indicator (fun _ => (1 : ℝ≥0∞))
  let G (i : Fin n) (p : ColumnIndex n) :=
    hardySectorGradient S (columnSlice z p.1 p.2.1) i d p.2.2
  let F (i : Fin n) (p : ColumnIndex n) :=
    χ (p.2.2 i).1 * ENNReal.ofReal (taggedCount U p.2.2) * ‖G i p‖ₑ ^ 2
  let t := tagSlot hn
  have hU : MeasurableSet U := measurableSet_radialCoreBall S y r
  have hχ : Measurable χ := measurable_const.indicator hU
  have hG (i) : Measurable (G i) := measurable_from_prod_countable_right fun k =>
    measurable_from_prod_countable_right fun σ =>
      (Lp.stronglyMeasurable (hardySectorGradient S (columnSlice z k σ) i d)).measurable
  have hF (i) : Measurable (F i) :=
    ((hχ.comp (measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd)))).mul
      (ENNReal.measurable_ofReal.comp ((measurable_taggedCount hU).comp
        (measurable_snd.comp measurable_snd)))).mul ((hG i).eNorm.pow_const 2)
  have hcov (π : Equiv.Perm (Fin n)) (i : Fin n) :
      ∀ᵐ p ∂columnMeasure S n, ‖G i (spectatorPermIndex π p)‖ = ‖G (π i) p‖ := by
    refine ae_columnMeasure_iff.mpr fun k σ => ?_
    have h := norm_sectorGradient_comp_perm S (hf k σ) (hv k σ) π i d
    simp only [sectorGradient_eq_hardySectorGradient S _ (hv k σ)] at h
    exact h
  have heach (i : Fin n) : (∫⁻ p, F i p ∂columnMeasure S n) =
      ∫⁻ p, F t p ∂columnMeasure S n := by
    let π := Equiv.swap i t
    have hπ : π i = t := Equiv.swap_apply_left _ _
    rw [← (measurePreserving_spectatorPermIndex S π).lintegral_comp (hF i)]
    refine lintegral_congr_ae ?_
    filter_upwards [hcov π i] with p hp
    change χ ((p.2.2 ∘ π) i).1 * ENNReal.ofReal (taggedCount U (p.2.2 ∘ π)) *
      ‖G i (spectatorPermIndex π p)‖ₑ ^ 2 = F t p
    simp only [F, ← ofReal_norm, hp, Function.comp_apply, hπ, taggedCount_perm]
  have hrep : G t =ᵐ[columnMeasure S n] ⇑D := by
    refine ae_columnMeasure_iff.mpr fun k σ => ?_
    have h := columnSlice_ae D k σ
    rw [hD] at h
    exact h
  have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖(s : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (s ^ 2) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, ENNReal.ofReal_pow hs]
  have hsq_n : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
    rw [hnorm _ (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  let f (θ : Cell) := ‖nuclearRestCountMul S m y r (singleSelection S hn D θ)‖ₑ ^ 2
  have hraw : StronglyMeasurable (Function.uncurry (singleSelectionFun S hn D)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable D).comp_measurable (measurable_singleSelectionMap hn))
  have hm : Measurable f :=
    ((nuclearRestCountMul S m y r).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_curryL2 hraw)).eNorm.pow_const 2
  have hpoint : ∀ᵐ θ ∂cellMeasure S, U.indicator f θ =
      ∫⁻ p, (n : ℝ≥0∞) * F t (singleSelectionMap hn (θ, p)) ∂columnMeasure' S m := by
    filter_upwards [ae_memLp_singleSelectionFun S hn D, ae_singleSelectionMap (S := S) hn hrep]
      with θ hmem he
    have hslot (p : ColumnIndex' m) : ((singleSelectionMap hn (θ, p)).2.2 t).1 = θ := by
      simp only [t, singleSelectionMap, tagJoin_tagSlot]
    by_cases hθ : θ ∈ U
    · rw [Set.indicator_of_mem hθ]
      unfold f
      rw [oneHoleNuclear_lp_eNorm_sq]
      refine lintegral_congr_ae ?_
      filter_upwards [nuclearRestCountMul_coe S m y r (singleSelection S hn D θ),
        coeFn_curryL2 hmem, he] with p hp hsel heq
      have hval : singleSelection S hn D θ p = singleSelectionFun S hn D θ p := hsel
      rw [hp, hval, eNorm_mul, mul_pow,
        hnorm _ (zero_le_one.trans (one_le_nuclearRestCountSymbol S m y r p)),
        oneHoleNuclear_restWeight_sq_eq_count hn y r hθ, singleSelectionFun,
        eNorm_mul, mul_pow, hsq_n]
      simp only [F, χ, hslot, Set.indicator_of_mem hθ, one_mul, heq]
      ac_rfl
    · rw [Set.indicator_of_notMem hθ]
      have hz (p : ColumnIndex' m) :
          (n : ℝ≥0∞) * F t (singleSelectionMap hn (θ, p)) = 0 := by
        simp [F, χ, hslot, Set.indicator_of_notMem hθ]
      simp only [hz, lintegral_zero]
  calc
    _ = ∫⁻ θ in U, f θ ∂cellMeasure S :=
      (oneHoleNuclear_projected_chart_lintegral S y hr hfit hm).symm
    _ = (n : ℝ≥0∞) * ∫⁻ p, F t p ∂columnMeasure S n := by
      rw [← lintegral_indicator hU, lintegral_congr_ae hpoint]
      have hmeas : Measurable (fun p : ColumnIndex n => (n : ℝ≥0∞) * F t p) :=
        measurable_const.mul (hF t)
      exact (lintegral_singleSelectionMap S hn hmeas).trans (lintegral_const_mul _ (hF t))
    _ = ∑ i : Fin n, ∫⁻ p, F i p ∂columnMeasure S n := by
      simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := rfl

private theorem selectedJet_integral {m : ℕ} {S : Lattice} {y : Phys} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {J : List (Fin 3) → Phys → ColumnSpace' S m}
    (hJ : IsHilbertSobolevJetOn (ball y (3 * r₀)) 1 J)
    (w : List (Fin 3)) (hw : w.length ≤ 1) :
    ENNReal.ofReal (∫ x in closedBall y (2 * r₀), ‖J w x‖ ^ 2) =
      ∫⁻ x in closedBall y (2 * r₀), ‖J w x‖ₑ ^ 2 := by
  have hsub : closedBall y (2 * r₀) ⊆ ball y (3 * r₀) := closedBall_subset_ball (by linarith)
  have hi : IntegrableOn (fun x => ‖J w x‖ ^ 2) (closedBall y (2 * r₀)) volume :=
    ((hJ.memLp w hw).mono_measure
      (Measure.restrict_mono hsub le_rfl)).integrable_norm_pow (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem selectedJet_first_energy {m : ℕ} {S : Lattice} {y : Phys} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {J : List (Fin 3) → Phys → ColumnSpace' S m}
    (hJ : IsHilbertSobolevJetOn (ball y (3 * r₀)) 1 J)
    {K : ℝ} (hK : 0 ≤ K)
    (h1 : (∑ d : Fin 3, ∫⁻ x in closedBall y (2 * r₀), ‖J [d] x‖ₑ ^ 2) ≤ ENNReal.ofReal K) :
    (∑ w : Fin 1 → Fin 3, ∫ x in closedBall y (2 * r₀), ‖J (List.ofFn w) x‖ ^ 2) ≤ K := by
  let U := closedBall y (2 * r₀)
  have hd : (∑ w : Fin 1 → Fin 3, ∫ x in U, ‖J (List.ofFn w) x‖ ^ 2) =
      ∑ d : Fin 3, ∫ x in U, ‖J [d] x‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun w => ?_
    simp [List.ofFn_succ]
  rw [hd]
  apply (ENNReal.ofReal_le_ofReal_iff hK).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
  refine le_trans (Finset.sum_le_sum fun d _ => ?_) h1
  exact (selectedJet_integral hr₀ hJ [d] (by simp)).le

end ThermalCrystals.Ground
