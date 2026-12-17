import ThermalCrystals.Ground.OneHoleChartObservable
import ThermalCrystals.Ground.OneHoleChartCountMoment

/-! # Count-weighted chart mass at field exponent zero -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-- Separate two squared-power costs in a masked chart. Measurability is only
needed for the second weight, which in the application is the smooth count. -/
theorem oneHole_chart_mixed_mass_le_squares {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (width R : ℝ)
    (f s : ColumnIndex (spectators M l) → ℝ) (hs : Measurable s) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let mask := oneHoleSmoothMask S n (cellPoint S c) width
    let mass (w : ColumnIndex n → ℝ) :=
      ∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
        ENNReal.ofReal (w p) * ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n
    mass (fun p => f p * s p) ≤ mass (fun p => f p ^ 2) + mass (fun p => s p ^ 2) := by
  intro S n mask mass
  let J (x : Phys) (p : ColumnIndex n) :=
    ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2)
  let JR (x : Phys) (p : ColumnIndex n) :=
    ENNReal.ofReal (‖(oneHoleSmoothSymbol (cellPoint S c) width n p : ℂ) *
      E.columnFun (greenProjection S (c+x)) p‖ ^ 2)
  have hCol := (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
    (ae_greenProjection_of_ae_cellMeasure S E.ae_column_eq_columnFun)
  have j_eq : ∀ᵐ x ∂(volume : Measure Phys), J x =ᵐ[columnMeasure S n] JR x := by
    filter_upwards [hCol] with x hx
    have hX : E.chartColumn c x = E.column (greenProjection S (c+x)) := E.chartColumn_eq c x
    filter_upwards [oneHoleSmoothMask_coe S n (cellPoint S c) width (E.chartColumn c x),hx]
      with p hm hp
    dsimp only [J, JR, mask]
    rw [hm, hX, hp]
  have jm : Measurable (fun q : Phys × ColumnIndex n => JR q.1 q.2) := by
    let F : Phys × ColumnIndex n → Cell × ColumnIndex n :=
      fun q => (greenProjection S (c+q.1),q.2)
    have hF : Measurable F :=
      (((measurable_liftId S).comp (measurable_const_add c)).comp measurable_fst).prodMk measurable_snd
    have hcol : Measurable (fun q : Phys × ColumnIndex n => E.columnFun (F q).1 (F q).2) :=
      E.columnFun_stronglyMeasurable.measurable.comp hF
    have hsym : Measurable (fun q : Phys × ColumnIndex n =>
        (oneHoleSmoothSymbol (cellPoint S c) width n q.2 : ℂ)) :=
      Complex.measurable_ofReal.comp ((measurable_oneHoleSmoothSymbol _ _ _).comp measurable_snd)
    exact ((hsym.mul hcol).norm.pow_const 2).ennreal_ofReal
  have hj (x : Phys) : AEMeasurable (J x) (columnMeasure S n) :=
    ((Lp.aestronglyMeasurable (mask (E.chartColumn c x))).aemeasurable.norm.pow_const 2).ennreal_ofReal
  have hm2 : AEMeasurable (fun x => ∫⁻ p, ENNReal.ofReal (s p ^ 2) * J x p ∂columnMeasure S n)
      ((volume : Measure Phys).restrict (ball (0 : Phys) R)) := by
    have hR : Measurable (fun q : Phys × ColumnIndex n => ENNReal.ofReal (s q.2 ^ 2) * JR q.1 q.2) :=
      (((hs.comp measurable_snd).pow_const 2).ennreal_ofReal).mul jm
    exact hR.lintegral_prod_right'.aemeasurable.congr
      (ae_restrict_of_ae (j_eq.mono fun x hx => lintegral_congr_ae
        (hx.mono fun p hp => by dsimp only; rw [hp])))
  change (∫⁻ x in ball (0 : Phys) R, ∫⁻ p, ENNReal.ofReal (f p * s p) * J x p ∂columnMeasure S n) ≤ _
  calc
    _ ≤ ∫⁻ x in ball (0 : Phys) R,
        ((∫⁻ p, ENNReal.ofReal (f p ^ 2) * J x p ∂columnMeasure S n) +
         ∫⁻ p, ENNReal.ofReal (s p ^ 2) * J x p ∂columnMeasure S n) := by
      apply lintegral_mono
      intro x
      change (∫⁻ p, ENNReal.ofReal (f p * s p) * J x p ∂columnMeasure S n) ≤
        (∫⁻ p, ENNReal.ofReal (f p ^ 2) * J x p ∂columnMeasure S n) +
        ∫⁻ p, ENNReal.ofReal (s p ^ 2) * J x p ∂columnMeasure S n
      have hsJ : AEMeasurable (fun p => ENNReal.ofReal (s p ^ 2) * J x p) (columnMeasure S n) :=
        (hs.pow_const 2).ennreal_ofReal.aemeasurable.mul (hj x)
      rw [← lintegral_add_right' _ hsJ]
      apply lintegral_mono
      intro p
      change _ ≤ ENNReal.ofReal (f p ^ 2) * J x p + ENNReal.ofReal (s p ^ 2) * J x p
      rw [← add_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f p - s p)])) _
    _ = _ := lintegral_add_right' _ hm2

/-- The count-only case of the weighted chart mass, for every fixed chart
radius and count exponent, with no field moment assumption. -/
theorem oneHole_chart_count_mass_le {Λ : Lattice} (M : NeutralMotif Λ) (R : ℝ) (b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (width : ℝ),
      let S := Λ.supercell l hl
      let n := spectators M l
      let mask := oneHoleSmoothMask S n (cellPoint S c) width
      (∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
        ENNReal.ofReal ((twoHoleCountMajorant l (cellPoint S c) (cellPoint S c)
          (fun i => (p.2.2 i).1)) ^ (2*b)) *
          ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n) ≤
        ENNReal.ofReal C := by
  obtain ⟨T, hT, obs⟩ := oneHole_chart_observable_le_groundLaw Λ R
  obtain ⟨B, hB, smooth⟩ := oneHole_ground_smooth_count_moment M (2*b*2)
  obtain ⟨r, hr, a, ha, D, hD, localMom⟩ := groundCountExpMoment_physical M
  obtain ⟨cover, nonempty, hit⟩ := exists_radialCoreBall_chart_cover R hr
  let K := (cover.card : ℝ) ^ (2+1) * twoTagMomentConst a D 2
  have hK : 0 ≤ K := by
    have hden : 0 ≤ 1 - Real.exp (-a / 2) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    dsimp [K, twoTagMomentConst]
    positivity
  refine ⟨T * (K+B), by positivity, ?_⟩
  intro l hl E c width S n mask
  let V := radialCoreBall S c R
  let A (X : SectorConfig (M.q * l ^ 3)) := taggedCount V X
  let F (X : SectorConfig (M.q * l ^ 3)) := twoHoleCountMajorant l (cellPoint S c) (cellPoint S c)
    (fun i => (X i).1)
  let Φ (X : SectorConfig (M.q * l ^ 3)) := ENNReal.ofReal (F X ^ (2*b))
  have hA : Measurable A := measurable_taggedCount (measurableSet_radialCoreBall ..)
  have hF : Measurable F := by
    unfold F twoHoleCountMajorant
    exact (Finset.measurable_fun_sum Finset.univ fun i _ =>
      (((continuous_twoHoleCountKernel l (cellPoint S c)).measurable.comp
        (measurable_fst.comp (measurable_pi_apply i)))).add
      (((continuous_twoHoleCountKernel l (cellPoint S c)).measurable.comp
        (measurable_fst.comp (measurable_pi_apply i))))).const_add 1
  have hΦ : Measurable Φ := (hF.pow_const _).ennreal_ofReal
  have perm (σ : Equiv.Perm (Fin (M.q*l^3))) (X : SectorConfig (M.q*l^3)) : Φ (X ∘ σ) = Φ X := by
    unfold Φ F
    rw [show (fun i => ((X ∘ σ) i).1) = (fun i => (X i).1) ∘ σ from rfl,
      twoHoleCountMajorant_perm]
  have cap : (∫⁻ X, ENNReal.ofReal ((1 + A X) ^ 2) ∂E.configurationLaw) ≤ ENNReal.ofReal K := by
    have localCap (j) (_ : j ∈ cover) :=
      E.count_pow_lintegral_le 2 (by linarith : 0 < a / 2) Subset.rfl (localMom E (c+j)).2
    have H := E.count_pow_lintegral_le_cover nonempty (hit S c)
      (fun j _ => measurableSet_radialCoreBall S (c+j) r) 2 localCap
    dsimp only [K]
    rw [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact H
  have subset (x : Phys) (p : ColumnIndex n) :
      twoHoleCountMajorant l (cellPoint S c) (cellPoint S c) (fun i => (p.2.2 i).1) ≤
        F (tagJoin (particles_succ M hl) ((cellPoint S (c+x), p.2.1), p.2.2)) := by
    let X := tagJoin (particles_succ M hl) ((cellPoint S (c+x), p.2.1), p.2.2)
    let e := fun i : Fin n => Fin.cast (particles_succ M hl).symm i.succ
    let f (j : Fin (M.q * l ^ 3)) := twoHoleCountKernel l (cellPoint S c) (X j).1 +
      twoHoleCountKernel l (cellPoint S c) (X j).1
    have he : Function.Injective e := (Fin.cast_injective _).comp (Fin.succ_injective n)
    let emb : Fin n ↪ Fin (M.q*l^3) := ⟨e, he⟩
    have hsum : (∑ i : Fin n, f (e i)) ≤ ∑ j, f j := by
      rw [← show (∑ j ∈ Finset.univ.map emb, f j) = ∑ i : Fin n, f (e i) from
        Finset.sum_map _ _ _]
      exact Finset.sum_le_univ_sum_of_nonneg fun j =>
        add_nonneg (twoHoleCountKernel_pos ..).le (twoHoleCountKernel_pos ..).le
    have hX (i : Fin n) : X (e i) = p.2.2 i := by simp [X, e, tagJoin_apply]
    have hread (i : Fin n) : f (e i) = twoHoleCountKernel l (cellPoint S c) (p.2.2 i).1 +
        twoHoleCountKernel l (cellPoint S c) (p.2.2 i).1 := by dsimp only [f]; rw [hX]
    simp_rw [hread] at hsum
    change _ ≤ twoHoleCountMajorant l (cellPoint S c) (cellPoint S c) (fun i => (X i).1)
    unfold twoHoleCountMajorant
    exact add_le_add_right hsum 1
  calc
    _ ≤ ∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
        Φ (tagJoin (particles_succ M hl) ((cellPoint S (c+x), p.2.1), p.2.2)) *
          ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n := by
      refine lintegral_mono fun x => lintegral_mono fun p => ?_
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (zero_le_one.trans (one_le_twoHoleCountMajorant ..)) (subset x p) _)) _
    _ ≤ ENNReal.ofReal T * ∫⁻ X, configCountE V X * Φ X ∂E.configurationLaw :=
      obs E c width Φ hΦ perm
    _ ≤ ENNReal.ofReal T * (ENNReal.ofReal K + ENNReal.ofReal B) := by
      apply mul_le_mul_right
      calc
        _ ≤ ∫⁻ X, ENNReal.ofReal ((1 + A X) ^ 2) + ENNReal.ofReal (F X ^ (2*b*2))
            ∂E.configurationLaw := by
          apply lintegral_mono
          intro X
          change configCountE V X * ENNReal.ofReal (F X ^ (2*b)) ≤
            ENNReal.ofReal ((1 + A X) ^ 2) + ENNReal.ofReal (F X ^ (2*b*2))
          have hF0 : 0 ≤ F X ^ (2*b*2) := by rw [pow_mul]; exact sq_nonneg _
          rw [configCountE_eq_ofReal, ← ENNReal.ofReal_mul (taggedCount_nonneg' _ _),
            ← ENNReal.ofReal_add (sq_nonneg _) hF0]
          apply ENNReal.ofReal_le_ofReal
          have h0 : 0 ≤ A X := taggedCount_nonneg' V X
          rw [pow_mul (F X) (2*b) 2]
          nlinarith only [sq_nonneg (A X - F X ^ (2*b)), h0, sq_nonneg (A X),
            sq_nonneg (F X ^ (2*b))]
        _ ≤ _ := by
          rw [lintegral_add_left ((hA.const_add 1).pow_const 2).ennreal_ofReal]
          exact add_le_add cap (smooth E c)
    _ = _ := by rw [← ENNReal.ofReal_add hK hB, ← ENNReal.ofReal_mul hT]

end ThermalCrystals.Ground
