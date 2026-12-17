import ThermalCrystals.Ground.TaggedColumn
import ThermalCrystals.PhysicalSpectatorRemovalLocal

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary
open PhysicalSpectator

private theorem columnPeriodic_tsum_inner_sq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (f : H) :
    (∑' i, ‖inner ℂ (b i) f‖ ^ 2) = ‖f‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr f)
  have h' : ‖b.repr f‖ ^ 2 = ∑' i, ‖b.repr f i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [b.repr.norm_map] at h'
  simpa only [HilbertBasis.repr_apply_apply] using h'.symm

private theorem columnPeriodic_weighted_summable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i => w i * ‖v i‖ ^ 2)) (B : H →L[ℂ] H) :
    Summable (fun i => w i * ‖B (v i)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _))
    (fun i => ?_) (hs.mul_left (‖B‖ ^ 2))
  have hp := pow_le_pow_left₀ (norm_nonneg (B (v i))) (B.le_opNorm (v i)) 2
  have hm := mul_le_mul_of_nonneg_left hp (hw i)
  simpa only [mul_pow, mul_left_comm] using hm

private theorem columnPeriodic_trace {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i => w i * ‖v i‖ ^ 2)) (B : H →L[ℂ] H)
    (hB : ∀ f g, inner ℂ f (B g) = inner ℂ (B f) g) :
    (∑' j, ∑' i, w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) =
      ∑' i, w i * ‖B (v i)‖ ^ 2 := by
  have hrow (i : ℕ) : Summable (fun j => w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) := by
    simpa only [hB, norm_inner_symm] using
      (b.orthonormal.inner_products_summable (B (v i))).mul_left (w i)
  have heq (i : ℕ) : (∑' j, w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) =
      w i * ‖B (v i)‖ ^ 2 := by
    rw [tsum_mul_left]
    congr 1
    calc
      _ = ∑' j, ‖inner ℂ (b j) (B (v i))‖ ^ 2 := by
        apply tsum_congr
        intro j
        rw [hB, norm_inner_symm]
      _ = _ := columnPeriodic_tsum_inner_sq b (B (v i))
  have hsum := columnPeriodic_weighted_summable w v hw hs B
  have hprod : Summable (fun x : ℕ × ι => w x.1 * ‖inner ℂ (v x.1) (B (b x.2))‖ ^ 2) :=
    (summable_prod_of_nonneg (fun x => mul_nonneg (hw x.1) (sq_nonneg _))).mpr
      ⟨hrow, by simpa only [heq] using hsum⟩
  have hcomm := Summable.tsum_comm
    (f := fun (i : ℕ) (j : ι) => w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) hprod
  exact hcomm.trans (tsum_congr heq)

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem columnPeriodic_weighted_translate (E : GroundCell M l hl) (t : Cell)
    (ht : l • t = 0) {a : Cell → ℝ} (ha : Measurable a) {K : ℝ} (hK : ∀ x, |a x| ≤ K) :
    ∑' k, E.weight k * ‖tagMult (Λ.supercell l hl) (tagSlot (particles_succ M hl)) ha hK
        (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))‖ ^ 2 =
      ∑' k, E.weight k * ‖tagMult (Λ.supercell l hl) (tagSlot (particles_succ M hl)) ha hK
        (E.cell.ψ k)‖ ^ 2 := by
  obtain ⟨ι, b, hb⟩ := exists_hilbertBasis ℂ
    (SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3))
  let B := tagMult (Λ.supercell l hl) (tagSlot (particles_succ M hl)) ha hK
  have hB : ∀ f g, inner ℂ f (B g) = inner ℂ (B f) g :=
    fun f g => (tagMult_inner (tagSlot (particles_succ M hl)) ha hK f g).symm
  have hs : Summable (fun k => E.weight k * ‖E.cell.ψ k‖ ^ 2) := by
    simpa only [E.cell.ortho.norm_eq_one, one_pow, mul_one] using E.weight_sum.summable
  have hnorm (k : ℕ) : ‖spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)‖ = 1 :=
    ((spatialTranslate (Λ.supercell l hl) (-t)).norm_map _).trans (E.cell.ortho.norm_eq_one k)
  have hst : Summable (fun k => E.weight k *
      ‖spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)‖ ^ 2) := by
    simpa only [hnorm, one_pow, mul_one] using E.weight_sum.summable
  have hinv (j : ι) :
      (∑' k, E.weight k * ‖inner ℂ (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))
        (B (b j))‖ ^ 2) =
      ∑' k, E.weight k * ‖inner ℂ (E.cell.ψ k) (B (b j))‖ ^ 2 := by
    rw [← E.invariant t ht (B (b j))]
    apply tsum_congr
    intro k
    apply congrArg (fun z : ℂ => E.weight k * ‖z‖ ^ 2)
    calc
      inner ℂ (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)) (B (b j)) =
          inner ℂ (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))
            (spatialTranslate (Λ.supercell l hl) (-t)
              (spatialTranslate (Λ.supercell l hl) t (B (b j)))) := by
        rw [← spatialTranslate_add, neg_add_cancel, spatialTranslate_zero]
      _ = inner ℂ (E.cell.ψ k) (spatialTranslate (Λ.supercell l hl) t (B (b j))) :=
        (spatialTranslate (Λ.supercell l hl) (-t)).inner_map_map _ _
  calc
    _ = ∑' j, ∑' k, E.weight k * ‖inner ℂ
        (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)) (B (b j))‖ ^ 2 :=
      (columnPeriodic_trace b E.weight
        (fun k => spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))
        E.weight_nonneg hst B hB).symm
    _ = ∑' j, ∑' k, E.weight k * ‖inner ℂ (E.cell.ψ k) (B (b j))‖ ^ 2 :=
      tsum_congr hinv
    _ = _ := columnPeriodic_trace b E.weight E.cell.ψ E.weight_nonneg hs B hB

private theorem columnPeriodic_tagMult_translate (t : Cell)
    {a : Cell → ℝ} (ha : Measurable a) {K : ℝ} (hK : ∀ x, |a x| ≤ K)
    (f : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)) :
    ENNReal.ofReal (‖tagMult (Λ.supercell l hl) (tagSlot (particles_succ M hl)) ha hK
      (spatialTranslate (Λ.supercell l hl) (-t) f)‖ ^ 2) =
    ∫⁻ c, ENNReal.ofReal (a ((c (tagSlot (particles_succ M hl))).1 + t) ^ 2) *
      ENNReal.ofReal (‖f c‖ ^ 2)
      ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) := by
  rw [← tagMult_lintegral (tagSlot (particles_succ M hl)) ha hK
    (spatialTranslate (Λ.supercell l hl) (-t) f)]
  have hG : Measurable (fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      ENNReal.ofReal (a ((c (tagSlot (particles_succ M hl))).1 + t) ^ 2) *
        ENNReal.ofReal (‖f c‖ ^ 2)) :=
    ((ha.comp ((measurable_fst.comp (measurable_pi_apply _)).add measurable_const)).pow_const 2
      |>.ennreal_ofReal).mul
      ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2 |>.ennreal_ofReal)
  rw [← (translateConfig_preserving (Λ.supercell l hl) (-t)).lintegral_comp hG]
  apply lintegral_congr_ae
  filter_upwards [spatialTranslate_config_ae (Λ.supercell l hl) (-t) f] with c hc
  rw [hc]
  simp [translateConfig, add_assoc]

private theorem columnPeriodic_ofReal_weighted (E : GroundCell M l hl) {a : Cell → ℝ}
    (ha : Measurable a) {K : ℝ} (hK : ∀ x, |a x| ≤ K) :
    ENNReal.ofReal (∑' k, E.weight k *
      ‖tagMult (Λ.supercell l hl) (tagSlot (particles_succ M hl)) ha hK (E.cell.ψ k)‖ ^ 2) =
    ∫⁻ c, ENNReal.ofReal (a (c (tagSlot (particles_succ M hl))).1 ^ 2)
      ∂E.configurationLaw := by
  have hs : Summable (fun k => E.weight k * ‖E.cell.ψ k‖ ^ 2) := by
    simpa only [E.cell.ortho.norm_eq_one, one_pow, mul_one] using E.weight_sum.summable
  have hG : Measurable (fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      ENNReal.ofReal (a (c (tagSlot (particles_succ M hl))).1 ^ 2)) :=
    (ha.comp (measurable_fst.comp (measurable_pi_apply _))).pow_const 2 |>.ennreal_ofReal
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (E.weight_nonneg k) (sq_nonneg _))
    (columnPeriodic_weighted_summable E.weight E.cell.ψ E.weight_nonneg hs _),
    E.lintegral_configurationLaw hG]
  apply tsum_congr
  intro k
  rw [ENNReal.ofReal_mul (E.weight_nonneg k)]
  congr 1
  rw [← tagMult_lintegral (tagSlot (particles_succ M hl)) ha hK (E.cell.ψ k)]
  apply lintegral_congr
  intro c
  rw [mul_comm]

private theorem columnPeriodic_ofReal_weighted_translate (E : GroundCell M l hl) (t : Cell)
    {a : Cell → ℝ} (ha : Measurable a) {K : ℝ} (hK : ∀ x, |a x| ≤ K) :
    ENNReal.ofReal (∑' k, E.weight k * ‖tagMult (Λ.supercell l hl)
      (tagSlot (particles_succ M hl)) ha hK
      (spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k))‖ ^ 2) =
    ∫⁻ c, ENNReal.ofReal (a ((c (tagSlot (particles_succ M hl))).1 + t) ^ 2)
      ∂E.configurationLaw := by
  have hs : Summable (fun k => E.weight k *
      ‖spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)‖ ^ 2) := by
    have hn (k : ℕ) : ‖spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)‖ = 1 :=
      ((spatialTranslate (Λ.supercell l hl) (-t)).norm_map _).trans (E.cell.ortho.norm_eq_one k)
    simpa only [hn, one_pow, mul_one] using E.weight_sum.summable
  have hG : Measurable (fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      ENNReal.ofReal (a ((c (tagSlot (particles_succ M hl))).1 + t) ^ 2)) :=
    (ha.comp ((measurable_fst.comp (measurable_pi_apply _)).add measurable_const)).pow_const 2
      |>.ennreal_ofReal
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (E.weight_nonneg k) (sq_nonneg _))
    (columnPeriodic_weighted_summable E.weight
      (fun k => spatialTranslate (Λ.supercell l hl) (-t) (E.cell.ψ k)) E.weight_nonneg hs _),
    E.lintegral_configurationLaw hG]
  apply tsum_congr
  intro k
  rw [ENNReal.ofReal_mul (E.weight_nonneg k)]
  congr 1
  rw [columnPeriodic_tagMult_translate t ha hK]
  apply lintegral_congr
  intro c
  rw [mul_comm]

private theorem columnPeriodic_bounded (E : GroundCell M l hl) (t : Cell) (ht : l • t = 0)
    {a : Cell → ℝ} (ha : Measurable a) {K : ℝ} (hK : ∀ x, |a x| ≤ K) :
    (∫⁻ c, ENNReal.ofReal (a ((c (tagSlot (particles_succ M hl))).1 + t) ^ 2)
      ∂E.configurationLaw) =
    ∫⁻ c, ENNReal.ofReal (a (c (tagSlot (particles_succ M hl))).1 ^ 2)
      ∂E.configurationLaw := by
  have h := congrArg ENNReal.ofReal (columnPeriodic_weighted_translate E t ht ha hK)
  rw [columnPeriodic_ofReal_weighted_translate, columnPeriodic_ofReal_weighted] at h
  exact h

private def columnPeriodic_root (g : Cell → ℝ≥0∞) (n : ℕ) (x : Cell) : ℝ :=
  Real.sqrt (min (g x) (n : ℝ≥0∞)).toReal

private theorem columnPeriodic_root_meas {g : Cell → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable (columnPeriodic_root g n) :=
  (ENNReal.measurable_toReal.comp (hg.min measurable_const)).sqrt

private theorem columnPeriodic_root_bound (g : Cell → ℝ≥0∞) (n : ℕ) (x : Cell) :
    |columnPeriodic_root g n x| ≤ Real.sqrt n := by
  rw [columnPeriodic_root, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top (ENNReal.natCast_lt_top n).ne (min_le_right _ _))
    (ENNReal.natCast_lt_top n).ne).2 (min_le_right _ _)

private theorem columnPeriodic_root_sq (g : Cell → ℝ≥0∞) (n : ℕ) (x : Cell) :
    ENNReal.ofReal (columnPeriodic_root g n x ^ 2) = min (g x) (n : ℝ≥0∞) := by
  rw [columnPeriodic_root, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_lt_top n).ne
    (min_le_right _ _))

private theorem columnPeriodic_iSup_min (a : ℝ≥0∞) : a = ⨆ n : ℕ, min a (n : ℝ≥0∞) := by
  apply le_antisymm
  · by_cases ha : a = ∞
    · subst a
      simp only [min_eq_right le_top]
      exact ENNReal.iSup_natCast.ge
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ha
      exact le_iSup_of_le n (by rw [min_eq_left hn.le])
  · exact iSup_le fun n => min_le_left _ _

theorem columnDensity_translate (E : GroundCell M l hl) (t : Cell) (ht : l • t = 0)
    {g : Cell → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (x + t) * ‖E.column x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) =
      ∫⁻ x, g x * ‖E.column x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) := by
  have htrunc (n : ℕ) :
      (∫⁻ x, min (g (x + t)) (n : ℝ≥0∞) * ‖E.column x‖ₑ ^ 2
        ∂cellMeasure (Λ.supercell l hl)) =
      ∫⁻ x, min (g x) (n : ℝ≥0∞) * ‖E.column x‖ₑ ^ 2
        ∂cellMeasure (Λ.supercell l hl) := by
    rw [E.lintegral_column (g := fun x => min (g (x + t)) (n : ℝ≥0∞))
      ((hg.comp (measurable_id.add measurable_const)).min measurable_const),
      E.lintegral_column (g := fun x => min (g x) (n : ℝ≥0∞)) (hg.min measurable_const)]
    congr 1
    simpa only [columnPeriodic_root_sq] using
      (columnPeriodic_bounded E t ht (columnPeriodic_root_meas hg n)
        (columnPeriodic_root_bound g n))
  have hleft :
      (∫⁻ x, g (x + t) * ‖E.column x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl)) =
      ⨆ n : ℕ, ∫⁻ x, min (g (x + t)) (n : ℝ≥0∞) * ‖E.column x‖ₑ ^ 2
        ∂cellMeasure (Λ.supercell l hl) := by
    calc
      _ = ∫⁻ x, (⨆ n : ℕ, min (g (x + t)) (n : ℝ≥0∞)) * ‖E.column x‖ₑ ^ 2
          ∂cellMeasure (Λ.supercell l hl) :=
        lintegral_congr fun x => by rw [← columnPeriodic_iSup_min (g (x + t))]
      _ = ∫⁻ x, ⨆ n : ℕ, min (g (x + t)) (n : ℝ≥0∞) * ‖E.column x‖ₑ ^ 2
          ∂cellMeasure (Λ.supercell l hl) := by simp_rw [ENNReal.iSup_mul]
      _ = _ := by
        apply lintegral_iSup'
        · intro n
          exact (((hg.comp (measurable_id.add measurable_const)).min measurable_const).mul
            (E.column_stronglyMeasurable.eNorm.pow_const 2)).aemeasurable
        · exact ae_of_all _ fun x m n hmn => by
            dsimp only
            gcongr
  have hright :
      (∫⁻ x, g x * ‖E.column x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl)) =
      ⨆ n : ℕ, ∫⁻ x, min (g x) (n : ℝ≥0∞) * ‖E.column x‖ₑ ^ 2
        ∂cellMeasure (Λ.supercell l hl) := by
    calc
      _ = ∫⁻ x, (⨆ n : ℕ, min (g x) (n : ℝ≥0∞)) * ‖E.column x‖ₑ ^ 2
          ∂cellMeasure (Λ.supercell l hl) :=
        lintegral_congr fun x => by rw [← columnPeriodic_iSup_min (g x)]
      _ = ∫⁻ x, ⨆ n : ℕ, min (g x) (n : ℝ≥0∞) * ‖E.column x‖ₑ ^ 2
          ∂cellMeasure (Λ.supercell l hl) := by simp_rw [ENNReal.iSup_mul]
      _ = _ := by
        apply lintegral_iSup'
        · intro n
          exact ((hg.min measurable_const).mul
            (E.column_stronglyMeasurable.eNorm.pow_const 2)).aemeasurable
        · exact ae_of_all _ fun x m n hmn => by
            dsimp only
            gcongr
  rw [hleft, hright]
  exact iSup_congr htrunc

end GroundCell
end ThermalCrystals.Ground
