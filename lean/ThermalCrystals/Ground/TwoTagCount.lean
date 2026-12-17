import ThermalCrystals.Ground.TwoColumnGraph
import ThermalCrystals.Ground.TwoHoleMask
import ThermalCrystals.Ground.GroundTaggedHessian

/-!
# Spectator count moments of the two-tag column

For the two-annihilation column `F₂ = E.twoColumn hN` and a window `U`, let
`twoCountMul S n U b` be multiplication by `(1 + N_U)^b` on `ColumnSpace' S n`, where `N_U`
counts the spectators in `U`. This file bounds

  `∫∫_{A × B} ‖(1 + N_U)^b F₂(x, y)‖² dx dy`

on the actual ground ensembles.

* `GroundCell.lintegral_twoLevelColumnFun_weighted`: the two-tag column norm with a weight
  `H` on the joined configuration (Tonelli, mirror of `lintegral_twoLevelColumnFun`).
* `GroundCell.lintegral_configurationLaw_perm`: the ground law is invariant under every
  relabelling of the electrons (antisymmetry of every `ψ_k`).
* `GroundCell.pair_symmetrize`: tag symmetry, `N (N - 1) ∫ 1_A(c₀) 1_B(c₁) K ≤ ∫ N_A N_B K` for
  any permutation invariant `K`.
* `GroundCell.twoTag_count_le_law`: the deterministic bound
  `∫∫_{A × B} ‖(1 + N_U)^b F₂‖² ≤ ∫ N_A N_B (1 + N_U)^{2b} d(law)`.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-! ## The spectator count multiplier -/

section Weight

variable (S : Lattice) {n : ℕ}

/-- Number of spectators of a two-tag column index in `U`. -/
def twoSpecCount (U : Set Cell) (p : ColumnIndex' n) : ℝ :=
  ∑ i, U.indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1

/-- The count weight `(1 + N_U)^b` on two-tag column indices. -/
def twoCountWeight (U : Set Cell) (b : ℕ) (n : ℕ) (p : ColumnIndex' n) : ℝ :=
  (1 + twoSpecCount U p) ^ b

variable {S}

theorem twoSpecCount_nonneg (U : Set Cell) (p : ColumnIndex' n) : 0 ≤ twoSpecCount U p :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem twoSpecCount_le (U : Set Cell) (p : ColumnIndex' n) : twoSpecCount U p ≤ n := by
  unfold twoSpecCount
  calc (∑ i, U.indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = n := by simp

theorem measurable_twoSpecCount {U : Set Cell} (hU : MeasurableSet U) :
    Measurable (twoSpecCount (n := n) U) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hU).comp
      (measurable_fst.comp ((measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))

theorem measurable_twoCountWeight {U : Set Cell} (hU : MeasurableSet U) (b : ℕ) :
    Measurable (twoCountWeight U b n) :=
  ((measurable_twoSpecCount hU).const_add 1).pow_const b

theorem abs_twoCountWeight_le (U : Set Cell) (b : ℕ) (p : ColumnIndex' n) :
    |twoCountWeight U b n p| ≤ (1 + n) ^ b := by
  have h0 := twoSpecCount_nonneg U p
  rw [twoCountWeight, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by linarith) (by linarith [twoSpecCount_le U p]) b

variable (S)

/-- Multiplication by `(1 + N_U)^b` on the two-tag column space. -/
def twoCountMul (n : ℕ) (U : Set Cell) (b : ℕ) : ColumnSpace' S n →L[ℂ] ColumnSpace' S n :=
  spectatorMul' S n (twoCountWeight U b n)

variable {S}

theorem twoCountMul_coe {U : Set Cell} (hU : MeasurableSet U) (b : ℕ) (u : ColumnSpace' S n) :
    twoCountMul S n U b u =ᵐ[columnMeasure' S n] fun p => (twoCountWeight U b n p : ℂ) * u p :=
  spectatorMul'_coe (measurable_twoCountWeight hU b) (abs_twoCountWeight_le U b) u

end Weight

/-! ## Spectator slots -/

section Spectators

variable {N n : ℕ}

/-- The slot of spectator `i`. -/
def spectatorSlot (hN : N = n + 2) (i : Fin n) : Fin N := ⟨i + 2, by omega⟩

theorem spectatorSlot_injective (hN : N = n + 2) : Injective (spectatorSlot hN) := by
  intro i j h
  simp only [spectatorSlot, Fin.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Fin.ext h

theorem twoTagJoin_spectator (hN : N = n + 2)
    (w : ((Cell × Fin 2) × (Cell × Fin 2)) × (Fin n → Cell × Fin 2)) (i : Fin n) :
    twoTagJoin hN w (spectatorSlot hN i) = w.2 i := by
  have hN' : N = (n + 1) + 1 := by omega
  simp only [twoTagJoin, MeasurableEquiv.coe_trans, Function.comp_apply, tagJoin_apply]
  have h1 : Fin.cast hN' (spectatorSlot hN i) = Fin.succ (Fin.succ i) := by
    ext; simp [spectatorSlot]
  rw [h1, Fin.cons_succ]
  change tagJoin (N := n + 1) (n := n) rfl (w.1.2, w.2) i.succ = w.2 i
  rw [tagJoin_apply]
  change (Fin.cons w.1.2 w.2 : Fin (n + 1) → Cell × Fin 2) i.succ = w.2 i
  rw [Fin.cons_succ]

theorem taggedCount_eq_sum (U : Set Cell) (c : Fin N → Cell × Fin 2) :
    taggedCount U c = ∑ i, U.indicator (fun _ => (1 : ℝ)) (c i).1 := by
  classical
  simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]

theorem taggedCount_perm (U : Set Cell) (σ : Equiv.Perm (Fin N)) (c : Fin N → Cell × Fin 2) :
    taggedCount U (c ∘ σ) = taggedCount U c := by
  rw [taggedCount_eq_sum, taggedCount_eq_sum]
  exact Equiv.sum_comp σ (fun i => U.indicator (fun _ => (1 : ℝ)) (c i).1)

theorem twoSpecCount_le_taggedCount (hN : N = n + 2) (U : Set Cell)
    (w : ((Cell × Fin 2) × (Cell × Fin 2)) × (Fin n → Cell × Fin 2)) (k : ℕ) (σ τ : Fin 2) :
    twoSpecCount U ((k, σ, τ, w.2) : ColumnIndex' n) ≤ taggedCount U (twoTagJoin hN w) := by
  classical
  rw [taggedCount_eq_sum, twoSpecCount]
  let e : Fin n ↪ Fin N := ⟨spectatorSlot hN, spectatorSlot_injective hN⟩
  have hsum : (∑ i : Fin n, U.indicator (fun _ => (1 : ℝ)) (w.2 i).1) =
      ∑ j ∈ Finset.univ.map e, U.indicator (fun _ => (1 : ℝ)) (twoTagJoin hN w j).1 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = U.indicator (fun _ => (1 : ℝ)) (twoTagJoin hN w (spectatorSlot hN i)).1
    rw [twoTagJoin_spectator]
  change (∑ i : Fin n, U.indicator (fun _ => (1 : ℝ)) (w.2 i).1) ≤ _
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Two ordered distinct slots can be moved to any two ordered distinct slots. -/
theorem exists_perm_pair {α : Type*} [DecidableEq α] {a b i j : α} (hab : a ≠ b)
    (hij : i ≠ j) : ∃ σ : Equiv.Perm α, σ a = i ∧ σ b = j := by
  refine ⟨Equiv.swap a i * Equiv.swap b (Equiv.swap a i j), ?_, ?_⟩
  · have hne : a ≠ Equiv.swap a i j := by
      intro h
      apply hij
      have h' := congrArg (Equiv.swap a i) h
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h'
      exact h'
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hne, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

end Spectators

/-! ## Counting in ℝ≥0∞ -/

/-- The number of electrons in `U`, as an extended nonnegative real. -/
def configCountE {N : ℕ} (U : Set Cell) (c : Fin N → Cell × Fin 2) : ℝ≥0∞ :=
  ∑ i, U.indicator (1 : Cell → ℝ≥0∞) (c i).1

theorem measurable_configCountE {N : ℕ} {U : Set Cell} (hU : MeasurableSet U) :
    Measurable (configCountE (N := N) U) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))

theorem configCountE_eq_ofReal {N : ℕ} (U : Set Cell) (c : Fin N → Cell × Fin 2) :
    configCountE U c = ENNReal.ofReal (taggedCount U c) := by
  rw [taggedCount_eq_sum, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _), configCountE]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (c i).1 ∈ U <;> simp [h]

private theorem eNorm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ 2 μ) :
    ‖g‖ₑ ^ 2 = ∫⁻ c, ‖g c‖ₑ ^ 2 ∂μ := by
  have hfin := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have h := norm_sq_toLp (Lp.memLp g)
  rw [Lp.toLp_coeFn, integral_norm_sq_eq_lintegral (Lp.aestronglyMeasurable g)] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h, ENNReal.ofReal_toReal hfin.ne]

private theorem eNorm_real_sq (w : ℝ) : ‖(w : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (w ^ 2) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "NN" => M.q * l ^ 3

/-! ## Weighted two-tag column norm -/

/-- Weighted two-tag column norm for an arbitrary family in the same ground mixture. -/
theorem lintegral_twoLevelColumnFun_weighted_family (hN : 2 ≤ NN) (f : ℕ → SpaceSpinL2 (Λ.supercell l hl) NN)
    {H : (Fin NN → Cell × Fin 2) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ xy, ∫⁻ p, ‖E.twoLevelColumnFun hN f xy p‖ₑ ^ 2 *
        H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, p.2)))
          ∂columnMeasure' (Λ.supercell l hl) (NN - 2)
        ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) =
      ∑' k, ENNReal.ofReal (E.weight k) * ((NN : ℕ) * (NN - 1 : ℕ)) *
        ∫⁻ c, ‖f k c‖ₑ ^ 2 * H c ∂fermionConfigMeasure (Λ.supercell l hl) NN := by
  have hmeas := (E.twoLevelColumnFun_stronglyMeasurable hN f).measurable.eNorm.pow_const 2
  have hψ (k : ℕ) : Measurable fun c => ‖f k c‖ₑ ^ 2 * H c :=
    ((Lp.stronglyMeasurable (f k)).measurable.eNorm.pow_const 2).mul hH
  have hz (k : ℕ) : Measurable fun p : (Cell × Cell) ×
      (Fin 2 × (Fin 2 × (Fin (NN - 2) → Cell × Fin 2))) =>
      ‖f k (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) p))‖ₑ ^ 2 *
        H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) p)) :=
    (hψ k).comp ((twoTagJoin (n := NN - 2) (by omega)).measurable.comp
      (twoTagArrange (NN - 2)).measurable)
  have hin (xy : Cell × Cell) :
      ∫⁻ p, ‖E.twoLevelColumnFun hN f xy p‖ₑ ^ 2 *
          H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, p.2)))
          ∂columnMeasure' (Λ.supercell l hl) (NN - 2) =
        ∑' k, ENNReal.ofReal (E.weight k) * ((NN : ℕ) * (NN - 1 : ℕ)) *
          ∫⁻ z, ‖f k (twoTagJoin (n := NN - 2) (by omega)
              (twoTagArrange (NN - 2) (xy, z)))‖ₑ ^ 2 *
              H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, z)))
            ∂((Measure.count : Measure (Fin 2)).prod
              ((Measure.count : Measure (Fin 2)).prod
                (fermionConfigMeasure (Λ.supercell l hl) (NN - 2)))) := by
    have hm : Measurable fun p : ColumnIndex' (NN - 2) =>
        ‖E.twoLevelColumnFun hN f xy p‖ₑ ^ 2 *
          H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, p.2))) := by
      have h1 : Measurable fun p : ColumnIndex' (NN - 2) =>
          ‖uncurry (E.twoLevelColumnFun hN f) (xy, p)‖ₑ ^ 2 :=
        hmeas.comp measurable_prodMk_left
      have h2 : Measurable fun p : ColumnIndex' (NN - 2) =>
          H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, p.2))) :=
        hH.comp ((twoTagJoin (n := NN - 2) (by omega)).measurable.comp
          ((twoTagArrange (NN - 2)).measurable.comp (measurable_const.prodMk measurable_snd)))
      exact h1.mul h2
    rw [lintegral_prod _ hm.aemeasurable, lintegral_count]
    refine tsum_congr fun k => ?_
    have hzx : Measurable fun z : Fin 2 × (Fin 2 × (Fin (NN - 2) → Cell × Fin 2)) =>
        ‖f k (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, z)))‖ₑ ^ 2 *
          H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, z))) :=
      (hz k).comp measurable_prodMk_left
    have hpt (z : Fin 2 × (Fin 2 × (Fin (NN - 2) → Cell × Fin 2))) :
        ‖E.twoLevelColumnFun hN f xy (k, z)‖ₑ ^ 2 *
            H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, z))) =
          ENNReal.ofReal (E.weight k) * ((NN : ℕ) * (NN - 1 : ℕ)) *
            (‖f k (twoTagJoin (n := NN - 2) (by omega)
              (twoTagArrange (NN - 2) (xy, z)))‖ₑ ^ 2 *
              H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, z)))) := by
      rw [← mul_assoc]
      congr 1
      exact E.eNorm_sq_twoEntry k _
    rw [lintegral_congr hpt, lintegral_const_mul _ hzx]
  simp_rw [hin]
  rw [lintegral_tsum fun k => (((hz k).lintegral_prod_right').const_mul _).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul _ (hz k).lintegral_prod_right', ← lintegral_prod _ (hz k).aemeasurable,
    (measurePreserving_twoTagJoin_arrange (Λ.supercell l hl) (n := NN - 2)
      (by omega)).lintegral_comp (hψ k)]

/-- **Weighted two-tag column norm.** -/
theorem lintegral_twoLevelColumnFun_weighted (hN : 2 ≤ NN)
    {H : (Fin NN → Cell × Fin 2) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ xy, ∫⁻ p, ‖E.twoLevelColumnFun hN E.cell.ψ xy p‖ₑ ^ 2 *
        H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, p.2)))
          ∂columnMeasure' (Λ.supercell l hl) (NN - 2)
        ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) =
      ∑' k, ENNReal.ofReal (E.weight k) * ((NN : ℕ) * (NN - 1 : ℕ)) *
        ∫⁻ c, ‖E.cell.ψ k c‖ₑ ^ 2 * H c ∂fermionConfigMeasure (Λ.supercell l hl) NN :=
  E.lintegral_twoLevelColumnFun_weighted_family hN E.cell.ψ hH

/-- The weighted column norm as `N (N - 1)` times a ground average. -/
theorem lintegral_twoLevelColumnFun_weighted_law (hN : 2 ≤ NN)
    {H : (Fin NN → Cell × Fin 2) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ xy, ∫⁻ p, ‖E.twoLevelColumnFun hN E.cell.ψ xy p‖ₑ ^ 2 *
        H (twoTagJoin (n := NN - 2) (by omega) (twoTagArrange (NN - 2) (xy, p.2)))
          ∂columnMeasure' (Λ.supercell l hl) (NN - 2)
        ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) =
      ((NN : ℕ) * (NN - 1 : ℕ)) * ∫⁻ c, H c ∂E.configurationLaw := by
  rw [E.lintegral_twoLevelColumnFun_weighted hN hH, E.lintegral_configurationLaw hH,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hk : (fun c => ‖E.cell.ψ k c‖ₑ ^ 2 * H c) =
      fun c => ENNReal.ofReal (‖E.cell.ψ k c‖ ^ 2) * H c := by
    funext c
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hk]
  ring

/-! ## Relabelling invariance and tag symmetry -/

/-- The ground law is invariant under relabelling the electrons. -/
theorem lintegral_configurationLaw_perm (σ : Equiv.Perm (Fin NN))
    {G : (Fin NN → Cell × Fin 2) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ c, G (c ∘ σ) ∂E.configurationLaw = ∫⁻ c, G c ∂E.configurationLaw := by
  have hσ : Measurable fun c : Fin NN → Cell × Fin 2 => c ∘ σ :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  have hGσ : Measurable fun c : Fin NN → Cell × Fin 2 => G (c ∘ σ) := hG.comp hσ
  rw [E.lintegral_configurationLaw hGσ, E.lintegral_configurationLaw hG]
  refine tsum_congr fun k => ?_
  congr 1
  exact lintegral_perm_of_fermion (E.member_fermion k) σ hG

/-- **Tag symmetry.** For a relabelling invariant weight `K`, the ordered pair of the first two
electrons, weighted by `N (N - 1)`, is dominated by the product of the counts. -/
theorem pair_symmetrize (hN : 2 ≤ NN) {A B : Set Cell} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {K : (Fin NN → Cell × Fin 2) → ℝ≥0∞} (hK : Measurable K)
    (hperm : ∀ (σ : Equiv.Perm (Fin NN)) c, K (c ∘ σ) = K c) :
    ((NN : ℕ) * (NN - 1 : ℕ) : ℝ≥0∞) *
        ∫⁻ c, A.indicator 1 (c ⟨0, by omega⟩).1 * B.indicator 1 (c ⟨1, by omega⟩).1 * K c
          ∂E.configurationLaw ≤
      ∫⁻ c, configCountE A c * configCountE B c * K c ∂E.configurationLaw := by
  classical
  let G : (Fin NN → Cell × Fin 2) → Fin NN × Fin NN → ℝ≥0∞ := fun c q =>
    A.indicator 1 (c q.1).1 * B.indicator 1 (c q.2).1 * K c
  have hG (q : Fin NN × Fin NN) : Measurable fun c => G c q :=
    (((measurable_const.indicator hA).comp (measurable_fst.comp (measurable_pi_apply q.1))).mul
      ((measurable_const.indicator hB).comp (measurable_fst.comp (measurable_pi_apply q.2)))).mul hK
  let i0 : Fin NN := ⟨0, by omega⟩
  let i1 : Fin NN := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have heach (q : Fin NN × Fin NN) (hq : q ∈ (Finset.univ : Finset (Fin NN)).offDiag) :
      ∫⁻ c, G c (i0, i1) ∂E.configurationLaw = ∫⁻ c, G c q ∂E.configurationLaw := by
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_pair h01 (Finset.mem_offDiag.1 hq).2.2
    rw [← E.lintegral_configurationLaw_perm σ (hG (i0, i1))]
    refine lintegral_congr fun c => ?_
    simp only [G, Function.comp_apply, hσ0, hσ1, hperm]
  have hcard : ((NN : ℕ) * (NN - 1 : ℕ) : ℝ≥0∞) =
      ((Finset.univ : Finset (Fin NN)).offDiag.card : ℝ≥0∞) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one]
    push_cast
    ring
  calc ((NN : ℕ) * (NN - 1 : ℕ) : ℝ≥0∞) * ∫⁻ c, G c (i0, i1) ∂E.configurationLaw
      = ∑ q ∈ (Finset.univ : Finset (Fin NN)).offDiag, ∫⁻ c, G c q ∂E.configurationLaw := by
        rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl heach
    _ = ∫⁻ c, ∑ q ∈ (Finset.univ : Finset (Fin NN)).offDiag, G c q ∂E.configurationLaw :=
        (lintegral_finsetSum _ fun q _ => hG q).symm
    _ ≤ ∫⁻ c, ∑ q : Fin NN × Fin NN, G c q ∂E.configurationLaw :=
        lintegral_mono fun c => Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    _ = ∫⁻ c, configCountE A c * configCountE B c * K c ∂E.configurationLaw := by
        refine lintegral_congr fun c => ?_
        simp only [G, configCountE, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm

/-! ## The deterministic bound -/

/-- The ground average controlling the two-tag count moment. -/
def twoTagCountLaw (A B U : Set Cell) (b : ℕ) : ℝ≥0∞ :=
  ∫⁻ c, configCountE A c * configCountE B c *
    ENNReal.ofReal ((1 + taggedCount U c) ^ (2 * b)) ∂E.configurationLaw

/-- **Deterministic two-tag count bound.** -/
theorem twoTag_count_le_law (hN : 2 ≤ NN) {A B U : Set Cell} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hU : MeasurableSet U) (b : ℕ) :
    ∫⁻ xy in A ×ˢ B, ‖twoCountMul (Λ.supercell l hl) (NN - 2) U b (E.twoColumn hN xy)‖ₑ ^ 2
        ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) ≤
      E.twoTagCountLaw A B U b := by
  classical
  have hN' : NN = (NN - 2) + 2 := by omega
  let F := E.twoLevelColumnFun hN E.cell.ψ
  let w := twoCountWeight U b (NN - 2)
  let K : (Fin NN → Cell × Fin 2) → ℝ≥0∞ := fun c =>
    ENNReal.ofReal ((1 + taggedCount U c) ^ (2 * b))
  have hK : Measurable K :=
    ENNReal.measurable_ofReal.comp (((measurable_taggedCount hU).const_add 1).pow_const _)
  let H : (Fin NN → Cell × Fin 2) → ℝ≥0∞ := fun c =>
    A.indicator 1 (c ⟨0, by omega⟩).1 * B.indicator 1 (c ⟨1, by omega⟩).1 * K c
  have hH : Measurable H :=
    (((measurable_const.indicator hA).comp (measurable_fst.comp (measurable_pi_apply _))).mul
      ((measurable_const.indicator hB).comp
        (measurable_fst.comp (measurable_pi_apply _)))).mul hK
  -- the multiplier at almost every pair of tag positions
  have hslice := ae_memLp_slice (E.twoLevelColumnFun_stronglyMeasurable hN E.cell.ψ)
    (E.twoLevelColumnFun_lintegral_lt_top hN E.cell.ψ)
  have hae : ∀ᵐ xy ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))),
      ‖twoCountMul (Λ.supercell l hl) (NN - 2) U b (E.twoColumn hN xy)‖ₑ ^ 2 =
        ∫⁻ p, ‖(w p : ℂ)‖ₑ ^ 2 * ‖F xy p‖ₑ ^ 2 ∂columnMeasure' (Λ.supercell l hl) (NN - 2) := by
    filter_upwards [hslice] with xy hxy
    rw [eNorm_sq_Lp]
    refine lintegral_congr_ae ?_
    filter_upwards [twoCountMul_coe hU b (E.twoColumn hN xy),
      coeFn_curryL2 (ν := columnMeasure' (Λ.supercell l hl) (NN - 2)) hxy] with p h₁ h₂
    rw [h₁]
    change ‖(w p : ℂ) * (E.twoColumn hN xy) p‖ₑ ^ 2 = _
    rw [E.twoColumn_eq_twoLevelColumn hN]
    change ‖(w p : ℂ) * (curryL2 (columnMeasure' (Λ.supercell l hl) (NN - 2))
      (E.twoLevelColumnFun hN E.cell.ψ) xy) p‖ₑ ^ 2 = _
    rw [h₂, eNorm_mul, mul_pow]
  -- pointwise domination by the joined weight
  have hpt (xy : Cell × Cell) (p : ColumnIndex' (NN - 2)) (hxy : xy ∈ A ×ˢ B) :
      ‖(w p : ℂ)‖ₑ ^ 2 * ‖F xy p‖ₑ ^ 2 ≤
        ‖F xy p‖ₑ ^ 2 * H (twoTagJoin hN' (twoTagArrange (NN - 2) (xy, p.2))) := by
    rw [mul_comm]
    refine mul_le_mul' le_rfl ?_
    have h0 : (twoTagJoin hN' (twoTagArrange (NN - 2) (xy, p.2)) ⟨0, by omega⟩).1 = xy.1 := by
      have := twoTagJoin_first hN' (twoTagArrange (NN - 2) (xy, p.2))
      exact congrArg Prod.fst this
    have h1 : (twoTagJoin hN' (twoTagArrange (NN - 2) (xy, p.2)) ⟨1, by omega⟩).1 = xy.2 := by
      have := twoTagJoin_second hN' (twoTagArrange (NN - 2) (xy, p.2))
      exact congrArg Prod.fst this
    simp only [H, h0, h1, Set.indicator_of_mem hxy.1, Set.indicator_of_mem hxy.2,
      Pi.one_apply, one_mul]
    rw [eNorm_real_sq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs : twoSpecCount U p ≤
        taggedCount U (twoTagJoin hN' (twoTagArrange (NN - 2) (xy, p.2))) :=
      twoSpecCount_le_taggedCount hN' U (twoTagArrange (NN - 2) (xy, p.2)) p.1 p.2.1 p.2.2.1
    have hs0 := twoSpecCount_nonneg U p
    change ((1 + twoSpecCount U p) ^ b) ^ 2 ≤ _
    rw [← pow_mul, mul_comm b 2]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hmeasF := (E.twoLevelColumnFun_stronglyMeasurable hN E.cell.ψ).measurable.eNorm.pow_const 2
  calc ∫⁻ xy in A ×ˢ B, ‖twoCountMul (Λ.supercell l hl) (NN - 2) U b (E.twoColumn hN xy)‖ₑ ^ 2
        ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl)))
      = ∫⁻ xy in A ×ˢ B, ∫⁻ p, ‖(w p : ℂ)‖ₑ ^ 2 * ‖F xy p‖ₑ ^ 2
          ∂columnMeasure' (Λ.supercell l hl) (NN - 2)
          ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) :=
        lintegral_congr_ae (ae_restrict_of_ae hae)
    _ ≤ ∫⁻ xy, ∫⁻ p, ‖F xy p‖ₑ ^ 2 * H (twoTagJoin hN' (twoTagArrange (NN - 2) (xy, p.2)))
          ∂columnMeasure' (Λ.supercell l hl) (NN - 2)
          ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) := by
        exact (setLIntegral_mono' (hA.prod hB) fun xy hxy =>
          lintegral_mono fun p => hpt xy p hxy).trans (setLIntegral_le_lintegral _ _)
    _ = ((NN : ℕ) * (NN - 1 : ℕ)) * ∫⁻ c, H c ∂E.configurationLaw :=
        E.lintegral_twoLevelColumnFun_weighted_law hN hH
    _ ≤ E.twoTagCountLaw A B U b :=
        E.pair_symmetrize hN hA hB hK fun σ c => by simp only [K, taggedCount_perm]

/-! ## Moments from the ground count moment -/

omit E in
theorem taggedCount_nonneg' {N : ℕ} (U : Set Cell) (x : Fin N → Cell × Fin 2) :
    0 ≤ taggedCount U x := by
  rw [taggedCount_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

omit E in
theorem taggedCount_le' {N : ℕ} (U : Set Cell) (x : Fin N → Cell × Fin 2) :
    taggedCount U x ≤ N := by
  rw [taggedCount_eq_sum]
  calc (∑ i, U.indicator (fun _ => (1 : ℝ)) (x i).1) ≤ ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = N := by simp

omit E in
theorem taggedCount_mono' {N : ℕ} {U V : Set Cell} (h : U ⊆ V) (x : Fin N → Cell × Fin 2) :
    taggedCount U x ≤ taggedCount V x := by
  rw [taggedCount_eq_sum, taggedCount_eq_sum]
  exact Finset.sum_le_sum fun i _ => Set.indicator_le_indicator_of_subset h
    (fun _ => zero_le_one) _

private theorem count_pow_lintegral_le_aux (m : ℕ) {V : Set Cell}
    {small : (Fin NN → Cell × Fin 2) → ℝ} (hsm : Measurable small) (hs0 : ∀ x, 0 ≤ small x)
    (hsN : ∀ x, small x ≤ ((NN : ℕ) : ℝ)) (hmono : ∀ x, taggedCount V x ≤ small x) {b Eb : ℝ} (hb : 0 < b)
    (hE : (∫ x, Real.exp (b * (small x) ^ (5/4:ℝ)) ∂E.configurationLaw) ≤ Eb) :
    ∫⁻ x, ENNReal.ofReal ((1 + taggedCount V x) ^ m) ∂E.configurationLaw ≤
      ENNReal.ofReal ((m.factorial * Real.exp (2 * b) / b ^ m) * Eb) := by
  have hCm : 0 ≤ (m.factorial * Real.exp (2 * b) / b ^ m) := by positivity
  have hexp : Integrable (fun x => Real.exp (b * (small x) ^ (5/4:ℝ))) E.configurationLaw := by
    refine Integrable.mono' (integrable_const (Real.exp (b * ((NN : ℕ) : ℝ) ^ (5/4:ℝ)))) ?_ ?_
    · exact (Real.measurable_exp.comp ((hsm.pow_const _).const_mul b)).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      gcongr
      · exact hs0 x
      · exact hsN x
  have hG : Integrable (fun x => (m.factorial * Real.exp (2 * b) / b ^ m) *
      Real.exp (b * (small x) ^ (5/4:ℝ))) E.configurationLaw := hexp.const_mul _
  calc ∫⁻ x, ENNReal.ofReal ((1 + taggedCount V x) ^ m) ∂E.configurationLaw
      ≤ ∫⁻ x, ENNReal.ofReal ((m.factorial * Real.exp (2 * b) / b ^ m) *
          Real.exp (b * (small x) ^ (5/4:ℝ))) ∂E.configurationLaw := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        have h0 := taggedCount_nonneg' V x
        exact (pow_le_pow_left₀ (by linarith) (by linarith [hmono x]) m).trans
          (pow_le_exp_rpow m hb (hs0 x))
    _ = ENNReal.ofReal (∫ x, (m.factorial * Real.exp (2 * b) / b ^ m) *
          Real.exp (b * (small x) ^ (5/4:ℝ)) ∂E.configurationLaw) :=
        (ofReal_integral_eq_lintegral_ofReal hG
          (ae_of_all _ fun x => mul_nonneg hCm (Real.exp_pos _).le)).symm
    _ ≤ ENNReal.ofReal ((m.factorial * Real.exp (2 * b) / b ^ m) * Eb) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hE hCm

/-- A pure count moment of the ground law on a window inside a moment ball. -/
theorem count_pow_lintegral_le (m : ℕ) {V : Set Cell} {z : Phys} {r b Eb : ℝ} (hb : 0 < b)
    (sub : V ⊆ radialCoreBall (Λ.supercell l hl) z r)
    (hE : (∫ x, Real.exp (b * (taggedCount (N := NN) (radialCoreBall (Λ.supercell l hl) z r) x)
      ^ (5/4:ℝ)) ∂E.configurationLaw) ≤ Eb) :
    ∫⁻ x, ENNReal.ofReal ((1 + taggedCount V x) ^ m) ∂E.configurationLaw ≤
      ENNReal.ofReal ((m.factorial * Real.exp (2 * b) / b ^ m) * Eb) :=
  E.count_pow_lintegral_le_aux (V := V)
    (small := taggedCount (N := NN) (radialCoreBall (Λ.supercell l hl) z r)) m
    (measurable_taggedCount (measurableSet_radialCoreBall (Λ.supercell l hl) z r))
    (fun x => taggedCount_nonneg' _ x) (fun x => taggedCount_le' _ x)
    (fun x => taggedCount_mono' sub x) hb hE

end GroundCell

/-- A count-moment constant for the exponent `m`. -/
def twoTagMomentConst (c D : ℝ) (m : ℕ) : ℝ :=
  (m.factorial * Real.exp (2 * (c / 2)) / (c / 2) ^ m) * (D / (1 - Real.exp (-c / 2)))

end ThermalCrystals.Ground
