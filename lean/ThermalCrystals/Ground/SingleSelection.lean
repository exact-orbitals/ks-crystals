module

public import ThermalCrystals.Ground.TwoColumn
public import ThermalCrystals.Ground.TwoHoleMask
public import ThermalCrystals.Ground.ColumnGraph
public import ThermalCrystals.L2Norm

/-!
# Single selection

A one-tag column vector `v ∈ ColumnSpace S n` (tag spin and `n` spectators) gives a
two-tag column whose second tag is the first spectator:

  `(𝒮 v)(y) (k, σ, τ, q) = √n · v (k, σ, ((y, τ), q))`,  `𝒮 v (y) ∈ ColumnSpace' S m`,
  `n = m + 1`.

* `lintegral_holdOneMore`: Tonelli for the map
  `(y, (k, σ, τ, q)) ↦ (k, σ, ((y, τ), q))`.
* `single_selection`: if `|v|²` is invariant under relabelling the spectators,
  then for every `s₀ > 0` and every `c, R`,
  `∫_{B_{s₀}(R)} ‖twoHoleSmooth(c, R, s₀) · (𝒮 v)(y)‖² dy ≤ ‖v‖²`.
  The smooth two-hole mask at radius `s₀` vanishes when a spectator lies in the ball
  `B_{s₀}(R)`, so with `y` in that ball only one spectator of `v` lies there; the factor `n`
  is absorbed by spectator symmetry.
* `GroundCell.holdOneMoreL2_column`: for almost every `x` and almost
  every `y`, `𝒮(F(x))(y) = F₂(x, y)`, with `F = E.column` (one tag, `N - 1` spectators) and
  `F₂ = E.twoColumn hN`.

The ball `B_{s₀}(R)` is the open ball of the cell metric (reduced coordinates), as in
`twoHoleSupport`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

/-! ## The first spectator as second tag -/

section Generic

variable (S : Lattice) {n m : ℕ}

variable {S}

variable (S) in
/-- **Tonelli for `holdOneMore`.** -/
theorem lintegral_holdOneMore (hn : n = m + 1) {g : ColumnIndex n → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y, ∫⁻ p, g (holdOneMore hn (y, p)) ∂twoTagColumnMeasure S m ∂cellMeasure S =
      ∫⁻ p, g p ∂columnMeasure S n := by
  have h := measurePreserving_holdOneMore S hn
  exact (lintegral_prod _ (hg.comp h.measurable).aemeasurable).symm.trans (h.lintegral_comp hg)

/-- A property of almost every one-tag index holds at the image of almost every two-tag index. -/
theorem ae_holdOneMore (hn : n = m + 1) {P : ColumnIndex n → Prop}
    (h : ∀ᵐ p ∂columnMeasure S n, P p) :
    ∀ᵐ y ∂cellMeasure S, ∀ᵐ p ∂twoTagColumnMeasure S m, P (holdOneMore hn (y, p)) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_holdOneMore S hn).quasiMeasurePreserving.ae h)

/-- Joining the second tag and then the first is the two-tag join. -/
theorem tagJoin_tagJoin {N : ℕ} (h1 : N = n + 1) (hn : n = m + 1) (h2 : N = m + 2)
    (a b : Cell × Fin 2) (q : Fin m → Cell × Fin 2) :
    tagJoin h1 (a, tagJoin hn (b, q)) = twoTagJoin h2 ((a, b), q) := by
  subst hn
  subst h1
  rfl

/-! ## The selection -/

variable (S)

/-- Entries of the selected two-tag column. -/
def holdOneMoreFun (hn : n = m + 1) (v : ColumnSpace S n) (y : Cell)
    (p : TwoColumnIndex m) : ℂ :=
  (Real.sqrt n : ℂ) * v (holdOneMore hn (y, p))

/-- **Single selection** `𝒮 v`: the first spectator of `v` becomes the second tag. -/
def holdOneMoreL2 (hn : n = m + 1) (v : ColumnSpace S n) : Cell → ColumnSpace' S m :=
  curryL2 _ (holdOneMoreFun S hn v)

/-- One-tag indices with spectator `j` in `B` and every other spectator outside `B`. -/
def soleSpectatorSet (B : Set Cell) (j : Fin n) : Set (ColumnIndex n) :=
  {p | (p.2.2 j).1 ∈ B ∧ ∀ i, i ≠ j → (p.2.2 i).1 ∉ B}

/-- Relabel the spectators of a one-tag index. -/
def spectatorPermIndex (π : Equiv.Perm (Fin n)) (p : ColumnIndex n) : ColumnIndex n :=
  (p.1, p.2.1, p.2.2 ∘ π)

variable {S}

theorem measurableSet_soleSpectatorSet {B : Set Cell} (hB : MeasurableSet B) (j : Fin n) :
    MeasurableSet (soleSpectatorSet (n := n) B j) := by
  have he : soleSpectatorSet (n := n) B j =
      (fun p : ColumnIndex n => (p.2.2 j).1) ⁻¹' B ∩
        ⋂ i ∈ ({j}ᶜ : Set (Fin n)), (fun p : ColumnIndex n => (p.2.2 i).1) ⁻¹' Bᶜ := by
    ext p
    simp [soleSpectatorSet]
  rw [he]
  have hc (i : Fin n) : Measurable fun p : ColumnIndex n => (p.2.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  exact ((hc j) hB).inter (MeasurableSet.biInter (to_countable _) fun i _ => (hc i) hB.compl)

variable (S) in
theorem measurePreserving_spectatorPermIndex (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (spectatorPermIndex π) (columnMeasure S n) (columnMeasure S n) := by
  have hc : MeasurePreserving (fun c : Fin n → Cell × Fin 2 => c ∘ π)
      (fermionConfigMeasure S n) (fermionConfigMeasure S n) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      π.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have h := (MeasurePreserving.id (Measure.count : Measure ℕ)).prod
    ((MeasurePreserving.id (Measure.count : Measure (Fin 2))).prod hc)
  exact ⟨h.measurable, h.map_eq⟩

theorem spectatorPermIndex_mem_soleSpectatorSet_swap (B : Set Cell) (j₀ j : Fin n)
    (p : ColumnIndex n) :
    spectatorPermIndex (Equiv.swap j₀ j) p ∈ soleSpectatorSet B j ↔
      p ∈ soleSpectatorSet B j₀ := by
  simp only [soleSpectatorSet, spectatorPermIndex, Set.mem_ofPred_eq, Function.comp_apply,
    Equiv.swap_apply_right]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have hne : Equiv.swap j₀ j i ≠ j := by
      intro h
      apply hi
      have := congrArg (Equiv.swap j₀ j) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    have := h2 _ hne
    rwa [Equiv.swap_apply_self] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => h2 _ fun h => hi ?_⟩
    have h' : Equiv.swap j₀ j i = Equiv.swap j₀ j j := by rw [h, Equiv.swap_apply_right]
    exact (Equiv.swap j₀ j).injective h'

/-- **Spectator symmetry.** For `v` with relabelling-invariant `|v|²`, the event "spectator
`j₀` alone in `B`" carries at most a `1/n` share of the mass. -/
theorem nsmul_sole_le (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖)
    {B : Set Cell} (hB : MeasurableSet B) (j₀ : Fin n) :
    (n : ℝ≥0∞) * ∫⁻ p, (soleSpectatorSet B j₀).indicator (fun p => ‖v p‖ₑ ^ 2) p
        ∂columnMeasure S n ≤ ∫⁻ p, ‖v p‖ₑ ^ 2 ∂columnMeasure S n := by
  classical
  let f : ColumnIndex n → ℝ≥0∞ := fun p => ‖v p‖ₑ ^ 2
  have hf : Measurable f := (Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2
  have hfj (j : Fin n) : Measurable ((soleSpectatorSet B j).indicator f) :=
    hf.indicator (measurableSet_soleSpectatorSet hB j)
  have heach (j : Fin n) :
      ∫⁻ p, (soleSpectatorSet B j₀).indicator f p ∂columnMeasure S n =
        ∫⁻ p, (soleSpectatorSet B j).indicator f p ∂columnMeasure S n := by
    rw [← (measurePreserving_spectatorPermIndex S (Equiv.swap j₀ j)).lintegral_comp (hfj j)]
    refine lintegral_congr_ae ?_
    filter_upwards [hsym (Equiv.swap j₀ j)] with p hp
    have hfp : f (spectatorPermIndex (Equiv.swap j₀ j) p) = f p := by
      simp only [f, ← ofReal_norm, hp]
    by_cases hm : p ∈ soleSpectatorSet B j₀
    · have hm' := (spectatorPermIndex_mem_soleSpectatorSet_swap B j₀ j p).2 hm
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm', hfp]
    · have hm' : spectatorPermIndex (Equiv.swap j₀ j) p ∉ soleSpectatorSet B j :=
        fun h => hm ((spectatorPermIndex_mem_soleSpectatorSet_swap B j₀ j p).1 h)
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
  have hsum (p : ColumnIndex n) : ∑ j, (soleSpectatorSet B j).indicator f p ≤ f p := by
    by_cases h : ∃ j, p ∈ soleSpectatorSet B j
    · obtain ⟨j₁, hj₁⟩ := h
      rw [Finset.sum_eq_single j₁ (fun j _ hj => Set.indicator_of_notMem
        (s := soleSpectatorSet B j) (fun hpj : p ∈ soleSpectatorSet B j => hj₁.2 j hj hpj.1) f)
        (by simp), Set.indicator_of_mem hj₁]
    · push Not at h
      rw [Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (h j) _]
      exact zero_le
  calc (n : ℝ≥0∞) * ∫⁻ p, (soleSpectatorSet B j₀).indicator f p ∂columnMeasure S n
      = ∑ j : Fin n, ∫⁻ p, (soleSpectatorSet B j).indicator f p ∂columnMeasure S n := by
        rw [← Finset.sum_congr rfl fun j _ => heach j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ = ∫⁻ p, ∑ j, (soleSpectatorSet B j).indicator f p ∂columnMeasure S n :=
        (lintegral_finsetSum _ fun j _ => hfj j).symm
    _ ≤ ∫⁻ p, f p ∂columnMeasure S n := lintegral_mono hsum

theorem holdOneMore_mem_sole (hn : n = m + 1) {B : Set Cell} {y : Cell} (hy : y ∈ B)
    {p : TwoColumnIndex m} (hp : ∀ i, (p.2.2.2 i).1 ∉ B) :
    holdOneMore hn (y, p) ∈ soleSpectatorSet B (tagIndex hn) := by
  refine ⟨?_, fun i hi => ?_⟩
  · change (tagJoin hn ((y, p.2.2.1), p.2.2.2) (tagIndex hn)).1 ∈ B
    rw [tagJoin_tagIndex]
    exact hy
  · change (tagJoin hn ((y, p.2.2.1), p.2.2.2) i).1 ∉ B
    rw [tagJoin_apply]
    have hne : Fin.cast hn i ≠ 0 := by
      intro h
      apply hi
      ext
      simp only [tagIndex, Fin.val_cast]
      have := congrArg Fin.val h
      simpa using this
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 hne
    rw [← hk, Fin.cons_succ]
    exact hp k

theorem twoHoleSmooth_eq_zero_of_mem_ball {c R : Cell} {s₀ : ℝ} (hs : 0 < s₀)
    {p : TwoColumnIndex m} (hp : ∃ i, (p.2.2.2 i).1 ∈ Metric.ball R s₀) :
    twoHoleSmooth c R s₀ m p = 0 := by
  apply twoHoleSmooth_eq_zero hs
  rw [twoHoleSymbol, Set.indicator_of_notMem]
  intro hsupp
  obtain ⟨i, hi⟩ := hp
  have h1 := (hsupp i).2
  rw [Metric.mem_ball, dist_comm] at hi
  linarith

/-- **Single selection.** For `v` with spectator-symmetric `|v|²`, the selected
column under the smooth two-hole mask at radius `s₀` has `L²` mass over `B_{s₀}(R)` at most
`‖v‖²`. -/
theorem single_selection (hn : n = m + 1) (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖)
    (c R : Cell) {s₀ : ℝ} (hs : 0 < s₀) :
    ∫⁻ y in Metric.ball R s₀,
        ‖twoHoleSmoothMask S m c R s₀ (holdOneMoreL2 S hn v y)‖ₑ ^ 2 ∂cellMeasure S ≤
      ‖v‖ₑ ^ 2 := by
  classical
  set B := Metric.ball R s₀ with hBdef
  have hB : MeasurableSet B := measurableSet_ball
  let f : ColumnIndex n → ℝ≥0∞ := fun p => ‖v p‖ₑ ^ 2
  have hf : Measurable f := (Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2
  let G : ColumnIndex n → ℝ≥0∞ := fun p =>
    (n : ℝ≥0∞) * (soleSpectatorSet B (tagIndex hn)).indicator f p
  have hG : Measurable G :=
    (hf.indicator (measurableSet_soleSpectatorSet hB _)).const_mul _
  have hsq : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
    rw [enorm_ofReal_sq, Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hstep (y : Cell) (hy : y ∈ B) :
      ‖twoHoleSmoothMask S m c R s₀ (holdOneMoreL2 S hn v y)‖ₑ ^ 2 ≤
        ∫⁻ p, G (holdOneMore hn (y, p)) ∂twoTagColumnMeasure S m := by
    by_cases hm : MemLp (holdOneMoreFun S hn v y) 2 (twoTagColumnMeasure S m)
    · rw [enorm_sq_Lp]
      refine lintegral_mono_ae ?_
      have h2 : ⇑(holdOneMoreL2 S hn v y) =ᵐ[twoTagColumnMeasure S m] holdOneMoreFun S hn v y :=
        coeFn_curryL2 hm
      filter_upwards [twoHoleSmoothMask_coe S m c R s₀ (holdOneMoreL2 S hn v y), h2]
        with p h₁ h₂
      rw [h₁, h₂, holdOneMoreFun, eNorm_mul, eNorm_mul, mul_pow, mul_pow, hsq]
      by_cases hgood : ∀ i, (p.2.2.2 i).1 ∉ B
      · have hmem := holdOneMore_mem_sole hn hy hgood
        simp only [G, Set.indicator_of_mem hmem, f]
        have hJ : ‖((twoHoleSmooth c R s₀ m p : ℝ) : ℂ)‖ₑ ^ 2 ≤ 1 := by
          rw [enorm_ofReal_sq]
          refine ENNReal.ofReal_le_one.2 ?_
          have h0 := twoHoleSmooth_nonneg c R s₀ m p
          have h1 := twoHoleSmooth_le_one c R s₀ m p
          nlinarith
        calc ‖((twoHoleSmooth c R s₀ m p : ℝ) : ℂ)‖ₑ ^ 2 *
              ((n : ℝ≥0∞) * ‖v (holdOneMore hn (y, p))‖ₑ ^ 2)
            ≤ 1 * ((n : ℝ≥0∞) * ‖v (holdOneMore hn (y, p))‖ₑ ^ 2) :=
              mul_le_mul' hJ le_rfl
          _ = _ := one_mul _
      · push Not at hgood
        rw [twoHoleSmooth_eq_zero_of_mem_ball hs hgood]
        simp
    · have h0 : holdOneMoreL2 S hn v y = 0 := curryL2_of_not_memLp hm
      rw [h0, map_zero, eNorm_zero]
      simp
  calc ∫⁻ y in B, ‖twoHoleSmoothMask S m c R s₀ (holdOneMoreL2 S hn v y)‖ₑ ^ 2 ∂cellMeasure S
      ≤ ∫⁻ y, ∫⁻ p, G (holdOneMore hn (y, p)) ∂twoTagColumnMeasure S m ∂cellMeasure S :=
        (setLIntegral_mono' hB hstep).trans (setLIntegral_le_lintegral _ _)
    _ = ∫⁻ p, G p ∂columnMeasure S n := lintegral_holdOneMore S hn hG
    _ = (n : ℝ≥0∞) * ∫⁻ p, (soleSpectatorSet B (tagIndex hn)).indicator f p
          ∂columnMeasure S n :=
        lintegral_const_mul _ (hf.indicator (measurableSet_soleSpectatorSet hB _))
    _ ≤ ∫⁻ p, f p ∂columnMeasure S n := nsmul_sole_le v hsym hB _
    _ = ‖v‖ₑ ^ 2 := (enorm_sq_Lp v).symm

end Generic

/-! ## Selection from the ground column -/

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "NN" => M.q * l ^ 3

theorem spectators_eq_succ (hN : 2 ≤ NN) : spectators M l = (NN - 2) + 1 := by
  unfold spectators
  omega

/-- Entry identity: `√(N - 1) · F(x)(k, σ, ((y, τ), q)) = F₂(x, y)(k, σ, τ, q)`. -/
theorem holdOneMoreL2_entry (hN : 2 ≤ NN) (x y : Cell) (p : TwoColumnIndex (NN - 2)) :
    (Real.sqrt (spectators M l) : ℂ) *
        E.columnFun x (holdOneMore (spectators_eq_succ hN) (y, p)) =
      E.twoColumnFun hN (x, y) p := by
  unfold columnFun twoColumnFun holdOneMore
  dsimp only
  rw [tagJoin_tagJoin (particles_succ M hl) (spectators_eq_succ hN) (by omega), ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 3
  have h1 : ((spectators M l : ℕ) : ℝ) = ((NN - 1 : ℕ) : ℝ) := rfl
  rw [h1]
  ring

/-- For almost every `x` and almost every `y`,
`𝒮(F(x))(y) = F₂(x, y)`. -/
theorem holdOneMoreL2_column (hN : 2 ≤ NN) :
    ∀ᵐ x ∂cellMeasure (Λ.supercell l hl), ∀ᵐ y ∂cellMeasure (Λ.supercell l hl),
      holdOneMoreL2 (Λ.supercell l hl) (spectators_eq_succ hN) (E.column x) y =
        E.twoColumn hN (x, y) := by
  have hcol : ∀ᵐ x ∂cellMeasure (Λ.supercell l hl),
      MemLp (E.columnFun x) 2 (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    ae_memLp_slice E.columnFun_stronglyMeasurable
      (by rw [E.lintegral_columnFun_total]; exact ENNReal.natCast_lt_top _)
  have htwo := Measure.ae_ae_of_ae_prod (ae_memLp_slice (E.twoColumnFun_stronglyMeasurable hN)
    (E.twoColumnFun_lintegral_lt_top hN))
  filter_upwards [hcol, htwo] with x hx hxy
  have hae := ae_holdOneMore (S := Λ.supercell l hl) (spectators_eq_succ hN)
    (coeFn_curryL2 hx)
  filter_upwards [hae, hxy] with y hy hy2
  have heq : holdOneMoreFun (Λ.supercell l hl) (spectators_eq_succ hN) (E.column x) y
      =ᵐ[twoTagColumnMeasure (Λ.supercell l hl) (NN - 2)] E.twoColumnFun hN (x, y) := by
    filter_upwards [hy] with p hp
    unfold holdOneMoreFun
    change (Real.sqrt (spectators M l) : ℂ) *
      (curryL2 _ E.columnFun x) (holdOneMore (spectators_eq_succ hN) (y, p)) = _
    rw [hp]
    exact E.holdOneMoreL2_entry hN x y p
  have hm := hy2.ae_eq heq.symm
  apply Lp.ext
  exact (coeFn_curryL2 hm).trans (heq.trans (coeFn_curryL2 hy2).symm)

end GroundCell

end ThermalCrystals.Ground
