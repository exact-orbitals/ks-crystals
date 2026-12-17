import ThermalCrystals.Ground.TwoHoleTailAssemblyXSlot
import ThermalCrystals.Ground.TwoHoleTailWordInputs

/-!
# The pad induction of the 2B engine and the x-layer (2B.T, item 8)

The engine `word_pad_engine` runs over the indices with empty transverse word, generic in the
chart `G : AngularChartDomain F Q H n`. The per-pad energy of an index is the infimum `secEnergy`
of its sections (`stageEnergy`). The payments are cited inside the induction:

* base slot of the root word: the external cap `M` (the only external payment);
* base slot of `v :: w`: the base energies of `w` at the next two pads (`pays_secEnergy_successor`);
* first weighted slot: the base energy at the next pad (`pays_secEnergy_base`);
* weighted slot `k + 1`: the slot-`k` energy at the next pad (`pays_secEnergy_previous`).

The engine uses `max_pad_induction_ok` with pad stride two and takes the slot step (`slot_step`)
as a hypothesis. Every admissible index has a nonempty per-pad section set and energy at most
`padBound K M (rank)`, with `K` independent of `δ`, the chart and the pads.

The x-layer (`xword_pad_assembly_orders`) is the engine for the root family, whose word rows carry
no extra source. Its per-pad data (`XPadDataOrders`) need one chart form of order `K₂` per pad.
The y-layer (TwoHoleTailAssemblyYLayer) is the engine for a quotient family.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- The Lemma-E slot of a stage. -/
def ConormalStage.lemK : ConormalStage → ℕ
  | .base => 0
  | .weighted k => k

/-- The weight exponent of a stage. -/
def ConormalStage.lemA (ε : ℝ) : ConormalStage → ℝ
  | .base => 0
  | .weighted k => angularExponent k ε

/-- The stage payment uses only the column family, masks and cutoffs. The two wider pads
pay for a successor word. For a weighted stage the first wider pad alone suffices. -/
theorem ConormalChartColumns.stage_pays
    {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n Ncol top : ℕ} (G : AngularChartDomain F Q H n) (C : ConormalChartColumns G.kinetic Ncol)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) {B c : ℝ}
    (smooth : ∀ j ≤ top, ContDiff ℝ ∞ (fun x : Phys => χ j ‖x‖))
    (compact : ∀ j ≤ top, HasCompactSupport (fun x : Phys => χ j ‖x‖))
    (meas : ∀ j ≤ top, Measurable (χ j))
    (nonneg : ∀ j ≤ top, ∀ r, 0 ≤ χ j r)
    (supp : ∀ j ≤ top, ∀ r, χ j r ≠ 0 → r ≤ 1)
    (cut_der : ∀ j ≤ top, ∀ x i,
      |fderiv ℝ (fun z : Phys => χ j ‖z‖) x (EuclideanSpace.single i 1)| ≤ c * χ (j+1) ‖x‖)
    (dom_val : ∀ j ≤ top, ∀ h, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (ε δ : ℝ) (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (M : ℝ) (j : ℕ) (hj : j + 2 ≤ top)
    (cap : Pays (fun r => χ (j+1) r * angularWeight 0 δ r) (J (j+1)).value
      (angularTail 0 (G.kinetic.compLp (C.column []))) M)
    (w : List ConormalGenerator) (hw : w.length < Ncol) (st : ConormalStage) (Y : ℝ) (hMY : M ≤ Y) (hM : 0 ≤ M)
    (cite : ∀ (st' : ConormalStage) (w' : List ConormalGenerator) (j' : ℕ), st'.slot ≤ st.slot →
      (w' = w ∧ st'.slot < st.slot ∨ w'.length < w.length) → j' ≤ j + 2 →
      (secEnergySet G.fibre st'.lemK (st'.lemA ε) δ (G.kinetic.compLp (C.column w')) (J j').value (χ j')
        (ConormalChartColumns.slotForm (J j') st'.lemK (st'.lemA ε) δ (χ j') (C.column w'))).Nonempty ∧
      secEnergy G.fibre st'.lemK (st'.lemA ε) δ (G.kinetic.compLp (C.column w')) (J j').value (χ j')
        (ConormalChartColumns.slotForm (J j') st'.lemK (st'.lemA ε) δ (χ j') (C.column w')) ≤ Y) :
    ∃ X, 0 ≤ X ∧ X ≤ (2 + 6 * (c^2 * B)) * Y ∧
      Pays (fun r => χ (j+1) r * angularWeight (st.lemA ε) δ r) (J (j+1)).value
        (angularTail st.lemK (G.kinetic.compLp (C.column w))) X := by
  have hj₁ : j + 1 ≤ top := by omega
  have hY : 0 ≤ Y := hM.trans hMY
  have hcB : 0 ≤ 6 * (c^2 * B) := by positivity
  have h₂ : Y + Y ≤ (2 + 6 * (c^2 * B)) * Y := by
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hcB) hY
  have h₁ : Y ≤ (2 + 6 * (c^2 * B)) * Y := (le_add_of_nonneg_right hY).trans h₂
  refine ⟨_, hY.trans h₁, le_rfl, ?_⟩
  cases st with
  | base =>
    cases w with
    | nil => exact cap.mono (hMY.trans h₁)
    | cons v w' =>
      have hw' : w'.length < Ncol := by simp at hw; omega
      have c1 := cite .base w' (j+1) le_rfl (Or.inr (by simp)) (by omega)
      have c2 := cite .base w' (j+2) le_rfl (Or.inr (by simp)) le_rfl
      have hg : HasHilbertWeakGradient ⇑(G.kinetic.compLp (C.column w')) (fun i => ⇑(C.dx w' i)) :=
        chartWeakGradient_congr_ae (C.weak w' hw') (Filter.EventuallyEq.symm (G.kinetic.coeFn_compLp _))
          (fun _ => .rfl)
      have succ : ⇑(G.kinetic.compLp (C.column (v :: w'))) =ᵐ[μ] v.ofGradient (fun i => ⇑(C.dx w' i)) :=
        Filter.EventuallyEq.trans (G.kinetic.coeFn_compLp _) (C.successor v w' hw')
      have pay := pays_secEnergy_successor (A := G.fibre) v hg succ c1.1 c2.1 hδ (smooth (j+1) hj₁)
        (compact (j+1) hj₁) (supp (j+1) hj₁) (supp (j+2) hj) hB
        (c₀ := c) (fun x i => (cut_der (j+1) hj₁ x i).trans
          (mul_le_mul_of_nonneg_left (le_abs_self _) hc)) (dom_val (j+1) hj₁)
      refine pay.mono ?_
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left c1.2 (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left c2.2 hcB)
  | weighted k =>
    cases k with
    | zero =>
      have c1 := cite .base w (j+1) (by simp [ConormalStage.slot])
        (Or.inl ⟨rfl, by simp [ConormalStage.slot]⟩) (by omega)
      have pay := pays_secEnergy_base (A := G.fibre) c1.1 hδ hε he (meas (j+1) hj₁)
      have bm := baseMass_le_secEnergy (A := G.fibre) c1.1 hδ (supp (j+1) hj₁)
      exact pay.mono ((add_le_add (bm.trans c1.2) c1.2).trans h₂)
    | succ k =>
      have c1 := cite (.weighted k) w (j+1) (by simp [ConormalStage.slot])
        (Or.inl ⟨rfl, by simp [ConormalStage.slot]⟩) (by omega)
      have pay := pays_secEnergy_previous (A := G.fibre) c1.1 hδ (meas (j+1) hj₁) (nonneg (j+1) hj₁)
      exact pay.mono (c1.2.trans h₁)

/-- The stage of a slot. -/
def stageOf : ℕ → ConormalStage
  | 0 => .base
  | k + 1 => .weighted k

theorem stageOf_slot (st : ConormalStage) : stageOf st.slot = st := by
  cases st <;> rfl

theorem lemK_le_slot (st : ConormalStage) : st.lemK ≤ st.slot := by
  cases st <;> simp [ConormalStage.lemK, ConormalStage.slot]

theorem lower_slot_lt {st : ConormalStage} {d : ℕ} (h : d < st.lemK) : (ConormalStage.weighted d).slot < st.slot := by
  cases st <;> simp_all [ConormalStage.lemK, ConormalStage.slot]

theorem stage_hyps (st : ConormalStage) {ε : ℝ} (hε : 0 < ε) (he : ε < 1/4) :
    0 ≤ st.lemA ε ∧ st.lemA ε < (st.lemK : ℝ) + 1/2 ∧ (st.lemK = 0 ∨ st.lemA ε = angularExponent st.lemK ε) := by
  cases st with
  | base => exact ⟨le_rfl, by norm_num [ConormalStage.lemA, ConormalStage.lemK], Or.inl rfl⟩
  | weighted k =>
    refine ⟨?_, ?_, Or.inr rfl⟩ <;> simp only [ConormalStage.lemA, ConormalStage.lemK, angularExponent]
    · have : (0:ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    · linarith

/-- The rank of an x-index decreases along shorter words and lower slots. -/
theorem xrank_lt (m₀ : ℕ) {w w' : List ConormalGenerator} {st st' : ConormalStage}
    (h : w'.length < w.length ∧ st'.slot ≤ m₀ + 2 ∨ w'.length = w.length ∧ st'.slot < st.slot) :
    (ConormalIndex.mk w' [] st').rank m₀ < (ConormalIndex.mk w [] st).rank m₀ := by
  simp only [ConormalIndex.rank, List.length_nil, add_zero]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : w'.length + 1 ≤ w.length := h1
    have : 3 * w'.length * (m₀ + 3) + 3 * (m₀ + 3) ≤ 3 * w.length * (m₀ + 3) :=
      calc 3 * w'.length * (m₀ + 3) + 3 * (m₀ + 3) = 3 * (w'.length + 1) * (m₀ + 3) := by ring
        _ ≤ 3 * w.length * (m₀ + 3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1')
    omega
  · rw [h1]; omega

namespace AngularChartDomain.Mask.ChartForm

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n K m : ℕ} {G : AngularChartDomain F Q H n} {J : G.Mask} {U : Set Phys} {σ C₁ C₂ : ℝ}

/-- The restriction of a chart form to a lower order. -/
def toOrder (A : J.ChartForm U K m σ C₁ C₂) {k : ℕ} (hk : k ≤ K) : J.ChartForm U k m σ C₁ C₂ where
  frozen := A.frozen
  spec := A.spec
  pair := A.pair
  spec_smooth f h := (A.spec_smooth f h).of_le (by exact_mod_cast hk)
  pair_smooth f h := (A.pair_smooth f h).of_le (by exact_mod_cast hk)
  spec_bound j hj := A.spec_bound j (hj.trans hk)
  pair_bound j hj := A.pair_bound j (hj.trans hk)
  multiply := A.multiply
  derivative := A.derivative
  ims := A.ims
  coercive := A.coercive

end AngularChartDomain.Mask.ChartForm

namespace ConormalChartColumns

/-- The per-pad section set of the index `(w, st)` at pad `j`. -/
def stageSet {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n Ncol : ℕ}
    {G : AngularChartDomain F Q H n} (C : ConormalChartColumns G.kinetic Ncol) (J : ℕ → G.Mask)
    (χ : ℕ → ℝ → ℝ) (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : Set ℝ :=
  secEnergySet G.fibre st.lemK (st.lemA ε) δ (G.kinetic.compLp (C.column w)) (J j).value (χ j)
    (slotForm (J j) st.lemK (st.lemA ε) δ (χ j) (C.column w))

/-- The per-pad energy of the index `(w, st)` at pad `j`: the infimum over its sections. -/
def stageEnergy {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n Ncol : ℕ}
    {G : AngularChartDomain F Q H n} (C : ConormalChartColumns G.kinetic Ncol) (J : ℕ → G.Mask)
    (χ : ℕ → ℝ → ℝ) (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : ℝ :=
  secEnergy G.fibre st.lemK (st.lemA ε) δ (G.kinetic.compLp (C.column w)) (J j).value (χ j)
    (slotForm (J j) st.lemK (st.lemA ε) δ (χ j) (C.column w))

end ConormalChartColumns

/-- One slot constant for all admissible indices: the slot step gives a constant for each word and
stage, and there are finitely many admissible words. -/
theorem uniform_slot_constant (j₀ m₀ : ℕ) {Φ : List ConormalGenerator → ConormalStage → ℝ → Prop}
    (h : ∀ w st, ∃ K, 0 ≤ K ∧ Φ w st K) :
    ∃ Ktot, 0 ≤ Ktot ∧ ∀ w st, w.length ≤ j₀ → st.slot ≤ m₀ + 2 → ∃ K, K ≤ Ktot ∧ Φ w st K := by
  choose Kof hKof using h
  obtain ⟨Ktot, hKtot, hKb⟩ := exists_bound_words j₀ (fun w => ∑ i ∈ Finset.range (m₀ + 3), Kof w (stageOf i))
  refine ⟨Ktot, hKtot, fun w st hw hs => ⟨Kof w st, ?_, (hKof w st).2⟩⟩
  rw [← stageOf_slot st]
  refine le_trans ?_ (hKb w hw)
  exact Finset.single_le_sum (f := fun i => Kof w (stageOf i)) (fun i _ => (hKof w _).1)
    (Finset.mem_range.mpr (by omega))

/-- **The pad induction of the 2B engine.** If every admissible index `(w, st)` with empty
transverse word satisfies the slot step at the pads `j ≤ 2N + 2` with constant `K`, then every
such index has a nonempty per-pad section set and energy at most `padBound K M (rank)`. The
payments are cited inside the induction (`ConormalChartColumns.stage_pays`), with the external cap
`M` for the base slot of the root word. -/
theorem word_pad_engine {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n Ncol : ℕ} (G : AngularChartDomain F Q H n) (C : ConormalChartColumns G.kinetic Ncol)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) {B c ε δ K M : ℝ} (j₀ m₀ N : ℕ) (hN : j₀ < Ncol)
    (smooth : ∀ j ≤ 2*N+4, ContDiff ℝ ∞ (fun x : Phys => χ j ‖x‖))
    (compact : ∀ j ≤ 2*N+4, HasCompactSupport (fun x : Phys => χ j ‖x‖))
    (meas : ∀ j ≤ 2*N+4, Measurable (χ j))
    (nonneg : ∀ j ≤ 2*N+4, ∀ r, 0 ≤ χ j r)
    (supp : ∀ j ≤ 2*N+4, ∀ r, χ j r ≠ 0 → r ≤ 1)
    (cut_der : ∀ j ≤ 2*N+4, ∀ x i,
      |fderiv ℝ (fun z : Phys => χ j ‖z‖) x (EuclideanSpace.single i 1)| ≤ c * χ (j+1) ‖x‖)
    (dom_val : ∀ j ≤ 2*N+4, ∀ h, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (cap : ∀ j ≤ 2*N+2, Pays (fun r => χ (j+1) r * angularWeight 0 δ r) (J (j+1)).value
      (angularTail 0 (G.kinetic.compLp (C.column []))) M)
    (slot : ∀ (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ), w.length ≤ j₀ → st.slot ≤ m₀ + 2 →
      j ≤ 2*N+2 → ∀ Y, 0 ≤ Y → M ≤ Y →
      -- the target's payment
      (∃ X, 0 ≤ X ∧ X ≤ (2 + 6 * (c^2 * B)) * Y ∧
        Pays (fun r => χ (j+1) r * angularWeight (st.lemA ε) δ r) (J (j+1)).value
          (angularTail st.lemK (G.kinetic.compLp (C.column w))) X) →
      -- lower slots of the target
      (∀ d : Fin st.lemK, (C.stageSet J χ ε δ w (.weighted d) j).Nonempty ∧
        C.stageEnergy J χ ε δ w (.weighted d) j ≤ Y) →
      -- slot and lower slots of the sources, and their payments
      (∀ s ∈ conormalWordSources w,
        ((C.stageSet J χ ε δ s.column st j).Nonempty ∧ C.stageEnergy J χ ε δ s.column st j ≤ Y ∧
          ∃ X, X ≤ (2 + 6 * (c^2 * B)) * Y ∧ Pays (fun r => χ (j+1) r * angularWeight (st.lemA ε) δ r)
            (J (j+1)).value (angularTail st.lemK (G.kinetic.compLp (C.column s.column))) X) ∧
        ∀ d : Fin st.lemK, (C.stageSet J χ ε δ s.column (.weighted d) j).Nonempty ∧
          C.stageEnergy J χ ε δ s.column (.weighted d) j ≤ Y ∧
          ∃ X, X ≤ (2 + 6 * (c^2 * B)) * Y ∧ Pays (fun r => χ (j+1) r * angularWeight (angularExponent d ε) δ r)
            (J (j+1)).value (angularTail d (G.kinetic.compLp (C.column s.column))) X) →
      (C.stageSet J χ ε δ w st j).Nonempty ∧ C.stageEnergy J χ ε δ w st j ≤ K * (1 + Y))
    (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) (hw : w.length ≤ j₀) (hst : st.slot ≤ m₀ + 2)
    (hj : j + 2 * (ConormalIndex.mk w [] st).rank m₀ ≤ 2 * (N + 1)) :
    (C.stageSet J χ ε δ w st j).Nonempty ∧
      C.stageEnergy J χ ε δ w st j ≤ padBound K M ((ConormalIndex.mk w [] st).rank m₀) := by
  set cX : ℝ := 2 + 6 * (c^2 * B)
  let e : Unit → ConormalIndex → ℕ → ℝ := fun _ p j =>
    if p.transverse = [] then C.stageEnergy J χ ε δ p.word p.stage j else 0
  let ok : Unit → ConormalIndex → ℕ → Prop := fun _ p j =>
    p.transverse = [] → (C.stageSet J χ ε δ p.word p.stage j).Nonempty
  have eng := max_pad_induction_ok e ok j₀ m₀ N 2 (K := K) (M := M) ?_ () ⟨w, [], st⟩ j
    ⟨hw, by simp, hst⟩ hj
  · exact ⟨eng.1 rfl, by simpa [e] using eng.2⟩
  intro _ p j hp hj Y hMY cite
  have hY : 0 ≤ Y := hM.trans hMY
  by_cases ht : p.transverse = []
  swap
  · exact ⟨fun h => absurd h ht, by simp only [e, ht, if_false]; exact mul_nonneg hK (by linarith)⟩
  obtain ⟨w, β, st⟩ := p
  simp only at ht
  subst ht
  obtain ⟨hw, -, hst⟩ := hp
  simp only at hw hst
  have hjtop : j + 2 ≤ 2*N+4 := by omega
  -- citations of x-indices
  have xcite : ∀ st' w' j', (w'.length < w.length ∧ st'.slot ≤ m₀ + 2 ∨ w'.length = w.length ∧ st'.slot < st.slot) →
      j' ≤ j + 2 → (C.stageSet J χ ε δ w' st' j').Nonempty ∧ C.stageEnergy J χ ε δ w' st' j' ≤ Y := by
    intro st' w' j' hlt hj'
    have hadm : (ConormalIndex.mk w' [] st').admissible j₀ m₀ := by
      refine ⟨?_, by simp, ?_⟩
      · rcases hlt with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at hw ⊢ <;> omega
      · rcases hlt with ⟨-, h⟩ | ⟨-, h⟩ <;> simp at hst ⊢ <;> omega
    have c := cite () ⟨w', [], st'⟩ j' hadm (xrank_lt m₀ hlt) hj'
    exact ⟨c.1 rfl, by simpa [e] using c.2⟩
  -- payments of any column at most as long, at a stage at most as high
  have pays : ∀ (u : List ConormalGenerator) (st'' : ConormalStage), u.length ≤ w.length → st''.slot ≤ st.slot →
      ∃ X, 0 ≤ X ∧ X ≤ cX * Y ∧
        Pays (fun r => χ (j+1) r * angularWeight (st''.lemA ε) δ r) (J (j+1)).value
          (angularTail st''.lemK (G.kinetic.compLp (C.column u))) X := by
    intro u st'' hu hs
    refine ConormalChartColumns.stage_pays G C J χ smooth compact meas nonneg supp cut_der dom_val ε δ hε he hδ
      hB hc M j hjtop (cap j (by omega)) u (by omega) st'' Y hMY hM ?_
    intro st' w' j' hs' hlt hj'
    apply xcite st' w' j' _ hj'
    have hs3 : st'.slot ≤ m₀ + 2 := by omega
    rcases hlt with ⟨rfl, h⟩ | h
    · rcases Nat.lt_or_ge w'.length w.length with h' | h'
      · exact Or.inl ⟨h', hs3⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, hs3⟩
  have low : ∀ d : Fin st.lemK, (C.stageSet J χ ε δ w (.weighted d) j).Nonempty ∧
      C.stageEnergy J χ ε δ w (.weighted d) j ≤ Y :=
    fun d => xcite (.weighted d) w j (Or.inr ⟨rfl, lower_slot_lt d.isLt⟩) (by omega)
  have src : ∀ s ∈ conormalWordSources w,
      ((C.stageSet J χ ε δ s.column st j).Nonempty ∧ C.stageEnergy J χ ε δ s.column st j ≤ Y ∧
        ∃ X, X ≤ cX * Y ∧ Pays (fun r => χ (j+1) r * angularWeight (st.lemA ε) δ r) (J (j+1)).value
          (angularTail st.lemK (G.kinetic.compLp (C.column s.column))) X) ∧
      ∀ d : Fin st.lemK, (C.stageSet J χ ε δ s.column (.weighted d) j).Nonempty ∧
        C.stageEnergy J χ ε δ s.column (.weighted d) j ≤ Y ∧
        ∃ X, X ≤ cX * Y ∧ Pays (fun r => χ (j+1) r * angularWeight (angularExponent d ε) δ r) (J (j+1)).value
          (angularTail d (G.kinetic.compLp (C.column s.column))) X := by
    intro s hs
    have hsh := conormalWordSources_shorter w s hs
    refine ⟨⟨(xcite st s.column j (Or.inl ⟨hsh, hst⟩) (by omega)).1,
      (xcite st s.column j (Or.inl ⟨hsh, hst⟩) (by omega)).2, ?_⟩, fun d => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨X, -, h1, h2⟩ := pays s.column st hsh.le le_rfl
      exact ⟨X, h1, h2⟩
    · have := lower_slot_lt d.isLt
      exact (xcite (.weighted d) s.column j (Or.inl ⟨hsh, by omega⟩) (by omega)).1
    · have := lower_slot_lt d.isLt
      exact (xcite (.weighted d) s.column j (Or.inl ⟨hsh, by omega⟩) (by omega)).2
    · obtain ⟨X, -, h1, h2⟩ := pays s.column (.weighted d) hsh.le (lower_slot_lt d.isLt).le
      exact ⟨X, h1, h2⟩
  obtain ⟨ne, bnd⟩ := slot w st j hw hst (by omega) Y hY hMY (pays w st le_rfl le_rfl) low src
  exact ⟨fun _ => ne, by simpa only [e, if_true] using bnd⟩

/-- **Per-pad data of the x-layer.** Each pad carries one chart form `A₂ j` of the fixed order `K₂`;
the forms of lower order are its restrictions (`ChartForm.toOrder`). All properties hold at the pads
`j ≤ top`; the step at pad `j` uses the pads `j + 1` and `j + 2` as the wider pads. -/
structure XPadDataOrders {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (G : AngularChartDomain F Q H n) {Ncol : ℕ} (C : ConormalChartColumns G.kinetic Ncol)
    (K₂ top : ℕ) (Zmax ζmax κmax σmax C₁' C₂' Rb B c : ℝ) where
  Z : ℝ
  ζ : ℝ
  κ : ℝ
  hZ : 0 ≤ Z ∧ Z ≤ Zmax
  hζ : 0 ≤ ζ ∧ ζ ≤ ζmax
  hκ : 0 ≤ κ ∧ κ ≤ κmax
  norming : ∀ f, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i, ‖G.dy i f‖^2
  J : ℕ → G.Mask
  vel : ∀ j, (J j).Velocity
  U : ℕ → Set Phys
  O : ℕ → Set Phys
  V : ℕ → Set Phys
  radius : ℕ → ℝ
  χ : ℕ → ℝ → ℝ
  m₂ : ℕ → ℕ
  σ₂ : ℕ → ℝ
  A₂ : ∀ j, (J j).ChartForm (V j) K₂ (m₂ j) (σ₂ j) C₁' C₂'
  F₀ : ∀ j, ConormalChartForm F (U j)
  openU : ∀ j, IsOpen (U j)
  geom : ∀ j ≤ top, IsOpen (O j) ∧ Convex ℝ (O j) ∧ O j ⊆ U j ∧ O j ⊆ V j ∧ (∀ x ∈ U j, ‖x‖ ≤ Rb) ∧
    0 ≤ radius j ∧ radius j ≤ Rb ∧ closedBall (0:Phys) (radius j) ⊆ O j
  σ_le : ∀ j ≤ top, 0 ≤ σ₂ j ∧ σ₂ j ≤ σmax
  same : ∀ j ≤ top, ∀ x ∈ O j, (F₀ j).val x = (A₂ j).full x
  smooth : ∀ j ≤ top, ContDiff ℝ ∞ (fun x : Phys => χ j ‖x‖)
  compact : ∀ j ≤ top, HasCompactSupport (fun x : Phys => χ j ‖x‖)
  vanish : ∀ j ≤ top, ∀ r > radius j, χ j r = 0
  diff : ∀ j ≤ top, ∀ r > 0, DifferentiableAt ℝ (χ j) r
  meas : ∀ j ≤ top, Measurable (χ j)
  nonneg : ∀ j ≤ top, ∀ r, 0 ≤ χ j r
  supp : ∀ j ≤ top, ∀ r, χ j r ≠ 0 → r ≤ 1
  nest : ∀ j ≤ top, ∀ r, |χ j r| ≤ χ (j+1) r
  cut_der : ∀ j ≤ top, ∀ x i, |fderiv ℝ (fun z : Phys => χ j ‖z‖) x (EuclideanSpace.single i 1)| ≤ c * χ (j+1) ‖x‖
  dom_form : ∀ j ≤ top, ∀ f, (∑ i, ‖(A₂ j).derivative i f‖^2) ≤ B * ‖(J (j+1)).value (G.embed f)‖^2
  dom_der : ∀ j ≤ top, ∀ i h, ‖(J j).derivative i h‖^2 ≤ B * ‖(J (j+1)).value h‖^2
  dom_val : ∀ j ≤ top, ∀ h, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2
  row : ∀ j ≤ top, ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U j → ∀ f,
    tagFormRow G.kinetic Z ((F₀ j).addConstant (openU j)
      (angularTransverseForm G.kinetic G.dy (vel j).derivative ζ κ)).val (C.column []) φ
        ((J j).full ((J j).full f)) = 0

namespace XPadDataOrders

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
  {G : AngularChartDomain F Q H n} {Ncol : ℕ} {C : ConormalChartColumns G.kinetic Ncol}
  {K₂ top : ℕ} {Zmax ζmax κmax σmax C₁' C₂' Rb B c : ℝ}
  (P : XPadDataOrders G C K₂ top Zmax ζmax κmax σmax C₁' C₂' Rb B c)

/-- The per-pad section set of an x-index. -/
def xSet (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : Set ℝ :=
  C.stageSet P.J P.χ ε δ w st j

/-- The per-pad energy of an x-index. -/
def xEnergy (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : ℝ :=
  C.stageEnergy P.J P.χ ε δ w st j

end XPadDataOrders

/-- **The x-layer of the 2B engine with forms of one order.** Each stage uses the restriction of
the order-`K₂` form to its slot. The x-layer is the engine with no extra row source: the jets and
the commutation of the form come from the chart form (`form_jets_of_chart`, `form_comm_of_chart`),
and the word rows from the homogeneous root row (`masked_word_row`). -/
theorem xword_pad_assembly_orders (n j₀ m₀ N K₂ : ℕ) {ε Zmax ζmax κmax σmax C₁' C₂' Rb B c : ℝ}
    (hε : 0 < ε) (he : ε < 1/4)
    (hZmax : 0≤Zmax) (hζmax : 0≤ζmax) (hκmax : 0≤κmax) (hσmax : 0≤σmax)
    (hc₁' : 0≤C₁') (hc₂' : 0≤C₂') (hK₂ : m₀ + 2 + j₀ ≤ K₂) (hB : 0≤B) (hc : 0 ≤ c) (hRb : 0≤Rb) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      (G : AngularChartDomain F Q H n) {Ncol : ℕ} (C : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol →
      ∀ (P : XPadDataOrders G C K₂ (2*N+4) Zmax ζmax κmax σmax C₁' C₂' Rb B c) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ (M : ℝ), 0 ≤ M →
      (∀ j ≤ 2*N+3, Pays (fun r => P.χ (j+1) r * angularWeight 0 δ r) (P.J (j+1)).value
        (angularTail 0 (G.kinetic.compLp (C.column []))) M) →
      ∀ (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ), w.length ≤ j₀ → st.slot ≤ m₀ + 2 →
        j + 2 * (ConormalIndex.mk w [] st).rank m₀ ≤ 2 * (N + 1) →
        (P.xSet ε δ w st j).Nonempty ∧
          P.xEnergy ε δ w st j ≤ padBound K M ((ConormalIndex.mk w [] st).rank m₀) := by
  have hcX : 0 ≤ 2 + 6 * (c^2 * B) := by positivity
  obtain ⟨Ktot, hKtot, hK⟩ := uniform_slot_constant j₀ m₀ fun w st =>
    ConormalChartColumns.slot_step n w st.lemK (stage_hyps st hε he).1 (stage_hyps st hε he).2.1 hε.le he
      (stage_hyps st hε he).2.2 hZmax hζmax hκmax hσmax hc₁' hc₂' (c := c) hB hRb (add_nonneg hc₁' hc₂') le_rfl hcX
      le_rfl
  refine ⟨Ktot, hKtot, ?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ G Ncol C hN P δ hδ hδ1 M hM cap w st j hw hst hj
  refine word_pad_engine G C P.J P.χ j₀ m₀ N hN P.smooth P.compact P.meas P.nonneg P.supp P.cut_der P.dom_val
    hε he hδ hB hc hKtot hM (fun j hj => cap j (by omega)) ?_ w st j hw hst hj
  intro w st j hw hst hj Y hY hMY payT low src
  obtain ⟨K, hKle, step⟩ := hK w st hw hst
  have hjt : j ≤ 2*N+4 := by omega
  have g := P.geom j hjt
  have hKk : max st.lemK 1 + w.length ≤ K₂ := by have := lemK_le_slot st; omega
  have hkK : st.lemK ≤ K₂ := by omega
  have contract : ∀ f, ‖G.spectator f‖ ≤ ‖f‖ := fun f => by
    have e := P.norming f
    have s0 : 0 ≤ ∑ i, ‖G.dy i f‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [norm_nonneg (G.spectator f), norm_nonneg f]
  have same : ∀ x ∈ P.O j, (P.F₀ j).val x = (P.A₂ j).full x := fun x hx => P.same j hjt x hx
  have jets := (P.A₂ j).form_jets_of_chart hc₁' hc₂' contract g.1 g.2.2.2.1 (P.F₀ j) same
  have inj : Function.Injective G.kinetic := G.embed_inj.comp G.spec_inj
  have wordRow := C.masked_word_row inj (P.openU j) g.2.2.2.2.1 P.Z (P.F₀ j)
    (angularTransverseForm G.kinetic G.dy (P.vel j).derivative P.ζ P.κ)
    (fun f => ∃ g, f = (P.J j).full ((P.J j).full g))
    (by rintro φ hs hc hu _ ⟨g, rfl⟩; exact P.row j hjt φ hs hc hu g) w (by omega)
  obtain ⟨ne, bnd⟩ := step P.hZ.1 P.hZ.2 P.hζ.1 P.hζ.2 P.hκ.1 P.hκ.2 (P.σ_le j hjt).1 (P.σ_le j hjt).2 G (P.J j)
    (P.vel j) P.norming (P.openU j) g.1 g.2.1 g.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2 (((P.A₂ j).toOrder hkK).mono g.2.2.2.1) (P.F₀ j) same
    (fun i h1 h2 x hx f h => jets i h1 (h2.trans hKk) x hx f h)
    ((P.A₂ j).form_comm_of_chart g.2.2.2.1 (P.F₀ j) same) (P.χ j)
    (P.smooth j hjt) (P.compact j hjt) (P.vanish j hjt) (P.diff j hjt) (P.meas j hjt) C (by omega) 0
    (fun φ hs hc hu f => by rw [wordRow φ hs hc hu _ ⟨f, rfl⟩, ContinuousLinearMap.zero_apply, add_zero])
    hδ hδ1 le_rfl (fun t _ _ => by simp) (P.J (j+1)).value (P.χ (j+1)) (P.nest j hjt) (P.supp j hjt)
    (P.dom_form j hjt) (P.dom_der j hjt) (P.dom_val j hjt) (P.cut_der j hjt) Y hY (zero_mul Y).ge payT low src
  exact ⟨ne, bnd.trans (mul_le_mul_of_nonneg_right hKle (by linarith))⟩

end ThermalCrystals.Ground.ColumnEngine
