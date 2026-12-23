module

public import ThermalCrystals.Ground.TwoHoleTailStageStep
public import ThermalCrystals.Ground.TwoHoleTailWordRow

/-! Induction over derivative words and angular degrees bounds the infimum of the sections' energies
under nested cutoffs. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnRegularity

local notation "μ" => (volume : Measure Phys)

/-- The angular degree index used by the weighted estimate. -/
def ConormalStage.degree : ConormalStage → ℕ
  | .base => 0
  | .weighted k => k

/-- The weight exponent of a stage. -/
def ConormalStage.weightExponent (ε : ℝ) : ConormalStage → ℝ
  | .base => 0
  | .weighted k => angularExponent k ε

/-- For a nonempty derivative word the localized mass is bounded using the
energies of the shorter word at two wider cutoff scales. For a weighted
angular degree the preceding angular energy at the first wider scale suffices. -/
theorem ConormalChartColumns.stage_weightedBound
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
    (cap : WeightedIntegralBound (fun r => χ (j+1) r * angularWeight 0 δ r) (J (j+1)).value
      (angularTail 0 (G.kinetic.compLp (C.column []))) M)
    (w : List ConormalGenerator) (hw : w.length < Ncol) (st : ConormalStage) (Y : ℝ) (hMY : M ≤ Y) (hM : 0 ≤ M)
    (cite : ∀ (st' : ConormalStage) (w' : List ConormalGenerator) (j' : ℕ), st'.position ≤ st.position →
      (w' = w ∧ st'.position < st.position ∨ w'.length < w.length) → j' ≤ j + 2 →
      (secEnergySet G.fibre st'.degree (st'.weightExponent ε) δ (G.kinetic.compLp (C.column w')) (J j').value (χ j')
        (ConormalChartColumns.sectionForm (J j') st'.degree (st'.weightExponent ε) δ (χ j') (C.column w'))).Nonempty ∧
      secEnergy G.fibre st'.degree (st'.weightExponent ε) δ (G.kinetic.compLp (C.column w')) (J j').value (χ j')
        (ConormalChartColumns.sectionForm (J j') st'.degree (st'.weightExponent ε) δ (χ j') (C.column w')) ≤ Y) :
    ∃ X, 0 ≤ X ∧ X ≤ (2 + 6 * (c^2 * B)) * Y ∧
      WeightedIntegralBound (fun r => χ (j+1) r * angularWeight (st.weightExponent ε) δ r) (J (j+1)).value
        (angularTail st.degree (G.kinetic.compLp (C.column w))) X := by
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
      have pay := weightedBound_secEnergy_successor (A := G.fibre) v hg succ c1.1 c2.1 hδ (smooth (j+1) hj₁)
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
      have c1 := cite .base w (j+1) (by simp [ConormalStage.position])
        (Or.inl ⟨rfl, by simp [ConormalStage.position]⟩) (by omega)
      have pay := weightedBound_secEnergy_base (A := G.fibre) c1.1 hδ hε he (meas (j+1) hj₁)
      have bm := baseMass_le_secEnergy (A := G.fibre) c1.1 hδ (supp (j+1) hj₁)
      exact pay.mono ((add_le_add (bm.trans c1.2) c1.2).trans h₂)
    | succ k =>
      have c1 := cite (.weighted k) w (j+1) (by simp [ConormalStage.position])
        (Or.inl ⟨rfl, by simp [ConormalStage.position]⟩) (by omega)
      have pay := weightedBound_secEnergy_previous (A := G.fibre) c1.1 hδ (meas (j+1) hj₁) (nonneg (j+1) hj₁)
      exact pay.mono (c1.2.trans h₁)

/-- The angular-weight stage indexed by a natural number. -/
def stageOf : ℕ → ConormalStage
  | 0 => .base
  | k + 1 => .weighted k

theorem stageOf_position (st : ConormalStage) : stageOf st.position = st := by
  cases st <;> rfl

theorem degree_le_position (st : ConormalStage) : st.degree ≤ st.position := by
  cases st <;> simp [ConormalStage.degree, ConormalStage.position]

theorem lower_position_lt {st : ConormalStage} {d : ℕ} (h : d < st.degree) : (ConormalStage.weighted d).position < st.position := by
  cases st <;> simp_all [ConormalStage.degree, ConormalStage.position]

theorem stage_hypotheses (st : ConormalStage) {ε : ℝ} (hε : 0 < ε) (he : ε < 1/4) :
    0 ≤ st.weightExponent ε ∧ st.weightExponent ε < (st.degree : ℝ) + 1/2 ∧ (st.degree = 0 ∨ st.weightExponent ε = angularExponent st.degree ε) := by
  cases st with
  | base => exact ⟨le_rfl, by norm_num [ConormalStage.weightExponent, ConormalStage.degree], Or.inl rfl⟩
  | weighted k =>
    refine ⟨?_, ?_, Or.inr rfl⟩ <;> simp only [ConormalStage.weightExponent, ConormalStage.degree, angularExponent]
    · have : (0:ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    · linarith

/-- The rank decreases for shorter derivative words and lower angular-weight stages. -/
theorem xrank_lt (m₀ : ℕ) {w w' : List ConormalGenerator} {st st' : ConormalStage}
    (h : w'.length < w.length ∧ st'.position ≤ m₀ + 2 ∨ w'.length = w.length ∧ st'.position < st.position) :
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
  held := A.held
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

/-- The set of section energies for derivative word `w`, stage `st` and cutoff index `j`. -/
def stageSet {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n Ncol : ℕ}
    {G : AngularChartDomain F Q H n} (C : ConormalChartColumns G.kinetic Ncol) (J : ℕ → G.Mask)
    (χ : ℕ → ℝ → ℝ) (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : Set ℝ :=
  secEnergySet G.fibre st.degree (st.weightExponent ε) δ (G.kinetic.compLp (C.column w)) (J j).value (χ j)
    (sectionForm (J j) st.degree (st.weightExponent ε) δ (χ j) (C.column w))

/-- The infimum over section energies for derivative word `w`, stage `st` and cutoff index `j`. -/
def stageEnergy {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n Ncol : ℕ}
    {G : AngularChartDomain F Q H n} (C : ConormalChartColumns G.kinetic Ncol) (J : ℕ → G.Mask)
    (χ : ℕ → ℝ → ℝ) (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : ℝ :=
  secEnergy G.fibre st.degree (st.weightExponent ε) δ (G.kinetic.compLp (C.column w)) (J j).value (χ j)
    (sectionForm (J j) st.degree (st.weightExponent ε) δ (χ j) (C.column w))

end ConormalChartColumns

/-- A common bound for all admissible derivative words and angular-weight stages,
by finiteness of the bounded word set. -/
theorem uniform_stage_constant (j₀ m₀ : ℕ) {Φ : List ConormalGenerator → ConormalStage → ℝ → Prop}
    (h : ∀ w st, ∃ K, 0 ≤ K ∧ Φ w st K) :
    ∃ Ktot, 0 ≤ Ktot ∧ ∀ w st, w.length ≤ j₀ → st.position ≤ m₀ + 2 → ∃ K, K ≤ Ktot ∧ Φ w st K := by
  choose Kof hKof using h
  obtain ⟨Ktot, hKtot, hKb⟩ := exists_bound_words j₀ (fun w => ∑ i ∈ Finset.range (m₀ + 3), Kof w (stageOf i))
  refine ⟨Ktot, hKtot, fun w st hw hs => ⟨Kof w st, ?_, (hKof w st).2⟩⟩
  rw [← stageOf_position st]
  refine le_trans ?_ (hKb w hw)
  exact Finset.single_le_sum (f := fun i => Kof w (stageOf i)) (fun i _ => (hKof w _).1)
    (Finset.mem_range.mpr (by omega))

/-- Induction over angular degrees and derivative words gives finite section energies and the rank
bound `padBound K M`, starting from the unweighted root-column bound `M`. -/
theorem angular_word_energy_induction {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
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
    (cap : ∀ j ≤ 2*N+2, WeightedIntegralBound (fun r => χ (j+1) r * angularWeight 0 δ r) (J (j+1)).value
      (angularTail 0 (G.kinetic.compLp (C.column []))) M)
    (slot : ∀ (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ), w.length ≤ j₀ → st.position ≤ m₀ + 2 →
      j ≤ 2*N+2 → ∀ Y, 0 ≤ Y → M ≤ Y →
      -- weighted mass bound of the target column
      (∃ X, 0 ≤ X ∧ X ≤ (2 + 6 * (c^2 * B)) * Y ∧
        WeightedIntegralBound (fun r => χ (j+1) r * angularWeight (st.weightExponent ε) δ r) (J (j+1)).value
          (angularTail st.degree (G.kinetic.compLp (C.column w))) X) →
      -- lower angular degrees of the target
      (∀ d : Fin st.degree, (C.stageSet J χ ε δ w (.weighted d) j).Nonempty ∧
        C.stageEnergy J χ ε δ w (.weighted d) j ≤ Y) →
      -- source energies and weighted mass bounds at this degree and below
      (∀ s ∈ conormalWordSources w,
        ((C.stageSet J χ ε δ s.column st j).Nonempty ∧ C.stageEnergy J χ ε δ s.column st j ≤ Y ∧
          ∃ X, X ≤ (2 + 6 * (c^2 * B)) * Y ∧ WeightedIntegralBound (fun r => χ (j+1) r * angularWeight (st.weightExponent ε) δ r)
            (J (j+1)).value (angularTail st.degree (G.kinetic.compLp (C.column s.column))) X) ∧
        ∀ d : Fin st.degree, (C.stageSet J χ ε δ s.column (.weighted d) j).Nonempty ∧
          C.stageEnergy J χ ε δ s.column (.weighted d) j ≤ Y ∧
          ∃ X, X ≤ (2 + 6 * (c^2 * B)) * Y ∧ WeightedIntegralBound (fun r => χ (j+1) r * angularWeight (angularExponent d ε) δ r)
            (J (j+1)).value (angularTail d (G.kinetic.compLp (C.column s.column))) X) →
      (C.stageSet J χ ε δ w st j).Nonempty ∧ C.stageEnergy J χ ε δ w st j ≤ K * (1 + Y))
    (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) (hw : w.length ≤ j₀) (hst : st.position ≤ m₀ + 2)
    (hj : j + 2 * (ConormalIndex.mk w [] st).rank m₀ ≤ 2 * (N + 1)) :
    (C.stageSet J χ ε δ w st j).Nonempty ∧
      C.stageEnergy J χ ε δ w st j ≤ padBound K M ((ConormalIndex.mk w [] st).rank m₀) := by
  set cX : ℝ := 2 + 6 * (c^2 * B)
  let e : Unit → ConormalIndex → ℕ → ℝ := fun _ p j =>
    if p.transverse = [] then C.stageEnergy J χ ε δ p.word p.stage j else 0
  let ok : Unit → ConormalIndex → ℕ → Prop := fun _ p j =>
    p.transverse = [] → (C.stageSet J χ ε δ p.word p.stage j).Nonempty
  have eng := max_radius_induction e ok j₀ m₀ N 2 (K := K) (M := M) ?_ () ⟨w, [], st⟩ j
    ⟨hw, by simp, hst⟩ hj
  · exact ⟨eng.1 rfl, by simpa [e] using eng.2⟩
  intro _ p j hp hj Y hMY cite
  have hY : 0 ≤ Y := hM.trans hMY
  by_cases ht : p.transverse = []
  swap
  · exact ⟨fun h => absurd h ht, by simp only [e, ht, ite_false]; exact mul_nonneg hK (by linarith)⟩
  obtain ⟨w, β, st⟩ := p
  simp only at ht
  subst ht
  obtain ⟨hw, -, hst⟩ := hp
  simp only at hw hst
  have hjtop : j + 2 ≤ 2*N+4 := by omega
  -- induction bounds for first-tag derivative words
  have xcite : ∀ st' w' j', (w'.length < w.length ∧ st'.position ≤ m₀ + 2 ∨ w'.length = w.length ∧ st'.position < st.position) →
      j' ≤ j + 2 → (C.stageSet J χ ε δ w' st' j').Nonempty ∧ C.stageEnergy J χ ε δ w' st' j' ≤ Y := by
    intro st' w' j' hlt hj'
    have hadm : (ConormalIndex.mk w' [] st').admissible j₀ m₀ := by
      refine ⟨?_, by simp, ?_⟩
      · rcases hlt with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at hw ⊢ <;> omega
      · rcases hlt with ⟨-, h⟩ | ⟨-, h⟩ <;> simp at hst ⊢ <;> omega
    have c := cite () ⟨w', [], st'⟩ j' hadm (xrank_lt m₀ hlt) hj'
    exact ⟨c.1 rfl, by simpa [e] using c.2⟩
  -- weighted mass bounds for shorter words and lower angular stages
  have pays : ∀ (u : List ConormalGenerator) (st'' : ConormalStage), u.length ≤ w.length → st''.position ≤ st.position →
      ∃ X, 0 ≤ X ∧ X ≤ cX * Y ∧
        WeightedIntegralBound (fun r => χ (j+1) r * angularWeight (st''.weightExponent ε) δ r) (J (j+1)).value
          (angularTail st''.degree (G.kinetic.compLp (C.column u))) X := by
    intro u st'' hu hs
    refine ConormalChartColumns.stage_weightedBound G C J χ smooth compact meas nonneg supp cut_der dom_val ε δ hε he hδ
      hB hc M j hjtop (cap j (by omega)) u (by omega) st'' Y hMY hM ?_
    intro st' w' j' hs' hlt hj'
    apply xcite st' w' j' _ hj'
    have hs3 : st'.position ≤ m₀ + 2 := by omega
    rcases hlt with ⟨rfl, h⟩ | h
    · rcases Nat.lt_or_ge w'.length w.length with h' | h'
      · exact Or.inl ⟨h', hs3⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, hs3⟩
  have low : ∀ d : Fin st.degree, (C.stageSet J χ ε δ w (.weighted d) j).Nonempty ∧
      C.stageEnergy J χ ε δ w (.weighted d) j ≤ Y :=
    fun d => xcite (.weighted d) w j (Or.inr ⟨rfl, lower_position_lt d.isLt⟩) (by omega)
  have src : ∀ s ∈ conormalWordSources w,
      ((C.stageSet J χ ε δ s.column st j).Nonempty ∧ C.stageEnergy J χ ε δ s.column st j ≤ Y ∧
        ∃ X, X ≤ cX * Y ∧ WeightedIntegralBound (fun r => χ (j+1) r * angularWeight (st.weightExponent ε) δ r) (J (j+1)).value
          (angularTail st.degree (G.kinetic.compLp (C.column s.column))) X) ∧
      ∀ d : Fin st.degree, (C.stageSet J χ ε δ s.column (.weighted d) j).Nonempty ∧
        C.stageEnergy J χ ε δ s.column (.weighted d) j ≤ Y ∧
        ∃ X, X ≤ cX * Y ∧ WeightedIntegralBound (fun r => χ (j+1) r * angularWeight (angularExponent d ε) δ r) (J (j+1)).value
          (angularTail d (G.kinetic.compLp (C.column s.column))) X := by
    intro s hs
    have hsh := conormalWordSources_shorter w s hs
    refine ⟨⟨(xcite st s.column j (Or.inl ⟨hsh, hst⟩) (by omega)).1,
      (xcite st s.column j (Or.inl ⟨hsh, hst⟩) (by omega)).2, ?_⟩, fun d => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨X, -, h1, h2⟩ := pays s.column st hsh.le le_rfl
      exact ⟨X, h1, h2⟩
    · have := lower_position_lt d.isLt
      exact (xcite (.weighted d) s.column j (Or.inl ⟨hsh, by omega⟩) (by omega)).1
    · have := lower_position_lt d.isLt
      exact (xcite (.weighted d) s.column j (Or.inl ⟨hsh, by omega⟩) (by omega)).2
    · obtain ⟨X, -, h1, h2⟩ := pays s.column (.weighted d) hsh.le (lower_position_lt d.isLt).le
      exact ⟨X, h1, h2⟩
  obtain ⟨ne, bnd⟩ := slot w st j hw hst (by omega) Y hY hMY (pays w st le_rfl le_rfl) low src
  exact ⟨fun _ => ne, by simpa only [e, ite_true] using bnd⟩

/-- The chart forms, cutoffs, and derivative estimates at the nested scales `j ≤ top`.
At each scale the form of order `K₂` restricts to the lower angular degrees;
the energy estimate uses the wider scales `j + 1` and `j + 2`. -/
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

/-- The section-energy set of a first-tag derivative word at a given cutoff scale. -/
def xSet (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : Set ℝ :=
  C.stageSet P.J P.χ ε δ w st j

/-- The section-energy infimum of a first-tag derivative word at a given cutoff scale. -/
def xEnergy (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : ℝ :=
  C.stageEnergy P.J P.χ ε δ w st j

end XPadDataOrders

/-- For a homogeneous first-tag equation, induction bounds the weighted angular
energy for all admissible derivative words and angular degrees at their nested
cutoff scales. The chart forms of lower order are restrictions of a common order. -/
theorem word_radius_orders (n j₀ m₀ N K₂ : ℕ) {ε Zmax ζmax κmax σmax C₁' C₂' Rb B c : ℝ}
    (hε : 0 < ε) (he : ε < 1/4)
    (hZmax : 0≤Zmax) (hκmax : 0≤κmax) (hσmax : 0≤σmax)
    (hc₁' : 0≤C₁') (hc₂' : 0≤C₂') (hK₂ : m₀ + 2 + j₀ ≤ K₂) (hB : 0≤B) (hc : 0 ≤ c) (hRb : 0≤Rb) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      (G : AngularChartDomain F Q H n) {Ncol : ℕ} (C : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol →
      ∀ (P : XPadDataOrders G C K₂ (2*N+4) Zmax ζmax κmax σmax C₁' C₂' Rb B c) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ (M : ℝ), 0 ≤ M →
      (∀ j ≤ 2*N+3, WeightedIntegralBound (fun r => P.χ (j+1) r * angularWeight 0 δ r) (P.J (j+1)).value
        (angularTail 0 (G.kinetic.compLp (C.column []))) M) →
      ∀ (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ), w.length ≤ j₀ → st.position ≤ m₀ + 2 →
        j + 2 * (ConormalIndex.mk w [] st).rank m₀ ≤ 2 * (N + 1) →
        (P.xSet ε δ w st j).Nonempty ∧
          P.xEnergy ε δ w st j ≤ padBound K M ((ConormalIndex.mk w [] st).rank m₀) := by
  have hcX : 0 ≤ 2 + 6 * (c^2 * B) := by positivity
  obtain ⟨Ktot, hKtot, hK⟩ := uniform_stage_constant j₀ m₀ fun w st =>
    ConormalChartColumns.stage_step n w st.degree (stage_hypotheses st hε he).1 (stage_hypotheses st hε he).2.1 hε.le he
      (stage_hypotheses st hε he).2.2 hZmax hκmax hσmax hc₁' hc₂' (c := c) hB hRb (add_nonneg hc₁' hc₂') le_rfl hcX
      le_rfl
  refine ⟨Ktot, hKtot, ?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ G Ncol C hN P δ hδ hδ1 M hM cap w st j hw hst hj
  refine angular_word_energy_induction G C P.J P.χ j₀ m₀ N hN P.smooth P.compact P.meas P.nonneg P.supp P.cut_der P.dom_val
    hε he hδ hB hc hKtot hM (fun j hj => cap j (by omega)) ?_ w st j hw hst hj
  intro w st j hw hst hj Y hY hMY payT low src
  obtain ⟨K, hKle, step⟩ := hK w st hw hst
  have hjt : j ≤ 2*N+4 := by omega
  have g := P.geom j hjt
  have hKk : max st.degree 1 + w.length ≤ K₂ := by have := degree_le_position st; omega
  have hkK : st.degree ≤ K₂ := by omega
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
    (fun φ hs hc hu f => by rw [wordRow φ hs hc hu _ ⟨f, rfl⟩, zero_apply, add_zero])
    hδ hδ1 le_rfl (fun t _ _ => by simp) (P.J (j+1)).value (P.χ (j+1)) (P.nest j hjt) (P.supp j hjt)
    (P.dom_form j hjt) (P.dom_der j hjt) (P.dom_val j hjt) (P.cut_der j hjt) Y hY (zero_mul Y).ge payT low src
  exact ⟨ne, bnd.trans (mul_le_mul_of_nonneg_right hKle (by linarith))⟩

end ThermalCrystals.Ground.ColumnRegularity
