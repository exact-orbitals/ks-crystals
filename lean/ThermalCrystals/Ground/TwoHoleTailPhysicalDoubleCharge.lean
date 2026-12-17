import ThermalCrystals.Ground.TwoHoleTailPhysicalTestRatio
import ThermalCrystals.Ground.TwoHoleTailPhysicalKernelAction
import ThermalCrystals.Ground.TwoHoleTailPhysicalMixedDriftTest
import ThermalCrystals.Ground.TwoHoleTailAssemblyXLayer

/-! Combine the three literal source pairs on the same test. The
j-kernel remains in the ordinary slot, so only five actions enter
the squared ratio. A is a common upper bound for individual masses. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns TransverseDomain
open private drift_weight_mem from ThermalCrystals.Ground.TwoHoleTailPhysicalPaidDrift

local notation "μ" => (volume : Measure Phys)

def physicalDoubleCharge (w : List ConormalGenerator) (k : ℕ)
    (Rb Cy Cy₂ ζmax B A : ℝ) : ℝ :=
  (physicalKernelCost w k Rb Cy + 2 * physicalDriftCost ζmax 1 B +
    physicalKernelCost w k Rb Cy₂ + 32 * ζmax)^2 * (((ySources w).length:ℝ) * A + 3*A)

/-- Choose one cap before the cell, both shifts, and the regularizer.
The admissible slots use their full range even at the smallest rank. -/
theorem physical_uniform_double_charge (j₀ m₀ : ℕ) (Rb Cy Cy₂ ζmax B : ℝ)
    {A : ℝ} (ha : 0 ≤ A) :
    ∃ M ≥ A, ∀ (w : List ConormalGenerator) (st : ConormalStage),
      w.length ≤ j₀ → st.slot ≤ m₀+2 →
      physicalDoubleCharge w st.lemK Rb Cy Cy₂ ζmax B A ≤ M := by
  let cost := fun w i => physicalDoubleCharge w (stageOf i).lemK Rb Cy Cy₂ ζmax B A
  have pos (w i) : 0 ≤ cost w i := by
    unfold cost physicalDoubleCharge
    positivity
  obtain ⟨M, _, bound⟩ := exists_bound_words j₀
    (fun w => ∑ i ∈ Finset.range (m₀+3), cost w i)
  refine ⟨max A M, le_max_left _ _, ?_⟩
  intro w st hw hs
  have one : cost w st.slot ≤ ∑ i ∈ Finset.range (m₀+3), cost w i :=
    Finset.single_le_sum (f := cost w) (fun i _ => pos w i) (Finset.mem_range.mpr (by omega))
  unfold cost at one
  rw [stageOf_slot] at one
  exact one.trans ((bound w hw).trans (le_max_right _ _))

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {E : F →L[ℂ] H} {N : ℕ} {U : Set Phys}

private theorem charge_drift
    {J J₂ : F →L[ℂ] F} {W : F →L[ℂ] H} {ζmax B : ℝ}
    {C : ConormalChartColumns E N} {G : ConormalChartForm F U}
    {D₀ : F →L⋆[ℂ] F →L[ℂ] ℂ} {Z : ℝ} {w : List ConormalGenerator}
    {L D : ProductChartGraph 3 F H →L⋆[ℂ] ℂ}
    (read : PhysicalSourceRead C G D₀ Z w L D)
    (paid : DriftPayment H D₀ J J₂ W ζmax 1 B) (hz : 0 ≤ ζmax) (hb : 0 ≤ B)
    {χ : ℝ → ℝ} (sm : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (cp : HasCompactSupport (fun x : Phys => χ ‖x‖)) {R : ℝ}
    (out : ∀ r > R, χ r = 0) (inside : closedBall (0:Phys) R ⊆ U)
    {u : Lp F 2 μ} {k : ℕ} {a δ Y : ℝ} (hδ : 0 < δ)
    (cap : driftMass J₂ W χ a δ k (C.column w) ≤ Y)
    (t : ProductChartGraph 3 F H)
    (test : PhysicalSquareTest J (angularTail k u) (fun r => angularWeight a δ r * χ r) t) :
    ‖D t‖ ≤ physicalDriftCost ζmax 1 B *
      Real.sqrt (physicalTestMass J (angularTail k u) (fun r => angularWeight a δ r * χ r)) *
      Real.sqrt Y := by
  have h := physical_paid_drift_test paid (C.column w) D (U := U) read.2
    χ sm cp out inside u k a δ hδ t test
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt cap)
    (mul_nonneg (physicalDriftCost_nonneg hz zero_le_one hb) (Real.sqrt_nonneg _)))

/-- At one admissible word and stage, take the shifted kernel masses
from Cj and Cr, the two drift masses from Ci and Cj, and the three
wider derivative reads from Cr. The pointwise hypothesis is the
slice conclusion of physical_double_supported_bound. -/
theorem physical_double_charge
    (Cr Ci Cj Cij : ConormalChartColumns E N)
    (Gi Gj Ghat : ConormalChartForm F U)
    (Bi Bj B₀ : F →L⋆[ℂ] F →L[ℂ] ℂ) (Z c d : ℝ) (T R' : F →L[ℂ] F)
    (w : List ConormalGenerator) (Lj Dj Li Di Lij Dij : ProductChartGraph 3 F H →L⋆[ℂ] ℂ)
    {ζ ζmax : ℝ} (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax)
    (rj : PhysicalSourceRead Ci Gj Bj Z w Lj Dj)
    (ri : PhysicalSourceRead Cj Gi Bi Z w Li Di)
    (rij : PhysicalSourceRead Cr Ghat (physicalMixedForm B₀ c d ζ T R') Z w Lij Dij)
    {k K₂ : ℕ} (order : max k 1 + w.length ≤ K₂)
    {Rb R : ℝ} (hr : 0 ≤ R) (hrb : R ≤ Rb) {O : Set Phys}
    (op : IsOpen O) (conv : Convex ℝ O) (sub : O ⊆ U)
    (ball : ∀ x ∈ O, ‖x‖ ≤ Rb) (inside : closedBall (0:Phys) R ⊆ O)
    {Cy Cy₂ B : ℝ} (hc : 0 ≤ Cy) (hc₂ : 0 ≤ Cy₂) (hb : 0 ≤ B)
    (J Jh Jk Jhk : F →L[ℂ] F) (W : F →L[ℂ] H)
    (jets : ∀ i ≤ K₂, ∀ x ∈ O, ∀ f v, ‖iteratedFDeriv ℝ i (fun y => Gi.val y f v) x‖ ≤
      Cy * ‖f‖ * ‖v‖)
    (move : ∀ x ∈ O, ∀ f v, Gi.val x (J (J f)) v = Gi.val x (J f) (Jh v))
    (jets₂ : ∀ i ≤ K₂, ∀ x ∈ O, ∀ f v, ‖iteratedFDeriv ℝ i (fun y => Ghat.val y f v) x‖ ≤
      Cy₂ * ‖f‖ * ‖v‖)
    (move₂ : ∀ x ∈ O, ∀ f v, Ghat.val x (J (J f)) v = Ghat.val x (J f) (Jhk v))
    (pj : DriftPayment H Bj J Jk W ζmax 1 B) (pi : DriftPayment H Bi J Jh W ζmax 1 B)
    {a ε δ : ℝ} (ha : 0 ≤ a) (he : ε < 1/4) (hδ : 0 < δ)
    (stage : k = 0 ∨ a = angularExponent k ε)
    (χ : ℝ → ℝ) (sm : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (cp : HasCompactSupport (fun x : Phys => χ ‖x‖)) (out : ∀ r > R, χ r = 0)
    {A : ℝ} (hA : 0 ≤ A)
    (yi : ∀ s ∈ ySources w, yMass Jh χ a δ ε k (Cj.column s.column) ≤ A)
    (yij : ∀ s ∈ ySources w, yMass Jhk χ a δ ε k (Cr.column s.column) ≤ A)
    (dj : driftMass Jk W χ a δ k (Ci.column w) ≤ A)
    (di : driftMass Jh W χ a δ k (Cj.column w) ≤ A)
    (V : Fin 3 → Lp F 2 μ) (wide : ∀ i, ‖V i‖^2 ≤ A)
    (point : ∀ᵐ x ∂μ,
      let f := angularTail k (Cij.column w) x
      let v := angularTail k (Cr.column w) x
      let α := angularWeight a δ ‖x‖ * χ ‖x‖
      let p := α^2 • J (J f)
      ‖(c*d) • (B₀ p (T v) - B₀ (R' p) v)‖ ≤
        32 * ‖α • J f‖ * Real.sqrt (∑ i, ‖V i x‖^2)) :
    physicalTestYd (Dj + (Li+Di) - (Lij+Dij)) J (angularTail k (Cij.column w))
      (fun r => angularWeight a δ r * χ r) ≤ physicalDoubleCharge w k Rb Cy Cy₂ ζmax B A := by
  let Y := ((ySources w).length:ℝ) * A + 3*A
  have hsum : ((ySources w).length:ℝ) * A ≤ Y :=
    le_add_of_nonneg_right (by positivity)
  have hthree : (∑ _i : Fin 3, A) ≤ Y := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_add_of_nonneg_left (by positivity)
  have hwide : A ≤ Y := by
    have le : 3*A ≤ Y := le_add_of_nonneg_left (by positivity)
    exact (show A ≤ 3*A by linarith only [hA]).trans le
  have hz := hζ.trans hζm
  let u := Cij.column w
  let «ω» := fun r => angularWeight a δ r * χ r
  have mχ : MemLp (fun x : Phys => χ ‖x‖) ⊤ μ := sm.continuous.memLp_top_of_hasCompactSupport cp μ
  have mω : MemLp (fun x : Phys => «ω» ‖x‖) ⊤ μ := drift_weight_mem (a := a) hδ χ sm cp
  have cover : closedBall (0:Phys) R ⊆ U := inside.trans sub
  unfold physicalDoubleCharge
  apply physicalTestYd_le _ _ _ _ (hA.trans hwide)
  intro t test
  have kj := charge_drift rj pj hz hb sm cp out cover (u := u) hδ (dj.trans hwide) t test
  have ki := charge_drift ri pi hz hb sm cp out cover (u := u) hδ (di.trans hwide) t test
  have li := physical_kernel_action_bound Cj Gi Bi Z w Li Di ri order hr hrb op conv sub
    ball inside hc J Jh jets move ha he hδ stage χ mχ out yi hsum u t test
  have lij := physical_kernel_action_bound Cr Ghat _ Z w Lij Dij rij order hr hrb op conv sub
    ball inside hc₂ J Jhk jets₂ move₂ ha he hδ stage χ mχ out yij hsum u t test
  have off : ∀ᵐ x ∂μ, x ∉ U → t.1 x = 0 := by
    unfold PhysicalSquareTest at test
    filter_upwards [test] with x hx outside
    have large : R < ‖x‖ :=
      lt_of_not_ge fun h => outside (cover (mem_closedBall_zero_iff.mpr h))
    rw [hx, out _ large]
    simp
  have mixed := physical_mixed_drift_test B₀ T R' J c d hζ hζm u (Cr.column w) t.1 k «ω» mω
    test V (fun _ => A) wide point
  have bound : ‖Dij t‖ ≤ 32 * ζmax * Real.sqrt (physicalTestMass J (angularTail k u) «ω») *
      Real.sqrt Y := by
    rw [rij.2 t off]
    exact mixed.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hthree)
      (mul_nonneg (mul_nonneg (by norm_num) hz) (Real.sqrt_nonneg _)))
  exact physical_source_correction_bound Dj Li Di Lij Dij t kj li ki lij bound

end ThermalCrystals.Ground.ColumnEngine
