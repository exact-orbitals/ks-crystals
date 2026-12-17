import ThermalCrystals.Ground.ShortReceiver

/-! Read the first and second receiver derivatives on the common masked column. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport GateKinetic JOrigin
open private testedSymbol_column testedSymbol_inner from ThermalCrystals.Ground.ShortReceiverIntegral
open private CFinalGDRetained.tested_eq from ThermalCrystals.Ground.ShortReceiver

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- A measurable symbol bounded on the support of a fixed test gives one
bounded test for every masked input. -/
theorem testedSymbol_dual {s U B : ℝ} {j : ℕ} {ξ : T.TestColumn j}
    (fixed : T.axisTest s U j ξ) {f : ColumnIndex' N(j) → ℝ}
    (mf : Measurable f) (hB : 0 ≤ B)
    (bound : ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 → |f p| ≤ B) :
    ∃ x : T.TestColumn j, ‖x‖ ≤ B * U ∧ ∀ v : T.TestColumn j,
      testedSymbol ξ v f = inner ℂ x ((T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s) v) := by
  obtain ⟨x,cap,hx⟩ := testedSymbol_column mf hB bound
  refine ⟨x,cap.trans (mul_le_mul_of_nonneg_left fixed.1 hB),?_⟩
  intro v
  rw [← T.tested_mask fixed v f,L2.inner_def]
  exact (integral_congr_ae (testedSymbol_inner ((T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s) v) hx)).symm

/-- Use the same physical support and multiplier thresholds for the gradient
and the half-Hessian. The resulting columns are independent of the chart point. -/
theorem gradient_test (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ →
    ∃ a > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ K : ℝ, ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ {green : T.TestGreen} {C U : ℝ}
      {ξ υ : T.TestColumn j}, T.sourcePair green η r s C K U j ξ υ →
    ∀ b : Fin (2*T.q+1),
      (∀ i : Fin 3, ∃ x : T.TestColumn j, ‖x‖ ≤ B * U ∧ ∀ z : Chart T.q,
        T.linearRead green j ξ b z i = inner ℂ x
          ((T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
            ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2))) ∧
      (∀ i k : Fin 3, ∃ x : T.TestColumn j, ‖x‖ ≤ B * U ∧ ∀ z : Chart T.q,
        T.quadRead green j ξ b z i k = inner ℂ x
          ((T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
            ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2))) := by
  obtain ⟨s₀,hs₀,tag⟩ := mult M c T.p T.r T.r T.pair 0 2
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨a,ha,t₀,ht₀,r₀,hr₀,atScale⟩ := tag s hs small
  refine ⟨a,ha,t₀,ht₀,r₀,hr₀,?_⟩
  intro η t r hη ht hr cut K
  obtain ⟨J,B,hB,spec⟩ := atScale η hη ht r hr cut (3*K)
  refine ⟨B,hB,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop J] with j hj
  intro green C U ξ υ pair b
  let E := T.seq.ensemble j
  let X := cellPoint S(j) c
  let Y := cellPoint S(j) R
  let v := fun z : Chart T.q => E.twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2
  obtain ⟨smooth,_,gate⟩ := spec _ hj (T.seq.size_pos j) E (green j)
  constructor
  · intro i
    obtain ⟨γ,_,bound,_,_,deriv⟩ := gate i
    let g := fun p : ColumnIndex' N(j) => B * γ p.2.2.2
    have mg : Measurable g := measurable_const.mul
      (γ.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have bg : ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 → |g p| ≤ B := by
      filter_upwards with p _
      simp only [g,abs_mul,abs_of_nonneg hB]
      exact mul_le_of_le_one_right hB (bound _)
    obtain ⟨x,hx,read⟩ := T.testedSymbol_dual pair.1.1 mg hB bg
    refine ⟨x,hx,fun z => Eq.trans ?_ (read (v z))⟩
    apply CFinalGDRetained.tested_eq (f := T.receiverGradient green j i) (g := g)
    filter_upwards [pair.2] with p hp nz
    exact deriv p (hp (Or.inl nz))
  · intro i k
    let u := T.receiverSymbol green j
    have hn : M.q * T.seq.size j ^ 3 = N(j)+2 := (Nat.sub_add_cancel (T.two j)).symm
    have mu : ∀ y, Measurable (u y) := fun y =>
      (E.measurable_oneTagIncrement hn (green j) X Y y).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have mH : Measurable (T.receiverHalf green j i k) :=
      measurable_const.mul (measurable_hessMult mu i k)
    have bH : ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 →
        |T.receiverHalf green j i k p| ≤ B := by
      filter_upwards [pair.2] with p hp nz
      have h := smooth p (hp (Or.inl nz))
      have zero : u 0 p = 0 := twoHoleOneTagIncrement_zero _ _ _ _ _ _
      have hess := abs_hessMult_le (u := u) (p := p) ha h.2.1 (h.2.2.2 3 le_rfl)
        zero (h.2.2.2 2 (by decide) 0 (mem_ball_self ha)) i k
      change |(1/2:ℝ) * hessMult u i k p| ≤ B
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith only [hess,hB]
    obtain ⟨x,hx,read⟩ := T.testedSymbol_dual pair.1.1 mH hB bH
    exact ⟨x,hx,fun z => read (v z)⟩

end CFinalGDRetained
end ThermalCrystals.Ground
