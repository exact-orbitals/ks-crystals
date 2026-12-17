import ThermalCrystals.Ground.ShortReceiver

/-! Test the entire receiver increment by a Lipschitz family of columns. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport GateKinetic JOrigin
open private testedSymbol_column testedSymbol_inner from ThermalCrystals.Ground.ShortReceiverIntegral

/-- Only the support of the fixed column needs a symbol bound. For each
pair of points, compare the two representatives on a common conull set. -/
private theorem moving_column {S : Lattice} {n : ℕ} {a B U : ℝ} {ξ : ColumnSpace' S n}
    (hξ : ‖ξ‖ ≤ U) (hB : 0 ≤ B) {f : Phys → ColumnIndex' n → ℝ}
    (mf : ∀ y, Measurable (f y))
    (cap : ∀ y ∈ ball 0 a, ∀ᵐ p ∂columnMeasure' S n, ξ p ≠ 0 → |f y p| ≤ B)
    (lip : ∀ y ∈ ball 0 a, ∀ y' ∈ ball 0 a,
      ∀ᵐ p ∂columnMeasure' S n, ξ p ≠ 0 → |f y p - f y' p| ≤ B * ‖y-y'‖) :
    ∃ x : Phys → ColumnSpace' S n,
      (∀ y ∈ ball 0 a, ‖x y‖ ≤ B * U) ∧
      (∀ y ∈ ball 0 a, ∀ y' ∈ ball 0 a, ‖x y - x y'‖ ≤ B * U * ‖y-y'‖) ∧
      ∀ y ∈ ball 0 a, ∀ v : ColumnSpace' S n, testedSymbol ξ v (f y) = inner ℂ (x y) v := by
  choose! x bound rep using fun y hy => testedSymbol_column (mf y) hB (cap y hy)
  refine ⟨x,fun y hy => (bound y hy).trans (mul_le_mul_of_nonneg_left hξ hB),?_,?_⟩
  · intro y hy y' hy'
    calc
      ‖x y - x y'‖ ≤ B * ‖y-y'‖ * ‖ξ‖ := by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [Lp.coeFn_sub (x y) (x y'),rep y hy,rep y' hy',lip y hy y' hy']
          with p sub hp hp' diff
        rw [sub,Pi.sub_apply,hp,hp',← sub_mul,← Complex.ofReal_sub,norm_mul,
          Complex.norm_real,Real.norm_eq_abs]
        by_cases nz : ξ p = 0
        · simp [nz]
        exact mul_le_mul_of_nonneg_right (diff nz) (norm_nonneg _)
      _ ≤ B * ‖y-y'‖ * U := mul_le_mul_of_nonneg_left hξ (by positivity)
      _ = B * U * ‖y-y'‖ := mul_right_comm _ _ _
  · intro y hy v
    rw [L2.inner_def]
    exact (integral_congr_ae (testedSymbol_inner v (rep y hy))).symm

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

set_option maxHeartbeats 450000 in
/-- The same receiver test works for every harmonic index on the selected cell. -/
theorem moving_test (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ →
    ∃ a > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ K : ℝ, ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ {green : T.TestGreen} {C U : ℝ}
      {ξ υ : T.TestColumn j}, T.sourcePair green η r s C K U j ξ υ →
    ∃ x : Phys → T.TestColumn j,
      (∀ y ∈ ball 0 a, ‖x y‖ ≤ B * U) ∧
      (∀ y ∈ ball 0 a, ∀ y' ∈ ball 0 a, ‖x y - x y'‖ ≤ B * U * ‖y-y'‖) ∧
      ∀ (b : Fin (2*T.q+1)) (z : Chart T.q), ‖z.2‖ < a →
        T.receiverIntegral green j ξ b z = inner ℂ (x z.2)
          ((T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
            ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2)) := by
  obtain ⟨s₀,hs₀,tag⟩ := mult M c T.p T.r T.r T.pair 0 2
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨a,ha,t₀,ht₀,r₀,hr₀,atScale⟩ := tag s hs small
  refine ⟨a,ha,t₀,ht₀,r₀,hr₀,?_⟩
  intro η t r hη ht hr cut K
  obtain ⟨J,B,hB,spec⟩ := atScale η hη ht r hr cut (3*K)
  refine ⟨B,hB,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop J] with j hj
  intro green C U ξ υ pair
  let E := T.seq.ensemble j
  let u := T.receiverSymbol green j
  obtain ⟨smooth,_⟩ := spec _ hj (T.seq.size_pos j) E (green j)
  have hn : M.q * T.seq.size j ^ 3 = N(j)+2 := (Nat.sub_add_cancel (T.two j)).symm
  have mu : ∀ y, Measurable (u y) := fun y =>
    (E.measurable_oneTagIncrement hn (green j) (cellPoint S(j) c) (cellPoint S(j) R) y).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have cap : ∀ y ∈ ball 0 a, ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 → |u y p| ≤ B := by
    intro y hy
    filter_upwards [pair.2] with p hp nz
    have h := (smooth p (hp (Or.inl nz))).2.2.2 0 (by decide) y hy
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    exact h
  have lip : ∀ y ∈ ball 0 a, ∀ y' ∈ ball 0 a,
      ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 → |u y p - u y' p| ≤ B * ‖y-y'‖ := by
    intro y hy y' hy'
    filter_upwards [pair.2] with p hp nz
    have h := smooth p (hp (Or.inl nz))
    let f := fun w => u w p
    have diff : ∀ w ∈ ball 0 a, DifferentiableAt ℝ f w :=
      fun w hw => (h.2.1.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
    have bd : ∀ w ∈ ball 0 a, ‖fderiv ℝ f w‖ ≤ B := by
      intro w hw
      rw [← norm_iteratedFDeriv_one]
      exact h.2.2.2 1 (by decide) w hw
    rw [← Real.norm_eq_abs]
    exact (convex_ball (0 : Phys) a).norm_image_sub_le_of_norm_fderiv_le (f := f) diff bd hy' hy
  obtain ⟨x,hx,dx,read⟩ := moving_column pair.1.1.1 hB mu cap lip
  refine ⟨x,hx,dx,?_⟩
  intro b z hz
  let v := E.twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2
  exact (T.tested_mask pair.1.1 v (u z.2)).symm.trans
    (read z.2 (mem_ball_zero_iff.mpr hz) _)

end CFinalGDRetained
end ThermalCrystals.Ground
