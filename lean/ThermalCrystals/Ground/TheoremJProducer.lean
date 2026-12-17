import ThermalCrystals.Ground.TheoremJProducerStatements

/-!
# Theorem J: the producer from tests, bounds and identification

* `theoremJ_extraction`: an equicontinuous, uniformly bounded
  sequence of functions on a closed chart ball, together with uniformly bounded matrices and
  vectors, converges along one subsequence (pointwise on the closed ball, to a function
  continuous there). Arzelà–Ascoli in `α →ᵇ ℂ` and Bolzano–Weierstrass in finite dimension.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap

/-- **Extraction** (Arzelà–Ascoli + Bolzano–Weierstrass). -/
theorem theoremJ_extraction {k : ℕ} {L C : ℝ} (ã : ℕ → Chart k → ℂ)
    (H : ℕ → Fin 3 → Fin 3 → ℝ) (π : ℕ → Fin 3 → ℂ)
    (heq : EquicontinuousOn ã (closedBall (0 : Chart k) L))
    (hbd : ∀ n, ∀ z ∈ closedBall (0 : Chart k) L, ‖ã n z‖ ≤ C)
    (hH : ∀ n a a', |H n a a'| ≤ C) (hπ : ∀ n j, ‖π n j‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (a : Chart k → ℂ) (Hl : Fin 3 → Fin 3 → ℝ) (πl : Fin 3 → ℂ),
      (∀ z ∈ closedBall (0 : Chart k) L, Tendsto (fun n => ã (ψ n) z) atTop (𝓝 (a z))) ∧
      ContinuousOn a (closedBall (0 : Chart k) L) ∧
      (∀ a a', Tendsto (fun n => H (ψ n) a a') atTop (𝓝 (Hl a a'))) ∧
      (∀ j, Tendsto (fun n => π (ψ n) j) atTop (𝓝 (πl j))) := by
  set S := closedBall (0 : Chart k) L
  have hC : 0 ≤ C := (abs_nonneg _).trans (hH 0 0 0)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 L)
  let F : ℕ → BoundedContinuousFunction S ℂ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨S.domRestrict (ã n), (heq.continuousOn n).domRestrict⟩
  have hF : ∀ n (x : S), F n x = ã n x := fun _ _ => rfl
  set A := range F
  have hAs : ∀ (f : BoundedContinuousFunction S ℂ) (x : S), f ∈ A → f x ∈ closedBall (0 : ℂ) C := by
    rintro f x ⟨n, rfl⟩
    rw [hF, mem_closedBall_zero_iff]
    exact hbd n x x.2
  have hAeq : Equicontinuous ((↑) : A → S → ℂ) := by
    have h0 : Equicontinuous (S.domRestrict ∘ ã) := (equicontinuous_restrict_iff ã).mpr heq
    let u : A → ℕ := fun f => f.2.choose
    have e : ((↑) : A → S → ℂ) = (S.domRestrict ∘ ã) ∘ u := by
      funext f x
      have hf : F (u f) = f.1 := f.2.choose_spec
      simp only [Function.comp_apply]
      rw [← hf, hF]
      rfl
    rw [e]
    exact h0.comp u
  have hKA : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) C) (isCompact_closedBall 0 C) A
      hAs hAeq
  have hKH : IsCompact (closedBall (0 : Fin 3 → Fin 3 → ℝ) C) := isCompact_closedBall 0 C
  have hKπ : IsCompact (closedBall (0 : Fin 3 → ℂ) C) := isCompact_closedBall 0 C
  have hmem : ∀ n, (F n, H n, π n) ∈ closure A ×ˢ closedBall (0 : Fin 3 → Fin 3 → ℝ) C ×ˢ
      closedBall (0 : Fin 3 → ℂ) C := by
    intro n
    refine ⟨subset_closure ⟨n, rfl⟩, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg hC).2 fun a => (pi_norm_le_iff_of_nonneg hC).2 fun a' => ?_
      rw [Real.norm_eq_abs]
      exact hH n a a'
    · rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg hC).2 fun j => hπ n j
  obtain ⟨⟨f, Hl, πl⟩, -, ψ, hψ, hlim⟩ := (hKA.prod (hKH.prod hKπ)).tendsto_subseq hmem
  have hf : Tendsto (fun n => F (ψ n)) atTop (𝓝 f) := (continuous_fst.tendsto _).comp hlim
  have hHl : Tendsto (fun n => H (ψ n)) atTop (𝓝 Hl) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
  have hπl : Tendsto (fun n => π (ψ n)) atTop (𝓝 πl) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
  classical
  let a : Chart k → ℂ := fun z => if h : z ∈ S then f ⟨z, h⟩ else 0
  refine ⟨ψ, hψ, a, Hl, πl, fun z hz => ?_, ?_, fun a a' => ?_, fun j => ?_⟩
  · have h1 := ((BoundedContinuousFunction.lipschitz_eval_const (β := ℂ) (⟨z, hz⟩ : S)).continuous.tendsto f).comp hf
    have e : a z = f ⟨z, hz⟩ := dite_eq_left hz
    rw [e]
    exact h1
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : S.domRestrict a = f := by
      funext x
      exact dite_eq_left x.2
    rw [e]
    exact f.continuous
  · exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hHl a)) a'
  · exact tendsto_pi_nhds.1 hπl j

end ThermalCrystals.Ground
