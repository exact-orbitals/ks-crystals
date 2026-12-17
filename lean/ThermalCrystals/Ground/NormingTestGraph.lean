import ThermalCrystals.Ground.NormingPhysicalLowerPairing

/-! # Norms, local form pairings, and a strict exterior plateau for the two wave tests -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace CStarAlgebra
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private normingWave_factor_apply from ThermalCrystals.Ground.NormingWaveEnergy

/-- At fixed time a single numerical bound works in every form Hilbert space,
including spaces in which the form resolvent has zero in its spectrum. -/
theorem normingWave_uniform_graph {τ : ℝ} (hτ : 0<τ) :
    ∃ B ≥ (0:ℝ), ∀ {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (ι : Q →L[ℂ] K), ‖ι‖≤1 →
    ∀ v : K, ∃ x y : Q, ι x=normingWavePower ι τ 0 v ∧ ι y=normingWavePower ι τ 1 v ∧
      (∀ θ : Q, inner ℂ x θ=inner ℂ (ι y) (ι θ)) ∧
      ‖ι x‖+‖x‖+‖ι y‖+‖y‖≤B*‖v‖ := by
  obtain ⟨A,hA,bound⟩ := waveFilter_div_bound
  refine ⟨2*(A/τ^2+A/τ^4),by positivity,?_⟩
  intro Q K _ _ _ _ _ _ ι hc v
  let x := (ContinuousLinearMap.adjoint ι) (normingWavePower ι τ 1 v)
  let y := (ContinuousLinearMap.adjoint ι) (normingWavePower ι τ 2 v)
  have ae : ‖ContinuousLinearMap.adjoint ι‖≤1 := (LinearIsometryEquiv.norm_map _ _).le.trans hc
  have nonexp (z : Q) := (ι.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  have nonexp' (z : K) := ((ContinuousLinearMap.adjoint ι).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) ae)
  have b₁ : ‖normingWavePower ι τ 1‖≤A/τ^2 := by
    apply norm_cfc_le (by positivity)
    exact fun ρ _ => by simpa only [pow_one,Real.norm_eq_abs] using (bound τ hτ ρ).1
  have b₂ : ‖normingWavePower ι τ 2‖≤A/τ^4 := by
    apply norm_cfc_le (by positivity)
    exact fun ρ _ => by simpa only [Real.norm_eq_abs] using (bound τ hτ ρ).2
  have bx : ‖x‖≤(A/τ^2)*‖v‖ := (nonexp' _).trans (((normingWavePower ι τ 1).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right b₁ (norm_nonneg _)))
  have bY : ‖y‖≤(A/τ^4)*‖v‖ := (nonexp' _).trans (((normingWavePower ι τ 2).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right b₂ (norm_nonneg _)))
  have h0 : ι x=normingWavePower ι τ 0 v := normingWave_factor_apply ι hτ (k:=0) (by decide) v
  have h1 : ι y=normingWavePower ι τ 1 v := normingWave_factor_apply ι hτ (k:=1) (by decide) v
  refine ⟨x,y,h0,h1,fun θ => ?_,?_⟩
  · rw [h1]; exact formResolvent_weak ι _ θ
  · linarith only [nonexp x,nonexp y,bx,bY]

/-- Moving every remaining spectator by less than b preserves the outer smooth
plateau at scale b/4. The separation holds for every spin and level choice. -/
theorem twoHole_strict_plateau {n : ℕ} {b : ℝ} (hb : 0<b) {X Y : Cell} (p : ColumnIndex' n)
    (outside : twoHoleSymbol X Y b n p=1) (p' : ColumnIndex' n)
    (near : ∀ i, dist (p.2.2.2 i).1 (p'.2.2.2 i).1 < b) :
    twoHoleSmooth X Y (b/4) n p'=1 := by
  have mem : p ∈ twoHoleSupport X Y b n := by
    by_contra h
    simp [twoHoleSymbol,h] at outside
  apply twoHoleSmooth_eq_one (by positivity)
  have reach (C : Cell) (i : Fin n) (hc : 2*b≤dist C (p.2.2.2 i).1) :
      2*(2*(b/4))≤dist C (p'.2.2.2 i).1 := by
    have h := dist_triangle C (p'.2.2.2 i).1 (p.2.2.2 i).1
    rw [dist_comm (p'.2.2.2 i).1] at h
    linarith [near i]
  have h : p'∈twoHoleSupport X Y (2*(b/4)) n := fun i => ⟨reach X i (mem i).1,reach Y i (mem i).2⟩
  simp [twoHoleSymbol,h]

end ThermalCrystals.Ground
