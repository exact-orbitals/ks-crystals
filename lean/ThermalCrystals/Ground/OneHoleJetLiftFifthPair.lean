import ThermalCrystals.Ground.OneHoleJetLiftPairBound

/-! # A fifth graph from a signed test of third differences

Fix the outer step first. The backward difference on the test is
then continuous in the graph norm. The uniform third-step bound
removes the moving part of this test before the outer step tends
to zero. No fourth derivative of the signed source is used.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private fourth_absorb from ThermalCrystals.Ground.OneHoleJetLiftPairBound

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- p is one Hessian entry, v the corresponding fourth graph. Only
arbitrarily small steps in each limit are required. The order of the
limits fixes the test when the third difference is taken. -/
def OneHoleFifthPairCap (I : F →L[ℝ] H) (v : energyGraph n I) (p : Column n H)
    (c i k : Fin n) (ε M : ℝ) : Prop :=
  ∃ᶠ h : ℝ in 𝓝[≠] 0,
    let e := EuclideanSpace.single k (1:ℝ)
    let θ := energyDifference I e h v
    ∃ᶠ t : ℝ in 𝓝[≠] 0,
      inner ℝ (difference (EuclideanSpace.single c 1) t p)
        (difference e (-h) (energyGradient I i θ)) ≤ ε * ‖θ‖^2 + M

private theorem fixed_test {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x u : ℝ → V) (w : V) (a b : ℝ → ℝ) {A B T M : ℝ}
    (hx : ∀ t, ‖x t‖ ≤ T) (hu : Tendsto u (𝓝[≠] 0) (𝓝 w))
    (ha : Tendsto a (𝓝[≠] 0) (𝓝 A)) (hb : Tendsto b (𝓝[≠] 0) (𝓝 B))
    (sq : ∀ t, a t ≤ inner ℝ (x t) (u t) + b t)
    (cap : ∃ᶠ t : ℝ in 𝓝[≠] 0, inner ℝ (x t) w ≤ M) :
    A ≤ M + B := by
  have err : Tendsto (fun t => M + T * ‖u t - w‖ + b t) (𝓝[≠] 0) (𝓝 (M+B)) := by
    have lim := tendsto_iff_norm_sub_tendsto_zero.mp hu
    simpa only [mul_zero,add_zero] using
      ((tendsto_const_nhds (x := M)).add ((tendsto_const_nhds (x := T)).mul lim)).add hb
  refine le_of_tendsto_of_tendsto_of_frequently ha err (cap.mono ?_)
  intro t h
  have step := (real_inner_le_norm (x t) (u t - w)).trans
    (mul_le_mul_of_nonneg_right (hx t) (norm_nonneg _))
  rw [inner_sub_right] at step
  linarith only [sq t,h,step]

private theorem diff_continuous (e : Space n) (h : ℝ) :
    Continuous (difference (H := H) e h) :=
  (continuous_const (y := h⁻¹)).smul ((translate (H := H) (h • e)).continuous.sub continuous_id)

private theorem graph_continuous (I : F →L[ℝ] H) (e : Space n) (h : ℝ) :
    Continuous (energyDifference I e h) :=
  (continuous_const (y := h⁻¹)).smul ((energyTranslate I (h • e)).continuous.sub continuous_id)

/-- Two remaining tag differences, after the derivative in direction i
has already been transferred to the test. The inner step disappears
against the actual fourth graph. -/
theorem oneHole_fifth_pair_limit (I : F →L[ℝ] H) (inj : Function.Injective I)
    {C T M : ℝ} (v u : energyGraph n I) (p : Column n H)
    (z y : Fin n → energyGraph n I) (i c k : Fin n) (w : Fin n → energyGraph n I)
    (read : ∀ j, energyValue I (z j) = energyGradient I j v)
    (loss : ∀ j, energyValue I (y j) = energyGradient I j u)
    (nextRow : ∀ j, energyValue I (w j) = energyGradient I j (z i))
    (paid : OneHoleIMSPair I C 3 v p (energyValue I u))
    (step : ∀ t, ‖difference (EuclideanSpace.single c 1) t p‖ ≤ T)
    (src : OneHoleFifthPairCap I (w c) p c i k (1/2) M) :
    ∃ᶠ h : ℝ in 𝓝[≠] 0,
      let e := EuclideanSpace.single k (1:ℝ)
      let θ := energyDifference I e h (w c)
      ‖θ‖^2 ≤ (1/2 : ℝ)*‖θ‖^2 + M + C * ‖difference e h (energyGradient I i (y c))‖^2 := by
  unfold OneHoleFifthPairCap at src
  refine src.mono ?_
  intro h test e θ
  let d := EuclideanSpace.single c (1:ℝ)
  let V := fun t => energyDifference I e h (energyDifference I d t (z i))
  let Y := fun t => energyDifference I d t u
  let P := fun t => difference d t p
  let probe := fun b : energyGraph n I => difference e (-h) (energyGradient I i b)
  let err := fun b : energyGraph n I => C * ‖difference e h (energyGradient I i b)‖^2
  have cp : Continuous probe := (diff_continuous e (-h)).comp (energyGradient I i).continuous
  have ce : Continuous err := (continuous_const (y := C)).mul
    (((diff_continuous e h).comp (energyGradient I i).continuous).norm.pow 2)
  have lim : Tendsto V (𝓝[≠] 0) (𝓝 θ) := ((graph_continuous I e h).tendsto _).comp
    (oneHole_graph_difference_tendsto I inj (z i) w nextRow c)
  have aux : Tendsto Y (𝓝[≠] 0) (𝓝 (y c)) := oneHole_graph_difference_tendsto I inj u y loss c
  refine fixed_test P (fun t => probe (V t)) (probe θ) (fun t => ‖V t‖^2)
    (fun t => err (Y t)) step ((cp.tendsto _).comp lim) (lim.norm.pow 2)
    ((ce.tendsto _).comp aux) ?_ test
  intro t
  have pay : OneHoleIMSPair I C 2 (energyDifference I d t v) (P t) (energyValue I (Y t)) := by
    unfold Y
    rw [energyDifference_value]
    exact paid c t
  have sq := oneHole_ims_pair_single I inj (energyDifference I d t v) (P t)
    (energyValue I (Y t)) (fun j => energyDifference I d t (z j))
    (fun j => energyGradient I j (Y t))
    (fun j => by rw [energyDifference_value,read,energyDifference_gradient])
    (energyValue_gradient I (Y t)) pay i k h
  change ‖V t‖^2 ≤ -inner ℝ (difference e h (P t)) (energyGradient I i (V t)) + err (Y t) at sq
  rw [difference_adjoint,neg_neg] at sq
  exact sq

-- Restrict to the good steps before taking the weak limit. The bound
-- need not hold eventually on the entire punctured neighbourhood.
private theorem fifth_recover {Q U : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [CompleteSpace Q] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (x : ℝ → Q) (C : ℝ) (inc : Q →L[ℝ] U) (target : U)
    (cap : ∃ᶠ h in 𝓝[≠] (0:ℝ), ‖x h‖ ≤ C)
    (obs : Tendsto (fun h => inc (x h)) (𝓝[≠] 0) (𝓝 target)) :
    ∃ b : Q, inc b = target ∧ ‖b‖ ≤ C := by
  let L := (𝓝[≠] (0:ℝ)) ⊓ Filter.principal {h | ‖x h‖ ≤ C}
  letI : L.NeBot := frequently_iff_neBot.mp cap
  have good : ∀ᶠ h in L, ‖x h‖ ≤ C := by
    unfold L
    exact eventually_inf_principal.mpr (.of_forall fun _ h => h)
  have limit : Tendsto (fun h => inc (x h)) L (𝓝 target) := obs.mono_left inf_le_left
  refine Exists.elim (bounded_form_lift x C (F := L) good inc target
    (fun a => ((innerSL ℝ a).continuous.tendsto _).comp limit)) (fun b data => ?_)
  exact ⟨b,data.2,data.1⟩

private theorem fifth_difference_recover (I : F →L[ℝ] H) (v : energyGraph n I)
    (k : Fin n) (C : ℝ)
    (cap : ∃ᶠ h in 𝓝[≠] (0:ℝ), ‖energyDifference I (EuclideanSpace.single k 1) h v‖ ≤ C) :
    ∃ b : energyGraph n I, energyValue I b = energyGradient I k v ∧ ‖b‖ ≤ C := by
  refine fifth_recover (fun h => energyDifference I (EuclideanSpace.single k 1) h v)
    C (energyValue I) (energyGradient I k v) cap ?_
  simp only [energyDifference_value]
  exact difference_tendsto (energyValue I v) (fun j => energyGradient I j v)
    (energyValue_gradient I v) k

/-- The IMS loss is a fourth graph at the next count weight. Its
energy is already uniform. Only the one-sided test costs M. -/
theorem oneHole_fifth_of_pair (I : F →L[ℝ] H) (inj : Function.Injective I)
    {C T M B : ℝ} (hC : 0 ≤ C) (v u : energyGraph n I) (p : Column n H)
    (z y : Fin n → energyGraph n I) (i c k : Fin n) (w : Fin n → energyGraph n I)
    (read : ∀ j, energyValue I (z j) = energyGradient I j v)
    (loss : ∀ j, energyValue I (y j) = energyGradient I j u)
    (nextRow : ∀ j, energyValue I (w j) = energyGradient I j (z i))
    (paid : OneHoleIMSPair I C 3 v p (energyValue I u))
    (step : ∀ t, ‖difference (EuclideanSpace.single c 1) t p‖ ≤ T)
    (r : energyGraph n I) (er : energyValue I r = energyGradient I i (y c)) (hr : ‖r‖ ≤ B)
    (src : OneHoleFifthPairCap I (w c) p c i k (1/2) M) :
    ∃ b : energyGraph n I, energyValue I b = energyGradient I k (w c) ∧
      ‖b‖ ≤ oneHoleFourthCost C B M := by
  let e := EuclideanSpace.single k (1:ℝ)
  refine fifth_difference_recover I (w c) k (oneHoleFourthCost C B M) ?_
  refine (oneHole_fifth_pair_limit I inj v u p z y i c k w read loss nextRow paid step src).mono ?_
  intro h sq
  have err : ‖difference e h (energyGradient I i (y c))‖ ≤ Real.sqrt 2 * B := by
    rw [← er]
    exact (difference_norm_le (energyValue I r) (fun j => energyGradient I j r)
      (energyValue_gradient I r) k h).trans
      (((energyGradient I k).le_opNorm _).trans
        (mul_le_mul (energyGradient_norm_le I k) hr (norm_nonneg _) (Real.sqrt_nonneg _)))
  let θ := energyDifference I e h (w c)
  exact fourth_absorb (x := ‖θ‖) (a := (1/2 : ℝ)*‖θ‖^2 + M)
    (r := ‖difference e h (energyGradient I i (y c))‖) hC (norm_nonneg _) sq le_rfl err

end ThermalCrystals.Ground.LiftRegularity
