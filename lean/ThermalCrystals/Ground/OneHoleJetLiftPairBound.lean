import ThermalCrystals.Ground.OneHoleJetLiftPairLimit

/-! # One-sided fourth graph budget

The estimate need hold only eventually along the real steps. The step
threshold can depend on the cell. Only the scalar cost must be uniform.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The exact contraction of a Hessian entry with the derivative of
the tested quotient of its corresponding third graph. -/
def OneHolePairCap (I : F →L[ℝ] H) (v : energyGraph n I) (p : Column n H)
    (i k : Fin n) (ε M : ℝ) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[≠] 0,
    let e := EuclideanSpace.single k (1:ℝ)
    let θ := energyDifference I e h v
    (-inner ℝ (difference e h p) (energyGradient I i θ)) ≤ ε * ‖θ‖^2 + M

private theorem diff_add (e : Space n) (h : ℝ) (p q : Column n H) :
    difference e h (p+q) = difference e h p + difference e h q := by
  simp only [difference,map_add,smul_sub,smul_add]
  abel

theorem oneHole_pair_cap_add (I : F →L[ℝ] H) (v : energyGraph n I)
    {p q : Column n H} {i k : Fin n} {a b M N : ℝ}
    (hp : OneHolePairCap I v p i k a M) (hq : OneHolePairCap I v q i k b N) :
    OneHolePairCap I v (p+q) i k (a+b) (M+N) := by
  unfold OneHolePairCap at *
  filter_upwards [hp,hq] with h h₁ h₂
  dsimp only at h₁ h₂ ⊢
  rw [diff_add,inner_add_left]
  linarith only [h₁,h₂]

/-- The regular shift, drift and cutoff part can instead be paid by an
ordinary one-step norm bound on its Hessian entry. -/
theorem oneHole_pair_cap_of_norm (I : F →L[ℝ] H) (v : energyGraph n I)
    (p : Column n H) (i k : Fin n) {T : ℝ}
    (cost : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖difference (EuclideanSpace.single k 1) h p‖ ≤ T) :
    OneHolePairCap I v p i k (1/4) ((Real.sqrt 2 * T)^2) := by
  unfold OneHolePairCap
  filter_upwards [cost] with h step
  intro e θ
  have gr : ‖energyGradient I i θ‖ ≤ Real.sqrt 2 * ‖θ‖ :=
    ((energyGradient I i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (energyGradient_norm_le I i) (norm_nonneg _))
  refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul step gr (norm_nonneg _) ((norm_nonneg _).trans step)).trans ?_))
  nlinarith only [sq_nonneg (‖θ‖ / 2 - Real.sqrt 2 * T)]

/-- The accumulated IMS loss uses the third graph at the error weight.
There is no power of the inverse difference step in this cost. -/
def oneHoleFourthCost (C Y M : ℝ) : ℝ :=
  Real.sqrt (2 * (M + C * (Real.sqrt 2 * Y)^2))

private theorem fourth_absorb {x a r C Y M : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (sq : x^2 ≤ a + C * r^2) (signed : a ≤ (1/2 : ℝ)*x^2 + M)
    (err : r ≤ Real.sqrt 2 * Y) : x ≤ oneHoleFourthCost C Y M := by
  have charge := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr err 2) hC
  have upper := sq.trans (add_le_add signed charge)
  unfold oneHoleFourthCost
  apply Real.le_sqrt_of_sq_le
  linarith only [upper]

private theorem pair_recover {Q U : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [CompleteSpace Q] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (x : ℝ → Q) (C : ℝ) (inc : Q →L[ℝ] U) (target : U)
    (cap : ∀ᶠ h in 𝓝[≠] (0:ℝ), ‖x h‖ ≤ C)
    (obs : Tendsto (fun h => inc (x h)) (𝓝[≠] 0) (𝓝 target)) :
    ∃ r : Q, inc r = target ∧ ‖r‖ ≤ C := by
  refine Exists.elim (bounded_form_lift x C (F := 𝓝[≠] 0) cap inc target
    (fun a => ((innerSL ℝ a).continuous.tendsto _).comp obs)) (fun r data => ?_)
  exact ⟨r,data.2,data.1⟩

private theorem pair_difference_recover (I : F →L[ℝ] H) (v : energyGraph n I)
    (k : Fin n) (C : ℝ)
    (cap : ∀ᶠ h in 𝓝[≠] (0:ℝ), ‖energyDifference I (EuclideanSpace.single k 1) h v‖ ≤ C) :
    ∃ r : energyGraph n I, energyValue I r = energyGradient I k v ∧ ‖r‖ ≤ C := by
  refine pair_recover (fun h => energyDifference I (EuclideanSpace.single k 1) h v)
    C (energyValue I) (energyGradient I k v) cap ?_
  simp only [energyDifference_value]
  exact difference_tendsto (energyValue I v) (fun j => energyGradient I j v)
    (energyValue_gradient I v) k

theorem oneHole_fourth_of_pair (I : F →L[ℝ] H) (inj : Function.Injective I)
    {C Y M : ℝ} (hC : 0 ≤ C) (v u : energyGraph n I) (p : Column n H)
    (z y : Fin n → energyGraph n I)
    (read : ∀ j, energyValue I (z j) = energyGradient I j v)
    (loss : ∀ j, energyValue I (y j) = energyGradient I j u)
    (paid : OneHoleIMSPair I C 2 v p (energyValue I u))
    (i k : Fin n) (hy : ‖y i‖ ≤ Y) (src : OneHolePairCap I (z i) p i k (1/2) M) :
    ∃ r : energyGraph n I, energyValue I r = energyGradient I k (z i) ∧
      ‖r‖ ≤ oneHoleFourthCost C Y M := by
  let e := EuclideanSpace.single k (1:ℝ)
  refine pair_difference_recover I (z i) k (oneHoleFourthCost C Y M) ?_
  unfold OneHolePairCap at src
  filter_upwards [src] with h bound
  have sq := oneHole_ims_pair_single I inj v p (energyValue I u) z
    (fun j => energyGradient I j u) read (energyValue_gradient I u) paid i k h
  have err : ‖difference e h (energyGradient I i u)‖ ≤ Real.sqrt 2 * Y := by
    rw [← loss i]
    exact (difference_norm_le (energyValue I (y i)) (fun j => energyGradient I j (y i))
      (energyValue_gradient I (y i)) k h).trans
      (((energyGradient I k).le_opNorm _).trans
        (mul_le_mul (energyGradient_norm_le I k) hy (norm_nonneg _) (Real.sqrt_nonneg _)))
  exact fourth_absorb (r := ‖difference e h (energyGradient I i u)‖)
    hC (norm_nonneg _) sq bound err

end ThermalCrystals.Ground.LiftRegularity
