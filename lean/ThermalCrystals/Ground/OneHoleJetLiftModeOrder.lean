import ThermalCrystals.Ground.OneHoleJetLiftModeGain

/-! # Order-indexed gain for one projected resolvent

All norms are on individual ordered words. Differentiating the equation
before using the last two graph estimates makes the factor independent
of the number of source derivatives.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private mode_gain_step mode_gain_law mode_gain_norm mode_gain_grad mode_gain_value from
  ThermalCrystals.Ground.OneHoleJetLiftModeGain

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every ordered weak column, including the empty word, has the same
bound. The witnesses are L² classes and so require no pointwise choice. -/
def OneHoleModeOrder : ℕ → Column n H → ℝ → Prop
  | 0, f, B => ‖f‖ ≤ B
  | s+1, f, B => ‖f‖ ≤ B ∧ ∃ g : Fin n → Column n H,
      HasHilbertWeakGradientN f (fun i => g i) ∧ ∀ i, OneHoleModeOrder s (g i) B

/-- Gain exactly two orders at a cost of four per resolvent, independent
of the input order, cell and dimension. -/
theorem oneHole_mode_resolvent_order (I : F →L[ℝ] H) (inj : Function.Injective I)
    (hI : ∀ y, ‖I y‖ ≤ ‖y‖) (s : ℕ) (w : energyGraph n I) (G : Column n H)
    (law : ∀ θ, inner ℝ w θ = inner ℝ G (energyValue I θ))
    {B : ℝ} (src : OneHoleModeOrder s G B) :
    OneHoleModeOrder (s+2) (energyValue I w) (4*B) := by
  induction s generalizing w G with
  | zero =>
    change ‖G‖ ≤ B at src
    have pos := (norm_nonneg _).trans src
    have bw := (mode_gain_norm I hI w G law).trans src
    change OneHoleModeOrder (1+1) (energyValue I w) (4*B)
    rw [OneHoleModeOrder]
    refine ⟨by linarith [mode_gain_value I hI w],fun i => energyGradient I i w,
      energyValue_gradient I w,?_⟩
    intro i
    obtain ⟨z,eq,bd⟩ := mode_gain_step I w G law i
    rw [OneHoleModeOrder]
    refine ⟨by linarith [mode_gain_grad I w i],fun j => energyGradient I j z,?_,?_⟩
    · exact Eq.subst (motive := fun f : Column n H =>
        HasHilbertWeakGradientN f (fun j => energyGradient I j z)) eq (energyValue_gradient I z)
    · intro j
      change ‖energyGradient I j z‖ ≤ 4*B
      linarith [mode_gain_grad I z j]
  | succ s ih =>
    rw [OneHoleModeOrder] at src
    obtain ⟨cap,dG,g,lower⟩ := src
    have pos := (norm_nonneg _).trans cap
    have bw := (mode_gain_norm I hI w G law).trans cap
    choose z eq _bd using mode_gain_step I w G law
    have nextLaw := mode_gain_law I inj w z eq G dG g law
    change OneHoleModeOrder ((s+2)+1) (energyValue I w) (4*B)
    rw [OneHoleModeOrder]
    refine ⟨by linarith [mode_gain_value I hI w],fun i => energyGradient I i w,
      energyValue_gradient I w,?_⟩
    intro i
    exact Eq.subst (motive := fun f : Column n H => OneHoleModeOrder (s+2) f (4*B))
      (eq i) (ih (z i) (dG i) (nextLaw i) (lower i))

end ThermalCrystals.Ground.LiftRegularity
