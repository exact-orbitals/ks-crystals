import ThermalCrystals.Ground.OneHoleJetLiftCutSplit

/-! # The localized Hessian of the complete signed right-hand side -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem chart_price (I : F →L[ℝ] H) (hI : ∀ u, ‖I u‖ ≤ ‖u‖)
    (b : energyGraph n I) (v : Fin n → energyGraph n I) (z : Fin n → Fin n → energyGraph n I)
    (dv : ∀ i, energyValue I (v i) = energyGradient I i b)
    (dz : ∀ i j, energyValue I (z i j) = energyGradient I j (v i))
    {B D : ℝ} (hb : ‖b‖ ≤ B) (hv : ∀ i, ‖v i‖ ≤ B) (hz : ∀ i j, ‖z i j‖ ≤ B)
    (φ : Cutoff n) (dφ : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (ddφ : ∀ i, OneHoleCutBudget (cutDeriv i (cutDeriv i φ)) D) :
    let R := B + Real.sqrt 2 * B
    OneHoleHessian (chartError I φ b) ((n : ℝ)*(4*D*R + (1/2)*(4*D*R))) := by
  intro R
  have pos := (norm_nonneg _).trans hb
  have val : ‖energyValue I b‖ ≤ R := by
    have bd : ‖energyValue I b‖ ≤ ‖energyTransverse I b‖ := by
      change ‖I.compLpL 2 volume (energyTransverse I b)‖ ≤ _
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [I.coeFn_compLpL (energyTransverse I b)] with x h
      rw [h]
      exact hI _
    exact bd.trans (((energyTransverse I).le_opNorm b).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (energyTransverse_norm_le I)).trans
        (hb.trans (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) pos)))))
  have gr (u : energyGraph n I) (hu : ‖u‖ ≤ B) (i : Fin n) : ‖energyGradient I i u‖ ≤ R :=
    ((energyGradient I i).le_opNorm u).trans
      ((mul_le_mul (energyGradient_norm_le I i) hu (norm_nonneg _) (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_left pos))
  have w (i : Fin n) : HasHilbertWeakGradientN (energyGradient I i b)
      (fun j => energyGradient I j (v i)) := by
    rw [← dv i]
    exact energyValue_gradient I _
  have nextRow (i j : Fin n) : HasHilbertWeakGradientN (energyGradient I j (v i))
      (fun k => energyGradient I k (z i j)) := by
    rw [← dz i j]
    exact energyValue_gradient I _
  unfold chartError
  apply oneHole_hessian_sum
  intro i
  exact oneHole_hessian_add
    (oneHole_hessian_cut _ (dφ i) _ (fun j => energyGradient I j (v i))
      (fun j k => energyGradient I k (z i j)) (w i) (nextRow i)
      (gr b hb i) (gr _ (hv i)) (fun j => gr _ (hz i j)))
    (oneHole_hessian_smul (oneHole_hessian_cut _ (ddφ i) _ (fun j => energyGradient I j b)
      (fun j k => energyGradient I k (v j)) (energyValue_gradient I b) w val
      (gr b hb) (fun j => gr _ (hv j))) (by norm_num : |(1/2 : ℝ)| ≤ 1/2))


/-- The terms are the signed increment, the gauged drift with constant
shift, and the two kinetic cutoff terms. -/
def oneHoleLocalizedCost (n : ℕ) (κ A B T D : ℝ) : ℝ :=
  let R := B + Real.sqrt 2 * B
  A + oneHoleDriftTwoCost n κ B T D + (n : ℝ)*(4*D*R + (1/2)*(4*D*R))

/-- The freely differentiated part of the cutoff needs only the diagonal
fourth derivatives with two further arbitrary indices. The force and
the mixed rows always refer to the original mode. -/
theorem oneHole_localized_hessian (hn : 4 < n) (I : F →L[ℝ] H) (hI : ∀ u, ‖I u‖ ≤ ‖u‖)
    (K : H →L[ℝ] H) (w : energyGraph n I) (ψ φ : Cutoff n)
    (plateau : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (κ t : ℝ) (f : Column n H) {A B T D : ℝ}
    (padded : OneHoleMixedRows I K w ψ B) (ht : |t| ≤ T)
    (cap : OneHoleCutBudget φ D) (dφ : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (ddφ : ∀ i, OneHoleCutBudget (cutDeriv i (cutDeriv i φ)) D)
    (inc : OneHoleHessian (tagMaskedColumn φ K (f - t • energyValue I w)) A) :
    OneHoleHessian
      (K.compLpL 2 volume (cutColumn φ (originalDriftForcing I κ (⇑f) w) - chartError I φ w))
      (oneHoleLocalizedCost n κ A B T D) := by
  obtain ⟨b,v,z,read,hb,dv,hv,dz,hz⟩ := padded
  rw [oneHole_lift_localized_split (n := n) (by omega) I K w b ψ φ plateau read κ t f]
  exact oneHole_hessian_sub
    (oneHole_hessian_add inc (oneHole_hessian_drift hn κ B T D ((norm_nonneg _).trans hb)
      ((abs_nonneg _).trans ht) I hI b v z dv dz hb hv hz φ cap t ht))
    (chart_price I hI b v z dv dz hb hv hz φ dφ ddφ)

end ThermalCrystals.Ground.LiftRegularity
