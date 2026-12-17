import ThermalCrystals.Ground.LiftTransverseMask

/-! # Squared spectator-mask testing on the mixed energy graph -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace H] in
theorem symmetric_column_pair (K : H →L[ℝ] H) (sym : K.toLinearMap.IsSymmetric) (u v : Column n H) :
    inner ℝ (K.compLpL 2 volume u) v = inner ℝ u (K.compLpL 2 volume v) := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.coeFn_compLpL u,K.coeFn_compLpL v] with x hu hv
  rw [hu,hv]
  exact sym _ _

omit [CompleteSpace F] [CompleteSpace H] [CompleteSpace V] in
/-- Integrate the physical fiber IMS inequality, retaining the ambient multiplier
error on that same column. The real form operator A may fail to be symmetric. -/
theorem squared_mask_column (I : F →L[ℝ] H) (A : F →L[ℝ] F) (E : H →L[ℝ] V)
    (ims : ∀ v : F, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖E (I v)‖^2) (u : Column n F) :
    ‖A.compLpL 2 volume u‖^2 ≤ inner ℝ u (A.compLpL 2 volume (A.compLpL 2 volume u)) +
      ‖E.compLpL 2 volume (I.compLpL 2 volume u)‖^2 := by
  let v := A.compLpL 2 volume u
  let w := A.compLpL 2 volume v
  let e := E.compLpL 2 volume (I.compLpL 2 volume u)
  change ‖v‖^2 ≤ inner ℝ u w+‖e‖^2
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (x := e)]
  simp only [L2.inner_def]
  rw [← integral_add (L2.integrable_inner (𝕜 := ℝ) u w) (L2.integrable_inner (𝕜 := ℝ) e e)]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) v v)
    ((L2.integrable_inner (𝕜 := ℝ) u w).add (L2.integrable_inner (𝕜 := ℝ) e e))
  filter_upwards [A.coeFn_compLpL u,A.coeFn_compLpL v,I.coeFn_compLpL u,E.coeFn_compLpL (I.compLpL 2 volume u)] with x hv hw hi he
  change v x=A (u x) at hv
  change w x=A (v x) at hw
  change e x=E ((I.compLpL 2 volume u) x) at he
  simp only [Pi.add_apply,real_inner_self_eq_norm_sq,hw,hv,he,hi]
  exact ims (u x)

omit [CompleteSpace V] in
/-- The graph energy of Bw is tested by B²w. Symmetry of the ambient multiplier
makes its Cartesian kinetic term exact. Only the transverse form contributes the IMS error. -/
theorem squared_mask_energy (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (E : H →L[ℝ] V) (compat : I.comp A=K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖E (I v)‖^2) (w : energyGraph n I) :
    ‖transverseMask I A K compat w‖^2 ≤ inner ℝ w (transverseMask I A K compat (transverseMask I A K compat w)) +
      ‖E.compLpL 2 volume (energyValue I w)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,energy_inner,energy_inner]
  simp only [transverseMask_transverse,transverseMask_gradient]
  have kin j := symmetric_column_pair K sym (energyGradient I j w) (K.compLpL 2 volume (energyGradient I j w))
  simp only [kin,real_inner_self_eq_norm_sq]
  have trans := squared_mask_column I A E ims (energyTransverse I w)
  change _ ≤ _ + ‖E.compLpL 2 volume (energyValue I w)‖^2 at trans
  linarith only [trans]

/-- The actual mixed-domain quotient exists at each fixed step. -/
def energyDifference (I : F →L[ℝ] H) (v : Space n) (h : ℝ) (w : energyGraph n I) :=
  h⁻¹ • (energyTranslate I (h•v) w-w)

theorem difference_fiber (A : F →L[ℝ] H) (v : Space n) (h : ℝ) (u : Column n F) :
    A.compLpL 2 volume (difference v h u)=difference v h (A.compLpL 2 volume u) := by
  simp only [difference,map_smul,map_sub,translate_compLp]

theorem energyDifference_transverse (I : F →L[ℝ] H) (v : Space n) (h : ℝ) (w : energyGraph n I) :
    energyTransverse I (energyDifference I v h w)=difference v h (energyTransverse I w) := by
  simp only [energyDifference,difference,map_smul,map_sub]
  rfl

theorem energyDifference_value (I : F →L[ℝ] H) (v : Space n) (h : ℝ) (w : energyGraph n I) :
    energyValue I (energyDifference I v h w)=difference v h (energyValue I w) := by
  change I.compLpL 2 volume (energyTransverse I (energyDifference I v h w))=_
  rw [energyDifference_transverse,difference_fiber]
  rfl

theorem energyDifference_gradient (I : F →L[ℝ] H) (v : Space n) (h : ℝ) (w : energyGraph n I) (j : Fin n) :
    energyGradient I j (energyDifference I v h w)=difference v h (energyGradient I j w) := by
  have shift (a : Space n) : energyGradient I j (energyTranslate I a w)=translate a (energyGradient I j w) := by
    change Real.sqrt 2 • translate a (w.val.snd j) = translate a (Real.sqrt 2 • w.val.snd j)
    rw [map_smul]
  simp only [energyDifference,difference,map_smul,map_sub,shift]

/-- The physical fiber mask commutes with the whole mixed-domain quotient. -/
theorem transverseMask_difference (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A=K.comp I) (v : Space n) (h : ℝ) (w : energyGraph n I) :
    transverseMask I A K compat (energyDifference I v h w)=energyDifference I v h (transverseMask I A K compat w) := by
  apply ext_inner_left ℝ
  intro z
  simp only [energy_inner,energyDifference_transverse,transverseMask_transverse,energyDifference_gradient,
    transverseMask_gradient,difference_fiber]

theorem energyDifference_adjoint (I : F →L[ℝ] H) (v : Space n) (h : ℝ) (w θ : energyGraph n I) :
    inner ℝ (energyDifference I v h w) θ = -inner ℝ w (energyDifference I v (-h) θ) := by
  simp only [energy_inner,energyDifference_transverse,energyDifference_gradient,difference_adjoint v h,Finset.sum_neg_distrib]
  ring

end ThermalCrystals.Ground.LiftRegularity
