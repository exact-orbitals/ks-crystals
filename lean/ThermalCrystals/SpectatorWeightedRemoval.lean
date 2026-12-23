module

public import ThermalCrystals.SpectatorSwapContraction
public import ThermalCrystals.SpectatorInsertionGraph
public import ThermalCrystals.SpectatorOccupationBound
public import ThermalCrystals.SpectatorMixedRemoval
public import ThermalCrystals.SpectatorLocalOrbitalPlaneWaves

/-!
# The local number of electrons after the removal of an electron

The number of electrons weighted by `a²` is the sum of the occupations of the orbitals `a e_k`,
where `e_k` are the plane waves. Since annihilation operators anticommute and `‖a(u)‖ ≤ 1`,
removing an electron from the orbital `u` does not increase this number. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Spectator
/-- A real function of position and spin as a complex function. -/
def complexAmplitude (a : C(SpaceSpin,ℝ)) : C(SpaceSpin,ℂ) := ⟨fun t => (a t : ℂ),Complex.continuous_ofReal.comp a.continuous⟩

/-- The product of a continuous function and an orbital. -/
def weightedMode (S : Lattice) (a : C(SpaceSpin,ℝ)) (f : SpinOrbital S) : SpinOrbital S :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL _ ∞ 2 2 (ContinuousMap.toLp (E:=ℂ) ∞ (spaceSpinMeasure S) ℂ (complexAmplitude a)) f

theorem weightedMode_ae (S : Lattice) (a : C(SpaceSpin,ℝ)) (f : SpinOrbital S) :
    ⇑(weightedMode S a f) =ᵐ[spaceSpinMeasure S] fun t => (a t : ℂ)*f t := by
  let A := ContinuousMap.toLp (E:=ℂ) ∞ (spaceSpinMeasure S) ℂ (complexAmplitude a)
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) A f,
    ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=∞) (spaceSpinMeasure S) (complexAmplitude a)] with t hf ha
  exact hf.trans (congrArg (· * f t) ha)

theorem removal_multiplier (S : Lattice) {n : ℕ} (a : C(SpaceSpin,ℝ)) (f : SpinOrbital S) (ψ : SpaceSpinL2 S (n+1)) :
    (insertMode S n (weightedMode S a f)).adjoint ψ = (insertMode S n f).adjoint (timesAmplitude S n a ψ) := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  have dis := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := Measure.quasiMeasurePreserving_fst.comp dis.quasiMeasurePreserving
  apply integral_congr_ae
  filter_upwards [insertMode_ae S (weightedMode S a f) v,insertMode_ae S f v,timesAmplitude_ae S n a ψ,
    head.ae_eq_comp (weightedMode_ae S a f)] with q h₁ h₂ h₃ h₄
  change weightedMode S a f (q 0) = (a (q 0) : ℂ)*f (q 0) at h₄
  rw [h₁,h₂,h₃,h₄]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

/-- The mean of `Σ_i a(x_i)²` is the sum of the occupations of the plane waves multiplied by `a`. -/
theorem hasSum_weighted_removal (S : Lattice) {n : ℕ} (a : C(SpaceSpin,ℝ)) (ψ : FermionSpace S (n+1)) :
    HasSum (fun p : Fin 2 × (Fin 3 → ℤ) => ‖(createMode (weightedMode S a (planeWaveMode S p.1 p.2))).adjoint ψ‖^2)
      ((n+1 : ℝ)*‖timesAmplitude S n a ψ.val‖^2) := by
  apply ((hasSum_head_removal S (timesAmplitude S n a ψ.val)).mul_left (n+1 : ℝ)).congr_fun
  intro p
  rw [← annihilatorSquare_eq S (weightedMode S a (planeWaveMode S p.1 p.2)) ψ]
  change (n+1 : ℝ) * ‖(insertMode S n (weightedMode S a (planeWaveMode S p.1 p.2))).adjoint ψ.val‖^2 = _
  rw [removal_multiplier]

/-- Removing an electron from a normalized orbital does not increase the mean of `Σ_i a(x_i)²`. -/
theorem orbital_removal_local_count (S : Lattice) {n : ℕ} (a : C(SpaceSpin,ℝ)) (u : SpinOrbital S)
    (hu : ‖u‖ = 1) (ψ : FermionSpace S (n+2)) :
    (n+1 : ℝ)*‖timesAmplitude S n a ((createMode u).adjoint ψ).val‖^2 ≤
      (n+1+1 : ℝ)*‖timesAmplitude S (n+1) a ψ.val‖^2 := by
  have original := hasSum_weighted_removal S a ψ
  have removed := hasSum_weighted_removal S a ((createMode u).adjoint ψ)
  rw [← removed.tsum_eq]
  have cap : ‖(createMode (n:=n) u).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (createMode_norm_le u).trans_eq hu
  have each (p : Fin 2 × (Fin 3 → ℤ)) :
      ‖(createMode (weightedMode S a (planeWaveMode S p.1 p.2))).adjoint ((createMode u).adjoint ψ)‖^2 ≤
      ‖(createMode (weightedMode S a (planeWaveMode S p.1 p.2))).adjoint ψ‖^2 := by
    let f := weightedMode S a (planeWaveMode S p.1 p.2)
    have eq := fermion_annihilation_anticommute S f u ψ
    let z := (createMode (n:=n+1) f).adjoint ψ
    change ‖(createMode f).adjoint ((createMode u).adjoint ψ)‖^2 ≤ ‖z‖^2
    rw [eq,norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (((createMode u).adjoint.le_opNorm z).trans
      ((mul_le_mul_of_nonneg_right cap (norm_nonneg z)).trans_eq (one_mul _))) 2
  exact (removed.summable.tsum_le_tsum each original.summable).trans_eq (by simpa only [Nat.cast_add,Nat.cast_one] using original.tsum_eq)

end ThermalCrystals.Spectator
