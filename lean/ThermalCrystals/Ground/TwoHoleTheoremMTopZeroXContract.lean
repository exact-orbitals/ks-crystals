import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroOnceTensor

/-! # Fixed receiver tests leave a free physical form column in X -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ContDiff

namespace ThermalCrystals.Ground.LiftRegularity
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A fixed receiver test gives D by integrating the form action and Z
by integrating the first receiver gradients against half the derivative
of the test. G is the integral of the already once-gated right side. -/
def TopZeroXContract (I : F →L[ℝ] H) (A : F →L[ℝ] F) (Ω : Set (Space n))
    (w : energyGraph n I) (D : Column n F) (Z G : Column n H) : Prop :=
  ∀ (ψ : Space n → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    ∀ v : F, let θ := A (A v)
    inner ℝ (∫ x, ψ x • D x) θ +
      (1 / 2 : ℝ) * (∑ i, inner ℝ (∫ x, fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) •
        energyGradient I i w x) (I θ)) +
      inner ℝ (∫ x, ψ x • Z x) (I θ) =
      inner ℝ (∫ x, ψ x • G x) (I (A v))

set_option maxHeartbeats 850000 in
/-- The receiver integral of the form action is not factored through
the receiver integral of the solution. Move the two form adjoints onto
D and move two kinetic gates onto Z, but only one onto G. -/
theorem topZero_x_contract_interior (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric) (Ω : Set (Space n)) (hΩ : IsOpen Ω)
    (w : energyGraph n I) (D : Column n F) (Z G : Column n H)
    (law : TopZeroXContract I A Ω w D Z G)
    (t : energyGraph n I) (inside : InteriorEnergyTest I Ω t) :
    let mask := transverseMask (n := n) I A K compat
    let θ := mask (mask t)
    inner ℝ D (energyTransverse I θ) +
      (1 / 2 : ℝ) * (∑ i, inner ℝ (energyGradient I i w) (energyGradient I i θ)) +
      inner ℝ Z (energyValue I θ) = inner ℝ G (energyValue I (mask t)) := by
  intro mask θ
  let u := mask (mask w)
  let R := A.adjoint.compLpL 2 volume (A.adjoint.compLpL 2 volume D)
  let S := energyTransverse I u - R
  let Y := K.compLpL 2 volume G - K.compLpL 2 volume (K.compLpL 2 volume Z)
  have ev (v : F) : K (I v) = I (A v) := (DFunLike.congr_fun compat v).symm
  have ks (a b : H) : inner ℝ (K a) b = inner ℝ a (K b) := sym a b
  have tensor (ψ : Space n → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
      (sub : tsupport ψ ⊆ Ω) (v : F) (_ : True) :
      inner ℝ (∫ x, ψ x • energyTransverse I u x) v +
        (1 / 2 : ℝ) * ∑ i, inner ℝ (∫ x,
          fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) • energyGradient I i u x) (I v) =
      inner ℝ (∫ x, ψ x • Y x) (I v) + inner ℝ (∫ x, ψ x • S x) v := by
    have hm : MemLp ψ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
    have grad (i : Fin n) :
        inner ℝ (∫ x, fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) •
          energyGradient I i u x) (I v) =
        inner ℝ (∫ x, fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) •
          energyGradient I i w x) (I (A (A v))) := by
      have hd : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ))) 2 volume :=
        ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hc.fderiv_apply ℝ _)
      have e : inner ℝ (probe hd (energyGradient I i u)) (I v) =
          inner ℝ (probe hd (energyGradient I i w)) (I (A (A v))) := by
        simp only [u, mask, transverseMask_gradient, probe_fiber, ks, ev]
      simpa only [probe_apply] using e
    have src : inner ℝ (∫ x, ψ x • Y x) (I v) =
        inner ℝ (∫ x, ψ x • G x) (I (A v)) - inner ℝ (∫ x, ψ x • Z x) (I (A (A v))) := by
      have e : inner ℝ (probe hm Y) (I v) =
          inner ℝ (probe hm G) (I (A v)) - inner ℝ (probe hm Z) (I (A (A v))) := by
        simp only [Y, map_sub, probe_fiber, inner_sub_left, ks, ev]
      simpa only [probe_apply] using e
    have tr : inner ℝ (∫ x, ψ x • S x) v =
        inner ℝ (∫ x, ψ x • energyTransverse I u x) v - inner ℝ (∫ x, ψ x • D x) (A (A v)) := by
      have e : inner ℝ (probe hm S) v =
          inner ℝ (probe hm (energyTransverse I u)) v - inner ℝ (probe hm D) (A (A v)) := by
        simp only [S, R, map_sub, probe_fiber, inner_sub_left, adjoint_inner_left]
      simpa only [probe_apply] using e
    have h := law ψ hs hc sub v
    dsimp only at h
    simp_rw [grad]
    rw [src, tr]
    linarith only [h]
  have h := energy_equation_of_tensor_tests I inj (fun _ => True) u Y S Ω hΩ tensor t inside
    (.of_forall fun _ => trivial)
  rw [energy_inner] at h
  have coeff : inner ℝ D (energyTransverse I θ) = inner ℝ R (energyTransverse I t) := by
    simp only [θ, mask, transverseMask_transverse, fiber_adjoint_pair, R]
  have kin (i : Fin n) : inner ℝ (energyGradient I i u) (energyGradient I i t) =
      inner ℝ (energyGradient I i w) (energyGradient I i θ) := by
    simp only [θ, u, mask, transverseMask_gradient, symmetric_column_pair K sym]
  have src : inner ℝ Y (energyValue I t) =
      inner ℝ G (energyValue I (mask t)) - inner ℝ Z (energyValue I θ) := by
    simp only [θ, mask, Y, inner_sub_left, transverseMask_value, symmetric_column_pair K sym]
  rw [src] at h
  simp only [S, inner_sub_left, kin] at h
  rw [coeff]
  linarith only [h]

set_option maxHeartbeats 500000 in
/-- Localize in X after the scalar transfer. The X commutator uses
the once-masked kinetic solution. No cutoff derivative hits D or Z. -/
theorem topZero_x_contract_cut (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric) (Ω : Set (Space n)) (hΩ : IsOpen Ω)
    (w : energyGraph n I) (D : Column n F) (Z G : Column n H)
    (law : TopZeroXContract I A Ω w D Z G)
    (χ : Cutoff n) (sub : tsupport (⇑χ) ⊆ Ω) (t : energyGraph n I) :
    let mask := transverseMask (n := n) I A K compat
    let θ := mask (mask t)
    inner ℝ (cutColumn χ D) (energyTransverse I θ) +
      (1 / 2 : ℝ) * (∑ i, inner ℝ (energyGradient I i (cutEnergy I χ w)) (energyGradient I i θ)) +
      inner ℝ (cutColumn χ Z) (energyValue I θ) =
      inner ℝ (cutColumn χ G - K.compLpL 2 volume (chartError I χ w)) (energyValue I (mask t)) := by
  intro mask θ
  have h := topZero_x_contract_interior I inj A K compat sym Ω hΩ w D Z G law
    (cutEnergy I χ t) (cutEnergy_interior I Ω χ sub t)
  dsimp only at h
  simp only [transverseMask_cutEnergy] at h
  change inner ℝ D (energyTransverse I (cutEnergy I χ θ)) +
      (1 / 2 : ℝ) * (∑ i, inner ℝ (energyGradient I i w) (energyGradient I i (cutEnergy I χ θ))) +
      inner ℝ Z (energyValue I (cutEnergy I χ θ)) =
      inner ℝ G (energyValue I (cutEnergy I χ (mask t))) at h
  rw [cutEnergy_transverse, cutEnergy_value, cutEnergy_value] at h
  have com := chart_energy_commutator I χ w θ
  rw [energy_inner, energy_inner, cutEnergy_transverse, cutEnergy_transverse,
    cutColumn_symmetric] at com
  have err : inner ℝ (K.compLpL 2 volume (chartError I χ w)) (energyValue I (mask t)) =
      inner ℝ (chartError I χ w) (energyValue I θ) := by
    rw [symmetric_column_pair K sym]
    exact congrArg (fun v => inner ℝ (chartError I χ w) v)
      (transverseMask_value I A K compat (mask t)).symm
  rw [inner_sub_left, err, cutColumn_symmetric, cutColumn_symmetric, cutColumn_symmetric]
  linarith only [h, com]

end ThermalCrystals.Ground.LiftRegularity
