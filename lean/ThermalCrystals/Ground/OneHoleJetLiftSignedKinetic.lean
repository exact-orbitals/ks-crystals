import ThermalCrystals.Ground.OneHoleJetLiftIMS

/-! # Testing the signed physical row before taking norms

Subtract the transverse part of the squared test only after combining it
with the signed ambient source. This leaves the full tag kinetic energy,
the remaining source, and the two actual IMS errors.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private cut_mask_pair from ThermalCrystals.Ground.OneHoleJetLiftIMS

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem signed_scale_pair (r C : ℝ) (a : F) (p v : H)
    (h : inner ℝ p v ≤ ‖a‖^2 + C * ‖v‖^2) :
    inner ℝ (r • p) (r • v) ≤
      inner ℝ (r • a) (r • a) + C * inner ℝ (r • v) (r • v) := by
  simp only [real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq]
  calc
    _ = r^2 * inner ℝ p v := by ring
    _ ≤ r^2 * (‖a‖^2 + C * ‖v‖^2) := mul_le_mul_of_nonneg_left h (sq_nonneg r)
    _ = _ := by ring

private theorem signed_cut_pair (u : Column n F) (P V : Column n H)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (U : Set (Space n)) (C : ℝ)
    (signed : ∀ᵐ x ∂volume, x ∈ U →
      inner ℝ (K (P x)) (K (V x)) ≤ ‖A (u x)‖^2 + C * ‖K (V x)‖^2)
    (χ : Cutoff n) (inside : tsupport (⇑χ) ⊆ U) :
    inner ℝ (cutColumn χ (K.compLpL 2 volume P)) (cutColumn χ (K.compLpL 2 volume V)) ≤
      ‖cutColumn χ (A.compLpL 2 volume u)‖^2 + C * ‖cutColumn χ (K.compLpL 2 volume V)‖^2 := by
  let f := cutColumn χ (K.compLpL 2 volume P)
  let g := cutColumn χ (K.compLpL 2 volume V)
  let a := cutColumn χ (A.compLpL 2 volume u)
  change inner ℝ f g ≤ ‖a‖^2 + C * ‖g‖^2
  rw [← real_inner_self_eq_norm_sq a,← real_inner_self_eq_norm_sq g]
  simp only [L2.inner_def]
  have ha := L2.integrable_inner (𝕜 := ℝ) a a
  have hg := (L2.integrable_inner (𝕜 := ℝ) g g).const_mul C
  rw [← integral_const_mul,← integral_add ha hg]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) f g) (ha.add hg)
  filter_upwards [signed,cutColumn_ae χ (K.compLpL 2 volume P),
    cutColumn_ae χ (K.compLpL 2 volume V),cutColumn_ae χ (A.compLpL 2 volume u),
    K.coeFn_compLpL P,K.coeFn_compLpL V,A.coeFn_compLpL u] with x h fp gv au kp kv ku
  change inner ℝ (f x) (g x) ≤ inner ℝ (a x) (a x) + C * inner ℝ (g x) (g x)
  unfold f g a
  rw [fp,gv,au,kp,kv,ku]
  by_cases hx : x ∈ tsupport (⇑χ)
  · exact signed_scale_pair (χ x) C (A (u x)) (K (P x)) (K (V x)) (h (inside hx))
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem signed_mask_energy (I : F →L[ℝ] H) (D : F → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖J (I v)‖ ^ 2)
    (range : ∀ f, D (A (A f))) (χ : Cutoff n) (inside : tsupport (⇑χ) ⊆ U) :
    ‖cutEnergy I χ (transverseMask I A K compat w)‖^2 ≤
      inner ℝ (cutColumn χ (K.compLpL 2 volume G))
        (cutColumn χ (K.compLpL 2 volume (energyValue I w))) +
      (1/2:ℝ) * (∑ j, ‖cutColumn (cutDeriv j χ) (K.compLpL 2 volume (energyValue I w))‖^2) +
      ‖cutColumn χ (J.compLpL 2 volume (energyValue I w))‖^2 := by
  let t := cutEnergy I χ w
  have eqn := squared_mask_equation_of_admissible I A K compat D range w G 0 U base
    (cutEnergy I χ t) (cutEnergy_interior I U χ inside t)
  simp only [EnergyEquationAt,inner_zero_left,add_zero,transverseMask_value] at eqn
  rw [← symmetric_column_pair K sym] at eqn
  simp only [t,cutEnergy_value,cutColumn_compLp] at eqn
  rw [← cutColumn_symmetric] at eqn
  have sq := squared_mask_energy I A K J compat sym ims (cutEnergy I χ w)
  rw [cut_mask_pair I A K compat sym χ w,eqn,transverseMask_cutEnergy,
    cutEnergy_value,cutColumn_compLp] at sq
  exact sq

private theorem signed_graph_split (I : F →L[ℝ] H) (v : energyGraph n I) :
    ‖v‖^2 = ‖energyTransverse I v‖^2 + (1/2:ℝ) * ∑ i, ‖energyGradient I i v‖^2 := by
  rw [← real_inner_self_eq_norm_sq v, energy_inner]
  simp only [real_inner_self_eq_norm_sq]

private theorem signed_cut_sub (K : H →L[ℝ] H) (χ : Cutoff n) (G P V : Column n H) :
    inner ℝ (cutColumn χ (K.compLpL 2 volume (G-P))) (cutColumn χ V) =
      inner ℝ (cutColumn χ (K.compLpL 2 volume G)) (cutColumn χ V) -
      inner ℝ (cutColumn χ (K.compLpL 2 volume P)) (cutColumn χ V) := by
  rw [map_sub, cutColumn_symmetric, inner_sub_left,
    ← cutColumn_symmetric χ (K.compLpL 2 volume G),
    ← cutColumn_symmetric χ (K.compLpL 2 volume P)]

private theorem signed_cancel {e a t g p c m j : ℝ}
    (split : e = a + t) (bound : e ≤ g + m + j) (paid : p ≤ a + c) :
    t ≤ g - p + c + m + j := by
  linarith only [split,bound,paid]

/-- The source is split as P plus G−P, so a physical drift or pole
remains paired with the identical masked test. -/
theorem oneHole_lift_signed_kinetic (I : F →L[ℝ] H) (D : F → Prop)
    (w : energyGraph n I) (G P : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖J (I v)‖ ^ 2)
    (range : ∀ f, D (A (A f))) (χ : Cutoff n) (inside : tsupport (⇑χ) ⊆ U)
    (C : ℝ) (signed : ∀ᵐ x ∂volume, x ∈ U →
      inner ℝ (K (P x)) (K (energyValue I w x)) ≤
        ‖A (energyTransverse I w x)‖^2 + C * ‖K (energyValue I w x)‖^2) :
    let v := cutEnergy I χ (transverseMask I A K compat w)
    let V := K.compLpL 2 volume (energyValue I w)
    (1/2:ℝ) * (∑ i, ‖energyGradient I i v‖^2) ≤
      inner ℝ (cutColumn χ (K.compLpL 2 volume (G-P))) (cutColumn χ V) +
        C * ‖cutColumn χ V‖^2 +
        (1/2:ℝ) * (∑ j, ‖cutColumn (cutDeriv j χ) V‖^2) +
        ‖cutColumn χ (J.compLpL 2 volume (energyValue I w))‖^2 := by
  intro v V
  have bound := signed_mask_energy I D w G U base A K J compat sym ims range χ inside
  have paid := signed_cut_pair (energyTransverse I w) P (energyValue I w) A K U C signed χ inside
  have split := signed_graph_split I v
  have tr : energyTransverse I v = cutColumn χ (A.compLpL 2 volume (energyTransverse I w)) := by
    unfold v
    rw [cutEnergy_transverse, transverseMask_transverse]
  rw [tr] at split
  rw [signed_cut_sub K χ G P V]
  exact signed_cancel split bound paid

end ThermalCrystals.Ground.LiftRegularity
