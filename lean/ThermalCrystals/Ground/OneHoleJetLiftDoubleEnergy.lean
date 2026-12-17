import ThermalCrystals.Ground.OneHoleJetLiftPairLimit
import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS

/-! # Two finite steps in the original energy equation

Keep the two steps fixed while transferring a third derivative to
the masked energy. The diagonal entry in the pairing has the same
first index as the selected Hessian row. No derivative of the twice
differenced source is taken in the resulting inequality.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private quotient_successor from ThermalCrystals.Ground.OneHoleJetLiftSecond
open private difference_law_again from ThermalCrystals.Ground.OneHoleJetLiftThird

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def oneHoleDouble (c k : Fin n) (t h : ℝ) (u : Column n H) : Column n H :=
  difference (EuclideanSpace.single k 1) h (difference (EuclideanSpace.single c 1) t u)

/-- V is the masked value, U the entire localized source and Y the
separate, less masked IMS column. All three keep their original signs. -/
def OneHoleDoubleEnergy (I : F →L[ℝ] H) (C : ℝ) (V U Y : Column n H) : Prop :=
  ∀ (c k : Fin n) (t h : ℝ),
    ∃ (z : Fin n → energyGraph n I) (y : Fin n → Column n H),
      HasHilbertWeakGradientN (oneHoleDouble c k t h V) (fun j => energyValue I (z j)) ∧
      HasHilbertWeakGradientN (oneHoleDouble c k t h Y) (fun j => y j) ∧
      ∀ a, ‖z a‖^2 ≤ -inner ℝ (oneHoleDouble c k t h U) (energyGradient I a (z a)) +
        C * ‖y a‖^2

/-- The only support test is on the original chart after multiplication
by the cutoff. The differences can cross the boundary of that chart. -/
theorem oneHole_double_energy (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D (A (A f))) (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U) :
    OneHoleDoubleEnergy I C (tagMaskedColumn φ K (energyValue I w))
      (K.compLpL 2 volume (cutColumn φ G - chartError I φ w))
      (tagMaskedColumn φ J (energyValue I w)) := by
  intro c k t h
  let d := EuclideanSpace.single c (1:ℝ)
  let e := EuclideanSpace.single k (1:ℝ)
  let W := energyDifference I e h (energyDifference I d t (cutEnergy I φ w))
  let P := cutColumn φ G - chartError I φ w
  let S := oneHoleDouble c k t h P
  have law := difference_law_again I A K compat (energyDifference I d t (cutEnergy I φ w))
    (difference d t P) (oneHole_lift_difference_law I A K compat D range w G U base φ inside d t) e h
  have pair := oneHole_ims_pair_of_law I A K J compat hC sym ims 1 W S law
  choose z read _ using quotient_successor I A K compat (Real.sqrt C • J) sym ims W S law
  let V := transverseMask I A K compat W
  have dz (j : Fin n) : energyValue I (z j) = energyGradient I j V := by
    unfold V
    rw [read,transverseMask_gradient]
  let y := fun j => J.compLpL 2 volume (energyGradient I j W)
  have dy : HasHilbertWeakGradientN (J.compLpL 2 volume (energyValue I W)) (fun j => y j) :=
    weakGradient_fiber J _ _ (energyValue_gradient I W)
  have value (L : H →L[ℝ] H) : L.compLpL 2 volume (energyValue I W) =
      oneHoleDouble c k t h (tagMaskedColumn φ L (energyValue I w)) := by
    unfold W
    rw [energyDifference_value,energyDifference_value,cutEnergy_value,difference_fiber,
      difference_fiber,cutColumn_compLp]
    rfl
  refine ⟨z,y,?_,?_,?_⟩
  · rw [← value K,← transverseMask_value I A K compat]
    simp only [dz]
    exact energyValue_gradient I V
  · rw [← value J]
    exact dy
  · intro a
    have pay := oneHole_ims_pair_back I inj V (K.compLpL 2 volume S)
      (J.compLpL 2 volume (energyValue I W)) z y dz dy pair a
    unfold S oneHoleDouble at pay
    rw [difference_fiber,difference_fiber] at pay
    exact pay

/-- Identify the exact signed contraction before any norm bound. The
Hessian row can be supplied by any weak representative of V. -/
theorem oneHole_double_hessian (I : F →L[ℝ] H) {C : ℝ} {V U Y : Column n H}
    (law : OneHoleDoubleEnergy I C V U Y) (g l : Fin n → Column n H)
    (p : Fin n → Fin n → Column n H)
    (weak : HasHilbertWeakGradientN V (fun j => g j))
    (grad : ∀ j, HasHilbertWeakGradientN (g j) (fun i => p j i))
    (loss : HasHilbertWeakGradientN Y (fun j => l j))
    (a b c k : Fin n) (t h : ℝ) :
    ‖oneHoleDouble c k t h (p a b)‖^2 ≤ 2 *
      (-inner ℝ (oneHoleDouble c k t h U) (oneHoleDouble c k t h (p a a)) +
        C * ‖oneHoleDouble c k t h (l a)‖^2) := by
  obtain ⟨z,y,dz,dy,pay⟩ := law c k t h
  have twice (u : Column n H) (f : Fin n → Column n H)
      (w : HasHilbertWeakGradientN u (fun j => f j)) :
      HasHilbertWeakGradientN (oneHoleDouble c k t h u) (fun j => oneHoleDouble c k t h (f j)) :=
    oneHole_difference_weak _ _ (oneHole_difference_weak u f w (EuclideanSpace.single c 1) t)
      (EuclideanSpace.single k 1) h
  have ev : energyValue I (z a) = oneHoleDouble c k t h (g a) :=
    tendsto_nhds_unique (difference_tendsto _ _ dz a) (difference_tendsto _ _ (twice V g weak) a)
  have ey : y a = oneHoleDouble c k t h (l a) :=
    tendsto_nhds_unique (difference_tendsto _ _ dy a) (difference_tendsto _ _ (twice Y l loss) a)
  have w := energyValue_gradient I (z a)
  rw [ev] at w
  have eq (j : Fin n) : energyGradient I j (z a) = oneHoleDouble c k t h (p a j) :=
    tendsto_nhds_unique (difference_tendsto _ _ w j) (difference_tendsto _ _ (twice _ _ (grad a)) j)
  have v := ((energyGradient I b).le_opNorm (z a)).trans
    (mul_le_mul_of_nonneg_right (energyGradient_norm_le I b) (norm_nonneg _))
  have sq := pow_le_pow_left₀ (norm_nonneg _) v 2
  rw [eq b,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at sq
  rw [← eq a,← ey]
  exact sq.trans (mul_le_mul_of_nonneg_left (pay a) (by norm_num))

theorem oneHole_double_le {T : ℝ} {u : Column n H} (src : OneHoleHessian u T)
    (c k : Fin n) (t h : ℝ) : ‖oneHoleDouble c k t h u‖ ≤ T := by
  obtain ⟨g,p,w,d,b⟩ := src
  have step := oneHole_difference_weak u g w (EuclideanSpace.single c 1) t
  exact (difference_norm_le _ _ step k h).trans
    ((difference_norm_le _ _ (d k) c t).trans (b k c))

/-- For a coordinate cutoff, two source derivatives and three IMS
value derivatives suffice. The diagonal test is absorbed first. -/
theorem oneHole_double_hessian_le (I : F →L[ℝ] H) {C T B : ℝ} (hC : 0 ≤ C)
    {V U Y : Column n H} (law : OneHoleDoubleEnergy I C V U Y)
    (g l : Fin n → Column n H) (p : Fin n → Fin n → Column n H)
    (weak : HasHilbertWeakGradientN V (fun j => g j))
    (grad : ∀ j, HasHilbertWeakGradientN (g j) (fun i => p j i))
    (loss : HasHilbertWeakGradientN Y (fun j => l j))
    (a b c k : Fin n) (t h : ℝ) (src : OneHoleHessian U T) (err : OneHoleHessian (l a) B) :
    ‖oneHoleDouble c k t h (p a b)‖ ≤ Real.sqrt (4 * (T^2 + C * B^2)) := by
  let D := oneHoleDouble (H := H) c k t h
  have est (j : Fin n) : ‖D (p a j)‖^2 ≤ 2 * (T * ‖D (p a a)‖ + C * B^2) := by
    refine (oneHole_double_hessian I law g l p weak grad loss a j c k t h).trans ?_
    have main := (neg_le_abs (inner ℝ (D U) (D (p a a)))).trans
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (oneHole_double_le src c k t h) (norm_nonneg _)))
    exact mul_le_mul_of_nonneg_left (add_le_add main
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (oneHole_double_le err c k t h) 2) hC)) (by norm_num)
  change ‖D (p a b)‖ ≤ _
  apply Real.le_sqrt_of_sq_le
  nlinarith only [est a,est b,sq_nonneg (‖D (p a a)‖ - 2*T)]

end ThermalCrystals.Ground.LiftRegularity
