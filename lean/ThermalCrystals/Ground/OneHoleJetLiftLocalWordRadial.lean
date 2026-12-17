import ThermalCrystals.Ground.OneHoleJetLiftLocalCoordinateRadial
import ThermalCrystals.Ground.OneHoleJetLiftLocalWordCut

/-! # Radial drift of a homogeneous tag product

For n coordinate factors the radial derivative of the weighted
column contributes exactly n times its simple pole. Projection is
performed on this column, before using the angular Hardy table.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem word_radial (τ : Cutoff 3) (U : Column 3 H) (g : Fin 3 → Column 3 H)
    (w : List (Fin 3)) :
    let V := oneHoleWordValue τ U
    let d := oneHoleWordGrad τ U g
    ∀ᵐ x ∂volume, ∀ χ : Cutoff 3,
      oneHoleWordCut χ w x • radialGradLp (d []) x =
        χ x • (radialGradLp (d w) x - (w.length:ℝ) • ‖x‖⁻¹ • V w x) := by
  intro V d
  have read (v : List (Fin 3)) : ⇑(radialGradLp (d v)) =ᵐ[volume]
      radialGradientField (fun j => d v j) :=
    (radialGradientField_memLp (fun j => Lp.memLp (d v j))).coeFn_toLp
  induction w with
  | nil =>
    filter_upwards with x χ
    simp [oneHoleWordCut]
  | cons i w ih =>
    filter_upwards [ih,oneHole_word_axis τ U i w,read w,read (i::w),
      ae_all_iff.mpr (fun j => oneHole_word_product τ U g i j w)] with x prev step a b c χ
    have e : radialGradLp (d (i::w)) x =
        x i • radialGradLp (d w) x + (x i / ‖x‖) • V w x := by
      rw [a,b]
      unfold radialGradientField d
      simp only [c,smul_add,Finset.sum_add_distrib]
      congr 1
      · rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
      · simp [V,EuclideanSpace.single,PiLp.single_apply,ite_smul]
    change (oneHoleWordCut χ w x * x i) • _ = _
    have step' : V (i::w) x = x i • V w x := step
    rw [mul_comm,mul_smul,prev χ,e,step',List.length_cons,Nat.cast_succ,div_eq_mul_inv]
    module

private theorem radial_split (χ τ : Cutoff 3) (U : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN U (fun j => g j)) (w : List (Fin 3)) :
    let V := oneHoleWordValue τ U
    let d := oneHoleWordGrad τ U g
    cutColumn (oneHoleWordCut χ w) (radialGradLp (d [])) =
      cutColumn χ (radialGradLp (d w) - (w.length:ℝ) • parentPrimaryPole 1 (V w)) := by
  intro V d
  let P := parentPrimaryPole 1 (V w)
  let A := radialGradLp (d w)
  let t := (w.length:ℝ)
  apply Lp.ext
  filter_upwards [word_radial τ U g w,cutColumn_ae (oneHoleWordCut χ w) (radialGradLp (d [])),
    cutColumn_ae χ (A-t • P),Lp.coeFn_sub A (t • P),Lp.coeFn_smul t P,
    parentPrimaryPole_ae 1 (V w) (d w) (oneHole_word_weak τ U g weak w)] with x r h e f b c
  change _ = cutColumn χ (A-t • P) x
  rw [h,e,f,Pi.sub_apply,b,Pi.smul_apply]
  unfold P
  rw [c,one_smul]
  exact r χ

def oneHoleWordDriftCost (s n : ℕ) (Z D X : ℝ) :=
  |Z| * (|1-(n:ℝ)| * oneHolePlainDriftCost s 1 D X +
    |(n:ℝ)| * (2^s * (D * oneHoleCorrectedDriftCost s X)))

theorem oneHole_word_radial_order (s k : ℕ) (le : s ≤ k+1) (Z : ℝ)
    (χ τ : Cutoff 3) (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖)
    (U : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN U (fun j => g j)) (w : List (Fin 3))
    {D X : ℝ} (cap : OneHoleLocalCap s χ D)
    (top : OneHoleModeOrder (s+1) (angularTail (k+1) (oneHoleWordValue τ U w)) X) :
    OneHoleModeOrder s (angularTail (k+1)
      (∑ j, oneHoleAxisDir Z j (cutColumn (oneHoleWordCut χ w) (oneHoleWordGrad τ U g [] j))))
      (oneHoleWordDriftCost s w.length Z D X) := by
  let V := oneHoleWordValue τ U w
  let d := oneHoleWordGrad τ U g w
  have du := oneHole_word_weak τ U g weak w
  exact CoordinateDrift.axis_order (k+1) s Z (oneHoleWordCut χ w) (oneHoleWordGrad τ U g [])
    (radial_split χ τ U g weak w)
    (CoordinateDrift.homogeneous s k le w.length χ rad V d du cap top)

end ThermalCrystals.Ground.LiftRegularity
