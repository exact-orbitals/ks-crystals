import ThermalCrystals.Ground.OneHoleJetLiftLocalHighDirection
import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveSource
import ThermalCrystals.Ground.GenericAngularCuspDirection

/-! # The radial derivative of the coordinate product

After the coordinate has been kept in the high column the source
is ∂ᵣu − u/r. The pole is half the commutator of divergence with the
unit direction. All identities use the original weak gradient.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private order_sub order_deriv from ThermalCrystals.Ground.OneHoleJetLiftLocalFiveSource
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

def oneHoleCorrectedDriftCost (s : ℕ) (B : ℝ) :=
  let A := 3 * oneHoleDirectionOrderCost s 1 B
  let D := 3 * oneHoleDirectionOrderCost (s+1) 1 B
  A + |(1/2:ℝ)| * (D+A)

private theorem high_divergence (s k : ℕ) (le : s ≤ k+1) (u : Column 3 H)
    (g : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN u (fun j => g j))
    (high : angularTail (k+1) u = u) {B : ℝ} (top : OneHoleModeOrder (s+1) u B)
    (i : Fin 3) :
    ∃ a : Column 3 H, OneHoleModeOrder s a (oneHoleDirectionOrderCost (s+1) 1 B) ∧
      ∀ᵐ x ∂volume, a x = cuspDirectionDerivative i i x • u x + cuspDirection i x • g i x := by
  have pole := column_div_radius_memLp (Lp.memLp u) (fun j => Lp.memLp (g j))
    (hasHilbertWeakGradientN_three_iff.mp weak)
  obtain ⟨mem,d⟩ := cuspDirection_weakGradient (by decide : 2 ≤ 3) i (Lp.memLp u)
    (fun j => Lp.memLp (g j)) weak pole
  let v := fun j => (mem j).toLp _
  have h : HasHilbertWeakGradientN (oneHoleAxisDir 1 i u) (fun j => v j) := by
    apply weakGradient_congr_ae d _ (fun j => (mem j).coeFn_toLp.symm)
    filter_upwards [oneHole_axis_dir_ae 1 i u] with x e
    rw [e,one_mul]
  exact ⟨v i,order_deriv (oneHole_high_direction (s+1) (k+1) (by omega) 1 i u high top) h i,
    (mem i).coeFn_toLp⟩

/-- In dimension three the trace of the derivative of x/r is 2/r.
The identity holds on the full L² column, without a boundary term. -/
theorem oneHole_corrected_high_drift (s k : ℕ) (le : s ≤ k+1) (u : Column 3 H)
    (g : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN u (fun j => g j))
    (high : angularTail (k+1) u = u) {B : ℝ} (top : OneHoleModeOrder (s+1) u B) :
    OneHoleModeOrder s (radialGradLp g - parentPrimaryPole 1 u)
      (oneHoleCorrectedDriftCost s B) := by
  choose a b r using high_divergence s k le u g weak high top
  let d := fun j => oneHoleAxisDir 1 j (g j)
  have e (j : Fin 3) : ∀ᵐ x ∂volume, d j x = cuspDirection j x • g j x := by
    filter_upwards [oneHole_axis_dir_ae 1 j (g j)] with x z
    exact z.trans (by rw [one_mul])
  have read : ⇑(radialGradLp g) =ᵐ[volume] radialGradientField (fun j => g j) :=
    (radialGradientField_memLp (fun j => Lp.memLp (g j))).coeFn_toLp
  have rad : radialGradLp g = ∑ j, d j := by
    apply Lp.ext
    filter_upwards [read,Lp.coeFn_fun_finsetSum Finset.univ d,ae_all_iff.mpr e] with x p q t
    rw [p,q]
    exact Finset.sum_congr rfl fun j _ => (t j).symm
  have div : parentPrimaryPole 1 u = (1/2:ℝ) • ((∑ j, a j) - radialGradLp g) := by
    apply Lp.ext
    filter_upwards [parentPrimaryPole_ae 1 u g weak,Lp.coeFn_smul (1/2:ℝ)
      ((∑ j, a j) - radialGradLp g),Lp.coeFn_sub (∑ j, a j) (radialGradLp g),
      Lp.coeFn_fun_finsetSum Finset.univ a,ae_all_iff.mpr r,read,volume.ae_ne (0:Phys)]
      with x p q t f h v hx
    rw [p,one_smul,q,Pi.smul_apply,t,Pi.sub_apply,f,v]
    simp only [h,Finset.sum_add_distrib,← Finset.sum_smul,cuspDirection_divergence hx]
    change ‖x‖⁻¹ • u x = (1/2:ℝ) • (((((3:ℕ):ℝ)-1)/‖x‖) • u x +
      radialGradientField (fun j => g j) x - radialGradientField (fun j => g j) x)
    rw [add_sub_cancel_right,smul_smul]
    congr 1
    norm_num [div_eq_mul_inv]
    <;> ring
  have grad (i : Fin 3) : OneHoleModeOrder s (d i) (oneHoleDirectionOrderCost s 1 B) :=
    oneHole_high_direction s k le 1 i (g i) (oneHole_tail_derivative k u g weak high i)
      (order_deriv top weak i)
  have first := oneHole_order_sum_three d grad
  rw [← rad] at first
  rw [div]
  exact order_sub first (oneHole_order_scale (order_sub (oneHole_order_sum_three a b) first) (1/2))

end ThermalCrystals.Ground.LiftRegularity
