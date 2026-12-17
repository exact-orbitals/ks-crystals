import ThermalCrystals.Ground.OneHoleJetLiftProjectedSource

/-! # Corrected radial derivative of the physical trace source

For a compact H¹ representative of the trace, the d/r term is a
three-dimensional Hardy cost. The physical ball is unchanged by
projection. No derivative of a normalized spherical coefficient at
the origin is taken.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

def oneHoleRadialTraceCost (d : ℕ) (κ B : ℝ) : ℝ :=
  Real.sqrt (3*B^2) + (Real.sqrt ((d:ℝ)^2 * (4*(3*B^2))) + |κ| * B)

theorem oneHole_radial_trace_norm (d : ℕ) (κ : ℝ)
    (q : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN q (fun i => g i)) {B : ℝ}
    (val : ‖q‖ ≤ B) (grad : ∀ i, ‖g i‖ ≤ B) :
    ‖oneHoleRadialRow d κ q g‖ ≤ oneHoleRadialTraceCost d κ B := by
  let v := jetColumn (radialGradientField (fun i => ⇑(g i)))
  let w := parentPrimaryPole (d:ℝ) q
  have intg (i : Fin 3) : Integrable (fun x => ‖g i x‖^2) volume :=
    (Lp.memLp (g i)).integrable_norm_pow (by norm_num)
  have sq : (∫ x, ∑ i, ‖g i x‖^2) ≤ 3*B^2 := by
    rw [integral_finsetSum _ (fun i _ => intg i)]
    simp only [integral_norm_sq_eq_norm_sq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (grad i) 2)
  have radial : ‖v‖ ≤ Real.sqrt (3*B^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [← integral_norm_sq_eq_norm_sq]
    refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_finsetSum _ (fun i _ => intg i)) ?_) sq
    filter_upwards [volume.ae_ne (0 : Phys),
      jetColumn_ae (radialGradientField_memLp (fun i => Lp.memLp (g i)))] with x hx eq
    change v x = radialGradientField (fun i => ⇑(g i)) x at eq
    rw [eq,← radial_rotation_energy_pointwise (fun i => ⇑(g i)) hx]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have pole : ‖w‖ ≤ Real.sqrt ((d:ℝ)^2 * (4*(3*B^2))) := by
    have hard := hardy_hilbert_integral (0:Phys) (Lp.memLp q) (fun i => Lp.memLp (g i))
      (hasHilbertWeakGradientN_three_iff.mp weak)
    simp only [sub_zero] at hard
    apply Real.le_sqrt_of_sq_le
    rw [← integral_norm_sq_eq_norm_sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hard.trans (mul_le_mul_of_nonneg_left sq (by norm_num))) (sq_nonneg (d:ℝ)))
    rw [← integral_const_mul]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [parentPrimaryPole_ae (d:ℝ) q g weak] with x e
    change w x = (d:ℝ) • (‖x‖⁻¹ • q x) at e
    rw [e,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,norm_inv,
      Real.norm_eq_abs,abs_norm,inv_pow]
    ring
  have mass : ‖κ • q‖ ≤ |κ| * B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left val (abs_nonneg _)
  exact (norm_sub_le v (w - κ • q)).trans
    (add_le_add radial ((norm_sub_le _ _).trans (add_le_add pole mass)))

private theorem local_norm (q : Column 3 H) {R B : ℝ} (cap : ‖q‖ ≤ B) :
    (∫⁻ x in ball (0 : Phys) R, ‖q x‖ₑ^2) ≤ ENNReal.ofReal (B^2) := by
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_enorm_sq_eq (Lp.memLp q),Lp.toLp_coeFn]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) cap 2)

def oneHoleTraceGradientCost (d : ℕ) (κ R D B : ℝ) : ℝ :=
  let A := (partialWaveArea d).toReal * Real.exp (κ * R)^2
  Real.sqrt (D^2 * (A * B^2)) + Real.sqrt (D^2 * (A * (oneHoleRadialTraceCost d κ B)^2))

/-- Project a single physical H¹ trace. The derivative of the cutoff,
the derivative of r⁻ᵈ and the derivative of the gauge are all included. -/
theorem oneHole_projected_gradient (d : ℕ) (a : Fin (2*d+1)) {Z : ℝ} (hZ : 0 ≤ Z)
    {R D B : ℝ} (χ φ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (inside : tsupport (⇑φ) ⊆ ball 0 R) (cap : OneHoleCutBudget φ D)
    (q : Column 3 H) (val : ‖q‖ ≤ B) (grad : OneHoleGradient q B) :
    let κ := oneHoleCuspRate Z d
    let S := cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a q))
    ∃ ds : Fin (2*d+3) → Column (2*d+3) H,
      HasHilbertWeakGradientN (cutColumn φ S) (fun i => ds i) ∧
        ∀ i, ‖ds i‖ ≤ oneHoleTraceGradientCost d κ R D B := by
  intro κ S
  obtain ⟨g,weak,pay⟩ := grad
  obtain ⟨ds,w,cost⟩ := oneHole_radial_row_gradient d a κ q g weak χ φ plateau inside
  refine ⟨ds,w,?_⟩
  intro i
  have sub : tsupport (⇑(cutDeriv i φ)) ⊆ ball 0 R :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans inside
  exact (cost i).trans (add_le_add
    (oneHole_radial_row_mass d a hZ χ _ plateau sub (cap.2.1 i) q (sq_nonneg B) (local_norm q val))
    (oneHole_radial_row_mass d a hZ χ φ plateau inside cap.1 _ (sq_nonneg _)
      (local_norm _ (oneHole_radial_trace_norm d κ q g weak val pay))))

end LiftRegularity
end ThermalCrystals.Ground
