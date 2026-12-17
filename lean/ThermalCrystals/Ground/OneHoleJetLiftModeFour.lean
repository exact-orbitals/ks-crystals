import ThermalCrystals.Ground.OneHoleJetLiftModeCompact
import ThermalCrystals.Ground.OneHoleJetLiftModeTrace
import ThermalCrystals.Ground.OneHoleJetLiftModeGain

/-! # Fourth jet of the normalized mode from the cut physical Hessian rows

The Hessian of each physical second derivative is the only paid input.
All traces are taken in three dimensions before any angular projection.
-/

noncomputable section
open MeasureTheory Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_smul gradient_sum from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private source_sub from ThermalCrystals.Ground.OneHoleJetLiftWeakColumns
open private rawGraphInner from ThermalCrystals.Ground.OneHoleJetLiftModeTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private local instance modeFourRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

private def trace_sum (u : Column 3 H) (p : Fin 3 → Column 3 H) : Column 3 H :=
  u - (1/2:ℝ) • ∑ i, p i

private theorem trace_sum_gradient (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (p : Fin 3 → Column 3 H) (q : Fin 3 → Fin 3 → Column 3 H)
    (w : HasHilbertWeakGradientN u (fun j => g j))
    (d : ∀ i, HasHilbertWeakGradientN (p i) (fun j => q i j)) :
    HasHilbertWeakGradientN (trace_sum u p) (fun j => trace_sum (g j) (fun i => q i j)) :=
  source_sub u ((1/2:ℝ) • ∑ i, p i) g (fun j => (1/2:ℝ) • ∑ i, q i j) w
    (gradient_smul (1/2:ℝ) (gradient_sum Finset.univ p q (fun i _ => d i)))

private theorem trace_sum_norm (u : Column 3 H) (p : Fin 3 → Column 3 H)
    {A B : ℝ} (a : ‖u‖ ≤ A) (b : ∀ i, ‖p i‖ ≤ B) :
    ‖trace_sum u p‖ ≤ A + (1/2:ℝ)*(3*B) := by
  refine (norm_sub_le u ((1/2:ℝ) • ∑ i, p i)).trans (add_le_add a ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
  simpa [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)

private theorem trace_hessian (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    {B T : ℝ} (bd : ∀ i j, ‖p i j‖ ≤ B) (cap : ∀ i, OneHoleHessian (p i i) T) :
    OneHoleHessian (oneHoleShiftedTrace u p) (B+(1/2:ℝ)*(3*T)) := by
  unfold OneHoleHessian at cap
  choose q r w h e using cap
  refine ⟨fun j => trace_sum (g j) (fun i => q i j),
    fun j k => trace_sum (p j k) (fun i => r i j k),
    trace_sum_gradient u g (fun i => p i i) q weak w,?_,?_⟩
  · intro j
    exact trace_sum_gradient (g j) (p j) (fun i => q i j) (fun i => r i j)
      (grad j) (fun i => h i j)
  · intro j k
    exact trace_sum_norm _ _ (bd j k) (fun i => e i j k)

/-- With D the original chart diameter, the source cost before projection
is (D⁴ + 3D² + 9/4)T. The remaining area factor depends only on degree. -/
def oneHoleModeFourCost (d : ℕ) (R T : ℝ) : ℝ :=
  16 * Real.sqrt ((partialWaveArea d).toReal *
    (((2*R)^4 + 3*(2*R)^2 + 9/4)*T)^2)

variable [TopologicalSpace.SeparableSpace H]

/-- The global compact row gives the entire projected fourth jet, including
all lower columns. No derivatives of a regauged mode enter this bound. -/
theorem oneHole_mode_four (d : ℕ) (a : Fin (2*d+1))
    (u : Column 3 H) (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    {R T : ℝ} (hR : 0 < R) (supp : ∀ᵐ x ∂volume, x ∉ ball (0:Phys) R → u x = 0)
    (cap : ∀ i j, OneHoleHessian (p i j) T) :
    ∃ J : List (Fin (2*d+3)) → Space (2*d+3) → H, IsHilbertSobolevJet 4 J ∧
      jetColumn (J []) = oneHoleRawMode d a u ∧
      ∀ b : List (Fin (2*d+3)), b.length ≤ 4 → ‖jetColumn (J b)‖ ≤ oneHoleModeFourCost d R T := by
  obtain ⟨hu,hp⟩ := oneHole_compact_four u g p weak grad hR supp cap
  let v := oneHoleShiftedTrace u p
  obtain ⟨f,q,w,h,e⟩ := trace_hessian u g p weak grad hp (fun i => cap i i)
  have cost : ‖oneHoleShiftedTrace v q‖ ≤ ((2*R)^4 + 3*(2*R)^2 + 9/4)*T := by
    have hv := trace_sum_norm u (fun i => p i i) hu (fun i => hp i i)
    exact (trace_sum_norm v (fun i => q i i) hv (fun i => e i i)).trans_eq (by ring)
  let I := ContinuousLinearMap.id ℝ H
  obtain ⟨W,read,law⟩ := oneHole_raw_mode_law d a u g p weak grad
  obtain ⟨V,row,nextLaw⟩ := oneHole_raw_mode_law d a v f q w h
  letI : Inner ℝ (energyGraph (2*d+3) I) := rawGraphInner (2*d+3) I
  have base (θ : energyGraph (2*d+3) I) :
      inner ℝ W θ = inner ℝ (energyValue I V) (energyValue I θ) := by
    rw [row]
    exact law θ
  rw [← read]
  exact oneHole_mode_gain_four I (fun _ _ h => h) (fun _ => le_rfl) W V _
    base nextLaw (oneHole_raw_mode_norm d a _ cost)

end ThermalCrystals.Ground.LiftRegularity
