module

public import ThermalCrystals.Ground.LiftEnergySuccessor
public import Mathlib.Analysis.Distribution.TestFunction

/-! # Compact chart multipliers on the Euclidean L² columns of the lift -/

@[expose] public noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace ContDiff Distributions BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity

/-- Smooth compactly supported scalar tests on the lifted space. -/
abbrev Cutoff (n : ℕ) := TestFunction (⊤ : Opens (Euclid n)) ℝ ⊤

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The partial derivative stays in the same compact chart. -/
def cutDeriv (j : Fin n) (χ : Cutoff n) : Cutoff n :=
  ⟨fun x => fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ)),
   (χ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
   χ.hasCompactSupport.fderiv_apply ℝ _,fun _ _ => trivial⟩


/-- Multiplication of a lifted L² column by a smooth compact cutoff. -/
def cutColumn (χ : Cutoff n) (f : Column n H) : Column n H :=
  (compact_mul_memLp χ.continuous χ.hasCompactSupport (Lp.memLp f)).toLp _

omit [CompleteSpace H] in
theorem cutColumn_ae (χ : Cutoff n) (f : Column n H) :
    ⇑(cutColumn χ f) =ᵐ[volume] fun x => χ x • f x := MemLp.coeFn_toLp _

omit [CompleteSpace H] in
theorem cutColumn_norm (χ : Cutoff n) (f : Column n H) :
    ‖cutColumn χ f‖ ≤ ‖(χ : Euclid n →ᵇ ℝ)‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cutColumn_ae χ f] with x hx
  rw [hx,norm_smul]
  exact mul_le_mul_of_nonneg_right ((χ : Euclid n →ᵇ ℝ).norm_coe_le_norm x) (norm_nonneg _)

omit [CompleteSpace H] in
theorem cutColumn_symmetric (χ : Cutoff n) (u v : Column n H) :
    inner ℝ (cutColumn χ u) v = inner ℝ u (cutColumn χ v) := by
  simp only [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutColumn_ae χ u,cutColumn_ae χ v] with x hu hv
  rw [hu,hv,real_inner_smul_left,real_inner_smul_right]

omit [CompleteSpace F] [CompleteSpace H] in
theorem cutColumn_compLp (I : F →L[ℝ] H) (χ : Cutoff n) (f : Column n F) :
    I.compLpL 2 volume (cutColumn χ f) = cutColumn χ (I.compLpL 2 volume f) := by
  apply Lp.ext
  filter_upwards [I.coeFn_compLpL (cutColumn χ f),cutColumn_ae χ f,
    cutColumn_ae χ (I.compLpL 2 volume f),I.coeFn_compLpL f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4,map_smul]

omit [CompleteSpace H] in
theorem weakGradient_congr_ae {u v : Euclid n → H} {g h : Fin n → Euclid n → H}
    (weak : HasHilbertWeakGradientN u g) (uv : u =ᵐ[volume] v) (gh : ∀ j, g j =ᵐ[volume] h j) :
    HasHilbertWeakGradientN v h := by
  intro φ hd hc e
  calc _ = ∫ x, fderiv ℝ φ x e • u x := integral_congr_ae (uv.mono fun x hx => by simp only [hx])
       _ = _ := weak φ hd hc e
       _ = _ := by
         congr 1
         apply integral_congr_ae
         filter_upwards [ae_all_iff.mpr gh] with x hx
         simp only [hx]

omit [CompleteSpace H] in
theorem cutColumn_gradient (χ : Cutoff n) (f : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN f (fun j => g j)) :
    HasHilbertWeakGradientN (cutColumn χ f)
      (fun j => (cutColumn (cutDeriv j χ) f + cutColumn χ (g j) : Column n H)) := by
  apply weakGradient_congr_ae (weak.smooth_smul ((Lp.memLp f).locallyIntegrable (by norm_num))
    (fun j => (Lp.memLp (g j)).locallyIntegrable (by norm_num)) χ.contDiff) (cutColumn_ae χ f).symm
  intro j
  filter_upwards [cutColumn_ae (cutDeriv j χ) f,cutColumn_ae χ (g j),
    Lp.coeFn_add (cutColumn (cutDeriv j χ) f) (cutColumn χ (g j))] with x hu hg ha
  rw [ha]
  change _ = cutColumn (cutDeriv j χ) f x + cutColumn χ (g j) x
  rw [hu,hg]
  rfl

/-- Green's identity for two arbitrary H¹ columns follows directly by taking the
strong limits of the signed difference pairing in both arguments. -/
theorem weakColumn_green (u v : Column n H) (du dv : Fin n → Column n H)
    (hu : HasHilbertWeakGradientN u (fun j => du j)) (hv : HasHilbertWeakGradientN v (fun j => dv j))
    (j : Fin n) : inner ℝ (du j) v = -inner ℝ u (dv j) := by
  let e := EuclideanSpace.single j (1:ℝ)
  have negLim : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using ((continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds),
      by
        filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := ({0}ᶜ : Set ℝ))] with t ht
        exact neg_ne_zero.mpr ht⟩
  have first : Tendsto (fun t => inner ℝ (difference e t u) v) (𝓝[≠] 0) (𝓝 (inner ℝ (du j) v)) :=
    Filter.Tendsto.inner (𝕜 := ℝ) (difference_tendsto u du hu j) tendsto_const_nhds
  have second : Tendsto (fun t => -inner ℝ u (difference e (-t) v)) (𝓝[≠] 0) (𝓝 (-inner ℝ u (dv j))) :=
    (Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds ((difference_tendsto v dv hv j).comp negLim)).neg
  exact tendsto_nhds_unique (first.congr fun t => difference_adjoint e t u v) second

end ThermalCrystals.Ground.LiftRegularity
