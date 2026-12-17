import ThermalCrystals.Ground.OneHoleJetLiftLocalTailOrder
import ThermalCrystals.Ground.GenericAngularChartTest
import ThermalCrystals.Ground.LiftSecondTagForm
import ThermalCrystals.Ground.OneHoleJetLiftSecond

/-! # Project the localized equation on exactly the squared-gate tests

Localize before projecting. This keeps the transverse range restriction on
the original physical test. The localized forcing still includes the entire
signed product and the cutoff commutator.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private real_column tail_pair from ThermalCrystals.Ground.OneHoleJetLiftLocalTailOrder
open private cut_zero from ThermalCrystals.Ground.OneHoleJetLiftSecond

section RealGraph
variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Fix the canonical graph pairing before restricting the two complex fibres.
private abbrev tailLawGraphInner (n : ℕ) (I : F →L[ℝ] H) : Inner ℝ (energyGraph n I) :=
  inferInstance

private theorem tail_cut_law (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (D : F → Prop) (range : ∀ f, D (A (A f)))
    (w : energyGraph 3 I) (G : Column 3 H) (U : Set Phys)
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ U) (t : energyGraph 3 I) :
    let θ := transverseMask I A K compat (transverseMask I A K compat t)
    inner ℝ (cutEnergy I φ w) θ =
      inner ℝ (cutColumn φ G - chartError I φ w) (energyValue I θ) := by
  intro θ
  have test := squared_mask_equation_of_admissible I A K compat D range w G 0 U base
    (cutEnergy I φ t) (cutEnergy_interior I U φ inside t)
  have law := localized_energy_equation_at I (ContinuousLinearMap.id ℝ F) φ w G 0 θ (by
    simpa only [θ,EnergyEquationAt,transverseMask_cutEnergy,inner_zero_left,add_zero] using test)
  simpa only [cut_zero,inner_zero_left,add_zero] using law

private theorem tail_graph_pair_of_rows (I : F →L[ℝ] H) (a b c d : energyGraph 3 I)
    (tr : inner ℝ (energyTransverse I a) (energyTransverse I b) =
      inner ℝ (energyTransverse I c) (energyTransverse I d))
    (kin : (∑ i, inner ℝ (energyGradient I i a) (energyGradient I i b)) =
      ∑ i, inner ℝ (energyGradient I i c) (energyGradient I i d)) :
    inner ℝ a b = inner ℝ c d :=
  (energy_inner I a b).trans
    ((congrArg₂ (fun x y : ℝ => x + (1/2 : ℝ)*y) tr kin).trans (energy_inner I c d).symm)

end RealGraph

attribute [local instance] InnerProductSpace.complexToReal
attribute [local instance 2200] tailLawGraphInner

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem tail_over_map (k : ℕ) (E : F →L[ℂ] H) (u : Column 3 F) :
    angularTail k ((E.restrictScalars ℝ).compLpL 2 volume u) =
      (E.restrictScalars ℝ).compLpL 2 volume (angularTail k u) := by
  have eq (v : Column 3 F) : (E.restrictScalars ℝ).compLpL 2 volume v = E.compLp v := by
    apply Lp.ext
    exact ((E.restrictScalars ℝ).coeFn_compLpL v).trans (E.coeFn_compLp' v).symm
  rw [eq,eq,angularTail_compLp_between]

variable [TopologicalSpace.SeparableSpace H]

private theorem tail_graph_row (k : ℕ) (E : F →L[ℂ] H) :
    let I := E.restrictScalars ℝ
    ∀ w : energyGraph 3 I, ∃ z : energyGraph 3 I,
      energyTransverse I z = angularTail k (energyTransverse I w) ∧
      energyValue I z = angularTail k (energyValue I w) := by
  intro I w
  obtain ⟨g,hg,_⟩ := angularTail_H1_contraction k (energyValue I w)
    (fun j => energyGradient I j w) (hasHilbertWeakGradientN_three_iff.mp (energyValue_gradient I w))
  have eq : I.compLpL 2 volume (angularTail k (energyTransverse I w)) =
      angularTail k (energyValue I w) := (tail_over_map k E _).symm
  exact ⟨energyOf I (angularTail k (energyTransverse I w)) g (by
    rw [eq]
    exact hasHilbertWeakGradientN_three_iff.mpr hg),rfl,eq⟩

-- The Dirichlet identity is about the four ambient columns. No
-- reductions of the mixed energy graph are needed in this proof.
private theorem tail_column_kinetic (k : ℕ) (u v a b : Column 3 H)
    (g h ga gb : Fin 3 → Column 3 H)
    (wu : HasHilbertWeakGradientN u (fun i => g i))
    (wv : HasHilbertWeakGradientN v (fun i => h i))
    (wa : HasHilbertWeakGradientN a (fun i => ga i))
    (wb : HasHilbertWeakGradientN b (fun i => gb i))
    (ea : a = angularTail k u) (eb : b = angularTail k v) :
    (∑ i, inner ℝ (ga i) (h i)) = ∑ i, inner ℝ (g i) (gb i) := by
  rw [ea] at wa
  rw [eb] at wb
  have dir := angularTail_dirichlet k u v g h ga gb
    (hasHilbertWeakGradientN_three_iff.mp wu) (hasHilbertWeakGradientN_three_iff.mp wv)
    (hasHilbertWeakGradientN_three_iff.mp wa) (hasHilbertWeakGradientN_three_iff.mp wb)
  simpa only [real_column,Complex.re_sum] using congrArg Complex.re dir

private theorem tail_graph_pair (k : ℕ) (I : F →L[ℝ] H)
    (T : energyGraph 3 I → energyGraph 3 I)
    (tr : ∀ w, energyTransverse I (T w) = angularTail k (energyTransverse I w))
    (val : ∀ w, energyValue I (T w) = angularTail k (energyValue I w))
    (w v : energyGraph 3 I) : inner ℝ (T w) v = inner ℝ w (T v) := by
  refine tail_graph_pair_of_rows I (T w) v w (T v) ?_ ?_
  · rw [tr w,tr v]
    exact tail_pair k (energyTransverse I w) (energyTransverse I v)
  let g := fun u : energyGraph 3 I => fun i => energyGradient I i u
  exact tail_column_kinetic k (energyValue I w) (energyValue I v)
    (energyValue I (T w)) (energyValue I (T v)) (g w) (g v) (g (T w)) (g (T v))
    (energyValue_gradient I w) (energyValue_gradient I v)
    (energyValue_gradient I (T w)) (energyValue_gradient I (T v)) (val w) (val v)

private theorem tail_graph (k : ℕ) (E : F →L[ℂ] H) :
    let I := E.restrictScalars ℝ
    ∃ T : energyGraph 3 I → energyGraph 3 I,
      (∀ w, energyValue I (T w) = angularTail k (energyValue I w)) ∧
      ∀ w v, inner ℝ (T w) v = inner ℝ w (T v) := by
  intro I
  choose T tr val using (fun w : energyGraph 3 I => tail_graph_row k E w)
  exact ⟨T,val,tail_graph_pair k I T tr val⟩

/-- The real form multiplier A need not be complex linear. Moving the
projection past its mask on the graph uses injectivity of E and the
actual complex ambient gate. There is no operator bound on the increment. -/
theorem oneHole_tail_squared_law (k : ℕ) (E : F →L[ℂ] H) (K₀ : H →L[ℂ] H) :
    let I := E.restrictScalars ℝ
    let K := K₀.restrictScalars ℝ
    ∀ (inj : Function.Injective I) (A : F →L[ℝ] F) (compat : I.comp A = K.comp I)
      (D : F → Prop), (∀ f, D (A (A f))) →
    ∀ (w : energyGraph 3 I) (G : Column 3 H) (U : Set Phys),
      (∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
        (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0) →
    ∀ φ : Cutoff 3, tsupport (⇑φ) ⊆ U →
    ∃ v : energyGraph 3 I,
      energyValue I v = angularTail k (cutColumn φ (energyValue I w)) ∧
      ∀ t : energyGraph 3 I,
        let θ := transverseMask I A K compat (transverseMask I A K compat t)
        inner ℝ v θ = inner ℝ (angularTail k (cutColumn φ G - chartError I φ w))
          (energyValue I θ) := by
  intro I K inj A compat D range w G U base φ inside
  obtain ⟨T,val,pair⟩ := tail_graph k E
  have commute (t : energyGraph 3 I) :
      T (transverseMask I A K compat t) = transverseMask I A K compat (T t) := by
    apply energyValue_injective I inj
    rw [val,transverseMask_value,transverseMask_value,val]
    exact tail_over_map k K₀ _
  refine ⟨T (cutEnergy I φ w),by rw [val,cutEnergy_value],?_⟩
  intro t θ
  rw [pair,tail_pair,← val θ]
  unfold θ
  rw [commute,commute]
  exact tail_cut_law I A K compat D range w G U base φ inside (T t)

end ThermalCrystals.Ground.LiftRegularity
