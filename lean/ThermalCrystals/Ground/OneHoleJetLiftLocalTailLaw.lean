module

public import ThermalCrystals.Ground.AngularChartTest
public import ThermalCrystals.Ground.AngularDirichlet
public import ThermalCrystals.Ground.LiftColumnCut
public import ThermalCrystals.Ground.LiftSecondTagForm
public import ThermalCrystals.Ground.OneHoleJetLiftIMS
public import ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery

/-! # The angular tail in the kinetic pairings

The projection on the angular degrees at least `k` is symmetric in `L²` and in the Dirichlet
form, commutes with radial cutoffs, and acts on the energy graph. A column is determined by its
pairings with the values of the free energy graph. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity

section Pairing

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem id_compLpL {n : ℕ} (u : Column n H) :
    (ContinuousLinearMap.id ℝ H).compLpL 2 volume u = u := by
  apply Lp.ext
  exact (ContinuousLinearMap.id ℝ H).coeFn_compLpL u

private theorem real_column (u v : Column 3 H) :
    inner ℝ u v = (inner ℂ u v).re := by
  calc
    inner ℝ u v = ∫ x : Euclid 3, inner ℝ (u x) (v x) := L2.inner_def (𝕜 := ℝ) u v
    _ = ∫ x : Euclid 3, (inner ℂ (u x) (v x)).re :=
      integral_congr_ae (.of_forall fun x => real_inner_eq_re_inner ℂ (u x) (v x))
    _ = (inner ℂ u v).re := by
      rw [L2.inner_def]
      exact integral_re (L2.integrable_inner (𝕜 := ℂ) u v)

variable [CompleteSpace H]

/-- The projection to the angular degrees above `k` is symmetric for the real inner product. -/
theorem inner_angularTail (k : ℕ) (u v : Column 3 H) :
    inner ℝ (angularTail k u) v = inner ℝ u (angularTail k v) := by
  rw [real_column,real_column,inner_angularTail_left]

theorem angularTail_radial_cut (k : ℕ) (φ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, φ x = p ‖x‖) (u : Column 3 H) :
    angularTail k (cutColumn φ u) = cutColumn φ (angularTail k u) := by
  obtain ⟨p,hp⟩ := rad
  let f := fun r => (p r : ℂ)
  have eq (v : Column 3 H) :
      ⇑(tagCutMap φ v) =ᵐ[volume] fun x => f ‖x‖ • v x := by
    filter_upwards [cutColumn_ae φ v] with x hx
    change cutColumn φ v x = _
    simp only [hx,hp,f,Complex.coe_smul]
  have mem (v : Column 3 H) : MemLp (fun x => f ‖x‖ • v x) 2 volume :=
    (Lp.memLp (tagCutMap φ v)).ae_eq (eq v)
  have rep (v : Column 3 H) : tagCutMap φ v = (mem v).toLp _ :=
    Lp.ext ((eq v).trans (mem v).coeFn_toLp.symm)
  have proj (d : ℕ) : angularProj d (tagCutMap φ u) = tagCutMap φ (angularProj d u) := by
    rw [rep,rep]
    exact angularProj_radial_smul d f u (mem u) (mem _)
  change angularTail k (tagCutMap φ u) = tagCutMap φ (angularTail k u)
  simp only [angularTail,sub_apply,one_apply_eq_self,sum_apply,map_sub,map_sum,proj]

end Pairing

section RealGraph
variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Fix the canonical graph pairing before restricting the two complex fibres.
/-- The real inner product of the conormal energy graph. -/
abbrev tailLawGraphInner (n : ℕ) (I : F →L[ℝ] H) : Inner ℝ (energyGraph n I) :=
  inferInstance

omit [CompleteSpace F] in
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

-- Apply the Dirichlet identity to the ambient columns.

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
    exact inner_angularTail k (energyTransverse I w) (energyTransverse I v)
  let g := fun u : energyGraph 3 I => fun i => energyGradient I i u
  exact tail_column_kinetic k (energyValue I w) (energyValue I v)
    (energyValue I (T w)) (energyValue I (T v)) (g w) (g v) (g (T w)) (g (T v))
    (energyValue_gradient I w) (energyValue_gradient I v)
    (energyValue_gradient I (T w)) (energyValue_gradient I (T v)) (val w) (val v)

theorem exists_angularTail_graph (k : ℕ) (E : F →L[ℂ] H) :
    let I := E.restrictScalars ℝ
    ∃ T : energyGraph 3 I → energyGraph 3 I,
      (∀ w, energyValue I (T w) = angularTail k (energyValue I w)) ∧
      ∀ w v, inner ℝ (T w) v = inner ℝ w (T v) := by
  intro I
  choose T tr val using (fun w : energyGraph 3 I => tail_graph_row k E w)
  exact ⟨T,val,tail_graph_pair k I T tr val⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem eq_of_inner_energyValue (u v : Column 3 H) :
    let I := (ContinuousLinearMap.id ℂ H).restrictScalars ℝ
    (∀ z : energyGraph 3 I, inner ℝ u (energyValue I z) = inner ℝ v (energyValue I z)) →
      u = v := by
  intro I pair
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro ψ s c
  apply ext_inner_right ℝ
  intro b
  let t := jetColumn (fun x => ψ x • b)
  let d := fun i : Fin 3 => jetColumn (fun x => fderiv ℝ ψ x (EuclideanSpace.single i (1:ℝ)) • b)
  have idt : I.compLpL 2 volume t = t := id_compLpL t
  let z := energyOf I t d (by rw [idt]; exact testPairing_tensor ψ s c b)
  have read : energyValue I z = t := idt
  have test := pair z
  rw [read] at test
  rw [← testPairing_pair ψ s.continuous c b u,← testPairing_pair ψ s.continuous c b v]
  -- The column inner product is the L2 one on the real structure of `H`.
  have comm (w : Column 3 H) : inner ℝ t w = inner ℝ w t :=
    @real_inner_comm _ _ MeasureTheory.L2.innerProductSpace w t
  rw [comm u,comm v]
  exact test

end ThermalCrystals.Ground.LiftRegularity
