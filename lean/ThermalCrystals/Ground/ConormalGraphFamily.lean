module

public import ThermalCrystals.Ground.ConormalGraphCut
public import ThermalCrystals.Ground.ConormalNextWord

/-! # Finite families of the original conormal graph derivatives -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "X(" E ")" => TransverseDomain.graph (ContinuousLinearMap.compLpL 2 μ E)

namespace TransverseDomain
/-- The observed value and conormal generator of a chart graph vector. -/
def observed (E : F →L[ℂ] H) (w : X(E)) : Phys → H := E.compLp w.val.fst

/-- The conormal combination of Cartesian gradients of a graph vector. -/
def gen (E : F →L[ℂ] H) (V : ConormalGenerator) (w : X(E)) : Phys → H := V.ofGradient (fun i => w.val.snd i)

theorem observed_add (E : F →L[ℂ] H) (w z : X(E)) :
    observed E (w+z) =ᵐ[μ] fun x => observed E w x+observed E z x := by
  change ⇑((E.compLpL 2 μ) (w.val.fst+z.val.fst)) =ᵐ[μ] _
  rw [map_add]
  exact Lp.coeFn_add _ _

theorem gen_add (E : F →L[ℂ] H) (V : ConormalGenerator) (w z : X(E)) :
    gen E V (w+z) =ᵐ[μ] fun x => gen E V w x+gen E V z x := by
  have e (i : Fin 3) := Lp.coeFn_add (w.val.snd i) (z.val.snd i)
  filter_upwards [ae_all_iff.mpr e] with x hx
  change (∑ i : Fin 3, V.coeff i x • ((w.val.snd i+z.val.snd i : Lp H 2 μ) x))=_
  simp only [hx,Pi.add_apply,smul_add,Finset.sum_add_distrib,gen,ConormalGenerator.ofGradient]

end TransverseDomain
open TransverseDomain

/-- Ordinary Hilbert chart graphs through a finite conormal order, linked by
their observed derivatives. Words are ordered with outermost letter first. -/
structure ConormalGraphFamily (E : F →L[ℂ] H) (N : ℕ) where
  level : List ConormalGenerator → X(E)
  next : ∀ V w, w.length<N → observed E (level (V::w)) =ᵐ[μ] gen E V (level w)

namespace ConormalGraphFamily
variable {E : F →L[ℂ] H} {N : ℕ}

/-- A graph at order zero has no additional derivative premise. -/
def single (E : F →L[ℂ] H) (u : X(E)) : ConormalGraphFamily E 0 :=
  ⟨fun _ => u,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩

/-- The graph family whose words end in the specified conormal letter. -/
def branch (C : ConormalGraphFamily E (N+1)) (V : ConormalGenerator) : ConormalGraphFamily E N :=
  ⟨fun w => C.level (w++[V]),fun W w h => C.next W (w++[V]) (by simpa using h)⟩

/-- The restriction of a graph family to one lower order. -/
def dropLastLevel (C : ConormalGraphFamily E (N+1)) : ConormalGraphFamily E N :=
  ⟨C.level,fun v w h => C.next v w (by omega)⟩

/-- Pointwise addition of two finite graph families. -/
def addFamilies (C A : ConormalGraphFamily E N) : ConormalGraphFamily E N :=
  ⟨fun w => C.level w+A.level w,fun v w h => by
    filter_upwards [observed_add E (C.level (v::w)) (A.level (v::w)),C.next v w h,A.next v w h,
      gen_add E v (C.level w) (A.level w)] with x hv hc ha hg
    exact hv.trans ((congrArg₂ (·+·) hc ha).trans hg.symm)⟩

/-- The root graph and its derivative branches assembled by the last letter of a word. -/
def glueLevel (root : X(E)) (branch : ConormalGenerator → ConormalGraphFamily E N) (w : List ConormalGenerator) : X(E) :=
  w.reverseRecOn root (fun w last _ => (branch last).level w)

theorem glue_nil (root : X(E)) (branch : ConormalGenerator → ConormalGraphFamily E N) : glueLevel root branch []=root := by
  simp [glueLevel]

private theorem glue_append (root : X(E)) (branch : ConormalGenerator → ConormalGraphFamily E N) (w : List ConormalGenerator) (v : ConormalGenerator) :
    glueLevel root branch (w++[v])=(branch v).level w := by
  simp [glueLevel]

/-- The graph family assembled from its root and first derivative families. -/
def glueBranches (root : X(E)) (branch : ConormalGenerator → ConormalGraphFamily E N)
    (agree : ∀ v, observed E ((branch v).level []) =ᵐ[μ] gen E v root) : ConormalGraphFamily E (N+1) where
  level := glueLevel root branch
  next V w := by
    induction w using List.reverseRecOn with
    | nil => intro _;rw [glue_nil,show [V]=[]++[V] from rfl,glue_append];exact agree V
    | append_singleton l v _ =>
      intro h
      rw [show V::(l++[v])=(V::l)++[v] from rfl,glue_append,glue_append]
      exact (branch v).next V l (by simpa using h)

theorem observed_off (C : ConormalGraphFamily E N) (U : Set Phys) (op : IsOpen U)
    (off : ∀ᵐ x ∂μ, x∈U → observed E (C.level []) x=0) (w : List ConormalGenerator) (h : w.length≤N) :
    ∀ᵐ x ∂μ, x∈U → observed E (C.level w) x=0 := by
  induction w with
  | nil => exact off
  | cons V w ih =>
    have lt : w.length<N := by simpa using h
    let z := C.level w
    let g := fun i : Fin 3 => z.val.snd i
    have hw := (mem_graph_iff (E.compLpL 2 μ) z.val).mp z.property
    have out (i : Fin 3) := ConormalGenerator.native_gradient_off (E.compLp z.val.fst) g hw op (ih lt.le) i
    filter_upwards [C.next V w lt,ae_all_iff.mpr out] with x hx hz hi
    rw [hx]
    change (∑ i : Fin 3, V.coeff i x • g i x)=0
    simp [fun i => hz i hi]

variable [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
/-- A finite graph family gives the distributional derivatives of all words through its maximal
order. -/
def columns (C : ConormalGraphFamily E N) : ConormalChartColumns E N where
  column w := (C.level w).val.fst
  dx w i := (C.level w).val.snd i
  weak w _ := chartWeakGradient_congr_ae ((mem_graph_iff (E.compLpL 2 μ) (C.level w).val).mp (C.level w).property)
    (E.coeFn_compLp (C.level w).val.fst) (fun _ => .rfl)
  successor V w h := Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (E.coeFn_compLp (C.level (V::w)).val.fst)) (C.next V w h)

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] in
/-- Every derivative column of the finite family retains its Cartesian weak gradient. -/
theorem columns_weak (C : ConormalGraphFamily E N) (w : List ConormalGenerator) :
    HasHilbertWeakGradient (fun x => E (C.columns.column w x)) (fun i => C.columns.dx w i) :=
  chartWeakGradient_congr_ae ((mem_graph_iff (E.compLpL 2 μ) (C.level w).val).mp (C.level w).property)
    (E.coeFn_compLp (C.level w).val.fst) (fun _ => .rfl)

end ConormalGraphFamily
end ThermalCrystals.Ground.ColumnRegularity
