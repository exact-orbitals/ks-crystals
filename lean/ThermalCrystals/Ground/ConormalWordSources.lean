module

public import ThermalCrystals.Ground.ConormalSourceKernels

/-! # The finite source formula for each ordered conormal word -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The kinetic, Coulomb and varying-form types of conormal source term. -/
inductive ConormalSourceKind
  | tag
  | pole
  | coefficient (word : List ConormalGenerator)

/-- One summand of the differentiated original equation. -/
structure ConormalWordSource where
  factor : ℝ
  kind : ConormalSourceKind
  column : List ConormalGenerator

/-- The adjoint product rule for an existing source term. -/
def ConormalWordSource.differentiate (s : ConormalWordSource) (v : ConormalGenerator) : List ConormalWordSource :=
  match s.kind with
  | .tag => [⟨s.factor,.tag,v::s.column⟩,⟨-2*v.radialDegree*s.factor,.tag,s.column⟩,⟨-v.radialDegree*s.factor,.pole,s.column⟩]
  | .pole => [⟨s.factor,.pole,v::s.column⟩,⟨-v.radialDegree*s.factor,.pole,s.column⟩]
  | .coefficient w => [⟨s.factor,.coefficient w,v::s.column⟩,⟨s.factor,.coefficient (v::w),s.column⟩]

/-- The signed list for `V::w` includes the commutators of the original tag and
coefficient, in addition to the derivatives of every shorter summand. -/
def conormalWordSources : List ConormalGenerator → List ConormalWordSource
  | [] => []
  | v::w => (conormalWordSources w).flatMap (fun s => s.differentiate v) ++
    [⟨2*v.radialDegree,.tag,w⟩,⟨v.radialDegree,.pole,w⟩,⟨-1,.coefficient [v],w⟩]

/-- Every generated integral contains a strictly shorter original column. -/
theorem conormalWordSources_shorter (w : List ConormalGenerator) :
    ∀ s ∈ conormalWordSources w, s.column.length<w.length := by
  induction w with
  | nil => simp [conormalWordSources]
  | cons v w ih =>
    intro s hs
    simp only [conormalWordSources,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with ⟨p,hp,hs⟩ | (rfl|rfl|rfl)
    · have lt := ih p hp
      cases p with | mk c kind col =>
        cases kind <;> simp_all [ConormalWordSource.differentiate] <;> grind
    all_goals simp

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "μ" => (volume : Measure Phys)

/-- Original finite-system graph representatives. The successor is specified only
by its first distributional derivative in the ambient kinetic fibre. -/
structure ConormalChartColumns (E : Q →L[ℂ] H) (N : ℕ) where
  column : List ConormalGenerator → Lp Q 2 μ
  dx : List ConormalGenerator → Fin 3 → Lp H 2 μ
  weak : ∀ w, w.length<N → HasHilbertWeakGradient (fun x => E (column w x)) (fun j => dx w j)
  successor : ∀ v w, w.length<N → (fun x => E (column (v::w) x)) =ᵐ[μ] v.ofGradient (fun j => dx w j)

namespace ConormalChartColumns
variable {E : Q →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N) {U : Set Phys} (F : ConormalChartForm Q U) (Z : ℝ)

/-- The signed scalar-tested source associated to one term in the differentiated equation. -/
def term (s : ConormalWordSource) (φ : Phys → ℝ) (a : Q) : ℂ :=
  s.factor • match s.kind with
  | .tag => conormalTagPair Z φ (fun x => inner ℂ (E a) (E (C.column s.column x)))
  | .pole => conormalPolePair Z φ (fun x => inner ℂ (E a) (E (C.column s.column x)))
  | .coefficient w => conormalWordFormPair F w φ a (C.column s.column)

omit [TopologicalSpace.SeparableSpace Q] in
private theorem successor_weak (inj : Function.Injective E) (v : ConormalGenerator) (w : List ConormalGenerator) (h : w.length<N) :
    v.WeakDerivativeOn U (C.column w) (C.column (v::w)) := by
  apply v.weakDerivative_of_inclusion E inj ((Lp.memLp _).locallyIntegrable (by norm_num)) ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro φ s c inside
  have hw := v.weakDerivative_ofGradient U (E.comp_memLp (C.column w)) (fun j => Lp.memLp (C.dx w j)) (C.weak w h) φ s c inside
  exact hw.trans (congrArg Neg.neg (integral_congr_ae ((C.successor v w h).symm.mono fun x hx => congrArg (φ x • ·) hx)))

/-- Every summand has the signed adjoint-test transfer prescribed by its kernel, with no higher
x-derivative of the preceding column. -/
theorem term_adjoint (inj : Function.Injective E) {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R)
    (v : ConormalGenerator) (s : ConormalWordSource) (h : s.column.length<N)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (inside : tsupport φ⊆U) (a : Q) :
    -C.term F Z s (v.adjointTest φ) a = ((s.differentiate v).map (fun t => C.term F Z t φ a)).sum := by
  let L := innerSL ℂ (E a)
  let w := s.column
  let u := fun x => L (E (C.column w x))
  let z := fun x => L (E (C.column (v::w) x))
  let g := fun (j : Fin 3) x => L (C.dx w j x)
  have mu := L.comp_memLp' (E.comp_memLp (C.column w))
  have mg (j : Fin 3) := L.comp_memLp (C.dx w j)
  have weak := weakGradient_comp L (E.comp_memLp (C.column w)) (fun j => Lp.memLp (C.dx w j)) (C.weak w h)
  have eq : z=ᵐ[μ] v.ofGradient g := by
    filter_upwards [C.successor v w h] with x hx
    dsimp only [z];rw [hx]
    simp only [ConormalGenerator.ofGradient,map_sum,ContinuousLinearMap.map_smul_of_tower,g]
  obtain ⟨tag,pole⟩ := v.transport_tag_pole U Z mu mg weak eq φ hs hc inside
  cases s with | mk c kind col =>
    cases kind with
    | tag =>
      simp only [term,ConormalWordSource.differentiate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      dsimp only [Function.comp_def,z,w,L,innerSL_apply_apply] at tag
      rw [←smul_neg,tag]
      module
    | pole =>
      simp only [term,ConormalWordSource.differentiate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      dsimp only [Function.comp_def,z,w,L,innerSL_apply_apply] at pole
      rw [←smul_neg,pole]
      module
    | coefficient word =>
      have op := v.transport_word_form word ho ball F ((Lp.memLp _).locallyIntegrable (by norm_num))
        ((Lp.memLp _).locallyIntegrable (by norm_num)) (C.successor_weak inj v col h) φ hs hc inside a
      simp only [term,ConormalWordSource.differentiate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rw [←smul_neg,op,smul_add]

end ConormalChartColumns
end ThermalCrystals.Ground.ColumnRegularity
