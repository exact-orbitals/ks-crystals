import ThermalCrystals.Ground.GenericConormalWordSources

/-! # The original compact-test equation at every conormal word -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine

/-- The original inhomogeneity applied to the formal signed adjoints, retaining
`−(Λ+3)` for dilation and the signed rotation derivative for each letter. -/
def conormalTransportedSource {Q : Type*} (S : (Phys → ℝ) → Q → ℂ) : List ConormalGenerator → (Phys → ℝ) → Q → ℂ
  | [],φ,a => S φ a
  | v::w,φ,a => -conormalTransportedSource S w (v.adjointTest φ) a

namespace ConormalChartColumns
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "μ" => (volume : Measure Phys)

theorem sum_neg_flatMap {T : Type*} (xs : List T) (V : T → List T) (X Y : T → ℂ)
    (single : ∀ s∈xs, -X s=((V s).map Y).sum) : -((xs.map X).sum)=((xs.flatMap V).map Y).sum := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,neg_add]
    rw [single t (List.mem_cons_self ..),ih (fun s hs => single s (List.mem_cons_of_mem _ hs))]

/-- Only the original equation for the empty word is supplied. Every other row is
derived from it, on the physical distributional derivatives: the residual is the
original transported source plus an explicit finite sum of strictly shorter native
Hamiltonian, point-pole and differentiated form integrals. -/
theorem original_word_equation {E : Q →L[ℂ] H} (inj : Function.Injective E) {N : ℕ} (C : ConormalChartColumns E N)
    {U : Set Phys} {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R) (Z : ℝ) (F : ConormalChartForm Q U)
    (S : (Phys → ℝ) → Q → ℂ) (base : TagFormEquation E U Z F.val (C.column []) S)
    (word : List ConormalGenerator) (legal : word.length≤N) :
    TagFormEquation E U Z F.val (C.column word) (fun φ a => conormalTransportedSource S word φ a +
      ((conormalWordSources word).map (fun s => C.term F Z s φ a)).sum) := by
  induction word with
  | nil => simpa only [conormalTransportedSource,conormalWordSources,List.map_nil,List.sum_nil,add_zero] using base
  | cons v w ih =>
    have prev : w.length<N := by simpa using legal
    obtain ⟨B,hB,cap⟩ := F.bound 1
    have Fc (x : Phys) (hx : x∈U) : ‖F.val x‖≤B := by
      apply ContinuousLinearMap.opNorm_le_bound _ hB
      intro f
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro h
      simpa only [norm_iteratedFDeriv_zero] using cap 0 (by norm_num) x hx f h
    obtain ⟨G,jet,step⟩ := v.tagFormEquation_successor E inj ho Z F.val F.smooth hB Fc
      (fun x hx f h => by simpa only [norm_iteratedFDeriv_one] using cap 1 le_rfl x hx f h)
    have governing := step ((Lp.memLp _).locallyIntegrable (by norm_num)) ((Lp.memLp _).locallyIntegrable (by norm_num))
      (E.comp_memLp (C.column w)) (fun j => Lp.memLp (C.dx w j)) (C.weak w prev) (C.successor v w prev) _ (ih prev.le)
    intro φ hs hc inside a
    rw [governing φ hs hc inside a]
    have moved := sum_neg_flatMap (conormalWordSources w) (fun s => s.differentiate v)
      (fun s => C.term F Z s (v.adjointTest φ) a) (fun s => C.term F Z s φ a)
      (fun s h => C.term_adjoint F Z inj ho ball v s ((conormalWordSources_shorter w s h).trans prev) φ hs hc inside a)
    have G_read : (∫ x : Phys, φ x • G x a (C.column w x))=conormalWordFormPair F [v] φ a (C.column w) := by
      apply integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x∈U
      · rw [(jet x hx).2 a (C.column w x)];rfl
      · simp [image_eq_zero_of_notMem_tsupport (fun hi => hx (inside hi))]
    dsimp only
    rw [neg_add,moved,G_read]
    simp only [conormalTransportedSource,conormalWordSources,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,term,conormalTagPair,conormalPolePair]
    module

end ConormalChartColumns
end ThermalCrystals.Ground.ColumnEngine
