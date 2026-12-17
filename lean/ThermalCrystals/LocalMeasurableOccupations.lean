import ThermalCrystals.LocalCompactWitness
import ThermalCrystals.LocalCanonicalPairRounding

/-! # A Borel family of canonical occupation laws at fixed spin and rank -/
noncomputable section
open Set MeasureTheory Finset
namespace ThermalCrystals.CanonicalOccupations
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Fractional mode occupations in one canonical spin block. -/
abbrev SectorOccupations (ι : Type) [Fintype ι] (q : ℕ) :=
  {v : ι → ℝ // (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ ∑ i, v i = (q : ℝ)}

/-- Select the same probability vector measurably in all occupations.
Its first moments are exact, its cardinality is fixed, and its distinct
pair moments satisfy the Hartree bound, including at repeated occupations. -/
theorem measurable_pauli_law (q : ℕ) :
    ∃ L : (v : SectorOccupations ι q) → PauliLaw v.val q,
      ∀ I, Measurable (fun v => (L v).prob I) := by
  classical
  let V := SectorOccupations ι q
  let Y := Finset ι → unitInterval
  let pr (t : V × Y) (I : Finset ι) : ℝ := t.2 I
  let occ (t : V × Y) (i : ι) : ℝ := t.1.val i
  have hp I : Continuous (fun t => pr t I) :=
    continuous_subtype_val.comp ((continuous_apply I).comp continuous_snd)
  have hv i : Continuous (fun t => occ t i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hm (f : Finset ι → ℝ) : Continuous (fun t => moment (pr t) f) :=
    continuous_finsetSum _ fun I _ => (hp I).mul continuous_const
  let R : Set (V × Y) := {t | moment (pr t) (fun _ => 1) = 1 ∧
    (∀ I, I.card ≠ q → pr t I = 0) ∧
    (∀ i, moment (pr t) (fun I => occupied I i) = occ t i) ∧
    (∀ i j, i ≠ j → moment (pr t) (fun I => occupied I i * occupied I j) ≤ occ t i * occ t j)}
  have hR : IsClosed R := by
    simp only [R,setOf_and,setOf_forall]
    apply (isClosed_eq (hm (fun _ => 1)) continuous_const).inter
    apply IsClosed.inter
    · exact isClosed_iInter fun I => isClosed_iInter fun _ => isClosed_eq (hp I) continuous_const
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_eq (hm _) (hv i)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (hm _) ((hv i).mul (hv j))
  have hne (v : V) : ∃ p : Y, (v,p) ∈ R := by
    obtain ⟨L⟩ := exists_pauli_law v.val q v.property.1 v.property.2
    have maxprob I : L.prob I ≤ 1 := by
      have h := single_le_sum (fun J _ => L.nonneg J) (mem_univ I)
      have one : ∑ J, L.prob J = 1 := by simpa [moment] using L.mass
      exact h.trans_eq one
    exact ⟨fun I => ⟨L.prob I,L.nonneg I,maxprob I⟩,L.mass,L.sector,L.mean,L.pair⟩
  obtain ⟨P,hP,hrel⟩ := BlobBudget.measurable_compact_witness R hR hne
  refine ⟨fun v => ⟨fun I => (P v I : ℝ),fun I => (P v I).property.1,(hrel v).1,
    (hrel v).2.1,(hrel v).2.2.1,(hrel v).2.2.2⟩,?_⟩
  intro I
  exact measurable_subtype_coe.comp ((measurable_pi_apply I).comp hP)

end ThermalCrystals.CanonicalOccupations
