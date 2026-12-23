module

public import ThermalCrystals.LatticeSums
public import Mathlib.Order.SuccPred.LinearLocallyFinite

/-! The free kinetic levels can be listed in increasing order with their multiplicities. -/

open MeasureTheory Filter Set Topology
@[expose] public noncomputable section
namespace ThermalCrystals.OperatorLayerOrder

/-- A countably infinite linear order with finite initial segments has the order type of `ℕ`. -/
theorem exists_strictMono_equiv_of_finite_Iic (α : Type*) [LinearOrder α] [Infinite α]
    (hfin : ∀ a : α, (Set.Iic a).Finite) : ∃ e : ℕ ≃ α, StrictMono e := by
  classical
  let a₀ : α := Classical.arbitrary α
  let s := (hfin a₀).toFinset
  have hs : s.Nonempty := ⟨a₀, by simp [s]⟩
  let m := s.min' hs
  have hm : m ≤ a₀ := by
    have hmem := Finset.min'_mem s hs
    simpa [m, s] using hmem
  have hmin : ∀ a : α, m ≤ a := by
    intro a
    by_cases ha : a ≤ a₀
    · exact Finset.min'_le s a (by simpa [s] using ha)
    · exact hm.trans (le_of_lt (lt_of_not_ge ha))
  let : OrderBot α := { bot := m, bot_le := hmin }
  let : NoMaxOrder α := ⟨fun a => by
    by_contra! h
    exact Set.infinite_univ ((hfin a).subset (fun x _ => h x))⟩
  let : LocallyFiniteOrder α := LocallyFiniteOrder.ofFiniteIcc (fun _ b =>
    (hfin b).subset (fun _ hx => hx.2))
  let : SuccOrder α := LinearLocallyFiniteOrder.succOrder α
  let : PredOrder α := LinearLocallyFiniteOrder.predOrder α
  let e : α ≃o ℕ := orderIsoNatOfLinearSuccPredArch
  exact ⟨e.symm.toEquiv, e.symm.strictMono⟩

/-- The free kinetic levels have an increasing enumeration, with multiplicities. -/
theorem exists_monotone_kin_equiv (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    ∃ e : ℕ ≃ (Fin 3 → ℤ), Monotone (fun j => L.kin κ (e j)) := by
  classical
  let f : (Fin 3 → ℤ) → ℝ ×ₗ ℕ := fun m => toLex (L.kin κ m, freeEnum.symm m)
  have hf : Function.Injective f := by
    intro m n h
    have he : freeEnum.symm m = freeEnum.symm n := congrArg (fun p : ℝ ×ₗ ℕ => (ofLex p).2) h
    exact freeEnum.symm.injective he
  let α := Set.range f
  let e : (Fin 3 → ℤ) ≃ α := Equiv.ofInjective f hf
  have hfin (b : α) : (Set.Iic b).Finite := by
    obtain ⟨C, hC⟩ := card_kin_le L
    have hb0 : 0 ≤ (ofLex b.1).1 := by
      obtain ⟨m, hm⟩ := b.2
      rw [← hm]
      exact kin_nonneg L κ m
    have hs := (hC κ hκ (ofLex b.1).1 hb0).1
    apply (hs.image e).subset
    intro a ha
    refine ⟨e.symm a, ?_, by simp⟩
    have hab := Prod.Lex.monotone_fst a.1 b.1 ha
    have hae : f (e.symm a) = a.1 := congrArg Subtype.val (e.apply_symm_apply a)
    change (ofLex (f (e.symm a))).1 ≤ (ofLex b.1).1
    rw [hae]
    exact hab
  let : Infinite α := Infinite.of_injective e e.injective
  obtain ⟨g, hg⟩ := exists_strictMono_equiv_of_finite_Iic α hfin
  refine ⟨g.trans e.symm, ?_⟩
  intro i j hij
  have h := Prod.Lex.monotone_fst (g i).1 (g j).1 (hg.monotone hij)
  have hgi : f (e.symm (g i)) = (g i).1 := congrArg Subtype.val (e.apply_symm_apply (g i))
  have hgj : f (e.symm (g j)) = (g j).1 := congrArg Subtype.val (e.apply_symm_apply (g j))
  change (ofLex (f (e.symm (g i)))).1 ≤ (ofLex (f (e.symm (g j)))).1
  rw [hgi, hgj]
  exact h

end ThermalCrystals.OperatorLayerOrder
