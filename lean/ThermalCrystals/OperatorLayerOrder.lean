import ThermalCrystals.LatticeSums
import Mathlib.Order.SuccPred.LinearLocallyFinite

open MeasureTheory Filter Set Topology
noncomputable section
namespace ThermalCrystals.OperatorLayerOrder

/-- A countably infinite linear order with finite initial segments has order type ℕ.
This elementary ordering lemma will enumerate the free kinetic modes with multiplicity. -/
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
  letI : OrderBot α := { bot := m, bot_le := hmin }
  letI : NoMaxOrder α := ⟨fun a => by
    by_contra! h
    exact Set.infinite_univ ((hfin a).subset (fun x _ => h x))⟩
  letI : LocallyFiniteOrder α := LocallyFiniteOrder.ofFiniteIcc (fun _ b =>
    (hfin b).subset (fun _ hx => hx.2))
  letI : SuccOrder α := LinearLocallyFiniteOrder.succOrder α
  letI : PredOrder α := LinearLocallyFiniteOrder.predOrder α
  let e : α ≃o ℕ := orderIsoNatOfLinearSuccPredArch
  exact ⟨e.symm.toEquiv, e.symm.strictMono⟩

/-- The free kinetic spectrum has an increasing enumeration, including every multiplicity.
No sorting of density-matrix zero slots is asserted. -/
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
  letI : Infinite α := Infinite.of_injective e e.injective
  obtain ⟨g, hg⟩ := exists_strictMono_equiv_of_finite_Iic α hfin
  refine ⟨g.trans e.symm, ?_⟩
  intro i j hij
  have h := Prod.Lex.monotone_fst (g i).1 (g j).1 (hg.monotone hij)
  have hgi : f (e.symm (g i)) = (g i).1 := congrArg Subtype.val (e.apply_symm_apply (g i))
  have hgj : f (e.symm (g j)) = (g j).1 := congrArg Subtype.val (e.apply_symm_apply (g j))
  change (ofLex (f (e.symm (g i)))).1 ≤ (ofLex (f (e.symm (g j)))).1
  rw [hgi, hgj]
  exact h

/-- The mode-count estimate gives a uniform lower growth condition for every increasing
kinetic enumeration. The constants depend only on the lattice. -/
theorem ordered_mode_count (L : Lattice) : ∃ C : ℝ, 0 < C ∧
    ∀ κ ∈ BZ, ∀ e : ℕ ≃ (Fin 3 → ℤ), Monotone (fun j => L.kin κ (e j)) →
      ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ≤ C * (1 + L.kin κ (e j)) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := card_kin_le L
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
  intro κ hκ e he j
  classical
  let S := (Finset.range (j + 1)).image e
  have hSc : S.card = j + 1 := by simp [S, Finset.card_image_of_injective _ e.injective]
  have hsub : (S : Set (Fin 3 → ℤ)) ⊆ {m | L.kin κ m ≤ L.kin κ (e j)} := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    exact he (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hc := hC κ hκ (L.kin κ (e j)) (kin_nonneg L κ _)
  have hn : j + 1 ≤ Nat.card {m : Fin 3 → ℤ | L.kin κ m ≤ L.kin κ (e j)} := by
    rw [Nat.card_coe_set_eq]
    calc
      j + 1 = S.card := hSc.symm
      _ = (S : Set (Fin 3 → ℤ)).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ _ := Set.ncard_le_ncard hsub hc.1
  have hnr : ((j + 1 : ℕ) : ℝ) ≤ (Nat.card {m : Fin 3 → ℤ | L.kin κ m ≤ L.kin κ (e j)} : ℝ) := by
    exact_mod_cast hn
  exact (hnr.trans hc.2).trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
    (Real.rpow_nonneg (by linarith [kin_nonneg L κ (e j)]) _))

end ThermalCrystals.OperatorLayerOrder
