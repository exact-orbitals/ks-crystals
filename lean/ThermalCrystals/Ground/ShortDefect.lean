import ThermalCrystals.Ground.ShortMeasured

/-! The tested Taylor remainder depends only on the physical coefficients. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Nat InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Replace the bounded extension by the actual Taylor defect on the test's
support, before integrating over the first-tag sphere. -/
theorem defect_eq {green : T.TestGreen} {s : ℝ} {j : ℕ} {ξ : T.TestColumn j}
    {Cm : ℝ} {γ : (t : ℕ) → (Fin t → Fin 3) → SectorConfig N(j) → ℝ}
    {G : Set (ColumnIndex' N(j))} (b : Fin (2*T.q+1)) (z : Chart T.q)
    (carry : ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 → p ∈ G)
    (agree : ∀ p ∈ G, ∀ t, 1 ≤ t → t ≤ T.q+8 → ∀ ι : Fin t → Fin 3,
      T.lowerCoeff green j t ι p.2.2.2 = Cm * γ t ι p.2.2.2) :
    let P := fun y => pairTaylorFn (S(j).lift (green j).value) (R - c + y)
    let f := fun y x => (T.seq.ensemble j).firstTagSymbol (T.two j) (green j) c R s x y
    let rem := fun y x (p : ColumnIndex' N(j)) => f y x p -
      ∑ t ∈ Finset.range (T.q+8+1), ∑ ι : Fin t → Fin 3,
        ((t ! : ℝ)⁻¹ * ∏ i, x (ι i)) * symbolCoeff Cm γ (P y) t ι p
    (∀ x : Phys, ‖x‖ = ‖z.1‖ → BddSymbol (G.indicator (rem z.2 x))) →
      remTerm T.q b ‖z.1‖ ξ
        (fun x => (T.seq.ensemble j).twoHoleChartColumn (T.two j) c R (x,z.2)) G (rem z.2) =
        T.measuredDefect green s j ξ b z := by
  intro P f rem bound
  have same (x : Phys) (p : ColumnIndex' N(j)) (hp : p ∈ G) :
      rem z.2 x p = T.tagDefect green s j z.2 x p := by
    dsimp only [rem,f,P,tagDefect]
    congr 1
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun ι _ => ?_
    unfold symbolCoeff
    by_cases h : t = 0
    · rw [if_pos h,if_pos h]
    have le := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [if_neg h,if_neg h,one_mul,agree p hp t (Nat.pos_of_ne_zero h) le ι]
  unfold remTerm measuredDefect
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  let x := ‖z.1‖ • (ω : Phys)
  let v := (T.seq.ensemble j).twoHoleChartColumn (T.two j) c R (x,z.2)
  have hx : ‖x‖ = ‖z.1‖ := by
    simp only [x,norm_smul,norm_norm,norm_eq_of_mem_sphere ω,mul_one]
  have hf := bound x hx
  refine congrArg (fun a : ℂ => (Yk ⟨T.q,b⟩ ω : ℂ) * a)
    ((inner_spectatorMul'_left hf ξ v).trans
      (testedSymbol_eq (ξ := ξ) v (g := T.tagDefect green s j z.2 x) hf ?_))
  filter_upwards [carry] with p hp nz
  rw [Set.indicator_of_mem (hp nz)]
  exact same x p (hp nz)

end ThermalCrystals.Ground.CFinalGDRetained
