import ThermalCrystals.Ground.OriginTestedLocal
import ThermalCrystals.Ground.TheoremJPhysicalStatements

/-! Read the contracted degree q+1 trace throughout a common receiver ball. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "Idx" => Fin (2*(T.q+1)+1)

/-- The radius works for all retained tests and subsequences. The sum at
y = 0 is the physical leading trace used by the detector. -/
theorem axis_profile (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ∃ B > (0 : ℝ), B ≤ L ∧ ∀ {φ : ℕ → ℕ}, StrictMono φ →
      ∀ (Ξ : ∀ n, T.TestColumn (φ n)),
      (∀ᶠ n in atTop, (T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
        (Ξ n) = Ξ n) →
      ∀ (b : Fin (2*T.q+1)) (u : ℕ → Idx → Chart (T.q+1) → ℂ),
      (∀ᶠ n in atTop, ∀ a, ContinuousOn (u n a) (ball 0 L) ∧
        u n a =ᵐ[volume.restrict (ball 0 L)]
          (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R (T.q+1) a (Ξ n)) →
      ∀ (j : Fin 3) (f : Phys → ℂ),
      (∀ y : Phys, ‖y‖ < L → Tendsto (fun n => ∑ a : Idx,
        (theoremJ_gradCoeff T.q a b j : ℂ) * u n a (0,y)) atTop (𝓝 (f y))) →
      ∀ y : Phys, ‖y‖ < B → Tendsto (fun n => inner ℂ (Ξ n)
        (∑ a : Idx, (theoremJ_gradCoeff T.q a b j : ℂ) •
          (T.seq.ensemble (φ n)).twoHoleSecondTrace (T.two (φ n)) c R Z
            (M.charge T.p.1) s (T.q+1) a y)) atTop (𝓝 (f y)) := by
  obtain ⟨B,hB,read⟩ := T.tested_axis_cap jet h4 hs (T.q+1)
  refine ⟨min L B,lt_min hL hB,min_le_left _ _,?_⟩
  intro φ mono Ξ fixed b u rep j f conv y hy
  refine (conv y (hy.trans_le (min_le_left _ _))).congr' ?_
  filter_upwards [mono.tendsto_atTop.eventually read,fixed,rep] with n hn hf hu
  simp only [inner_sum,inner_smul_right]
  refine Finset.sum_congr rfl fun a _ => congrArg (fun w : ℂ =>
    (theoremJ_gradCoeff T.q a b j : ℂ) * w) ?_
  have sub := ball_subset_ball (x := (0 : Chart (T.q+1))) (min_le_left L B)
  have e := hn a (Ξ n) hf (min L B) (min_le_right _ _) (u n a)
    ((hu a).1.mono sub) (ae_restrict_of_ae_restrict_of_subset sub (hu a).2) y hy
  let S := Λ.supercell (T.seq.size (φ n)) (T.seq.size_pos (φ n))
  let J := (T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
  let v := (T.seq.ensemble (φ n)).twoHoleSecondTrace (T.two (φ n)) c R Z
    (M.charge T.p.1) s (T.q+1) a y
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_twoHoleSmoothMask S (M.q*T.seq.size (φ n)^3-2) (cellPoint S c)
      (cellPoint S R) (2*s/(T.seq.size (φ n):ℝ))) (Ξ n) v
  change inner ℂ (J (Ξ n)) v = inner ℂ (Ξ n) (J v) at sym
  change J (Ξ n) = Ξ n at hf
  rw [hf] at sym
  exact e.trans sym.symm

end ThermalCrystals.Ground.CFinalGDRetained
