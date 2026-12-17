import ThermalCrystals.Ground.OriginPairHessianLocal
import ThermalCrystals.Ground.TheoremJRowSplitPair
import ThermalCrystals.Ground.TheoremJPairDerivBridge

/-! Simultaneous physical pair entries for rows 3 and 6.
Apply to φ ∘ θ after origin_obstruction, before any remaining refinements. -/
noncomputable section
set_option autoImplicit false
open Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)

/-- E is the first-tag Taylor coefficient, already carrying its minus sign.
Choose H to be the free matrix itself in Pieces. The second-tag increment
appears with positive sign inside the parenthesized row 3. -/
theorem origin_pair_field (green : T.TestGreen) {φ : ℕ → ℕ} (mono : StrictMono φ)
    {L : ℝ} (hL : 0 < L) (cut : L < ‖R-c‖ / 2) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
    ∃ (E : Fin 3 → Phys → ℝ) (E₀ : Fin 3 → ℝ) (Q : Fin 3 → Phys → ℝ)
      (w : Phys → ℂ) (C : ℝ),
      PairFieldExpansion E E₀ (fun i => cfinalGDHessian (fun z => ‖z‖⁻¹) (c-R) i) Q ∧
      0 ≤ C ∧ Continuous w ∧ (∀ y, ‖w y‖ ≤ C * ‖y‖) ∧
      (∀ i y, ‖y‖ ≤ L → Tendsto (fun n =>
        pairCoeff (S(φ (χ n)).lift (green (φ (χ n))).value) (R-c) y 1 (fun _ => i))
        atTop (𝓝 (E i y))) ∧
      (∀ y : Phys, ‖y‖ ≤ L → Tendsto (fun n =>
        (twoHoleSelectedPairIncrement (green (φ (χ n))) (cellPoint S(φ (χ n)) c)
          (cellPoint S(φ (χ n)) R) 0 y : ℂ)) atTop (𝓝 (w y))) ∧
      (∀ n (y : Phys), ‖y‖ ≤ L →
        |twoHoleSelectedPairIncrement (green (φ (χ n))) (cellPoint S(φ (χ n)) c)
          (cellPoint S(φ (χ n)) R) 0 y| ≤ C * ‖y‖) := by
  have ne : R-c ≠ 0 := sub_ne_zero.mpr T.pair.ne_centre
  obtain ⟨N,C,nn,bound⟩ := pairLift_bounds theoremJ_pairDeriv_bounded_of_m6 Λ ne 4
  have sizes : Tendsto (fun n => T.seq.size (φ n)) atTop atTop :=
    T.seq.size_tendsto.comp mono.tendsto_atTop
  obtain ⟨m,large⟩ := eventually_atTop.mp (sizes.eventually_ge_atTop N)
  let F := fun n => S(φ (n+m)).lift (green (φ (n+m))).value
  have deriv := fun (n : ℕ) => bound _ (T.seq.size_pos (φ (n+m)))
    (large (n+m) (Nat.le_add_left m n)) (T.seq.ensemble (φ (n+m))).cell.green_eq
    (green (φ (n+m)))
  obtain ⟨ν,hν,E,E₀,H,Q,_,u,pair,e,_,_,hess,_,_,_,_,_,_,inc,cont,cap⟩ :=
    pairField_limit (Ls := F) (v₀ := R-c) (ρ := ‖R-c‖/2) (CL := C) deriv hL cut
  let χ := fun n => ν n + m
  have hχ : StrictMono χ := fun _ _ h => Nat.add_lt_add_right (hν h) m
  have matchH := T.origin_pair_hessian green (mono.comp hχ) (H := H) hess
  rw [matchH] at pair
  refine ⟨χ,hχ,E,E₀,Q,fun y => (u y : ℂ),C,pair,nn,Complex.continuous_ofReal.comp cont,
    ?_,e,?_,?_⟩
  · intro y
    simpa only [Complex.norm_real,Real.norm_eq_abs] using cap y
  · intro y hy
    refine ((Complex.continuous_ofReal.tendsto _).comp (inc y hy)).congr fun n => ?_
    simp only [Function.comp_apply,twoHoleSelectedPairIncrement_eq_lift,sub_zero,F,χ]
  · intro n y hy
    rw [twoHoleSelectedPairIncrement_eq_lift,sub_zero]
    have hx : R-c ∈ ball (R-c) (‖R-c‖/2) := mem_ball_self (hL.trans cut)
    have hz : R-c+y ∈ ball (R-c) (‖R-c‖/2) := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
      exact hy.trans_lt cut
    have d (w : Phys) (hw : w ∈ ball (R-c) (‖R-c‖/2)) :
        ContDiffAt ℝ 1 (F (ν n)) w ∧ ‖iteratedFDeriv ℝ 1 (F (ν n)) w‖ ≤ C := by
      have h := deriv (ν n) 1 le_rfl (by norm_num) w hw
      exact ⟨by exact_mod_cast h.1,h.2⟩
    have step := (convex_ball (R-c) (‖R-c‖/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (d w hw).1.differentiableAt one_ne_zero)
      (fun w hw => by rw [← norm_iteratedFDeriv_one]; exact (d w hw).2) hx hz
    rw [add_sub_cancel_left,Real.norm_eq_abs] at step
    exact step

end ThermalCrystals.Ground.CFinalGDRetained
