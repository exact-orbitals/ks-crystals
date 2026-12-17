import ThermalCrystals.Ground.G1RungTwoCompactShellPairStatements
import ThermalCrystals.Ground.G1CompactDilationMatrix
import ThermalCrystals.Ground.G1JointEulerMeasurability

/-! # Read both shell symbols and the literal tested derivative from one model -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace ThermalCrystals.Ground

open private g1_compact_symbol_bdd g1_compact_tested_functional
  from ThermalCrystals.Ground.G1CompactDilationMatrix

/-- Derive the two symbol measurability goals and the scalar matrix
identity simultaneously, on the original shell. -/
theorem g1_rungTwo_compact_shell_pair_holds : g1_rungTwo_compact_shell_pair_statement := by
  classical
  intro S n D _ _ _ _ _ X Y hX hY q hq a ha F hF b he O W hO hW hOX hWY C b₁ hcap
  let L := X ×ˢ Y
  let A := O ×ˢ W
  have hL : IsOpen L := hX.prod hY
  have hA : MeasurableSet A := hO.prod hW
  have hAL : A ⊆ L := fun _ hz => ⟨hOX hz.1, hWY hz.2⟩
  let N (j : ℕ) (z : Phys × Phys) (p : ColumnIndex' n) := a p * g1JointFirstEuler j F z (q p)
  obtain ⟨hFibre, hMeas⟩ := g1_joint_euler_measurability_holds hX hY q hq a ha.meas F hF
  have hz₀ (z : Phys × Phys) (hz : z ∈ L) : b z = N 0 z :=
    funext fun p => he z hz p
  have hz₁ (z : Phys × Phys) (hz : z ∈ L) : b₁ z = N 1 z := by
    funext p
    have hG : (fun x => b (x,z.2) p) =ᶠ[𝓝 z.1] (fun x => N 0 (x,z.2) p) :=
      (hX.eventually_mem hz.1).mono fun x hx => congrFun (hz₀ (x,z.2) ⟨hx,hz.2⟩) p
    change fderiv ℝ (fun x => b (x,z.2) p) z.1 z.1 = _
    rw [Filter.EventuallyEq.fderiv_eq hG]
    exact hFibre 1 p z.2 hz.2 z.1 hz.1
  have hInd (u v : Phys × Phys → ColumnIndex' n → ℝ) (huv : EqOn u v L) :
      (fun e : (Phys × Phys) × ColumnIndex' n => A.indicator (fun z => u z e.2) e.1) =
        (fun e => A.indicator (fun z => v z e.2) e.1) := by
    funext e
    by_cases heA : e.1 ∈ A
    · simp only [indicator_of_mem heA, huv (hAL heA)]
    · simp only [indicator_of_notMem heA]
  refine ⟨?_, ?_, ?_, hcap, ?_⟩
  · change Measurable (fun e : (Phys × Phys) × ColumnIndex' n => A.indicator (fun z => b z e.2) e.1)
    rw [hInd b (N 0) hz₀]
    exact hMeas 0 hA hAL
  · change Measurable (fun e : (Phys × Phys) × ColumnIndex' n => A.indicator (fun z => b₁ z e.2) e.1)
    rw [hInd b₁ (N 1) hz₁]
    exact hMeas 1 hA hAL
  · intro z hz
    rw [hz₀ z (hAL hz), hz₁ z (hAL hz)]
    exact ⟨g1_compact_symbol_bdd hq ha _, g1_compact_symbol_bdd hq ha _⟩
  · filter_upwards [ae_restrict_mem hW] with y hy
    have hyY : y ∈ Y := hWY hy
    have hFxy : ContDiffOn ℝ ∞ (fun x => F (x,y)) X :=
      hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x hx => ⟨hx,hyY⟩)
    have htest (u v : ColumnSpace' S n) :
        ∃ L₀ : C(D, ℝ) →L[ℝ] ℝ, ∀ (x : Phys), x ∈ X → ∀ j : ℕ,
          L₀ (g1JointFirstEuler j F (x,y)) =
            (⟪u, spectatorMul' S n (N j (x,y)) v⟫_ℂ).re := by
      obtain ⟨L₀, hL₀⟩ := g1_compact_tested_functional hq ha u v
      exact ⟨L₀, fun x _ j => hL₀ (g1JointFirstEuler j F (x,y))⟩
    have heq (u v : ColumnSpace' S n) (L₀ : C(D, ℝ) →L[ℝ] ℝ)
        (hL₀ : ∀ x ∈ X, L₀ (F (x,y)) = (⟪u, spectatorMul' S n (N 0 (x,y)) v⟫_ℂ).re) :
        EqOn (fun x => (⟪u, spectatorMul' S n (b (x,y)) v⟫_ℂ).re)
          (fun x => L₀ (F (x,y))) X := by
      intro x hx
      exact (congrArg (fun m => (⟪u, spectatorMul' S n m v⟫_ℂ).re)
        (hz₀ (x,y) ⟨hx,hyY⟩)).trans (hL₀ x hx).symm
    refine ⟨?_,?_⟩
    · intro u v
      obtain ⟨L₀,hL₀⟩ := htest u v
      exact ((L₀.contDiff.comp_contDiffOn hFxy).congr
        (heq u v L₀ (fun x hx => hL₀ x hx 0))).mono hOX
    · intro x hx u v
      obtain ⟨L₀,hL₀⟩ := htest u v
      have hxX := hOX hx
      have hxL : (x,y) ∈ L := ⟨hxX,hyY⟩
      have hg := ((hF.contDiffAt (hL.mem_nhds hxL)).differentiableAt (by simp)).hasFDerivAt.comp
        x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
      have hf := L₀.hasFDerivAt.comp x hg
      have hf' : fderiv ℝ (fun z : Phys => L₀ (F (z,y))) x x =
          L₀ (g1JointFirstEuler 1 F (x,y)) :=
        congrArg (fun T : Phys →L[ℝ] ℝ => T x) hf.fderiv
      have he : (fun z => (⟪u, spectatorMul' S n (b (z,y)) v⟫_ℂ).re) =ᶠ[𝓝 x]
          (fun z => L₀ (F (z,y))) := by
        filter_upwards [hX.eventually_mem hxX] with z hz
        exact heq u v L₀ (fun x hx => hL₀ x hx 0) hz
      calc
        _ = (⟪u, spectatorMul' S n (N 1 (x,y)) v⟫_ℂ).re :=
          congrArg (fun m => (⟪u, spectatorMul' S n m v⟫_ℂ).re) (hz₁ (x,y) hxL)
        _ = L₀ (g1JointFirstEuler 1 F (x,y)) := (hL₀ x hxX 1).symm
        _ = fderiv ℝ (fun z : Phys => L₀ (F (z,y))) x x := hf'.symm
        _ = _ := congrArg (fun T : Phys →L[ℝ] ℝ => T x) (Filter.EventuallyEq.fderiv_eq he).symm

end ThermalCrystals.Ground
