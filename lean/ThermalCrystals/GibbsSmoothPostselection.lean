module

public import ThermalCrystals.GibbsSmoothCutoffComparison

/-! The free-energy inequality for the Gibbs state localized by a smooth symmetric function `g`.
-/

@[expose] public noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Interacting

/-- For the localized state `T`, `β` times its expected energy above the free energy is at most
its entropy plus `-log p` plus `β` times the localization error `E|∇g|² / (2p)`. -/
theorem GibbsCell.smooth_postselection {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (g : SmoothMultiplier.Rep (M.q*l^3))
    (G : SmoothMultiplier.Derivatives (Λ.supercell l hl) g) (hg : ∀ x, |g x| ≤ 1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ) = g x)
    (hp : (B.truncatedLaw g) univ ≠ 0) :
    let T := B.radialSelectedOperator g g.continuous.measurable hg
    let p := ((B.truncatedLaw g) univ).toReal
    let H := SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)
    let F := canonicalFreeEnergy B.levels
    ∃ (ι : Type) (u : HilbertBasis ι ℂ H) (q : ι → ℝ),
      (∀ j, 0 ≤ q j ∧ T (u j) = (q j:ℂ) • u j) ∧ (∑' j, ENNReal.ofReal (q j)) = 1 ∧
      ENNReal.ofReal β * (∑' j, ENNReal.ofReal ((B.levels.energy j-F) *
        (inner ℂ (B.ψ j) (T (B.ψ j))).re)) ≤
        (∑' j, ENNReal.ofReal (Real.negMulLog (q j))) + ENNReal.ofReal (-Real.log p) +
        ENNReal.ofReal (β * ((∑ i, ∑ a, ∫ x, (G.d i a x)^2 ∂B.configurationLaw) / (2*p))) := by
  intro T p H F
  let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg
  let w := fun n => canonicalGibbs B.levels n / p
  let E := fun n => B.levels.energy n - F
  let C := (∑ i, ∑ a, ∫ x, (G.d i a x)^2 ∂B.configurationLaw) / (2*p)
  have hb : 0 ≤ β := (B.temperature ▸ B.levels.beta_pos).le
  obtain ⟨ι,u,q,eigen,trace,ent⟩ := B.radialSelected_entropy g g.continuous.measurable hg hp
  refine ⟨ι,u,q,eigen,trace,?_⟩
  have h := B.radialSelected_localization g G hg symm hp ∅
  have exactEnergy : (∑' j, ENNReal.ofReal (E j*(inner ℂ (B.ψ j) (T (B.ψ j))).re)) =
      (∑' n, ENNReal.ofReal (w n * (E n * ‖v n‖^2))) + ENNReal.ofReal C := by
    exact (sum_add_tsum_compl (s:=∅) (f:=fun j => ENNReal.ofReal (E j * (inner ℂ (B.ψ j) (T (B.ψ j))).re))).symm.trans h
  change ENNReal.ofReal β * _ ≤ _ + ENNReal.ofReal (β * C)
  rw [exactEnergy,mul_add,ENNReal.ofReal_mul hb]
  refine add_le_add ?_ le_rfl
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) ent
  rw [← ENNReal.ofReal_mul hb]
  congr 1
  dsimp only [w,E,F,v,p]
  ring

end ThermalCrystals.Interacting

