import ThermalCrystals.Ground.TheoremJTestedEqPointwise

/-! # The tested two-tag identity for almost every pair of displacements

The strong graph, the regular form action and the spectator regularity of the column hold
for almost every pair of tag displacements. On a chart ball inside the injectivity radius,
the tested identity of `tested_tagKinetic_eq` therefore holds almost everywhere. -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- Almost every pair of physical displacements has both entries nonzero. -/
theorem ae_fst_snd_ne_zero : ∀ᵐ z : Phys × Phys ∂volume, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  have h0 : ∀ᵐ x : Phys ∂volume, x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
    Measure.quasiMeasurePreserving_snd.ae h0] with z h1 h2
  exact ⟨h1, h2⟩

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- **The tested identity almost everywhere on the chart ball.** -/
theorem tested_tagKinetic_ae (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Phys)
    {δJ δB ρ : ℝ} (hδJ : 0 < δJ) (hδB : δB / (l : ℝ) ≤ δJ)
    (hρ : ρ ≤ greenInjectivityRadius (Λ.supercell l hl))
    {Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    (hΘ : TwoHoleFormDomain (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) δJ Θ)
    (hfix : twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) δJ Θ = Θ)
    (hJF : ∀ᵐ z ∂(volume : Measure (Phys × Phys)), z ∈ ball (0 : Phys × Phys) ρ →
      TwoHoleFormDomain (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) δJ
        (twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) δJ (Γ.twoHoleChartColumn hN c R z)))
    {Bd Bd' : ℝ}
    (hBsup : ∀ z ∈ ball (0 : Phys × Phys) ρ,
      ∀ q ∈ twoHoleExteriorSet (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) (δB / (l : ℝ)),
      |Γ.twoHoleFirstTagIncrement hN g c R z.1 z.2 q| ≤ Bd)
    (huR : ∀ y ∈ ball (0 : Phys) ρ, ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2),
      Θ p ≠ 0 → |twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) R) y p.2.2.2| ≤ Bd') :
    ∀ᵐ z ∂(volume : Measure (Phys × Phys)), z ∈ ball (0 : Phys × Phys) ρ →
      let S := Λ.supercell l hl
      let xy := (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2)
      let J := twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R) δJ
      let F := Γ.twoHoleChartColumn hN c R z
      inner ℂ Θ (Γ.twoTagKinFirst hN xy + Γ.twoTagKinSecond hN xy) =
        (((twoHoleSiteCharge M l hl (cellPoint S c) / ‖z.1‖ +
            twoHoleSiteCharge M l hl (cellPoint S R) / ‖z.2‖ : ℝ)) : ℂ) * inner ℂ Θ F -
          Γ.twoHoleRegularFormPair (n := M.q * l ^ 3 - 2) (by omega) g (cellPoint S c)
            (cellPoint S R) (twoHoleSiteCharge M l hl (cellPoint S c))
            (twoHoleSiteCharge M l hl (cellPoint S R)) 0 z.2 Θ (J F) -
          inner ℂ Θ (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F) := by
  let S := Λ.supercell l hl
  let X := cellPoint S c
  let Y := cellPoint S R
  have hgraph := Γ.ae_twoHoleGraph hN X Y
  have haction := ae_twoHoleChart S X Y (Γ.twoColumn_regularForm_graph_action hN g)
  have hkinOp := ae_twoHoleChart S X Y (Γ.twoColumn_spectator_kinOp_ae hN)
  filter_upwards [hgraph, haction, hkinOp, hJF, ae_fst_snd_ne_zero] with z hg ha hk hj hnz hz
  have hz1 : ‖z.1‖ < ρ := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have hz2 : ‖z.2‖ < ρ := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have hx : z.1 ∈ ball (0 : Phys) (greenInjectivityRadius S) :=
    mem_ball_zero_iff.mpr (hz1.trans_le hρ)
  have hy : z.2 ∈ ball (0 : Phys) (greenInjectivityRadius S) :=
    mem_ball_zero_iff.mpr (hz2.trans_le hρ)
  refine Γ.tested_tagKinetic_eq hN g c R hδJ hδB hΘ hfix z hg ?_ ?_ (hj hz)
    (fun q hq => hBsup z hz q hq) (huR z.2 (mem_ball_zero_iff.mpr hz2))
  · exact ha X Y _ _ z.1 z.2 rfl hx hy hnz.1 hnz.2 Θ hΘ.memH1
  · intro k a b
    obtain ⟨h, -⟩ := hk k a b
    exact h.memH1

end GroundCell
end ThermalCrystals.Ground
