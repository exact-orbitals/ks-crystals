import ThermalCrystals.Ground.TheoremJTestedEqTagWeak
import ThermalCrystals.Ground.GenericMultiplierGroundKineticJet
import ThermalCrystals.Ground.GenericMultiplierTagLadder
import ThermalCrystals.Ground.TwoHoleLiftStatements

/-! # The tested two-tag column solves the weak tag Poisson equation on the chart ball -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine Transport
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "X" => ProductChartSpace 6

/-- Where the cutoff gradient vanishes, the cut-off ground column has the weak Laplacian
`−2 (Kin₁ + Kin₂)` of its two cut-off tag kinetic columns. -/
theorem fieldChart_weakLaplacian (Γ : GroundCell M l hl) (hN : 2 ≤ N) (c : FieldTagCutoffs S)
    {W : Set X} (flat : ∀ w ∈ W, ∀ j, c.delta j w = 0)
    {ψ : X → ℝ} (sm : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hW : tsupport ψ ⊆ W) :
    (∫ w, productChartLaplacian ψ w •
        (jointTagCutoff c.χ c.η w • Γ.twoColumn hN (FieldTagCutoffs.pair S w))) =
      (-2:ℝ) • ∫ w, ψ w • (jointTagCutoff c.χ c.η w • Γ.twoTagKinFirst hN (FieldTagCutoffs.pair S w) +
        jointTagCutoff c.χ c.η w • Γ.twoTagKinSecond hN (FieldTagCutoffs.pair S w)) := by
  let J := ContinuousLinearMap.id ℂ K
  let V := Γ.fieldChartValue hN c J
  let u := Γ.cell.ψ
  have h1 (k : ℕ) : sectorMemH1 S (u k) := (Γ.cell.graph k).memH1
  have mask {v : ℕ → SpaceSpinL2 S N} (j : Fin 6) : ∀ᵐ w ∂(volume : Measure X), w ∈ W →
      ⇑((Γ.fieldChartJet hN c J v).2 j) w = V (tagFamilyD hN j v) w := by
    filter_upwards [Lp.coeFn_add (Γ.fieldChartMaskD hN c J j v) (V (tagFamilyD hN j v)),
      Γ.fieldChartMaskD_ae hN c J j v] with w hadd hm hw
    change ⇑(Γ.fieldChartMaskD hN c J j v + V (tagFamilyD hN j v)) w = _
    rw [hadd, Pi.add_apply, hm, flat w hw j, zero_smul, map_zero, zero_add]
  have core := productChart_weak_trace (f := ⇑(V u))
    (G := fun j => ⇑((Γ.fieldChartJet hN c J u).2 j)) (a := fun j => ⇑(V (tagFamilyD hN j u)))
    (H := fun j k => ⇑((Γ.fieldChartJet hN c J (tagFamilyD hN j u)).2 k))
    (b := fun j => ⇑(V (tagFamilyD hN j (tagFamilyD hN j u))))
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (fun j => (Lp.memLp _).locallyIntegrable (by norm_num)) (Γ.fieldChartJet_weak hN c J u h1)
    (fun j => Γ.fieldChartJet_weak hN c J _ (Γ.tagFamilyD_ground_h1 hN j)) mask (fun j => mask j)
    sm hc hW
  have trace := Γ.fieldChart_second_trace hN c J
  let K₁ := V (fun k => tagKinOp S (tagSlotFirst (n := N-2) (by omega)) (u k))
  let K₂ := V (fun k => tagKinOp S (tagSlotSecond (n := N-2) (by omega)) (u k))
  have lhs : (∫ w, productChartLaplacian ψ w •
      (jointTagCutoff c.χ c.η w • Γ.twoColumn hN (FieldTagCutoffs.pair S w))) =
      ∫ w, productChartLaplacian ψ w • V u w := by
    apply integral_congr_ae
    filter_upwards [Γ.fieldChartValue_ae hN c J u] with w hw
    rw [hw]
    rfl
  have rhs : (fun w => ψ w • ∑ j, V (tagFamilyD hN j (tagFamilyD hN j u)) w) =ᵐ[volume]
      fun w => (-2:ℝ) • (ψ w • (jointTagCutoff c.χ c.η w • Γ.twoTagKinFirst hN (FieldTagCutoffs.pair S w) +
        jointTagCutoff c.χ c.η w • Γ.twoTagKinSecond hN (FieldTagCutoffs.pair S w))) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => V (tagFamilyD hN j (tagFamilyD hN j u))),
      Lp.coeFn_smul (-2:ℂ) (K₁ + K₂), Lp.coeFn_add K₁ K₂, Γ.fieldChartValue_ae hN c J _,
      Γ.fieldChartValue_ae hN c J _] with w hsum hsmul hadd e₁ e₂
    have s : (∑ j, V (tagFamilyD hN j (tagFamilyD hN j u)) w) = ((-2:ℂ) • (K₁ + K₂)) w := by
      rw [← hsum]
      exact congrArg (fun F : Lp K 2 (volume : Measure X) => F w) trace
    rw [s, hsmul, Pi.smul_apply, hadd, Pi.add_apply, e₁, e₂]
    have two (r : ℝ) (v : K) : r • ((-2:ℂ) • v) = (-2:ℝ) • (r • v) := by
      rw [smul_comm r (-2:ℂ) v, show (-2:ℂ) = ((-2:ℝ):ℂ) by push_cast; ring, Complex.coe_smul]
      rfl
    rw [two]
    rfl
  rw [lhs, core, integral_congr_ae rhs, integral_smul]

/-- The tested chart column solves the weak tag Poisson equation on every chart ball on which
both tag cutoffs are one. -/
theorem twoHole_tested_tagLaplacian_of_cutoffs (E : GroundCell M l hl) (hN : 2 ≤ N)
    (cut : FieldTagCutoffs S) {c R : Phys} {ρ : ℝ} (hχ : EqOn cut.χ 1 (closedBall c ρ))
    (hη : EqOn cut.η 1 (closedBall R ρ)) (Θ : K) :
    IntegrableOn (fun z => ⟪Θ, E.twoHoleChartColumn hN c R z⟫_ℂ) (ball (0 : AxisBootstrap.Chart 0) ρ) ∧
    IntegrableOn (fun z : Phys × Phys => ⟪Θ, E.twoTagKinFirst hN (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2) +
        E.twoTagKinSecond hN (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2)⟫_ℂ)
      (ball (0 : AxisBootstrap.Chart 0) ρ) ∧
    AxisBootstrap.WeakPoissonOn (ball (0 : AxisBootstrap.Chart 0) ρ)
      (fun z => ⟪Θ, E.twoHoleChartColumn hN c R z⟫_ℂ)
      (fun z : Phys × Phys => ⟪Θ, E.twoTagKinFirst hN (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2) +
        E.twoTagKinSecond hN (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2)⟫_ℂ) := by
  let pt : Phys × Phys → Cell × Cell := fun z =>
    (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2)
  change IntegrableOn (fun z => ⟪Θ, E.twoHoleChartColumn hN c R z⟫_ℂ) (ball (0 : AxisBootstrap.Chart 0) ρ) ∧
    IntegrableOn (fun z => ⟪Θ, E.twoTagKinFirst hN (pt z) + E.twoTagKinSecond hN (pt z)⟫_ℂ)
      (ball (0 : AxisBootstrap.Chart 0) ρ) ∧
    AxisBootstrap.WeakPoissonOn (ball (0 : AxisBootstrap.Chart 0) ρ)
      (fun z => ⟪Θ, E.twoHoleChartColumn hN c R z⟫_ℂ)
      (fun z => ⟪Θ, E.twoTagKinFirst hN (pt z) + E.twoTagKinSecond hN (pt z)⟫_ℂ)
  let W : Set X := jointTagCoords ⁻¹' (ball c ρ ×ˢ ball R ρ)
  have flat1 {f : Phys → ℝ} {x₀ : Phys} (one : EqOn f 1 (closedBall x₀ ρ)) (x : Phys)
      (hx : x ∈ ball x₀ ρ) : f x = 1 ∧ gradient f x = 0 := by
    have ev : f =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => one (ball_subset_closedBall hy)
    refine ⟨one (ball_subset_closedBall hx), ?_⟩
    simp [gradient, ev.fderiv_eq]
  have flat (w : X) (hw : w ∈ W) : jointTagCutoff cut.χ cut.η w = 1 ∧ ∀ j, cut.delta j w = 0 := by
    have fx := flat1 hχ _ hw.1
    have fy := flat1 hη _ hw.2
    refine ⟨by simp only [jointTagCutoff]; rw [fx.1, fy.1, mul_one], fun j => ?_⟩
    refine Fin.addCases (m := 3) (n := 3) (fun a => ?_) (fun a => ?_) j
    · simp only [FieldTagCutoffs.delta, Fin.addCases_left]
      rw [fx.2, PiLp.zero_apply, zero_mul]
    · simp only [FieldTagCutoffs.delta, Fin.addCases_right]
      rw [fy.2, PiLp.zero_apply, mul_zero]
  -- the cut-off representatives on the Cartesian tag chart
  let vRep : X → K := fun w => jointTagCutoff cut.χ cut.η w • E.twoColumn hN (FieldTagCutoffs.pair S w)
  let sRep : X → K := fun w =>
    jointTagCutoff cut.χ cut.η w • E.twoTagKinFirst hN (FieldTagCutoffs.pair S w) +
      jointTagCutoff cut.χ cut.η w • E.twoTagKinSecond hN (FieldTagCutoffs.pair S w)
  have mv : MemLp vRep 2 volume := cut.mem_factor (E.twoLevelColumn_memLp hN _)
  have ms : MemLp sRep 2 volume :=
    (cut.mem_factor (E.twoLevelColumn_memLp hN _)).add (cut.mem_factor (E.twoLevelColumn_memLp hN _))
  let Aθ : K →L[ℂ] ℂ := innerSL ℂ Θ
  -- the scalar weak Laplacian on the Cartesian chart
  have hX (ψ : X → ℝ) (sm : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hW : tsupport ψ ⊆ W) :
      (∫ x, productChartLaplacian ψ x • Aθ (vRep x)) = (-2:ℝ) • ∫ x, ψ x • Aθ (sRep x) := by
    have key := congrArg Aθ (E.fieldChart_weakLaplacian hN cut (fun w hw => (flat w hw).2) sm hc hW)
    have i₁ : Integrable (fun x => productChartLaplacian ψ x • vRep x) volume :=
      (mv.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        (productChartLaplacian_continuous sm) (productChartLaplacian_hasCompactSupport hc)
    have i₂ : Integrable (fun x => ψ x • sRep x) volume :=
      (ms.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport sm.continuous hc
    rw [← Aθ.integral_comp_comm i₁, ContinuousLinearMap.map_smul_of_tower,
      ← Aθ.integral_comp_comm i₂] at key
    simpa only [ContinuousLinearMap.map_smul_of_tower] using key
  have sub (w : X) (hw : jointTagCoords w - (c, R) ∈ ball (0 : AxisBootstrap.Chart 0) ρ) : w ∈ W := by
    have h : jointTagCoords w ∈ ball (c, R) ρ := mem_ball_iff_norm.mpr (mem_ball_zero_iff.mp hw)
    rwa [← ball_prod_same] at h
  have weak := weakPoissonOn_of_jointTag (c, R) sub hX
  -- identify the representatives on the chart ball
  have back (z : AxisBootstrap.Chart 0) (hz : z ∈ ball (0 : AxisBootstrap.Chart 0) ρ) :
      jointTagCutoff cut.χ cut.η (jointTagCoords.symm (z + (c, R))) = 1 ∧
      FieldTagCutoffs.pair S (jointTagCoords.symm (z + (c, R))) = pt z := by
    have e := ContinuousLinearEquiv.apply_symm_apply jointTagCoords (z + (c, R))
    have hz' : jointTagCoords (jointTagCoords.symm (z + (c, R))) - (c, R) ∈
        ball (0 : AxisBootstrap.Chart 0) ρ := by
      rwa [e, add_sub_cancel_right]
    refine ⟨(flat _ (sub _ hz')).1, ?_⟩
    change (greenProjection S (jointTagCoords (jointTagCoords.symm (z + (c, R)))).1,
      greenProjection S (jointTagCoords (jointTagCoords.symm (z + (c, R)))).2) =
      (greenProjection S c + greenProjection S z.1, greenProjection S R + greenProjection S z.2)
    rw [e]
    change (greenProjection S (z.1 + c), greenProjection S (z.2 + R)) = _
    rw [greenProjection_add, greenProjection_add, add_comm (greenProjection S z.1),
      add_comm (greenProjection S z.2)]
  have eu : EqOn (fun z => Aθ (vRep (jointTagCoords.symm (z + (c, R)))))
      (fun z => ⟪Θ, E.twoHoleChartColumn hN c R z⟫_ℂ) (ball (0 : AxisBootstrap.Chart 0) ρ) := by
    intro z hz
    change Aθ (jointTagCutoff cut.χ cut.η _ • E.twoColumn hN (FieldTagCutoffs.pair S _)) = _
    rw [(back z hz).1, (back z hz).2, one_smul]
    rfl
  have es : EqOn (fun z => Aθ (sRep (jointTagCoords.symm (z + (c, R)))))
      (fun z => ⟪Θ, E.twoTagKinFirst hN (pt z) + E.twoTagKinSecond hN (pt z)⟫_ℂ)
      (ball (0 : AxisBootstrap.Chart 0) ρ) := by
    intro z hz
    change Aθ (jointTagCutoff cut.χ cut.η _ • E.twoTagKinFirst hN (FieldTagCutoffs.pair S _) +
      jointTagCutoff cut.χ cut.η _ • E.twoTagKinSecond hN (FieldTagCutoffs.pair S _)) = _
    rw [(back z hz).1, (back z hz).2, one_smul, one_smul]
    rfl
  refine ⟨(integrableOn_ball_jointTag (c, R) (Aθ.comp_memLp' mv) ρ).congr_fun eu measurableSet_ball,
    (integrableOn_ball_jointTag (c, R) (Aθ.comp_memLp' ms) ρ).congr_fun es measurableSet_ball, ?_⟩
  intro φ sm hc hsub
  have h := weak φ sm hc hsub
  rwa [setIntegral_congr_fun measurableSet_ball (fun z hz => congrArg (_ • ·) (eu hz)),
    setIntegral_congr_fun measurableSet_ball (fun z hz => congrArg (_ • ·) (es hz))] at h

end GroundCell

end ThermalCrystals.Ground
