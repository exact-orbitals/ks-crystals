import ThermalCrystals.Ground.PhysicalFrozenModeData
import ThermalCrystals.Ground.TheoremJTestedEqBSource
import ThermalCrystals.Ground.TwoHoleLiftBase

/-! # A physical ambient source for projection on the first lift chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary ColumnEngine TransverseDomain LiftRegularity Transport
open private clip_cont from ThermalCrystals.Ground.LiftRealFormOperator

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^(3:ℕ)
local notation "nₛ" => N-(2:ℕ)
local notation "H₀" => ColumnSpace' S nₛ
local notation "P" => Phys × Phys
variable (Γ : GroundCell M l hl) (hn : 2 ≤ (M.q*l^3))

/-- Clipping the operator extends the signed source to a nested L² column.
This is a representative construction. Its cell-dependent extension bound
is absent from the first-lift energy estimate. -/
theorem firstLift_local_source (gr : GreenLocalRepresentative S Γ.cell.green)
    (c R : Phys) (ζ δ : ℝ) (cut : FieldTagCutoffs S) {r : ℝ} (hr : 0 < r)
    (cx : ∀ x ∈ ball (0 : Phys) r, cut.χ (x+c) = 1)
    (cy : ∀ y ∈ ball (0 : Phys) r, cut.η (y+R) = 1)
    (cont : ContinuousOn (fun z : P => Γ.twoHoleBMultiplier hn gr c R (δ/2) z.1 z.2)
      (closedBall 0 r)) :
    ∃ g : Column 3 (Column 3 H₀), ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) r →
      ∀ᵐ y ∂volume, y ∈ ball (0 : Phys) r →
        g x y = -(Γ.twoHoleBMultiplier hn gr c R (δ/2) x y (Γ.twoHoleGaugedColumn hn c R ζ (x,y))) := by
  let O := fun z : P =>
    -(Real.exp (ζ*‖z.2‖) • Γ.twoHoleBMultiplier hn gr c R (δ/2) z.1 z.2)
  have he : Continuous (fun z : P => Real.exp (ζ*‖z.2‖)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd.norm)
  have ho : ContinuousOn O (closedBall 0 r) := (he.continuousOn.smul cont).neg
  refine ((isCompact_closedBall (0 : P) r).exists_bound_of_continuousOn ho).elim fun B hB => ?_
  let T := fun z : P => O (chartClip r z)
  have tc : Continuous T := ho.comp_continuous (clip_cont hr) (chartClip_mem hr)
  have tm : MemLp T ∞ volume :=
    memLp_top_of_bound tc.aestronglyMeasurable B (.of_forall fun z => hB _ (chartClip_mem hr z))
  let W := fun z : P => (cut.χ (z.1+c) * cut.η (z.2+R)) • Γ.twoHoleChartColumn hn c R z
  have m : MemLp (fun z : P => T z (W z)) 2 volume :=
    (ContinuousLinearMap.id ℂ (H₀ →L[ℂ] H₀)).memLp_of_bilin 2 tm (Γ.memLp_chartColumn_cutoff hn c R cut)
  refine (exists_curry_physical_L2 m).elim fun g rep => ⟨g, ?_⟩
  filter_upwards [rep] with x row hx
  filter_upwards [row] with y eq hy
  have hz : (x,y) ∈ ball (0 : P) r := by
    simpa only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] using
      And.intro (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy)
  change g x y = T (x,y) (W (x,y)) at eq
  rw [eq]
  simp only [T, chartClip_eq hr (ball_subset_closedBall hz), O, W, cx x hx, cy y hy,
    one_mul, one_smul, ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
    twoHoleGaugedColumn, ContinuousLinearMap.map_smul_of_tower]

/-- The graph representative produced by the physical chart recovers the
actual second-cusp gauge behind the outer form mask on its plateau. -/
theorem firstLift_chart_base {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ}
    {gr : GreenLocalRepresentative S Γ.cell.green} {hN : N = nₛ+2}
    {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) (δ/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
    (cut : FieldTagCutoffs S) (U : Lp Q.Carrier 2 (volume : Measure P))
    (rep : (fun z => Q.evaluation (U z)) =ᵐ[volume] (Γ.physicalFrozenModeData hn F G cut U).value)
    (cx : ∀ x ∈ ball (0 : Phys) b, cut.χ (x+c) = 1)
    (cy : ∀ y ∈ ball (0 : Phys) b, cut.η (y+R) = 1) :
    ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) b → ∀ᵐ y ∂volume, y ∈ ball (0 : Phys) b →
      Q.evaluation (U (x,y)) = Γ.twoHolePhysicalSmoothMask c R δ
        (Γ.twoHoleGaugedColumn hn c R (twoHoleSiteCharge M l hl (greenProjection S R)) (x,y)) := by
  have rows := Measure.ae_ae_of_ae_prod (μ := (volume : Measure Phys)) (ν := (volume : Measure Phys))
    (p := fun z => Q.evaluation (U z) = (Γ.physicalFrozenModeData hn F G cut U).value z) rep
  filter_upwards [rows] with x row hx
  filter_upwards [row] with y eq hy
  rw [eq]
  change _ • Γ.chartYSlice hn _ R cut.χ cut.η Γ.cell.ψ (x+c) y = _
  rw [Γ.chartYSlice_physical_ground hn c R cut _ (x,y)]
  simp only [cx x hx, cy y hy, one_mul, one_smul, twoHoleGaugedColumn,
    ContinuousLinearMap.map_smul_of_tower]
  <;> rfl

end ThermalCrystals.Ground.GroundCell
