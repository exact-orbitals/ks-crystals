import ThermalCrystals.ContinuumTargetSpectralMap

/-! A positive continuous represented density and its L² Laplacian retain
uniform bounds on sufficiently fine samples of the same forward potential. -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell
local notation "R" => C(Cell,ℝ)

/-- Every representation of a continuous density at a fixed potential has
the same physical diagonal as the canonical forward map. -/
theorem represented_density_eq {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : V} {d : R}
    (B : BlochFDRep L β μ v d) : forwardDensity L hβ μ v = d := by
  letI : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  let r := physicalZoneField L (fun k : BZ => densityFibre (B.E k.val) β μ)
  have hv : eLpNorm (v : Cell → ℝ) 2 μcell ≤ ENNReal.ofReal ‖v‖ := by
    rw [←ofReal_lpNorm (Lp.memLp v)]
    rfl
  have lim : Tendsto (fun _ : ℕ => forwardDensity L hβ μ v) atTop (𝓝 r) :=
    (joint_zone_fields (μ:=μ) hβ (norm_nonneg v) (fun _ => forwardBasis L hβ μ v)
      (fun k : BZ => B.E k.val) (fun _ => hv) hv (fun _ _ => tendsto_const_nhds)).1
  have hd : r = d := DFunLike.coe_injective (Measure.eq_of_ae_eq (μ:=μcell)
    (density_average_ae hβ (Lp.memLp v) B) r.continuous d.continuous)
  exact (tendsto_nhds_unique tendsto_const_nhds lim).trans hd

/-- One common mesh works for the pointwise physical density bounds and
the distributional Laplacian norm. Its order can depend on the potential. -/
theorem eventually_sample_bounds {d : R} {g : V} {m M K : ℝ} (hm : 0 < m)
    (box : ∀ x, m ≤ d x ∧ d x ≤ M) (hg : ‖g‖ ≤ K)
    {r : ℕ → R} {l : ℕ → V} (hr : Tendsto r atTop (𝓝 d)) (hl : Tendsto l atTop (𝓝 g)) :
    ∀ᶠ G in atTop, 0 < G ∧ (∀ x, m/2 ≤ r G x ∧ r G x ≤ M+1) ∧ ‖l G‖ ≤ K+1 := by
  have hε : 0 < min (m/2) 1 := lt_min (half_pos hm) zero_lt_one
  have dist : ∀ᶠ G in atTop, dist (r G) d < min (m/2) 1 :=
    (Metric.tendsto_nhds.mp hr) _ hε
  have ctl : ∀ᶠ G in atTop, ‖l G‖ < K+1 := hl.norm.eventually_lt_const (by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),dist,ctl] with G hG hb hK
  refine ⟨hG,fun x => ?_,hK.le⟩
  rw [dist_eq_norm] at hb
  have hx : |r G x - d x| < min (m/2) 1 := ((r G - d).norm_coe_le_norm x).trans_lt hb
  have hx' := abs_lt.mp hx
  have h₁ := min_le_left (m/2) (1:ℝ)
  have h₂ := min_le_right (m/2) (1:ℝ)
  have h := box x
  constructor <;> linarith

end ThermalCrystals.ContinuumTarget
