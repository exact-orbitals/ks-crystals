import ThermalCrystals.ContinuumTargetSpectralKineticIdentity

/-! Strong passage of the actual physical kinetic density in real cell L². -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
open Passage ForwardRegularity
local notation "V" => Lp ℝ 2 μcell

/-- Strong L² continuity of every one-component gradient density on bounded
weak potential sequences, also for moving physical quasi-momentum. -/
theorem joint_gradient_diagonal {L : Lattice} {β μ W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    {v : V} {vs : ℕ → V} {ks : ℕ → BZ} {k : BZ}
    (E : ∀ j, Eigenbasis L (vs j) (ks j).val) (F : Eigenbasis L v k.val)
    (hs : ∀ j, ‖vs j‖ ≤ W) (hv : ‖v‖ ≤ W)
    (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun n => ∫ x, vs n x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) (wk : Tendsto ks atTop (𝓝 k)) (a : Fin 3) :
    Tendsto (fun j => gradientDiagonal (E j) β μ a) atTop (𝓝 (gradientDiagonal F β μ a)) := by
  have sE j : Summable (fun i => fd β μ ((E j).ε i)) := by
    simpa using fd_polynomial_moment hβ μ (Lp.memLp (vs j)) (ks j).property (E j) 0
  have sF : Summable (fun i => fd β μ (F.ε i)) := by
    simpa using fd_polynomial_moment hβ μ (Lp.memLp v) k.property F 0
  have hb (u : V) (h : ‖u‖ ≤ W) : eLpNorm (u : Cell → ℝ) 2 μcell ≤ ENNReal.ofReal W := by
    rw [←ofReal_lpNorm (Lp.memLp u)]
    exact ENNReal.ofReal_le_ofReal (show lpNorm (u:Cell→ℝ) 2 μcell ≤ W from h)
  have lim := joint_fibre_fd (v:=(v:Cell→ℝ)) (vs:=fun j => (vs j : Cell→ℝ)) (κs:=ks) (κ:=k) hβ hW E F sE sF (fun j => hb _ (hs j)) (hb _ hv) weak wk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Q,hQ⟩ := gradient_approx_ball L hβ μ hW (show 0 < ε/3 by positivity)
  let z j := ContinuousMap.toLp 2 μcell ℝ (compressedDiagonal Q (gradWeight L (ks j) a) (fdMatrix β μ (E j) (sE j)).operator)
  let y := ContinuousMap.toLp 2 μcell ℝ (compressedDiagonal Q (gradWeight L k a) (fdMatrix β μ F sF).operator)
  have weightLim := ((continuous_gradWeight L a).tendsto k).comp wk
  have cmpLim := ((continuous_compressedDiagonal Q).tendsto (gradWeight L k a,(fdMatrix β μ F sF).operator)).comp
    (weightLim.prodMk_nhds lim)
  have hlim : Tendsto z atTop (𝓝 y) :=
    ((ContinuousMap.toLp 2 μcell ℝ).continuous.tendsto (compressedDiagonal Q (gradWeight L k a) (fdMatrix β μ F sF).operator)).comp cmpLim
  have hy : dist (gradientDiagonal F β μ a) y < ε/3 := by
    rw [dist_eq_norm]
    exact hQ _ hv k F a sF
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/3) (by positivity)] with j hj
  have hz : dist (gradientDiagonal (E j) β μ a) (z j) < ε/3 := by
    rw [dist_eq_norm]
    exact hQ _ (hs j) _ (E j) a (sE j)
  have tri := dist_triangle4 (gradientDiagonal (E j) β μ a) (z j) y (gradientDiagonal F β μ a)
  rw [dist_comm y] at tri
  exact tri.trans_lt ((add_lt_add (add_lt_add hz hj) hy).trans_eq (by ring))

theorem joint_kinetic_fibre {L : Lattice} {β μ W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    {v : V} {vs : ℕ → V} {ks : ℕ → BZ} {k : BZ}
    (E : ∀ j, Eigenbasis L (vs j) (ks j).val) (F : Eigenbasis L v k.val)
    (hs : ∀ j, ‖vs j‖ ≤ W) (hv : ‖v‖ ≤ W)
    (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun n => ∫ x, vs n x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) (wk : Tendsto ks atTop (𝓝 k)) :
    Tendsto (fun j => kineticFibre (E j) β μ) atTop (𝓝 (kineticFibre F β μ)) :=
  (tendsto_finsetSum _ (fun a _ => joint_gradient_diagonal hβ hW E F hs hv weak wk a)).const_smul _

theorem continuous_kinetic_fibre {L : Lattice} {β μ : ℝ} (hβ : 0 < β) (v : V)
    (E : ∀ k : BZ, Eigenbasis L v k.val) : Continuous (fun k => kineticFibre (E k) β μ) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro ks wk
  exact joint_kinetic_fibre hβ (norm_nonneg v) (fun j => E (ks j)) (E k)
    (fun _ => le_rfl) le_rfl (fun _ _ => tendsto_const_nhds) wk

end ThermalCrystals.ContinuumTarget
