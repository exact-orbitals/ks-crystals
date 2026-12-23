module

public import ThermalCrystals.PrescribedDensityRepresentedResidual
public import ThermalCrystals.Ground.CoolingMoments
public import ThermalCrystals.Ground.NormalizedResidual
public import ThermalCrystals.Ground.OrbitalFamily

/-!
# The potential is bounded on a class of densities

Let `v` represent a continuous density `n` at an inverse temperature `β ≥ b`, with `m ≤ n ≤ M` and
`‖Δn‖₂ ≤ K`. Then `‖v‖₂` and `‖v - Δn / (4n)‖₃` are bounded by constants that depend only on the
lattice and on `b`, `m`, `M`, `K`.

The energy and moment estimates of the thermal state are uniform in `β ≥ b`. The thermal state is a
limit of finite families of orbitals, so the bound for finite families passes to it.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open PrescribedDensity
local notation "R" => C(Cell, ℝ)
local notation "V" => Lp ℝ 2 μcell
attribute [local instance] Measure.Subtype.measureSpace
local instance : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance

private theorem eLpNorm_three_le {f : Cell → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f μcell)
    (hi : Integrable (fun x => |f x| ^ 3) μcell) (h : ∫ x, |f x| ^ 3 ∂μcell ≤ C) :
    eLpNorm f 3 μcell ≤ ENNReal.ofReal (C ^ (3 : ℝ)⁻¹) := by
  have h3 : MemLp f 3 μcell := by
    refine (integrable_norm_rpow_iff hf (by norm_num) (by norm_num)).mp ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs] using hi
  rw [← ofReal_lpNorm h3, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs]
  gcongr

/-- The `L³` bound for finite families of orbitals holds for their limits. -/
theorem residual_of_mem_closure (L : Lattice) {m : ℝ} (hm : 0 < m) (M K T e₀ : ℝ) :
    ∃ C : ℝ, ∀ {v : V}, (∀ f, MemH1 f → -e₀ * (inner2 f f).re ≤ (form L v 0 f f).re) →
      ∀ y ∈ closure (OrbitalFamily L v), (∀ x, m ≤ y.1.1 x ∧ y.1.1 x ≤ M) →
      ‖orbitalLaplacianCLM v y.1‖ ≤ K → y.2 ≤ T →
      eLpNorm (fun x => v x - orbitalLaplacianCLM v y.1 x / (4 * y.1.1 x)) 3 μcell ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := finite_family_residual L (half_pos hm) (M + 1) (K + 1) (T + 1) e₀
  refine ⟨C ^ (3 : ℝ)⁻¹, fun {v} hE y hy hr hK hT => ?_⟩
  obtain ⟨p, hp, lim⟩ := mem_closure_iff_seq_limit.mp hy
  have l1 : Tendsto (fun j => (p j).1.1) atTop (𝓝 y.1.1) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp lim
  have l2 : Tendsto (fun j => orbitalLaplacianCLM v (p j).1) atTop (𝓝 (orbitalLaplacianCLM v y.1)) :=
    ((orbitalLaplacianCLM v).continuous.comp continuous_fst).continuousAt.tendsto.comp lim
  have l3 : Tendsto (fun j => (p j).2) atTop (𝓝 y.2) := continuous_snd.continuousAt.tendsto.comp lim
  have meas (u : R) (w : V) : AEStronglyMeasurable (fun x => v x - w x / (4 * u x)) μcell :=
    ((Lp.aestronglyMeasurable v).aemeasurable.sub ((Lp.aestronglyMeasurable w).aemeasurable.div
      (u.continuous.aemeasurable.const_mul 4))).aestronglyMeasurable
  have bound : ∀ᶠ j in atTop, eLpNorm (fun x => v x - orbitalLaplacianCLM v (p j).1 x /
      (4 * (p j).1.1 x)) 3 μcell ≤ ENNReal.ofReal (C ^ (3 : ℝ)⁻¹) := by
    filter_upwards [Metric.tendsto_nhds.mp l1 (min (m / 2) 1) (lt_min (half_pos hm) one_pos),
      l2.norm.eventually_le_const (hK.trans_lt (lt_add_one K)),
      l3.eventually_le_const (hT.trans_lt (lt_add_one T))] with j h1 h2 h3
    obtain ⟨ι, _, κ, ε, φ, e1, e2, e3, e4, e5⟩ := hp j
    have hb (x) : (p j).1.1 x ∈ Icc (m / 2) (M + 1) := by
      have h := abs_lt.mp ((ContinuousMap.dist_apply_le_dist x).trans_lt h1)
      have := min_le_left (m / 2) 1
      have := min_le_right (m / 2) 1
      exact ⟨by linarith [h.1, (hr x).1], by linarith [h.2, (hr x).2]⟩
    obtain ⟨i3, b3⟩ := hC (Lp.memLp v) hE e1 e2 e4 (Lp.memLp _)
      (by rwa [Lp.norm_def, toReal_eLpNorm] at h2) e3 (.of_forall hb) (e5.trans h3)
    exact eLpNorm_three_le (meas _ _) i3 b3
  obtain ⟨s, hs, ae⟩ := (tendstoInMeasure_of_tendsto_Lp l2).exists_seq_tendsto_ae
  refine eLpNorm_le_of_tendstoInMeasure (hs.tendsto_atTop.eventually bound)
    (tendstoInMeasure_of_tendsto_ae (fun _ => meas _ _) ?_) fun _ => meas _ _
  · filter_upwards [ae] with x hx
    have h1 : Tendsto (fun j => (p (s j)).1.1 x) atTop (𝓝 (y.1.1 x)) :=
      ((continuous_eval_const x).continuousAt.tendsto.comp l1).comp hs.tendsto_atTop
    exact (hx.div (h1.const_mul 4) (by linarith [(hr x).1])).const_sub (v x)

/-- The potential is the residual plus `g / (4 n)`, and both are bounded in `L²`. -/
private theorem potential_le_of_residual {v n g : Cell → ℝ} {m K C : ℝ} (hm : 0 < m)
    (hn : AEStronglyMeasurable n μcell) (floor : ∀ x, m ≤ n x) (hg : MemLp g 2 μcell)
    (hK : eLpNorm g 2 μcell ≤ ENNReal.ofReal K)
    (hC : eLpNorm (fun x => v x - g x / (4 * n x)) 3 μcell ≤ ENNReal.ofReal C) :
    eLpNorm v 2 μcell ≤ ENNReal.ofReal (max C 0 + 1 / (4 * m) * max K 0) := by
  have hs := memLp_div_pos_density (show 0 < 4 * m by positivity) (hn.const_mul 4)
    (.of_forall fun x => by linarith [floor x]) hg
  have split : v = (fun x => v x - g x / (4 * n x)) + fun x => g x / (4 * n x) := by
    ext x
    simp
  rw [split, ENNReal.ofReal_add (le_max_right _ _) (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ (hs.2.trans ?_))
  · exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans
      (hC.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  · exact mul_le_mul' le_rfl (hK.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- **One bound for a class of densities.** The potentials that represent a continuous density
between `m > 0` and `M` whose Laplacian `g` has `L²` norm at most `K`, at any `β ≥ b`, are bounded
in `L²`, and their distance to `g / (4 n)` is bounded in `L³`. -/
theorem represented_potential_bound (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ P C : ℝ, ∀ {β : ℝ}, b ≤ β → ∀ {v : V} {n g : Cell → ℝ}, BlochFDRep L β 0 v n →
      Continuous n → IsLaplacian L n g → (∀ x, m ≤ n x ∧ n x ≤ M) →
      MemLp g 2 μcell → eLpNorm g 2 μcell ≤ ENNReal.ofReal K →
      eLpNorm v 2 μcell ≤ ENNReal.ofReal P ∧
        eLpNorm (fun x => v x - g x / (4 * n x)) 3 μcell ≤ ENNReal.ofReal C := by
  obtain ⟨E, -, low⟩ := represented_eigenvalue_lower L (M := M) (K := K) hb hm
  obtain ⟨T, -, maj⟩ := cooling_moment_majorant L (M := M) (K := K) hb hm 3
  obtain ⟨C, hC⟩ := residual_of_mem_closure L hm M (max K 0) (L.vol⁻¹ * T) E
  refine ⟨max C 0 + 1 / (4 * m) * max K 0, C, fun {β} hβ {v n g} B hn lap box hg hK => ?_⟩
  have hβ0 : 0 < β := hb.trans_le hβ
  suffices h : eLpNorm (fun x => v x - g x / (4 * n x)) 3 μcell ≤ ENNReal.ofReal C from
    ⟨potential_le_of_residual hm hn.aestronglyMeasurable (fun x => (box x).1) hg hK h, h⟩
  obtain ⟨G, iG, hGT, -, hG⟩ := maj hβ (Lp.memLp v) lap box hK B
  have iG' : Integrable (fun k : BZ => G k) := (integrableOn_iff_comap_subtypeVal measurableSet_BZ).mp iG
  have hy := OrbitalFamily.zone (μ := 0) hβ0 (fun k : BZ => B.E k.val) iG' fun k => hG k k.property
  have hz := zone_orbital_laplacian (μ := 0) hβ0 fun k : BZ => B.E k.val
  have hd := density_average_ae hβ0 (Lp.memLp v) B
  have hd' := Measure.eq_of_ae_eq hd (ContinuousMap.continuous _) hn
  dsimp only at hz
  rw [hd'] at hz
  have hl := isLaplacian_unique lap hz hg (Lp.memLp _)
  have hform (f) (hf : MemH1 f) : -E * (inner2 f f).re ≤ (form L v 0 f f).re := by
    obtain ⟨c, -, lower⟩ := (Uniqueness.GibbsFormBounds.of_memLp_two (L := L) (Lp.memLp v)).lower
    have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
    exact GammaGround.spectral_rayleigh (Lp.aestronglyMeasurable v) (B.E 0)
      (low hβ (Lp.memLp v) lap box hK B 0 h0) (lower 0 h0)
      ((formDom_iff_memH1_of_memLp_two (Lp.memLp v)).mpr hf)
  refine (eLpNorm_congr_ae ?_).trans_le (hC hform _ hy (fun x => ?_) ?_ ?_)
  · filter_upwards [hl] with x hx
    exact congrArg₂ (fun a b => v x - a / (4 * b)) hx (congrFun hd' x).symm
  · rw [hd']
    exact box x
  · rw [Lp.norm_def, ← eLpNorm_congr_ae hl]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (hK.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (vol_pos L).le)
    rwa [integral_subtype measurableSet_BZ]

end ThermalCrystals.Ground
