module

public import ThermalCrystals.PrescribedDensityHomotopy
public import ThermalCrystals.PrescribedDensityPath
public import ThermalCrystals.PrescribedDensitySpectralMap
public import ThermalCrystals.PrescribedDensityOrbitalZone
public import ThermalCrystals.PrescribedDensityLowerBound
public import ThermalCrystals.QuotientDensityGradient

/-! The prescribed-density problem at positive temperature, reduced to an a priori `L²` bound for
the potentials along the path of densities. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity
local notation "V" => Lp ℝ 2 μcell
local notation "R" => C(Cell,ℝ)

/-- The corrected potential at the parameter `t`, for given density, energy density and kinetic
energy density. -/
private def targetCorrection (L : Lattice) {m : ℝ} (hm : 0 < m) (d₀ : ℝ) (d : R) (g : V)
    (z : ℝ × ForwardFieldSpace) : V := correctedInLp L 1 m hm z.2.1 (densityPath d₀ d z.1)
      (z.1 • g) (ContinuousMap.toLp 2 μcell ℝ z.2.2.1) z.2.2.2

private theorem correction_continuous (L : Lattice) {m : ℝ} (hm : 0 < m) (d₀ : ℝ) (d : R) (g : V) :
    Continuous (targetCorrection L hm d₀ d g) :=
  continuous_correctedInLp L 1 m hm (continuous_fst.comp continuous_snd)
    ((continuous_targetPath d₀ d).comp continuous_fst) (continuous_fst.smul continuous_const)
    ((ContinuousMap.toLp 2 μcell ℝ).continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    (continuous_snd.comp (continuous_snd.comp continuous_snd))

/-- Suppose all potentials that represent a density on the path from the constant free density to
`d` lie in one ball of `L²`. Then `d` is represented by a potential in `L²`. -/
theorem inverse_of_a_priori_bound (L : Lattice) {β : ℝ} (hβ : 0 < β) (d : R) (g : V)
    (hLap : IsLaplacian L d g) {P : ℝ} (hP : 0 ≤ P)
    (bound : ∀ s ∈ Icc (0:ℝ) 1, ∀ v : V,
      Nonempty (BlochFDRep L β 0 v (densityPath (freeDensity L β 0) d s)) → ‖v‖ ≤ P) :
    ∃ v : V, Nonempty (BlochFDRep L β 0 v d) := by
  let d₀ := freeDensity L β 0
  obtain ⟨m,hm,floors⟩ := trial_ball_density_floor L hβ 0 (show 0 ≤ P+1 by linarith)
  let f := forwardFields L hβ 0
  let q := targetCorrection L hm d₀ d g
  let F (p : ℝ × V) := q (p.1,f p.2)
  have fc : Continuous f := continuous_forwardFields L hβ 0
  have qc : Continuous q := correction_continuous L hm d₀ d g
  have Fc : Continuous F := qc.comp (continuous_fst.prodMk (fc.comp continuous_snd))
  let r := forwardDensity L hβ 0
  let e := forwardSignedEnergy L hβ 0
  let τ := forwardKineticDensity L hβ 0
  let b := forwardBlochRep L hβ 0
  let l (v : V) := orbitalLaplacianCLM v (f v)
  have lap (v : V) : IsLaplacian L (r v) (l v) := zone_orbital_laplacian hβ (forwardBasis L hβ 0 v)
  have orbital (v : V) : ∀ᵐ x ∂μcell, l v x/4 = v x*r v x + τ v x-e v x :=
    (orbitalLaplacianCLM_ae v (r v) (e v) (τ v)).mono fun x hx => by
      change l v x = 4*(v x*r v x + τ v x - e v x) at hx
      linarith only [hx]
  have floor (v : V) (hv : ‖v‖ ≤ P+1) : ∀ᵐ x ∂μcell, m ≤ r v x :=
    (ae_cellMeasure_iff L).mp (floors v hv (r v) (b v))
  have correct (s : ℝ) (v : V) (hv : ‖v‖ ≤ P+1) : (F (s,v) : Cell → ℝ) =ᵐ[μcell]
      correctedPotential L 1 (densityPath d₀ d s) (s • g : V) (r v) (e v) (τ v) := by
    have h := correctedInLp_ae L 1 m hm (r v) (densityPath d₀ d s) (s • g) (ContinuousMap.toLp 2 μcell ℝ (e v)) (τ v) (floor v hv)
    filter_upwards [h,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μcell (e v)] with x hx ex
    exact hx.trans (by dsimp only [correctedPotential]; rw [ex])
  have free (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (v : V) (hv : ‖v‖ ≤ P+1) (eqn : t • F (0,v) = v) : v = 0 := by
    have fix : ∀ᵐ x ∂μcell, v x = t * correctedPotential L 1 (fun _ => d₀) 0 (r v) (e v) (τ v) x := by
      filter_upwards [correct 0 v hv,Lp.coeFn_smul t (F (0,v)),Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μcell)] with x hc hs hz
      rw [eqn] at hs
      change v x = t * F (0,v) x at hs
      rw [hs,hc]
      simp only [densityPath_zero,zero_smul]
      dsimp only [correctedPotential,ContinuousMap.const_apply]
      rw [hz]
      rfl
    have top : MemLp (r v) ∞ μcell := (r v).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
    apply Lp.ext
    exact (free_path_fixedPoint (c:=1) hβ zero_lt_one ht.1 ht.2 (Lp.memLp v) (b v) top
      (Quotient.memH1_of_isLaplacian_L2 L (lap v) (top.mono_exponent (by simp)) (Lp.memLp _)) (lap v)
      (Lp.memLp _) hm (floor v hv) (orbital v) fix).trans (Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μcell)).symm
  have represented (s : ℝ) (v : V) (hv : ‖v‖ ≤ P+1) (eqn : F (s,v) = v) :
      Nonempty (BlochFDRep L β 0 v (densityPath d₀ d s)) := by
    have hs : (v : Cell → ℝ) =ᵐ[μcell] correctedPotential L 1 (densityPath d₀ d s) (s • g : V) (r v) (e v) (τ v) := by
      filter_upwards [correct s v hv] with x hx
      exact (congrArg (fun u : V => u x) eqn.symm).trans hx
    have fl := floor v hv
    have av : m ≤ ∫ x, r v x ∂μcell := by
      simpa using integral_mono_ae (integrable_const m) (lap v).1 fl
    have hr := (fixedPoint_density zero_lt_one (lap v) (densityPath_laplacian hLap d₀ s)
      (fl.mono fun _ h => hm.trans_le h) (hm.trans_le av) (orbital v) hs)
    exact ⟨{b v with density := by filter_upwards [(b v).density,hr] with x h hx; rwa [←hx]}⟩
  let S := f '' closedBall (0:V) (P+1)
  have compact : IsCompact (q '' (Icc (0:ℝ) 1 ×ˢ S)) := (isCompact_Icc.prod
    (isCompact_forwardFields_ball L hβ 0 (show 0 ≤ P+1 by linarith))).image qc
  obtain ⟨v,vb,eqn⟩ := joined_endpoint F Fc hP free (fun s hs v hv h => bound s hs v (represented s v hv h)) compact
    (fun s hs v hv => ⟨(s,f v),⟨hs,v,mem_closedBall_zero_iff.mpr hv,rfl⟩,rfl⟩)
  exact ⟨v,by simpa only [densityPath_one] using represented 1 v (by linarith only [vb]) eqn⟩

end ThermalCrystals.PrescribedDensity
