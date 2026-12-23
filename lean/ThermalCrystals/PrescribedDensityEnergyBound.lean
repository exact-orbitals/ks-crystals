module

public import ThermalCrystals.ReferenceMeasure
public import ThermalCrystals.PrescribedDensityGibbsTrial
public import ThermalCrystals.PrescribedDensityFibreContinuity

/-! Bounds on the kinetic energy of a represented positive `H²` density and on the mean of its
potential, by comparison with trial states of density `t d`. -/

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit Uniqueness

/-- The kinetic energy of the fibres is measurable in the momentum. -/
theorem measurable_kineticTrace {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : Cell → ℝ}
    (hv : MemLp v 2 μcell) (E : ∀ k, Eigenbasis L v k) :
    AEStronglyMeasurable (fun k => kineticTrace β μ (E k)) (volume.restrict BZ) := by
  apply AEMeasurable.aestronglyMeasurable
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_BZ
  let s (k : BZ) := (finite_fibre_kinetic (μ:=μ) hβ hv k.property (E k)).choose
  let γ (k : BZ) := fdMatrix β μ (E k) (s k)
  have co := continuous_fibre_fd hβ hv (fun k : BZ => E k) s
  have ht (k : BZ) := (finite_fibre_kinetic (μ:=μ) hβ hv k.property (E k)).choose_spec
  have hm (m : Fin 3 → ℤ) : Continuous (fun k : BZ => (γ k).modeOccupation m) := by
    let e : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d:=Fin 3)) m
    change Continuous (fun k : BZ => ((γ k).traceFunctional (InnerProductSpace.rankOne ℂ e e)).re)
    simp only [DensityMatrix.traceFunctional_rankOne]
    exact Complex.continuous_re.comp (continuous_const.inner (co.clm_apply continuous_const))
  have hsum (k : BZ) : kineticTrace β μ (E k) =
      ∑' m, L.kin k.val m * (γ k).modeOccupation m := OperatorLayerMajorization.kineticEnergy_eq_modes _ L _ (ht k)
  simp only [hsum]
  exact Measurable.tsum fun m => (((continuous_kin L m).comp continuous_subtype_val).mul (hm m)).measurable

/-- Comparison with a trial state of density `t d`. The case `t = 1` bounds the kinetic energy.
The cases `t < 1` and `t > 1` bound the mean `∫ v d` from both sides. -/
theorem scaled_kinetic_bound (L : Lattice) {b t m M K : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hm : 0 < m) :
    ∃ C ≥ (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ B : BlochFDRep L β 0 v d,
      IntegrableOn (fun k => kineticTrace β 0 (B.E k)) BZ ∧
      (∫ k in BZ, kineticTrace β 0 (B.E k))/2 ≤
        C + (t-1)*(∫ x, v x*d x ∂cellMeasure L) := by
  obtain ⟨A,hA,trial⟩ := GridMinimizer.scaled_density_trial L (M:=M) (K:=K) ht hm (p:=2) (by norm_num)
  obtain ⟨D,hD,comparison⟩ := fibre_trial_comparison L hb
  refine ⟨A+D,add_nonneg hA hD,fun {β} hβ {v d l} hv hl hbox hK B => ?_⟩
  obtain ⟨γ,tr,fin,energyBound,_,faithful⟩ := trial d l hl hbox (by simpa using hK)
  have htop : MemLp d ∞ μcell := memLp_top_of_bound hl.1.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hm.trans_le (hbox x).1).le]; exact (hbox x).2)
  have hi := hv.integrable (by norm_num)
  have hiV := bloch_density_mul_integrable B htop hi
  have hiA := bloch_density_mul_integrable B htop hi.abs
  have hηabs : Integrable (fun x => |v x| * γ.density x) μcell := by
    have h := ((memLp_one_iff_integrable.mpr hi.abs).integrable_mul htop).const_mul (t*L.vol)
    apply h.congr
    filter_upwards [tr] with x hx
    change t*L.vol*(|v x| * d x) = |v x| * γ.density x
    rw [hx]; ring
  let ν := volume.restrict BZ
  let : IsProbabilityMeasure ν := ⟨by simp [ν,volume_BZ]⟩
  let T k := kineticTrace β 0 (B.E k)
  let P k := ∫ x, v x * fibreDensity β 0 (B.E k) x ∂μcell
  let p := ∫ x, v x * d x ∂cellMeasure L
  have pId : (∫ k, P k ∂ν) = p := by
    rw [show (∫ k, P k ∂ν) = _ from (integral_prod _ hiV).symm,bloch_density_mul_integral B htop hi]
    simp [p,cellMeasure,integral_smul_measure,(vol_pos L).le]
  have ηId : (∫ x, v x * γ.density x ∂μcell) = t*p := by
    rw [show (∫ x, v x * γ.density x ∂μcell) = ∫ x, (t*L.vol)*(v x*d x) ∂μcell from
      integral_congr_ae (tr.mono fun x hx => by change v x * γ.density x = _; rw [hx]; ring), integral_const_mul]
    simp [p,cellMeasure,integral_smul_measure,(vol_pos L).le,mul_assoc]
  let U := A+D+t*p
  have point : ∀ᵐ k ∂ν, T k/2 + P k ≤ U := by
    filter_upwards [ae_restrict_mem measurableSet_BZ,hiA.prod_right_ae] with k hk ha
    have h := comparison hβ hv hk (B.E k) ha γ faithful (fin k hk) hηabs
    rw [ηId] at h
    exact h.trans (by dsimp [U]; linarith only [energyBound k hk (fin k hk)])
  have iP : Integrable P ν := hiV.integral_prod_left
  have iT : Integrable T ν := ((integrable_const U).sub iP |>.const_mul 2).mono'
    (measurable_kineticTrace (hb.trans_le hβ) hv B.E)
    (point.mono fun k h => by
      change ‖T k‖ ≤ 2*(U-P k)
      rw [Real.norm_of_nonneg (show 0 ≤ T k from ENNReal.toReal_nonneg)]
      linarith)
  refine ⟨iT,?_⟩
  have hs := integral_mono_ae ((iT.div_const 2).add iP) (integrable_const U) point
  change (∫ k, T k/2 + P k ∂ν) ≤ ∫ _k, U ∂ν at hs
  rw [integral_add (iT.div_const 2) iP,integral_div,pId,integral_const,probReal_univ,one_smul] at hs
  dsimp only [U] at hs
  change (∫ k, T k ∂ν)/2 ≤ A+D+(t-1)*p
  linarith

end ThermalCrystals.PrescribedDensity
