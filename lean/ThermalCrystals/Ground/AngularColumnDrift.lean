module

public import ThermalCrystals.Ground.AngularPrimitiveDomain

/-! # Contraction of the physical transverse drift in the angular energy section -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity.AngularChartDomain
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n k : ℕ} {a δ : ℝ}
local notation "μ" => (volume : Measure Phys)

namespace Mask
variable {G : AngularChartDomain F Q H n} (J : G.Mask)

/-- The physical radial transverse velocity selects a direction of length at most
one and commutes with the real mask. It can vary within the transverse Hilbert fibre. -/
structure Velocity where
  row : (Fin n → H) →L[ℂ] H
  contract : ∀ d, ‖row d‖^2 ≤ ∑ i, ‖d i‖^2
  commute : ∀ d : Fin n → H, row (fun i => J.value (d i))=J.value (row d)

namespace Velocity
variable {J} (V : J.Velocity)
/-- The velocity contracted with the derivative of the form column. -/
def derivative := V.row.comp (ContinuousLinearMap.pi G.dy)
/-- The velocity contracted with the derivative of the spectator cutoff. -/
def cutoff := V.row.comp (ContinuousLinearMap.pi J.derivative)

omit [CompleteSpace Q] in
/-- The signed drift pairing is controlled by the transverse energy and the derivative of the
transverse mask. -/
theorem original_drift (D : AngularEnergySection G.fibre k a δ)
    (u : Lp F 2 μ) (w : Lp H 2 μ) (rep : G.kinetic.compLp u=D.u) (jval : D.J=J.value)
    (hg : MemLp (fun x : Phys => angularWeight a δ ‖x‖*D.χ ‖x‖) ∞ μ)
    (test : ⇑w =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x)))
    (dy : ∀ i, D.dy i =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖) •
      (J.value (G.dy i (angularTail k u x))+J.derivative i (G.kinetic (angularTail k u x))))
    {ζ : ℝ} (hζ : 0≤ζ) :
    let g := fun r => angularWeight a δ r*D.χ r
    let v := angularTail k u
    0-ζ*(inner ℂ w (V.derivative.compLp u)).re ≤ ζ*Real.sqrt D.yEnergy*Real.sqrt D.mass +
      angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative/2 + ζ^2/2*D.mass := by
  intro g v
  let Hf := fun x : Phys => g ‖x‖ • J.value (G.kinetic (v x))
  let Y := fun (i : Fin n) (x : Phys) => g ‖x‖ • (J.value (G.dy i (v x))+J.derivative i (G.kinetic (v x)))
  let C := fun (i : Fin n) (x : Phys) => g ‖x‖ • J.derivative i (G.kinetic (v x))
  let YR := fun x : Phys => g ‖x‖ • (J.value (V.derivative (v x))+V.cutoff (G.kinetic (v x)))
  let CR := fun x : Phys => g ‖x‖ • V.cutoff (G.kinetic (v x))
  rw [←rep,jval] at test
  have b := angularChart_drift_test k u w g hg G.kinetic V.derivative J.value V.cutoff test hζ
  change _ ≤ ζ*Real.sqrt (∫ x, ‖YR x‖^2)*Real.sqrt (∫ x, ‖Hf x‖^2) +
    (∫ x, ‖CR x‖^2)/2 + ζ^2/2*(∫ x, ‖Hf x‖^2) at b
  have he : D.weighted =ᵐ[μ] Hf := by
    unfold AngularEnergySection.weighted localizedTail
    rw [←rep,jval,angularTail_compLp_between]
    filter_upwards [J.value.coeFn_compLp (G.kinetic.compLp v),G.kinetic.coeFn_compLp v] with x h1 h2
    change (g ‖x‖ : ℂ) • J.value.compLp (G.kinetic.compLp v) x=_
    rw [h1,h2,Complex.coe_smul]
  have mass : (∫ x, ‖Hf x‖^2)=D.mass := integral_congr_ae (he.symm.mono fun x h => congrArg (fun p : H => ‖p‖^2) h)
  rw [mass] at b
  have nrm (f : Phys → H) (m : MemLp f 2 μ) := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  have mc (i : Fin n) : Integrable (fun x => ‖C i x‖^2) μ :=
    nrm _ (hg.smul ((J.derivative i).comp_memLp' (G.kinetic.comp_memLp v)))
  have myr : Integrable (fun x => ‖YR x‖^2) μ := nrm _ (hg.smul
    ((J.value.comp_memLp' (V.derivative.comp_memLp v)).add (V.cutoff.comp_memLp' (G.kinetic.comp_memLp v))))
  have mcr : Integrable (fun x => ‖CR x‖^2) μ := nrm _ (hg.smul (V.cutoff.comp_memLp' (G.kinetic.comp_memLp v)))
  have yid (x : Phys) : YR x=V.row (fun i => Y i x) := by
    let c := fun i => J.derivative i (G.kinetic (v x))
    let d := fun i => G.dy i (v x)
    change g ‖x‖ • (J.value (V.row d)+V.row c)=V.row (g ‖x‖ • ((fun i => J.value (d i))+c))
    rw [V.row.map_smul_of_tower,map_add,V.commute]
  have cid (x : Phys) : CR x=V.row (fun i => C i x) :=
    (V.row.map_smul_of_tower (g ‖x‖) (fun i => J.derivative i (G.kinetic (v x)))).symm
  have yb : (∫ x, ‖YR x‖^2) ≤ D.yEnergy := by
    apply integral_mono_ae myr (integrable_finsetSum _ (fun i _ => nrm _ (D.dy_mem i)))
    filter_upwards [ae_all_iff.mpr dy] with x hx
    rw [yid]
    exact (V.contract _).trans_eq (Finset.sum_congr rfl fun i _ => congrArg (fun p : H => ‖p‖^2) (hx i).symm)
  have cb : (∫ x, ‖CR x‖^2) ≤ angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative := by
    change (∫ x, ‖CR x‖^2) ≤ ∑ i, ∫ x, ‖C i x‖^2
    rw [←integral_finsetSum _ (fun i _ => mc i)]
    apply integral_mono_ae mcr (integrable_finsetSum _ (fun i _ => mc i))
    exact .of_forall fun x => (congrArg (fun p : H => ‖p‖^2) (cid x)).le.trans (V.contract _)
  apply b.trans
  gcongr

end Velocity
end Mask
end ThermalCrystals.Ground.ColumnRegularity.AngularChartDomain
