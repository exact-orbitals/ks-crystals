import ThermalCrystals.ContinuumTargetRepresentedResidual
import ThermalCrystals.BoundaryReadout
import ThermalCrystals.H2Cont
import ThermalCrystals.KatoLp

/-! Transfer the direct solution for continuous positive representatives to
the caller's original H² target and its specified distributional Laplacian. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
open Hydrodynamic PhysicalBoundary
local notation "V" => Lp ℝ 2 μcell
local instance : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance

/-- Every target and Laplacian in the residual inverse interface can use its
continuous positive density representative and L² Laplacian class in the
direct solver. Restoring the original representatives preserves the same
potential and every orbital in its integrated density representation. -/
theorem h2_residual_inverse_of_continuous_solutions (L : Lattice) {β : ℝ} (hβ : 0 < β)
    (solve : ∀ (r : C(Cell,ℝ)) (g : V), (∃ m > (0:ℝ), ∀ x, m ≤ r x) →
      IsLaplacian L r g → ∃ v : V, Nonempty (BlochFDRep L β 0 v r)) :
    H2ResidualInverse L β := by
  intro d g target lap hg
  obtain ⟨m,hm,hfloor⟩ := target.floor
  obtain ⟨z,hz,hdz⟩ := ae_eq_continuous_of_laplacian L (target.bounded.mono_exponent le_top) lap hg
  let r : C(Cell,ℝ) := ⟨fun x => (z x).re, Complex.continuous_re.comp hz⟩
  let G := hg.toLp g
  have hd : d =ᵐ[μcell] ⇑r := hdz.mono fun x hx => congrArg Complex.re hx
  have hf : ∀ᵐ x ∂μcell, m ≤ r x := hfloor.mp (hd.mono fun x hx h => hx ▸ h)
  have eq : (fun x => max m (r x)) = (r : Cell → ℝ) :=
    Measure.eq_of_ae_eq (μ:=μcell) (hf.mono fun x hx => max_eq_right hx) (continuous_const.max r.continuous) r.continuous
  have hl : IsLaplacian L r G := by
    refine ⟨lap.1.congr hd,(Lp.memLp G).integrable (by norm_num),fun n => ?_⟩
    exact (mode_congr hg.coeFn_toLp n).trans ((lap.2.2 n).trans
      (congrArg ((L.lapSymbol n:ℂ)* ·) (mode_congr hd n)))
  obtain ⟨v,⟨B⟩⟩ := solve r G ⟨m,hm,fun x => (le_max_left _ _).trans_eq (congrFun eq x)⟩ hl
  let original : BlochFDRep L β 0 v d :=
    { B with density := hd.mp (B.density.mono fun x hx h => h ▸ hx) }
  exact ⟨v,kato_of_memLp L (s:=2) (by norm_num) (by simpa using Lp.memLp v),
    ⟨original⟩,represented_cubic_residual hβ original lap hm hfloor⟩

end ThermalCrystals.ContinuumTarget
