import ThermalCrystals.SharedCellFourierTest
import ThermalCrystals.ContinuumTargetMap
import ThermalCrystals.GridPotentialIdentity

/-! The weak product equation is a closed linear condition on the three
physical forward fields at a fixed real scalar potential. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
open Hydrodynamic
local notation "R" => C(Cell,ℝ)
local notation "V" => Lp ℝ 2 μcell
local notation "Mode" => Fin 3 → ℤ

/-- Multiplication by a fixed physical L² potential on continuous spatial fields. -/
def multiplyContinuous (v : V) : R →L[ℝ] V :=
  (((ContinuousLinearMap.mul ℝ ℝ).holderL μcell ∞ 2 2).flip v).comp (ContinuousMap.toLp ∞ μcell ℝ)

theorem multiplyContinuous_ae (v : V) (r : R) :
    (multiplyContinuous v r : Cell → ℝ) =ᵐ[μcell] fun x => v x*r x := by
  let z := (ContinuousMap.toLp ∞ μcell ℝ) r
  filter_upwards [((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=2) z v),
    ContinuousMap.coeFn_toLp (p:=∞) (𝕜:=ℝ) μcell r] with x h hz
  change multiplyContinuous v r x = z x*v x at h
  rw [h,show z x = r x from hz,mul_comm]

/-- Components are density, signed energy density and half the squared
physical gradient. The scalar multiple by four comes from the orbital equation. -/
def orbitalLaplacianCLM (v : V) : R × R × V →L[ℝ] V :=
  (4:ℝ) • ((multiplyContinuous v).comp (ContinuousLinearMap.fst ℝ R (R×V)) +
      (ContinuousLinearMap.snd ℝ R V).comp (ContinuousLinearMap.snd ℝ R (R×V)) -
        (ContinuousMap.toLp 2 μcell ℝ).comp
          ((ContinuousLinearMap.fst ℝ R V).comp (ContinuousLinearMap.snd ℝ R (R×V))))

theorem orbitalLaplacianCLM_ae (v : V) (r e : R) (τ : V) :
    (orbitalLaplacianCLM v (r,e,τ) : Cell → ℝ) =ᵐ[μcell] fun x => 4*(v x*r x+τ x-e x) := by
  let P := multiplyContinuous v r
  let E := (ContinuousMap.toLp 2 μcell ℝ) e
  filter_upwards [Lp.coeFn_smul (4:ℝ) (P+τ-E), Lp.coeFn_sub (P+τ) E,
    Lp.coeFn_add P τ, multiplyContinuous_ae v r, ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μcell e]
    with x sc su ad pr en
  change ((4:ℝ) • (P+τ-E) : V) x = _
  rw [sc]
  change 4 * ((P+τ-E) x) = _
  rw [su]
  change 4 * ((P+τ) x - E x) = _
  rw [ad]
  change 4 * ((P x+τ x)-E x) = _
  rw [show P x = _ from pr,show E x = _ from en]

/-- Vanishing of this bounded linear map is exactly one Fourier test of the
orbital product equation. It commutes with norm-convergent band sums and
with the physical Bochner zone integral. -/
def orbitalMode (L : Lattice) (v : V) (n : Mode) : R × R × V →L[ℝ] ℂ :=
  (realLpMode 2 n).comp (orbitalLaplacianCLM v) -
    (L.lapSymbol n:ℂ) • ((realLpMode 2 n).comp
      ((ContinuousMap.toLp 2 μcell ℝ).comp (ContinuousLinearMap.fst ℝ R (R×V))))

theorem orbitalMode_eq_zero_iff (L : Lattice) (v : V) (r e : R) (τ : V) (n : Mode) :
    orbitalMode L v n (r,e,τ) = 0 ↔
      mode (orbitalLaplacianCLM v (r,e,τ)) n = (L.lapSymbol n:ℂ) * mode r n := by
  change mode (orbitalLaplacianCLM v (r,e,τ)) n -
    (L.lapSymbol n:ℂ) * mode ((ContinuousMap.toLp 2 μcell ℝ) r) n = 0 ↔ _
  rw [sub_eq_zero,mode_congr (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μcell r) n]

theorem isLaplacian_of_orbitalModes (L : Lattice) (v : V) (r e : R) (τ : V)
    (eqn : ∀ n, orbitalMode L v n (r,e,τ) = 0) :
    IsLaplacian L r (orbitalLaplacianCLM v (r,e,τ)) :=
  ⟨r.continuous.integrable_of_hasCompactSupport (.of_compactSpace _),
    (Lp.memLp _).integrable (by norm_num),fun n => (orbitalMode_eq_zero_iff L v r e τ n).mp (eqn n)⟩

end ThermalCrystals.ContinuumTarget
