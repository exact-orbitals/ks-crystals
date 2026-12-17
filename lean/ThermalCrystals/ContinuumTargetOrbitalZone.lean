import ThermalCrystals.ContinuumTargetOrbitalEquation
import ThermalCrystals.ContinuumTargetSpectralKineticAverage
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.Convex.Integral

/-! Physical zone integral of the thermal orbital product equation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
open Hydrodynamic
local notation "R" => C(Cell,ℝ)
local notation "V" => Lp ℝ 2 μcell
attribute [local instance] Measure.Subtype.measureSpace

private theorem zoneField_pair {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    (L : Lattice) {f : BZ → X} {g : BZ → Y} (hf : Integrable f) (hg : Integrable g) :
    physicalZoneField L (fun k => (f k,g k)) = (physicalZoneField L f,physicalZoneField L g) := by
  unfold physicalZoneField
  rw [integral_pair hf hg]
  rfl

private theorem zone_map_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (L : Lattice) (T : X →L[ℝ] ℂ) {F : BZ → X} (hF : Integrable F)
    (hz : ∀ k, T (F k) = 0) : T (physicalZoneField L F) = 0 := by
  change T (L.vol⁻¹ • ∫ k, F k) = _
  rw [map_smul,← T.integral_comp_comm hF]
  have h : (fun k => T (F k)) = fun _ : BZ => (0:ℂ) := funext hz
  rw [h,integral_zero,smul_zero]

private theorem mode_zone_mean {L : Lattice} {v : V} (n : Fin 3 → ℤ)
    {r e : BZ → R} {τ : BZ → V} (ir : Integrable r) (ie : Integrable e) (it : Integrable τ)
    (vanish : ∀ k, orbitalMode L v n (r k,e k,τ k) = 0) :
    orbitalMode L v n (physicalZoneField L r,physicalZoneField L e,physicalZoneField L τ) = 0 := by
  let F k := (r k,e k,τ k)
  have triple : physicalZoneField L F =
      (physicalZoneField L r, physicalZoneField L e, physicalZoneField L τ) :=
    (zoneField_pair L ir (ie.prodMk it)).trans (congrArg (physicalZoneField L r, ·) (zoneField_pair L ie it))
  exact (congrArg (orbitalMode L v n) triple).symm.trans
    (zone_map_zero L (orbitalMode L v n) (F:=F) (ir.prodMk (ie.prodMk it)) vanish)

/-- Integrating all the fibres of the same local potential gives the
distributional Laplacian of their physical density. -/
theorem zone_orbital_laplacian {L : Lattice} {v : V} {β μ : ℝ} (hβ : 0 < β)
    (E : ∀ k : BZ, Eigenbasis L v k.val) :
    let r := physicalZoneField L (fun k => densityFibre (E k) β μ)
    let e := physicalZoneField L (fun k => energyFibre (E k) β μ)
    let τ := physicalZoneField L (fun k => kineticFibre (E k) β μ)
    IsLaplacian L r (orbitalLaplacianCLM v (r,e,τ)) := by
  obtain ⟨ir,ie⟩ := integrable_fibre_fields (μ:=μ) hβ (Lp.memLp v) E
  exact isLaplacian_of_orbitalModes L v _ _ _ fun n => mode_zone_mean n ir ie
    (integrable_kinetic_fibre (μ:=μ) hβ v E) (fun k => fibre_orbitalMode hβ (E k) n)

theorem zone_kinetic_nonnegative {L : Lattice} {v : V} {β μ : ℝ} (hβ : 0 < β)
    (E : ∀ k : BZ, Eigenbasis L v k.val) :
    0 ≤ physicalZoneField L (fun k => kineticFibre (E k) β μ) := by
  have scale {a : ℝ} (ha : 0 ≤ a) {u : V} (hu : 0 ≤ u) : 0 ≤ a • u := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [(Lp.coeFn_nonneg _).mpr hu,Lp.coeFn_smul a u] with x hx he
    rw [he]
    exact mul_nonneg ha hx
  have convex : Convex ℝ (Set.Ici (0:V)) :=
    fun _ hu _ hv _ _ ha hb _ => add_nonneg (scale ha hu) (scale hb hv)
  apply scale (inv_nonneg.mpr (vol_pos L).le)
  apply convex.integral_mem isClosed_Ici _ (integrable_kinetic_fibre (μ:=μ) hβ v E)
  apply Eventually.of_forall
  intro k
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [kineticFibre_ae (μ:=μ) hβ (E k)] with x hx
  rw [hx]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
    tsum_nonneg fun i => mul_nonneg (fd_pos ..).le (sq_nonneg _))

/-- Every specified physical Bloch representation gives the same equation
against any specified distributional Laplacian of its integrated density.
The signed spectral energy and the nonnegative kinetic density are the
actual normalized full-zone averages from that representation. -/
theorem physical_forward_orbital_eq {L : Lattice} {v : V} {d g : Cell → ℝ} {β μ : ℝ}
    (hβ : 0 < β) (B : BlochFDRep L β μ v d) (hg : IsLaplacian L d g) :
    let e := physicalZoneField L (fun k : BZ => energyFibre (B.E k.val) β μ)
    let τ := physicalZoneField L (fun k : BZ => kineticFibre (B.E k.val) β μ)
    ∀ᵐ x ∂μcell, 0 ≤ τ x ∧ g x/4 = v x*d x + τ x - e x := by
  let E (k : BZ) := B.E k.val
  let r := physicalZoneField L (fun k => densityFibre (E k) β μ)
  let e := physicalZoneField L (fun k => energyFibre (E k) β μ)
  let τ := physicalZoneField L (fun k => kineticFibre (E k) β μ)
  have eqn := zone_orbital_laplacian (μ:=μ) hβ E
  have hr : (r : Cell → ℝ) =ᵐ[μcell] d := density_average_ae hβ (Lp.memLp v) B
  have hrep : g =ᵐ[μcell] (orbitalLaplacianCLM v (r,e,τ) : Cell → ℝ) := by
    refine eq_ae_of_mode hg.2.1 eqn.2.1 fun n => ?_
    exact (hg.2.2 n).trans ((congrArg ((L.lapSymbol n:ℂ)* ·) (mode_congr hr n).symm).trans (eqn.2.2 n).symm)
  have hpos := (Lp.coeFn_nonneg τ).mpr (zone_kinetic_nonnegative (μ:=μ) hβ E)
  filter_upwards [hrep,hr,orbitalLaplacianCLM_ae v r e τ,hpos] with x hx hd hl ht
  refine ⟨ht,?_⟩
  change g x / 4 = v x*d x+τ x-e x
  rw [hx,hl,hd]
  ring

end ThermalCrystals.ContinuumTarget
