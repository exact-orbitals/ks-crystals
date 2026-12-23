module

public import ThermalCrystals.PrescribedDensityOrbitalModes
public import ThermalCrystals.PrescribedDensitySpectralKineticIdentity
public import ThermalCrystals.PrescribedDensitySpectralZone

/-! The orbital identity for the density of one fibre, by summing over its eigenfunctions. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
open Hydrodynamic ThermalCrystals.Quotient
local notation "V" => Lp ℝ 2 μcell
local notation "Mode" => Fin 3 → ℤ

/-- The kinetic energy density `½ |(∇ + ik) φᵢ|²` of the `i`-th eigenfunction. -/
private def bandKinetic {L : Lattice} {v : V} {k : BZ}
    (E : Eigenbasis L v k.val) (i : ℕ) : V :=
  (1/2:ℝ) • ∑ a, gradientPair (fibreGradient E i a) (fibreGradient E i a)

private theorem bandKinetic_ae {L : Lattice} {v : V} {k : BZ}
    (E : Eigenbasis L v k.val) (i : ℕ) :
    (bandKinetic E i : Cell → ℝ) =ᵐ[μcell] fun x =>
      (1/2:ℝ) * ∑ a, ‖covGrad L k.val (E.eigen i).1.1 a x‖^2 := by
  let A a := gradientPair (fibreGradient E i a) (fibreGradient E i a)
  have h a : (A a : Cell → ℝ) =ᵐ[μcell] fun x => ‖covGrad L k.val (E.eigen i).1.1 a x‖^2 := by
    filter_upwards [gradientPair_square_ae (fibreGradient E i a),fibreGradient_ae E i a] with x hs hf
    exact hs.trans (congrArg (fun z : ℂ => ‖z‖^2) hf)
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (∑ a, A a),
    Lp.coeFn_fun_finsetSum Finset.univ A,ae_all_iff.mpr h] with x sc su hh
  change ((1/2:ℝ) • ∑ a, A a : V) x = _
  rw [sc]
  change (1/2:ℝ)*(∑ a, A a : V) x = _
  rw [su]
  exact congrArg ((1/2:ℝ)* ·) (Finset.sum_congr rfl fun a _ => hh a)

private theorem band_orbitalMode {L : Lattice} {v : V} {k : BZ}
    (E : Eigenbasis L v k.val) (i : ℕ) (n : Mode) :
    orbitalMode L v n (orbitalSquare (continuousOrbital E i),
      E.ε i • orbitalSquare (continuousOrbital E i),bandKinetic E i) = 0 := by
  let F := continuousOrbital E i
  let r := orbitalSquare F
  have rep := continuousOrbital_ae (Lp.memLp v) E i
  have hr : (r : Cell → ℝ) =ᵐ[μcell] fun x => ‖E.φ i x‖^2 :=
    rep.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx
  have hB : MemLp (E.φ i) ∞ μcell := memLp_top_of_bound (E.memL2 i).aestronglyMeasurable ‖F‖
    (rep.mono fun x hx => hx ▸ F.norm_coe_le_norm x)
  have lap := orbital_density_isLaplacian L (Lp.memLp v).aestronglyMeasurable (E.eigen i) hB
  apply (orbitalMode_eq_zero_iff L v r (E.ε i • r) (bandKinetic E i) n).2
  rw [mode_congr hr]
  refine (mode_congr ?_ n).trans (lap.2.2 n)
  filter_upwards [orbitalLaplacianCLM_ae v r (E.ε i • r) (bandKinetic E i), hr,bandKinetic_ae E i]
    with x h hx ht
  rw [h]
  change 4*(v x*r x+bandKinetic E i x-E.ε i*r x) = _
  rw [hx,ht]
  ring

/-- Every Fourier mode of the orbital identity holds for the density, energy density and kinetic
energy density of one fibre. -/
theorem fibre_orbitalMode {L : Lattice} {v : V} {k : BZ} {β μ : ℝ}
    (hβ : 0 < β) (E : Eigenbasis L v k.val) (n : Mode) :
    orbitalMode L v n (densityFibre E β μ, energyFibre E β μ, kineticFibre E β μ) = 0 := by
  let f i := fd β μ (E.ε i)
  let r i := orbitalSquare (continuousOrbital E i)
  let A i a := gradientPair (fibreGradient E i a) (fibreGradient E i a)
  have sums := fibreOrbital_sums (μ:=μ) hβ (Lp.memLp v) k E
  have kin := (hasSum_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    gradientDiagonal_hasSum (μ:=μ) hβ E a).const_smul (1/2:ℝ)
  have ht : HasSum (fun i => f i • bandKinetic E i) (kineticFibre E β μ) := by
    apply kin.congr_fun
    intro i
    change f i • ((1/2:ℝ) • ∑ a, A i a) = (1/2:ℝ) • ∑ a, f i • A i a
    rw [←Finset.smul_sum,smul_comm]
  have hj := (sums.1.prodMk (sums.2.prodMk ht)).mapL (orbitalMode L v n)
  rw [← hj.tsum_eq]
  refine (tsum_congr (g:=fun _ : ℕ => (0:ℂ)) ?_).trans (by simp)
  intro i
  change orbitalMode L v n (f i • r i, (E.ε i*f i) • r i, f i • bandKinetic E i) = 0
  rw [mul_comm (E.ε i),←smul_smul]
  change orbitalMode L v n (f i • (r i,E.ε i • r i,bandKinetic E i)) = 0
  rw [map_smul,band_orbitalMode,smul_zero]

end ThermalCrystals.PrescribedDensity
