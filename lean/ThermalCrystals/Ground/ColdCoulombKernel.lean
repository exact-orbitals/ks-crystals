import ThermalCrystals.Ground.GroundShellTransfer
import ThermalCrystals.Ground.TaggedColumn
import ThermalCrystals.SharedTaggedHessianRelocProfile
import ThermalCrystals.GibbsNonvacuity.TagEstimate
import ThermalCrystals.GibbsTrialCoulomb
import ThermalCrystals.ElectronicKernelSampling

/-! # Square integrability of the physical ground relocation kernel

Insert the anchor into the shell-gated ket as a labelled tensor on one more
particle coordinate. The two Coulomb factors act on two selections of distinct
coordinates of this tensor. The tagged Coulomb multiplier estimate applies to
each pair and nuclear term on the enlarged graph domain. -/

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => (M.q*l^3 : ℕ)

/-- A Coulomb energy evaluated on any selection of distinct coordinates is
an L² multiplier on each H² vector of the enlarged sector. -/
private theorem selectedCoulomb_memLp {d : ℕ} (e : Fin N → Fin d) (he : Injective e)
    {G : Cell → ℝ} (hm : Measurable G) (hg : MemLp G 2 μcell)
    (v : SpaceSpinL2 S d) (hv : sectorMemH2 S v) :
    MemLp (fun q => (coulomb M l hl G (q ∘ e) : ℂ) * v q) 2 (fermionConfigMeasure S d) := by
  classical
  let _ := M.fintypeSite
  let nuc (j : Fin 3 → Fin l) (a : M.Site) := toCell (toCoord S (M.nuclearPosition l j a))
  let pair (i j : Fin N) (q : SectorConfig d) := (G ((q (e i)).1 - (q (e j)).1) : ℂ) * v q
  let ion (i : Fin N) (j : Fin 3 → Fin l) (a : M.Site) (q : SectorConfig d) :=
    (M.charge a : ℂ) * ((G ((q (e i)).1 - nuc j a) : ℂ) * v q)
  have p (i j : Fin N) (hji : j < i) : MemLp (pair i j) 2 (fermionConfigMeasure S d) :=
    GibbsNonvacuity.tag_memLp S (e i) (fun q => (q (e j)).1)
      (measurable_fst.comp (measurable_pi_apply _))
      (fun _ _ => by rw [Function.update_of_ne (he.ne hji.ne)]) _ (Complex.measurable_ofReal.comp hm) hg.ofReal v hv
  have a (i : Fin N) (j : Fin 3 → Fin l) (s : M.Site) : MemLp (ion i j s) 2 (fermionConfigMeasure S d) :=
    (GibbsNonvacuity.tag_memLp S (e i) (fun _ => nuc j s) measurable_const (fun _ _ => rfl)
      _ (Complex.measurable_ofReal.comp hm) hg.ofReal v hv).const_mul _
  have h := (memLp_finsetSum Finset.univ (fun i _ => memLp_finsetSum (Finset.Iio i)
    (fun j hj => p i j (Finset.mem_Iio.mp hj)))).sub
    (memLp_finsetSum Finset.univ (fun i _ => memLp_finsetSum Finset.univ
      (fun j _ => memLp_finsetSum Finset.univ (fun s _ => a i j s))))
  refine h.ae_eq (.of_forall fun q => ?_)
  simp only [coulomb, Pi.sub_apply, pair, ion, nuc, Function.comp_apply,
    Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, sub_mul, Finset.sum_mul, mul_assoc]

end ThermalCrystals.Ground
