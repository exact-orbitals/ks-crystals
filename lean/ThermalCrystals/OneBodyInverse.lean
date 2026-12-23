module

public import ThermalCrystals.PotentialUniqueness
public import ThermalCrystals.PrescribedDensityInverse
public import ThermalCrystals.PrescribedDensityRepresentedResidual
public import ThermalCrystals.GridPotentialIdentity
public import ThermalCrystals.Ground.CoolingBound
public import ThermalCrystals.Ground.CoolingGroundField

/-!
# The one-body inverse at both temperatures

A continuous density with a positive minimum and a square-integrable Laplacian, on any lattice and
with any number of electrons per cell, is the density of non-interacting electrons in a square-integrable
potential: at every positive temperature, and in the ground state. At positive temperature the
converse holds: every square-integrable potential has such a density.
-/

open MeasureTheory Filter Set
open scoped ENNReal

@[expose] public noncomputable section
namespace ThermalCrystals

/-- **One-body inverse.** Let `n` be continuous on the cell of a lattice, with a positive minimum and
a square-integrable Laplacian `g`.
At every inverse temperature `β > 0`, and in the ground state at Fermi level zero, a
square-integrable potential `v` has density `n`, and `v - g / (4 n)` lies in `L³`.
Every other Kato potential with this density, at any chemical potential or Fermi level and any
filling, differs from `v` by a constant. -/
theorem one_body_inverse (L : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    (floor : ∃ m > (0:ℝ), ∀ x, m ≤ n x) (lap : IsLaplacian L n g) (hg : MemLp g 2 μcell) :
    (∀ β : ℝ, 0 < β → ∃ v : Cell → ℝ, MemLp v 2 μcell ∧ Nonempty (BlochFDRep L β 0 v n) ∧
      MemLp (fun x => v x - g x / (4 * n x)) 3 μcell ∧
      ∀ w μ, Kato L w → Nonempty (BlochFDRep L β μ w n) → w =ᵐ[μcell] fun x => v x + μ) ∧
    (∃ (v : Cell → ℝ) (O : Ground.GroundOccupation L v 0 (∫ x, n x ∂cellMeasure L)),
      MemLp v 2 μcell ∧ O.density =ᵐ[μcell] n ∧
      MemLp (fun x => v x - g x / (4 * n x)) 3 μcell ∧
      ∀ w μ q (W : Ground.GroundOccupation L w μ q), Kato L w → W.density =ᵐ[μcell] n →
        ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c) := by
  obtain ⟨m, hm, low⟩ := id floor
  have bounded : MemLp n ∞ μcell := hn.memLp_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨fun β hβ => ?_, ?_⟩
  · have lap' : IsLaplacian L (⟨n, hn⟩ : C(Cell, ℝ)) (hg.toLp g) :=
      Ground.isLaplacian_congr_ae .rfl hg.coeFn_toLp.symm lap
    obtain ⟨v, ⟨B⟩⟩ :=
      PrescribedDensity.direct_continuum_inverse L hβ ⟨n, hn⟩ (hg.toLp g) lap' hm low
    have v2 := Lp.memLp v
    refine ⟨v, v2, ⟨B⟩, PrescribedDensity.represented_cubic_residual hβ B lap hm
      (.of_forall low), fun w μ hw ⟨W⟩ => ?_⟩
    exact Interacting.kato_potential_unique hβ bounded
      (kato_of_memLp L (s := 2) (by norm_num) (by simpa using v2)) hw B W
  · have mass : (∫ x, n x ∂cellMeasure L) = L.vol * ∫ x, n x ∂μcell := by
      rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos L).le, smul_eq_mul]
    rw [mass]
    obtain ⟨v, O, v2, res, dens⟩ := Ground.cooling_ground_occupation L hn hm low lap hg
      (Ground.exists_coolingBound L hn floor lap hg)
    exact ⟨v, O, v2, dens, res, fun w μ q W hw hW =>
      (O.eq_add_const_of_density_eq W v2 hw
        (Ground.strictZoneFormBound_of_kato L hw) hn (fun x => hm.trans_le (low x)) dens hW).2⟩

/-- A representation depends on the potential only up to a null set. -/
private def BlochFDRep.congr_potential {L : Lattice} {β μ : ℝ} {v w n : Cell → ℝ}
    (h : v =ᵐ[μcell] w) (B : BlochFDRep L β μ v n) : BlochFDRep L β μ w n := by
  have dom {v w : Cell → ℝ} (h : v =ᵐ[μcell] w) {f : Cell → ℂ} (hf : FormDom v f) :
      FormDom w f := ⟨hf.1, hf.2.congr (h.mono fun x hx => by simp only [hx])⟩
  have form_eq (κ : Fin 3 → ℝ) (f k : Cell → ℂ) : form L w κ f k = form L v κ f k :=
    congrArg (kinForm L κ f k + ·) (integral_congr_ae (h.mono fun x hx => by simp only [hx]))
  exact
    { E := fun κ =>
        { φ := (B.E κ).φ
          ε := (B.E κ).ε
          memL2 := (B.E κ).memL2
          orthonormal := (B.E κ).orthonormal
          complete := (B.E κ).complete
          eigen := fun i => ⟨dom h ((B.E κ).eigen i).1, fun ψ hψ =>
            (form_eq κ _ ψ).trans (((B.E κ).eigen i).2 ψ (dom h.symm hψ))⟩ }
      summable := B.summable
      integrable := B.integrable
      density := B.density }

/-- **Converse at positive temperature.** Let `v` be a square-integrable potential, `β > 0` and
`μ` any chemical potential. Then `v` has a density at `β` and `μ`, unique almost everywhere, and
this density is continuous on the cell, with a positive minimum and a square-integrable
Laplacian. -/
theorem one_body_density_regularity (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ) {v : Cell → ℝ}
    (hv : MemLp v 2 μcell) :
    ∃ (n : C(Cell, ℝ)) (g : Cell → ℝ), Nonempty (BlochFDRep L β μ v n) ∧
      (∀ d : Cell → ℝ, Nonempty (BlochFDRep L β μ v d) → d =ᵐ[μcell] n) ∧
      (∃ m > (0:ℝ), ∀ x, m ≤ n x) ∧ IsLaplacian L n g ∧ MemLp g 2 μcell := by
  let u := hv.toLp v
  have huv : u =ᵐ[μcell] v := hv.coeFn_toLp
  let B := PrescribedDensity.forwardBlochRep L hβ μ u
  obtain ⟨m, hm, floor⟩ := PrescribedDensity.trial_ball_density_floor L hβ μ (norm_nonneg u)
  have low := (ae_cellMeasure_iff L).mp (floor u le_rfl _ B)
  refine ⟨PrescribedDensity.forwardDensity L hβ μ u, _, ⟨B.congr_potential huv⟩, fun d ⟨C⟩ => ?_,
    ⟨m, hm, fun x => ?_⟩,
    PrescribedDensity.zone_orbital_laplacian hβ (PrescribedDensity.forwardBasis L hβ μ u),
    Lp.memLp _⟩
  · let D := C.congr_potential huv.symm
    have bound := PrescribedDensity.enorm_le_of_norm_le (le_refl ‖u‖)
    have same := tendsto_nhds_unique tendsto_const_nhds
      (PrescribedDensity.joint_zone_fields (μ := μ) hβ (norm_nonneg u) (fun _ k => D.E k.val)
        (PrescribedDensity.forwardBasis L hβ μ u) (fun _ => bound) bound
        fun _ _ => tendsto_const_nhds).1
    exact (PrescribedDensity.density_average_ae hβ (Lp.memLp u) D).symm.trans
      (.of_eq (congrArg DFunLike.coe same))
  · have closed : IsClosed {x | m ≤ PrescribedDensity.forwardDensity L hβ μ u x} :=
      isClosed_le continuous_const (ContinuousMap.continuous _)
    exact closed.closure_subset (Measure.dense_of_ae low x)

end ThermalCrystals
