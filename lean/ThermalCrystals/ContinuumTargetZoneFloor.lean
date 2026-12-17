import ThermalCrystals.WeakDensityFloor
import ThermalCrystals.ProbeFree

/-! The physical normalization of a uniform fibre lower bound. The jointly
integrable Bloch field suffices even when its orbitals are defined only up
to fibrewise almost-everywhere equivalence. -/

open MeasureTheory Filter Set
noncomputable section
namespace ThermalCrystals.ContinuumTarget

theorem physical_floor_of_fibre_floor {L : Lattice} {β μ m : ℝ} {v d : Cell → ℝ}
    (B : BlochFDRep L β μ v d)
    (lower : ∀ κ ∈ BZ, ∀ᵐ x ∂μcell, m ≤ fibreDensity β μ (B.E κ) x) :
    ∀ᵐ x ∂cellMeasure L, m / L.vol ≤ d x := by
  let f (z : (Fin 3 → ℝ) × Cell) := fibreDensity β μ (B.E z.1) z.2
  let z := B.integrable.aestronglyMeasurable.mk f
  have heq : f =ᵐ[(volume.restrict BZ).prod μcell] z := B.integrable.aestronglyMeasurable.ae_eq_mk
  have hz : Measurable z := B.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hl : ∀ᵐ k ∂volume.restrict BZ, ∀ᵐ x ∂μcell, m ≤ z (k,x) := by
    filter_upwards [ae_restrict_mem measurableSet_BZ,Measure.ae_ae_of_ae_prod heq] with k hk hsame
    exact (lower k hk).mp (hsame.mono fun x hx hmx => by rwa [← hx])
  have hprod : ∀ᵐ t ∂(volume.restrict BZ).prod μcell, m ≤ z t :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hz)).mpr hl
  have hraw := (heq.and hprod).mono fun p hp => hp.2.trans_eq hp.1.symm
  have hf : ∀ᵐ x ∂μcell, ∀ᵐ k ∂volume.restrict BZ, m ≤ f (k,x) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ:=μcell) (ν:=volume.restrict BZ)).quasiMeasurePreserving.ae hraw)
  apply (ae_cellMeasure_iff L).mpr
  filter_upwards [B.integrable.prod_left_ae,B.density,hf] with x hi hdx hlx
  have hm : IntegrableOn (fun _ : Fin 3 → ℝ => m) BZ volume :=
    integrableOn_const (by rw [volume_BZ]; exact ENNReal.one_ne_top)
  have h := integral_mono_ae hm hi hlx
  rw [setIntegral_const,Measure.real,volume_BZ,ENNReal.toReal_one,one_smul,← hdx] at h
  exact (div_le_iff₀ (vol_pos L)).mpr (by linarith only [h])

end ThermalCrystals.ContinuumTarget
