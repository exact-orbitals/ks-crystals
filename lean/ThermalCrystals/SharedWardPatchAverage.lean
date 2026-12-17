import ThermalCrystals.SharedWardFoldedForce
import ThermalCrystals.NeutralField

/-! Integrating a unit-mass physical window over its centers restores each
tag exactly once. This avoids assigning boundary tags to a discrete tiling. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance

/-- A normalized window recovers the extensive marked moment from the local
canonical expectations, including at torus seams. -/
theorem GibbsCell.patch_average (B : GibbsCell M β l hl) (η : NeutralSmear)
    (h : Fin N → C(SectorConfig N,ℝ)) :
    let S := Λ.supercell l hl
    let W := periodizedSmear S η.profile
    (∫ p, ∫ x, ∑ i, W (p-(x i).1)*h i x ∂B.configurationLaw ∂cellMeasure S) =
      ∑ i, ∫ x, h i x ∂B.configurationLaw := by
  intro S W
  have cw : Continuous W := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have unit (θ : Cell) : (∫ p, W (p-θ) ∂cellMeasure S) = 1 := by
    have mass := (periodizedSmear_mass S η.smooth η.compact).trans η.mass
    rw [cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal (vol_pos S).le,smul_eq_mul] at mass ⊢
    rwa [integral_sub_right_eq_self]
  have joint : Continuous (fun z : Cell × SectorConfig N => ∑ i, W (z.1-(z.2 i).1)*h i z.2) :=
    continuous_finsetSum _ fun i _ => (cw.comp (continuous_fst.sub
      (continuous_fst.comp ((continuous_apply i).comp continuous_snd)))).mul ((h i).continuous.comp continuous_snd)
  rw [integral_integral_swap (f:=fun p (x : SectorConfig N) => ∑ i, W (p-(x i).1)*h i x)
    (joint.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have one (x : SectorConfig N) :
      (∫ p, ∑ i, W (p-(x i).1)*h i x ∂cellMeasure S) = ∑ i, h i x := by
    have hi (i : Fin N) : Integrable (fun p : Cell => W (p-(x i).1)*h i x) (cellMeasure S) :=
      ((cw.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_mul_const,unit,one_mul]
  simp_rw [one]
  exact integral_finsetSum _ (fun i _ => (h i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- A bound valid on every translated center costs precisely one physical
primitive volume in the intensive canonical moment. -/
theorem GibbsCell.patch_moment_bound (B : GibbsCell M β l hl) (η : NeutralSmear)
    (h : Fin N → C(SectorConfig N,ℝ)) {K : ℝ}
    (localBound : ∀ p, (∫ x, ∑ i, periodizedSmear (Λ.supercell l hl) η.profile
      (p-(x i).1)*h i x ∂B.configurationLaw) ≤ K) :
    ((l:ℝ)^3)⁻¹ * (∑ i, ∫ x, h i x ∂B.configurationLaw) ≤ Λ.vol*K := by
  let S := Λ.supercell l hl
  let W := periodizedSmear S η.profile
  let g (p : Cell) := ∫ x, ∑ i, W (p-(x i).1)*h i x ∂B.configurationLaw
  have cw : Continuous W := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have cj : Continuous (fun z : Cell × SectorConfig N => ∑ i, W (z.1-(z.2 i).1)*h i z.2) :=
    continuous_finsetSum _ fun i _ => (cw.comp (continuous_fst.sub
      (continuous_fst.comp ((continuous_apply i).comp continuous_snd)))).mul ((h i).continuous.comp continuous_snd)
  have cg : Continuous g := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ:=B.configurationLaw)
        (f:=fun p (x : SectorConfig N) => ∑ i, W (p-(x i).1)*h i x) cj isCompact_univ)
  have hb := integral_mono (μ:=cellMeasure S) (cg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const K) localBound
  have avg := B.patch_average η h
  change (∫ p, g p ∂cellMeasure S) = _ at avg
  rw [avg,cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal (vol_pos S).le] at hb
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul] at hb
  have hl' : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  apply (inv_mul_le_iff₀ (pow_pos hl' 3)).mpr
  simpa only [S,supercell_volume,mul_assoc] using hb

end ThermalCrystals.PhysicalBoundary
