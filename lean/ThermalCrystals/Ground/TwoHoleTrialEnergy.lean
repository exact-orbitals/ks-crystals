module

public import ThermalCrystals.Ground.TwoHoleCoulombAverage
public import ThermalCrystals.Ground.TwoHoleRadialTrials
public import ThermalCrystals.Ground.SpectatorFormDensity

/-! # The Coulomb expectation of the antisymmetric two-orbital trial -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open Interacting Spectator

variable {S : Lattice} {n : ℕ}

theorem twoHoleKetLaw_real_univ (u : SpaceSpinL2 S n) :
    (twoHoleKetLaw S u).real univ = ‖u‖^2 := by
  rw [Measure.real, twoHoleKetLaw_apply u MeasurableSet.univ, Measure.restrict_univ]
  have h := norm_sq_toLp (Lp.memLp u)
  rw [Lp.toLp_coeFn] at h
  rw [← h, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem integral_twoHoleKetLaw (u : SpaceSpinL2 S n) (F : SectorConfig n → ℝ) :
    (∫ q, F q ∂twoHoleKetLaw S u) = ∫ q, F q * ‖u q‖^2 ∂fermionConfigMeasure S n := by
  rw [twoHoleKetLaw, integral_withDensity_eq_integral_toReal_smul
    (((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

theorem integrable_twoHoleKetLaw_iff (u : SpaceSpinL2 S n) (F : SectorConfig n → ℝ) :
    Integrable F (twoHoleKetLaw S u) ↔
      Integrable (fun q => F q * ‖u q‖^2) (fermionConfigMeasure S n) := by
  rw [twoHoleKetLaw, integrable_withDensity_iff
    (((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Transport a physical `n+2` ket across the electron-number identity. -/
def twoHoleFullKet {N : ℕ} (hN : N = n+2) (w : SpaceSpinL2 S (n+2)) : SpaceSpinL2 S N := hN.symm ▸ w

private theorem full_trial_integrable_iff {N : ℕ} (hN : N=n+2) (w : SpaceSpinL2 S (n+2))
    (V : SectorConfig N → ℝ) :
    Integrable (fun q => V q * ‖twoHoleFullKet hN w q‖^2) (fermionConfigMeasure S N) ↔
      Integrable (fun q => V (q ∘ Fin.cast hN)) (twoHoleKetLaw S w) := by
  subst N
  exact (integrable_twoHoleKetLaw_iff w V).symm

private theorem full_trial_integral {N : ℕ} (hN : N=n+2) (w : SpaceSpinL2 S (n+2))
    (V : SectorConfig N → ℝ) :
    (∫ q, V q * ‖twoHoleFullKet hN w q‖^2 ∂fermionConfigMeasure S N) =
      ∫ q, V (q ∘ Fin.cast hN) ∂twoHoleKetLaw S w := by
  subst N
  exact (integral_twoHoleKetLaw w V).symm

theorem twoHoleFullKet_fermion {N : ℕ} (hN : N=n+2) (w : FermionSpace S (n+2)) :
    twoHoleFullKet hN w.val ∈ FermionSpace S N := by subst N; exact w.property

theorem twoHoleFullKet_memH1 {N : ℕ} (hN : N=n+2) {w : SpaceSpinL2 S (n+2)}
    (hw : sectorMemH1 S w) : sectorMemH1 S (twoHoleFullKet hN w) := by subst N; exact hw

theorem twoHoleFullKet_norm {N : ℕ} (hN : N=n+2) (w : SpaceSpinL2 S (n+2)) :
    ‖twoHoleFullKet hN w‖ = ‖w‖ := by subst N; rfl

theorem twoHoleFullKet_kinetic {N : ℕ} (hN : N=n+2) (w : SpaceSpinL2 S (n+2)) :
    sectorKin S (twoHoleFullKet hN w) (twoHoleFullKet hN w) = sectorKin S w w := by subst N; rfl

private theorem productLaw_ac (f k : OneMode S) (u : SpaceSpinL2 S n) :
    twoHoleProductLaw f k u ≪ ((spaceSpinMeasure S).prod (spaceSpinMeasure S)).prod (fermionConfigMeasure S n) :=
  ((withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)).prod
    (withDensity_absolutelyContinuous _ _)

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "L" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- The antisymmetric trial has exactly the computed Coulomb form on the exterior
spectator ket. The expectation and its spectator marginal are absolutely integrable on H¹.
Either inserted orbital may have either spin, independently. -/
theorem twoHoleTrial_coulomb_expectation {n : ℕ} (hN : N=n+2) (g : GreenLocalRepresentative L E.cell.green)
    {X Y : Cell} {r s : ℝ} {ρ σ : Phys → ℝ} {f k : OneMode L}
    (hf : IsRadialOrbital L X r ρ f) (hk : IsRadialOrbital L Y s σ k)
    {C D : Set (Cell × Fin 2)} (hdis : Disjoint C D) (u : FermionSpace L n)
    (vac : VacantSpinHole C u) (vad : VacantSpinHole D u)
    (sf : ∀ᵐ p ∂spaceSpinMeasure L, p ∉ C → f p = 0)
    (sk : ∀ᵐ p ∂spaceSpinMeasure L, p ∉ D → k p = 0)
    (hw : sectorMemH1 L (createMode f (createMode k u)).val) :
    let w := twoHoleFullKet hN (createMode f (createMode k u)).val
    let A := twoHoleAveragedCoulomb M l hl hN g ρ σ X Y
    Integrable A (twoHoleKetLaw L u.val) ∧
      (∫ q, coulomb M l hl E.cell.green q * ‖w q‖^2 ∂fermionConfigMeasure L N) =
        (∫ q, A q ∂twoHoleKetLaw L u.val) ∧
      (∫ q, |A q| ∂twoHoleKetLaw L u.val) ≤
        ∫ q, |coulomb M l hl E.cell.green q| * ‖w q‖^2 ∂fermionConfigMeasure L N := by
  let w := (createMode f (createMode k u)).val
  let T (q : SectorConfig (n+2)) := coulomb M l hl E.cell.green (q ∘ Fin.cast hN)
  let B := coulomb M l hl E.cell.green ∘ twoTagJoin hN
  let V (p : ((Cell × Fin 2) × (Cell × Fin 2)) × SectorConfig n) :=
    twoHoleCoulombPotential M l hl hN g.value p.1.1.1 p.1.2.1 p.2
  let A := twoHoleAveragedCoulomb M l hl hN g ρ σ X Y
  let μ := twoHoleKetLaw L w
  let ν := twoHoleProductLaw f k u.val
  have law : Measure.map T μ = Measure.map B ν :=
    E.twoHoleCoulomb_trialLaw hN hdis f k u vac vad sf sk
  have hVm : AEStronglyMeasurable (coulomb M l hl E.cell.green) (fermionConfigMeasure L N) :=
    coulomb_aestronglyMeasurable M l hl E.cell.green_eq.1.aestronglyMeasurable
  have hfull := E.integrable_abs_coulomb_of_memH1 (twoHoleFullKet_memH1 hN hw)
  have hT : Integrable T μ := by
    apply (full_trial_integrable_iff hN w _).mp
    apply hfull.mono' (hVm.mul ((Lp.aestronglyMeasurable _).norm.pow 2))
    exact ae_of_all _ fun q => by simp [Real.norm_eq_abs, w]
  have hBV : B =ᵐ[ν] V := (productLaw_ac f k u.val).ae_le
    ((twoHoleCoulombPotential_ae M l hl hN g).mono fun _ he => he.symm)
  have mG : Measurable g.value := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have mV : Measurable V := by
    have e : V = coulomb M l hl g.value ∘ twoTagJoin hN := funext fun p =>
      (coulomb_twoTagJoin_spin M l hl hN g.value _ _ _ _ _).symm
    rw [e]
    exact (GibbsNonvacuity.coulomb_measurable M l hl mG).comp (twoTagJoin hN).measurable
  have mB : AEMeasurable B ν := mV.aemeasurable.congr hBV.symm
  have hm : Integrable (id : ℝ → ℝ) (Measure.map T μ) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hT.aemeasurable).mpr hT
  rw [law] at hm
  have hB : Integrable B ν := (integrable_map_measure continuous_id.aestronglyMeasurable mB).mp hm
  have hV : Integrable V ν := hB.congr hBV
  have hmean (q : SectorConfig n) : (∫ p, V (p,q) ∂(twoHoleOrbitalLaw L f).prod (twoHoleOrbitalLaw L k)) = A q :=
    (twoHoleCoulombPotential_orbital_average M l hl hN E.cell.green_eq g hf hk q).2
  have hA := hV.integral_prod_right.congr (ae_of_all _ hmean)
  refine ⟨hA, ?_, ?_⟩
  · rw [full_trial_integral hN w]
    calc ∫ q, T q ∂μ = ∫ t, t ∂(Measure.map T μ) :=
           (integral_map hT.aemeasurable continuous_id.aestronglyMeasurable).symm
       _ = ∫ t, t ∂(Measure.map B ν) := by rw [law]
       _ = ∫ p, B p ∂ν := integral_map mB continuous_id.aestronglyMeasurable
       _ = ∫ p, V p ∂ν := integral_congr_ae hBV
       _ = ∫ q, A q ∂twoHoleKetLaw L u.val :=
         (integral_prod_symm V hV).trans (integral_congr_ae (ae_of_all _ hmean))
  · rw [full_trial_integral hN w]
    have habs (q : SectorConfig n) : |A q| ≤
        ∫ p, |V (p,q)| ∂(twoHoleOrbitalLaw L f).prod (twoHoleOrbitalLaw L k) := by
      rw [← hmean]
      exact norm_integral_le_integral_norm (μ := (twoHoleOrbitalLaw L f).prod (twoHoleOrbitalLaw L k)) (fun p => V (p,q))
    calc (∫ q, |A q| ∂twoHoleKetLaw L u.val) ≤ ∫ q,
            ∫ p, |V (p,q)| ∂(twoHoleOrbitalLaw L f).prod (twoHoleOrbitalLaw L k) ∂twoHoleKetLaw L u.val :=
          integral_mono hA.abs hV.abs.integral_prod_right habs
       _ = ∫ p, |V p| ∂ν := (integral_prod_symm _ hV.abs).symm
       _ = ∫ p, |B p| ∂ν := integral_congr_ae (hBV.mono fun _ h => congrArg abs h.symm)
       _ = ∫ t, |t| ∂Measure.map B ν := (integral_map mB continuous_abs.aestronglyMeasurable).symm
       _ = ∫ t, |t| ∂Measure.map T μ := by rw [law]
       _ = ∫ q, |T q| ∂μ := integral_map hT.aemeasurable continuous_abs.aestronglyMeasurable

end GroundCell
end ThermalCrystals.Ground
