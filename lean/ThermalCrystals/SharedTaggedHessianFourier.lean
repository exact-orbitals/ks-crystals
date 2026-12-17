import ThermalCrystals.PhysicalSpectatorInsertionGraph
import ThermalCrystals.PhysicalSpectatorWeightedRemoval
import ThermalCrystals.GibbsShortRangeSlices

/-! Physical single-spin plane-wave tests in the same supercell as the
canonical Hamiltonian. The local cutoff retains the exact inverse volume. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Tag := Cell × Fin 2
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private abbrev headEquiv := MeasurableEquiv.piUnique (fun _ : Fin 1 => Tag)
private abbrev headPres (S : Lattice) := measurePreserving_piUnique (fun _ : Fin 1 => spaceSpinMeasure S)

theorem oneElectron_planeWave (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) :
    oneElectron S (planeWaveMode S s k) = sectorMode S (fun _ : Fin 1 => s) (fun _ => k) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (planeWaveMode S s k) (headPres S),
    (headPres S).quasiMeasurePreserving.ae (planeWaveMode_ae S s k),
    sectorMode_apply_ae S (fun _ : Fin 1 => s) (fun _ => k)] with q h₁ h₂ h₃
  change oneElectron S (planeWaveMode S s k) q = planeWaveMode S s k (headEquiv q) at h₁
  rw [h₁,h₂,h₃]
  congr 1
  funext i
  exact congrArg q (Subsingleton.elim _ _)

theorem planeWave_orthonormal (S : Lattice) (s : Fin 2) : Orthonormal ℂ (planeWaveMode S s) := by
  classical
  let U := Lp.compMeasurePreservingₗᵢ (E:=ℂ) (p:=2) ℂ headEquiv (headPres S)
  rw [orthonormal_iff_ite]
  intro k m
  rw [←U.inner_map_map]
  change inner ℂ (oneElectron S _) (oneElectron S _) = _
  rw [oneElectron_planeWave,oneElectron_planeWave]
  change sectorCoeff S (sectorMode S _ _) _ _ = _
  rw [sectorCoeff_mode]
  by_cases same : k=m
  · subst m; simp
  · have ne : (fun _ : Fin 1 => k) ≠ fun _ => m := fun eqn => same (congrFun eqn 0)
    simp [ne,same]

/-- Actual localized one-electron Fourier probe for a fixed spin. -/
def cutoffPlaneWave (S : Lattice) (θ : C(Cell,ℝ)) (s : Fin 2) (k : Fin 3 → ℤ) : Mode S :=
  weightedMode S (θ.comp ⟨Prod.fst,continuous_fst⟩) (planeWaveMode S s k)

theorem cutoffPlaneWave_ae (S : Lattice) (θ : C(Cell,ℝ)) (s : Fin 2) (k : Fin 3 → ℤ) :
    ⇑(cutoffPlaneWave S θ s k) =ᵐ[spaceSpinMeasure S] fun x => (θ x.1:ℂ) * planeWaveMode S s k x :=
  weightedMode_ae S _ _

theorem cutoffPlaneWave_mass (S : Lattice) (θ : C(Cell,ℝ)) (s : Fin 2) (k : Fin 3 → ℤ) :
    ‖cutoffPlaneWave S θ s k‖^2 ≤ (∫ x : Tag, (θ x.1)^2 ∂spaceSpinMeasure S) / S.vol := by
  let u := cutoffPlaneWave S θ s k
  have mass : (∫ x, ‖u x‖^2 ∂spaceSpinMeasure S) = ‖u‖^2 := by
    calc
      _ = ∫ x, (inner ℂ (u x) (u x)).re ∂spaceSpinMeasure S :=
        integral_congr_ae (.of_forall fun x => (inner_self_eq_norm_sq (𝕜:=ℂ) (u x)).symm)
      _ = (inner ℂ u u).re := integral_re (L2.integrable_inner (𝕜:=ℂ) u u)
      _ = _ := inner_self_eq_norm_sq (𝕜:=ℂ) u
  change ‖u‖^2 ≤ _
  rw [←mass,←integral_div]
  apply integral_mono_ae (Lp.memLp u).norm.integrable_sq
    (((θ.continuous.comp continuous_fst).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _) |>.div_const _)
  filter_upwards [cutoffPlaneWave_ae S θ s k,planeWaveMode_ae S s k] with x hx hy
  change u x = _ at hx
  rw [hx,hy]
  simp only [sectorModeValue,Fin.prod_univ_one]
  change ‖(θ x.1:ℂ) * ((constantOrbitalValue S * UnitAddTorus.mFourier k x.1) * if x.2=s then 1 else 0)‖^2 ≤ _
  by_cases spin : x.2 = s
  · rw [ite_eq_left spin,mul_one,norm_mul,norm_mul,norm_mFourier_apply,mul_one]
    simp only [constantOrbitalValue,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,sq_abs,inv_pow,Real.sq_sqrt (vol_pos S).le,div_eq_mul_inv,Pi.pow_apply,Function.comp_apply,le_refl]
  · simp [spin,div_nonneg (sq_nonneg _) (vol_pos S).le]

end ThermalCrystals.PhysicalSpectator
