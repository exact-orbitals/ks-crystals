import ThermalCrystals.PhysicalSpectatorW2Base
import ThermalCrystals.PhysicalSpectatorLocalDonorUnit
import ThermalCrystals.PhysicalSpectatorInsertionGraph
import ThermalCrystals.LocalWindowPhysicalDerivative

/-! The physical free Hamiltonian on an explicitly spin-selected packet,
including arbitrary centres and its exact real kinetic multiplier. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace ThermalCrystals.PhysicalSpectator
open BlobBudget PhysicalBoundary
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

/-- The one-electron tensor coefficient in physical spin and spatial volume. -/
theorem oneElectron_spin_coeff (S : Lattice) (s : Fin 2) (U : DonorProfile)
    (t : SectorSpin 1) (n : SectorFreq 1) :
    sectorCoeff S (oneElectron S (donorSpinLift S s U)) t n =
      (if t 0=s then 1 else 0) * (constantOrbitalValue S * (S.vol:ℂ) * coeff U (n 0)) := by
  let k := n 0
  let j := t 0
  have t0 : t = fun _ => j := funext fun i => congrArg t (Subsingleton.elim i 0)
  have n0 : n = fun _ => k := funext fun i => congrArg n (Subsingleton.elim i 0)
  conv_lhs => rw [t0,n0,oneElectron_coeff]
  let F θ := constantOrbitalValue S * (UnitAddTorus.mFourier (-k) θ * U θ)
  let δ (spin : Fin 2) : ℂ := (if spin=j then 1 else 0)*(if spin=s then 1 else 0)
  have form : (fun x : Cell × Fin 2 => inner ℂ (sectorModeValue S (fun _ : Fin 1 => j) (fun _ => k) (fun _ => x)) (donorSpinLift S s U x)) =ᵐ[spaceSpinMeasure S] fun x : Cell × Fin 2 => F x.1*δ x.2 := by
    filter_upwards [donorSpinLift_ae S s U] with x hx
    change inner ℂ (sectorModeValue S (fun _ : Fin 1 => j) (fun _ => k) (fun _ => x))
      (donorSpinLift S s U x) = _
    rw [hx]
    simp only [sectorModeValue,Fin.prod_univ_one,RCLike.inner_apply']
    change conj ((constantOrbitalValue S*UnitAddTorus.mFourier k x.1)*(if x.2=j then 1 else 0))*
      ((if x.2=s then 1 else 0)*U x.1) = F x.1*δ x.2
    dsimp only [F,δ]
    split_ifs <;> simp [constantOrbitalValue,UnitAddTorus.mFourier_neg,mul_assoc]
  change (∫ x : Cell × Fin 2, inner ℂ (sectorModeValue S (fun _ : Fin 1 => j) (fun _ => k) (fun _ => x)) (donorSpinLift S s U x) ∂spaceSpinMeasure S) = _
  rw [integral_congr_ae form,spaceSpinMeasure,integral_prod_mul F δ]
  have spin : (∫ σ, δ σ ∂Measure.count) = if j=s then 1 else 0 := by
    by_cases h : j=s
    · simp [δ,h,integral_fintype]
    · have z σ : δ σ=0 := by by_cases hh : σ=j <;> simp [δ,hh,h]
      simp [z,h]
  rw [spin,cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal (vol_pos S).le,Complex.real_smul]
  change (S.vol:ℂ) * (∫ θ, constantOrbitalValue S * (UnitAddTorus.mFourier (-k) θ * U θ) ∂μcell) * _ = _
  rw [integral_const_mul]
  change _ * (constantOrbitalValue S * coeff U k) * _ = _
  change _ = (if j=s then 1 else 0)*(constantOrbitalValue S*(S.vol:ℂ)*coeff U k)
  ring

private theorem reflected_coeff (U : DonorProfile) (y : Cell) (k : Fin 3 → ℤ) :
    coeff (donorTranslate U y) k = UnitAddTorus.mFourier (-k) y * coeff U (-k) := by
  haveI : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  haveI : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  rw [coeff,←integral_sub_left_eq_self (fun θ => UnitAddTorus.mFourier (-k) θ * donorTranslate U y θ) μcell y]
  change (∫ θ, UnitAddTorus.mFourier (-k) (y-θ) * U (y-(y-θ)) ∂μcell) = _
  simp_rw [sub_sub_cancel,sub_eq_add_neg,cell_character_add,mul_assoc]
  rw [integral_const_mul,coeff,neg_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  congr 1
  simp [UnitAddTorus.mFourier,AddCircle.toCircle_neg]

/-- A tested kinetic Fourier identity on ordinary spatial profiles gives the
actual H² graph and its exact spin-selected Riesz representative. -/
theorem translated_packet_kinetic_graph (S : Lattice) (u G : DonorProfile)
    (id : ∀ k, coeff G k = (S.kin 0 k : ℂ)*coeff u k) (s : Fin 2) (y : Cell) :
    let f := donorSpinLift S s (donorTranslate u y)
    let g := donorSpinLift S s (donorTranslate G y)
    ∃ h : sectorMemH2 S (oneElectron S f), probeKinOp S f h = g := by
  intro f g
  have graph : ∃ h : sectorMemH2 S (oneElectron S f), sectorKinOp S (oneElectron S f) h = oneElectron S g := by
    apply GateKinetic.graph_of_coeff
    intro t n
    change sectorCoeff S (oneElectron S (donorSpinLift S s (donorTranslate G y))) t n = _
    rw [oneElectron_spin_coeff,reflected_coeff,id]
    change _ = (sectorSymbol S n:ℂ) * sectorCoeff S (oneElectron S (donorSpinLift S s (donorTranslate u y))) t n
    rw [oneElectron_spin_coeff,reflected_coeff]
    have neg : S.kin 0 (-(n 0)) = S.kin 0 (n 0) := by
      have mom : S.momentum 0 (-(n 0)) = -S.momentum 0 (n 0) := by
        funext i
        simp [Lattice.momentum,Matrix.mulVec,dotProduct,Finset.sum_neg_distrib]
      simp [Lattice.kin,mom]
    simp only [sectorSymbol,Fin.sum_univ_one,neg]
    ring
  obtain ⟨h,he⟩ := graph
  refine ⟨h,?_⟩
  let T : Mode S →ₗᵢ[ℂ] SpaceSpinL2 S 1 := Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_piUnique (fun _ : Fin 1 => spaceSpinMeasure S))
  apply T.injective
  exact (oneElectron_probeKinOp S f h).trans he

end ThermalCrystals.PhysicalSpectator
