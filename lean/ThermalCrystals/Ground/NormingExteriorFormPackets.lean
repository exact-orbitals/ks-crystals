import ThermalCrystals.Ground.TwoHoleExteriorEnergy
import ThermalCrystals.SharedCountCalibratedForm

/-! # Fixed-system spectator form bounds from two opposite-spin physical insertions -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator
open private greenProjection_openQuotient greenProjection_zero from ThermalCrystals.GreenLocalRepresentative
open private vacant_ae_law torusDist_of_notMem_packet from ThermalCrystals.Ground.TwoHoleExteriorEnergy
open private exists_exterior_offset physical_coulomb_abs_bound from ThermalCrystals.Ground.TwoHoleExteriorEnergy

private structure FormPacket (S : Lattice) (X : Phys) (r : ℝ) (σ : Fin 2) where
  f : OneMode S
  ρ : Phys → ℝ
  graph : sectorMemH2 S (oneElectron S f)
  radial : IsRadialPacket S (greenProjection S X) r ρ f
  unit : ‖f‖=1
  core : Set (Cell × Fin 2)
  inBall : core ⊆ twoHolePacketSet S X r
  spin : ∀ p∈core, p.2=σ
  support : ∀ᵐ p ∂spaceSpinMeasure S, p∉core → f p=0
  kinetic_support : ∀ᵐ p ∂spaceSpinMeasure S, p∉core → probeKinOp S f graph p=0

private theorem formPacket_exists (S : Lattice) (x : Phys) {r : ℝ} (hr : 0<r)
    (small : r<greenInjectivityRadius S) (spin : Fin 2) : Nonempty (FormPacket S x r spin) := by
  obtain ⟨_,_,packet⟩ := exists_shellRadialPacket
  obtain ⟨ρ,f,H,rad,unit,supp,ksupp,_⟩ := packet (s := r/2) (w := r/8) (b := r)
    (by positivity) (by linarith) (by linarith) S small (greenProjection S x) spin
  let C := shellPacketCore S (greenProjection S x) spin {u : Phys | |‖u‖-r/2| ≤ (r/8)/2}
  refine ⟨⟨f,ρ,H,rad,unit,C,?_,fun _ h => h.1,supp,ksupp⟩⟩
  rintro p ⟨_,u,hu,he⟩
  change |‖u‖-r/2| ≤ (r/8)/2 at hu
  refine ⟨x-u, ?_, ?_⟩
  · rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg]
    linarith [(abs_le.mp hu).2]
  · change greenProjection S (x-u)=p.1
    rw [PhysicalBoundary.greenProjection_sub,he]
    abel

private theorem two_form_packets {S : Lattice} {n : ℕ} {X Y : Phys} {r : ℝ}
    (f : FormPacket S X r 0) (t : FormPacket S Y r 1) (u : FermionSpace S n)
    (hu : sectorMemH1 S u.val) (vac : VacantSpinHole f.core u) (vad : VacantSpinHole t.core u) :
    let w := createMode f.f (createMode t.f u)
    Disjoint f.core t.core ∧ sectorMemH1 S w.val ∧ ‖w.val‖^2=‖u.val‖^2 ∧
      (sectorKin S w.val w.val).re = (sectorKin S u.val u.val).re +
        ((inner ℂ f.f (probeKinOp S f.f f.graph)).re + (inner ℂ t.f (probeKinOp S t.f t.graph)).re)*‖u.val‖^2 := by
  intro w
  have ds : Disjoint f.core t.core := Set.disjoint_left.mpr fun _ hf ht => Fin.zero_ne_one ((f.spin _ hf).symm.trans (t.spin _ ht))
  let u₂ := createMode t.f u
  have vac' : VacantSpinHole f.core u₂ :=
    vac.createMode t.f (t.support.mono fun p hp h => hp (fun h' => Set.disjoint_left.mp ds h h'))
  have h₂ := memH1_createMode t.f t.graph.memH1 u hu
  have n₂ : ‖u₂‖^2=‖u‖^2 := by simpa [u₂,t.unit] using norm_sq_createMode_of_hole u vad t.f t.support
  have n₁ : ‖w‖^2=‖u₂‖^2 := by simpa [w,u₂,f.unit] using norm_sq_createMode_of_hole u₂ vac' f.f f.support
  refine ⟨ds,memH1_createMode f.f f.graph.memH1 u₂ h₂,n₁.trans n₂,?_⟩
  change (sectorKin S (createMode f.f u₂).val (createMode f.f u₂).val).re=_
  rw [kinetic_create_of_vacancy f.f f.graph u₂ u₂ h₂ h₂ vac' f.support f.kinetic_support,
    show sectorKin S u₂.val u₂.val = _ from kinetic_create_of_vacancy t.f t.graph u u hu hu vad t.support t.kinetic_support]
  have mass {j : ℕ} (a : FermionSpace S j) : inner ℂ a.val a.val = ((‖a‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [mass,mass,n₂,f.unit,t.unit]
  simp only [one_pow,Complex.ofReal_one,one_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  change _=(sectorKin S u.val u.val).re+_*‖u‖^2
  ring

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- The frozen reference potential on a positive exterior has fixed-system upper
and lower bounds on *every* exterior slice. Opposite packet spins make separation
automatic even when the two reduced centres coincide. -/
theorem exterior_reference_slice_bounds (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative S Γ.cell.green)
    (c R : Cell) {δ : ℝ} (hδ : 0<δ) :
    let P := Γ.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) 0 0
    ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ (v : ColumnSpace' S n), TwoHoleFormDomain c R δ v →
      ∀ k α β, let u := twoHoleSlice v k α β
        Integrable (fun q => P q*‖u q‖^2) (fermionConfigMeasure S n) ∧
        (∫ q, |P q| *‖u q‖^2 ∂fermionConfigMeasure S n) ≤ a*(sectorKin S u u).re+b*‖u‖^2 ∧
        -(1/2:ℝ)*(sectorKin S u u).re-D*‖u‖^2 ≤ ∫ q, P q*‖u q‖^2 ∂fermionConfigMeasure S n := by
  obtain ⟨X,rfl⟩ := (greenProjection_openQuotient S).surjective c
  obtain ⟨Y,rfl⟩ := (greenProjection_openQuotient S).surjective R
  intro P
  let c := greenProjection S X
  let R := greenProjection S Y
  have hl' : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
  let K := ‖toCoordCLM Λ‖
  have hK : 0≤K := norm_nonneg _
  let r := min (greenInjectivityRadius S/2) (δ*(l:ℝ)/(K+1))
  have hr : 0<r := lt_min (half_pos (greenInjectivityRadius_spec S).1) (div_pos (mul_pos hδ hl') (by linarith))
  have fit : K*(0+r)<2*(δ*l) := by
    have b := (le_div_iff₀ (show 0<K+1 by linarith)).mp (min_le_right (greenInjectivityRadius S/2) (δ*(l:ℝ)/(K+1)))
    change r*(K+1)≤δ*l at b
    nlinarith [mul_pos hδ hl']
  have small : r<greenInjectivityRadius S := (min_le_left _ _).trans_lt (half_lt_self (greenInjectivityRadius_spec S).1)
  obtain ⟨f⟩ := formPacket_exists S X hr small 0
  obtain ⟨t⟩ := formPacket_exists S Y hr small 1
  let T := (inner ℂ f.f (probeKinOp S f.f f.graph)).re+(inner ℂ t.f (probeKinOp S t.f t.graph)).re
  let A := twoHoleAveragedCoulomb M l hl hN g f.ρ t.ρ c R
  obtain ⟨J,offset⟩ := exists_exterior_offset Γ hN g f.radial.1 t.radial.1 c R 0 0
    (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R)
  obtain ⟨a,ha,b,hb,upper⟩ := physical_coulomb_abs_bound Γ
  obtain ⟨D,lower⟩ := Γ.cell.form_stability
  refine ⟨a,ha,max 0 (a*T+b+|J|),le_max_left ..,max 0 (T/2+D-J),le_max_left ..,?_⟩
  intro v hv k α β
  let u : FermionSpace S n := ⟨twoHoleSlice v k α β,hv.fermion k α β⟩
  let μ := twoHoleKetLaw S u.val
  have hv' : TwoHoleFormDomain c R ((δ*(l:ℝ))/(l:ℝ)) v := by simpa only [mul_div_cancel_right₀ δ hl'.ne'] using hv
  obtain ⟨vac,vad⟩ := hv'.packetVacancies k α β (dist_self X).le (dist_self Y).le fit fit
  have hf : VacantSpinHole f.core u := vac.mono fun q hq ⟨i,hi⟩ => hq ⟨i,f.inBall hi⟩
  have ht : VacantSpinHole t.core u := vad.mono fun q hq ⟨i,hi⟩ => hq ⟨i,t.inBall hi⟩
  let w := createMode f.f (createMode t.f u)
  obtain ⟨ds,hw,normid,kin⟩ := two_form_packets f t u (hv.memH1 k α β) hf ht
  obtain ⟨iA,eqA,absA⟩ := Γ.twoHoleTrial_coulomb_expectation hN g f.radial t.radial ds u hf ht f.support t.support hw
  have good : ∀ᵐ q ∂μ, (∀ i, TorusDistGe S r ((q i).1-c)) ∧ ∀ i, TorusDistGe S r ((q i).1-R) := by
    filter_upwards [vacant_ae_law u vac,vacant_ae_law u vad] with q hq ht'
    exact ⟨fun i => torusDist_of_notMem_packet (hq i),fun i => torusDist_of_notMem_packet (ht' i)⟩
  have ePJ : (fun q => A q+J) =ᵐ[μ] P := by
    filter_upwards [good] with q hq
    simpa only [greenProjection_zero,add_zero,A] using
      (offset q (by simpa only [greenProjection_zero,add_zero] using hq.1) (by simpa only [greenProjection_zero,add_zero] using hq.2)).symm
  have iP := (iA.add (integrable_const J)).congr ePJ
  have hm : μ.real univ=‖u.val‖^2 := twoHoleKetLaw_real_univ u.val
  have eqP : (∫ q, P q ∂μ)=(∫ q, A q ∂μ)+J*‖u.val‖^2 := by
    rw [← integral_congr_ae ePJ,integral_add iA (integrable_const _),integral_const,hm,smul_eq_mul,mul_comm]
  have absP : ∀ᵐ q ∂μ, |P q| ≤ |A q|+|J| := ePJ.mono fun q he => he ▸ abs_add_le _ _
  have absbound := integral_mono_ae iP.abs (iA.abs.add (integrable_const _)) absP
  change (∫ q, |P q| ∂μ)≤∫ q, |A q|+|J| ∂μ at absbound
  rw [integral_add iA.abs (integrable_const _),integral_const,hm,smul_eq_mul] at absbound
  let full := twoHoleFullKet hN w.val
  have hfull : sectorMemH1 S full := twoHoleFullKet_memH1 hN hw
  have upper' := absA.trans (upper full hfull)
  have meas := coulomb_aesm_of M l hl Γ.cell.green_eq.1.aestronglyMeasurable
  have iV := (Γ.integrable_abs_coulomb_of_memH1 hfull).mono' (meas.mul ((Lp.aestronglyMeasurable full).norm.pow 2))
    (ae_of_all _ fun q => by simp [Real.norm_eq_abs])
  have lower' := lower full hfull iV
  change _ ≤ (sectorKin S (twoHoleFullKet hN w.val) (twoHoleFullKet hN w.val)).re +
    ∫ q, coulomb M l hl Γ.cell.green q * ‖twoHoleFullKet hN w.val q‖^2 ∂fermionConfigMeasure S _ at lower'
  dsimp only [full] at upper' lower'
  rw [twoHoleFullKet_norm,twoHoleFullKet_kinetic,normid,kin] at upper'
  rw [eqA,twoHoleFullKet_norm,twoHoleFullKet_kinetic,normid,kin] at lower'
  change (∫ q, |A q| ∂μ) ≤ a*((sectorKin S u.val u.val).re+T*‖u.val‖^2)+b*‖u.val‖^2 at upper'
  change (1/2:ℝ)*((sectorKin S u.val u.val).re+T*‖u.val‖^2)-D*‖u.val‖^2 ≤
    (sectorKin S u.val u.val).re+T*‖u.val‖^2+∫ q, A q ∂μ at lower'
  refine ⟨(integrable_twoHoleKetLaw_iff u.val P).mp iP,?_,?_⟩
  · change (∫ q, |P q| *‖u.val q‖^2 ∂fermionConfigMeasure S n) ≤ _
    rw [← integral_twoHoleKetLaw]
    have maj := mul_le_mul_of_nonneg_right (le_max_right 0 (a*T+b+|J|)) (sq_nonneg ‖u.val‖)
    change (∫ q, |P q| ∂μ)≤a*(sectorKin S u.val u.val).re+max 0 (a*T+b+|J|)*‖u.val‖^2
    linarith only [absbound,upper',maj]
  · change _ ≤ ∫ q, P q*‖u.val q‖^2 ∂fermionConfigMeasure S n
    rw [← integral_twoHoleKetLaw]
    have maj := mul_le_mul_of_nonneg_right (le_max_right 0 (T/2+D-J)) (sq_nonneg ‖u.val‖)
    change -(1/2:ℝ)*(sectorKin S u.val u.val).re-max 0 (T/2+D-J)*‖u.val‖^2 ≤ ∫ q, P q ∂μ
    linarith only [eqP,lower',maj]

end GroundCell
end ThermalCrystals.Ground
