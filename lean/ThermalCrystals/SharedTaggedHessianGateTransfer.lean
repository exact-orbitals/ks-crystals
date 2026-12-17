import ThermalCrystals.SharedTaggedHessianRemoval
import ThermalCrystals.SharedCountConfigurationGate

/-! A single smooth macroscopic count selector commutes with neutral
replacement wherever both orbitals are supported on its unit plateau. -/
noncomputable section
set_option maxHeartbeats 900000
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary GateKinetic RadialCountGate
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

private theorem mult_alternating (S : Lattice) {n : ℕ} (G : Rep n)
    (sym : ∀ q (σ : Equiv.Perm (Fin n)),G (q ∘ σ)=G q) (u : FermionSpace S n) :
    mult S G u.val ∈ FermionSpace S n := by
  let W := mult S G
  apply (mem_fermionSpace _).mpr
  intro σ
  have perm : MeasurePreserving (fun q : SectorConfig n => q ∘ σ)
      (fermionConfigMeasure S n) (fermionConfigMeasure S n) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  let c : ℂ := Equiv.Perm.sign σ
  have h := fermionPerm_apply_ae σ u.val
  rw [(mem_fermionSpace _).mp u.property σ] at h
  have hu : ∀ᵐ q ∂fermionConfigMeasure S n, u.val (q ∘ σ) = c * u.val q :=
    h.symm.trans (Lp.coeFn_smul c u.val)
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae σ (W u.val),perm.quasiMeasurePreserving.ae (mult_ae S G u.val),
    hu,mult_ae S G u.val,Lp.coeFn_smul c (W u.val)] with q h₁ h₂ h₃ h₄ h₅
  change (fermionPerm S σ (W u.val)) q = _ at h₁
  change W u.val (q ∘ σ) = (G (q ∘ σ):ℂ) * u.val (q ∘ σ) at h₂
  change (c • W u.val) q = c * W u.val q at h₅
  rw [h₁,h₂,sym,h₃,h₅,h₄]
  ring

def countMultiplier (S : Lattice) (n : ℕ) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ)) : FermionSpace S n →L[ℂ] FermionSpace S n :=
  let G := F.comp (profileCount (N:=n) χ)
  ((mult S G).comp (FermionSpace S n).subtypeL).codRestrict _ (mult_alternating S G (by
    intro q σ
    simp only [G,ContinuousMap.comp_apply,profileCount_value,Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => χ (q i).1)]))

theorem countMultiplier_ae (S : Lattice) {n : ℕ} (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ)) (u : FermionSpace S n) :
    ⇑(countMultiplier S n χ F u).val =ᵐ[fermionConfigMeasure S n] fun q => (F (∑ i,χ (q i).1):ℂ) * u.val q := by
  change ⇑(mult S (F.comp (profileCount (N:=n) χ)) u.val) =ᵐ[_] _
  simpa only [ContinuousMap.comp_apply,profileCount_value] using mult_ae S (F.comp (profileCount (N:=n) χ)) u.val

private theorem countMultiplier_symmetric (S : Lattice) {n : ℕ} (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ)) (u v : FermionSpace S n) :
    inner ℂ (countMultiplier S n χ F u) v = inner ℂ u (countMultiplier S n χ F v) := by
  change inner ℂ (countMultiplier S n χ F u).val v.val = inner ℂ u.val (countMultiplier S n χ F v).val
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [countMultiplier_ae S χ F u,countMultiplier_ae S χ F v] with q hu hv
  rw [hu,hv]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]; ring

private def shifted (F : C(ℝ,ℝ)) : C(ℝ,ℝ) := F.comp (ContinuousMap.const ℝ 1 + ContinuousMap.id ℝ)

theorem count_removal_plateau (S : Lattice) {n : ℕ} (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ)) (f : Mode S)
    (sup : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → f t = 0) (u : FermionSpace S (n+1)) :
    (createMode f).adjoint (countMultiplier S (n+1) χ F u) =
      countMultiplier S n χ (shifted F) ((createMode f).adjoint u) := by
  apply Subtype.ext
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) 0).symm
  have he : MeasurePreserving e (μ.prod ν) (fermionConfigMeasure S (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have frozen := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).quasiMeasurePreserving.ae
    (he.quasiMeasurePreserving.ae (countMultiplier_ae S χ F u)))
  let U := countMultiplier S (n+1) χ F u
  let z := (createMode f).adjoint u
  let c := (Real.sqrt (n+1):ℂ)
  apply Lp.ext
  rw [createMode_adjoint_val]
  have zz : ⇑z.val =ᵐ[ν] fun y => c*(∫ t,inner ℂ (f t) (u.val (frozenTag 0 y t)) ∂μ) := by
    dsimp only [z]
    rw [createMode_adjoint_val]
    filter_upwards [Lp.coeFn_smul c ((insertMode S n f).adjoint u.val),removeMode_ae S f u.val] with y hy hq
    rw [hy,Pi.smul_apply,hq]; rfl
  filter_upwards [countMultiplier_ae S χ (shifted F) z,Lp.coeFn_smul c ((insertMode S n f).adjoint U.val),
    removeMode_ae S f U.val,frozen,zz] with y hy hs hr hu hz
  let m := ∑ i,χ (y i).1
  have aux : (∫ t,inner ℂ (f t) (U.val (frozenTag 0 y t)) ∂μ) =
      (F (1+m):ℂ)*(∫ t,inner ℂ (f t) (u.val (frozenTag 0 y t)) ∂μ) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [sup,hu] with t hsup ht
    by_cases one : χ t.1=1
    · have eq0 : frozenTag 0 y t 0 = t := by simp [frozenTag,MeasurableEquiv.piFinSuccAbove_symm_apply]
      have eqs (i : Fin n) : frozenTag 0 y t i.succ = y i := by simp [frozenTag,MeasurableEquiv.piFinSuccAbove_symm_apply]
      change U.val (frozenTag 0 y t) = (F (∑ i,χ (frozenTag 0 y t i).1):ℂ)*u.val (frozenTag 0 y t) at ht
      rw [ht,Fin.sum_univ_succ,eq0,one]
      simp only [eqs,m,RCLike.inner_apply]; ring
    · simp [hsup one]
  change (c • (insertMode S n f).adjoint U.val) y = (countMultiplier S n χ (shifted F) z).val y
  rw [hs,hy,Pi.smul_apply,hr,aux,hz]
  change c*((F (1+m):ℂ)*_) = (F (1+m):ℂ)*(c*_)
  ring

theorem count_replacement_commutes (S : Lattice) {n : ℕ} (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ))
    (f g : Mode S) (sf : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → f t = 0)
    (sg : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → g t = 0) (u : FermionSpace S (n+1)) :
    createMode g ((createMode f).adjoint (countMultiplier S (n+1) χ F u)) =
      countMultiplier S (n+1) χ F (createMode g ((createMode f).adjoint u)) := by
  rw [count_removal_plateau S χ F f sf]
  apply ext_inner_left ℂ
  intro z
  let a := (createMode f).adjoint u
  let H := countMultiplier S n χ (shifted F)
  let G := countMultiplier S (n+1) χ F
  calc
    _ = inner ℂ ((createMode g).adjoint z) (H a) := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = inner ℂ (H ((createMode g).adjoint z)) a := (countMultiplier_symmetric ..).symm
    _ = inner ℂ ((createMode g).adjoint (G z)) a := congrArg (fun v => inner ℂ v a) (count_removal_plateau S χ F g sg z).symm
    _ = inner ℂ (G z) (createMode g a) := ContinuousLinearMap.adjoint_inner_left .. 
    _ = _ := countMultiplier_symmetric ..

end ThermalCrystals.PhysicalSpectator
