import ThermalCrystals.Ground.PhysicalModeRadialMultiplier
import ThermalCrystals.Ground.GenericConormalAdjointGradient

/-! # Weak derivatives of normalized real harmonic coefficients -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped lp ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
universe u
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Place a real Hilbert space into a complex one with a bounded real left inverse. -/
private theorem complex_retract [TopologicalSpace.SeparableSpace F] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (hH : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H),
      let := hH.complexToReal
      ∃ (I : F →L[ℝ] H) (P : H →L[ℝ] F), ∀ v, P (I v)=v := by
  obtain ⟨idx,b,_⟩ := exists_hilbertBasis ℝ F
  let H : Type u := ℓ²(idx,ℂ)
  let inc := lp.mapCLM (E:=fun _ : idx => ℝ) (F:=fun _ => ℂ) 2 (fun _ => Complex.ofRealCLM)
    (by norm_num : (0:ℝ)≤1) (fun _ => Complex.ofRealCLM_norm.le)
  let re := lp.mapCLM (E:=fun _ : idx => ℂ) (F:=fun _ => ℝ) 2 (fun _ => Complex.reCLM)
    (by norm_num : (0:ℝ)≤1) (fun _ => Complex.reCLM_norm.le)
  let im := lp.mapCLM (E:=fun _ : idx => ℂ) (F:=fun _ => ℝ) 2 (fun _ => Complex.imCLM)
    (by norm_num : (0:ℝ)≤1) (fun _ => Complex.imCLM_norm.le)
  let I := inc.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let P := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp re
  let P' := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp im
  have reim (z : H) : I (P z)+Complex.I • I (P' z)=z := by
    ext j
    change ((b.repr (b.repr.symm (re z)) j : ℝ) : ℂ)+Complex.I*(b.repr (b.repr.symm (im z)) j : ℝ)=z j
    simp only [LinearIsometryEquiv.apply_symm_apply]
    change ((z j).re : ℂ)+Complex.I*((z j).im : ℂ)=z j
    simpa only [mul_comm Complex.I] using Complex.re_add_im (z j)
  have sep : TopologicalSpace.SeparableSpace H := by
    let pack := fun uv : F×F => I uv.1+Complex.I • I uv.2
    have hc : Continuous pack := (I.continuous.comp continuous_fst).add
      ((I.continuous.comp continuous_snd).const_smul Complex.I)
    have onto : Function.Surjective pack := fun z => ⟨(P z,P' z),reim z⟩
    exact onto.denseRange.separableSpace hc
  refine ⟨H,inferInstance,inferInstance,inferInstance,sep,I,P,?_⟩
  intro v
  change b.repr.symm (re (inc (b.repr v)))=v
  apply b.repr.injective
  simp only [LinearIsometryEquiv.apply_symm_apply]
  ext j
  rfl

private theorem weak_map_column {n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (u : Column n X) (g : Fin n → Column n X)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) :
    HasHilbertWeakGradientN (L.compLpL 2 volume u) (fun j => L.compLpL 2 volume (g j)) :=
  weakGradient_congr_ae (HasHilbertWeakGradientN.map_real L weak (Lp.memLp u) (fun j => Lp.memLp (g j)))
    (L.coeFn_compLpL u).symm (fun j => (L.coeFn_compLpL (g j)).symm)

/-- Dimension-raising preserves the form-valued weak gradient through the origin. -/
theorem normalizedRealMode_gradient [TopologicalSpace.SeparableSpace F] (d : ℕ) (Y : Fin (2*d+1))
    (u : Column 3 F) (g : Fin 3 → Column 3 F) (weak : HasHilbertWeakGradientN u (fun i => g i)) :
    ∃ du : Fin (2*d+3) → Column (2*d+3) F,
      HasHilbertWeakGradientN (jetColumn (normalizedRealMode d Y u)) (fun j => du j) ∧
        ∀ i, ⇑(du i) =ᵐ[volume] fun z =>
          (z i/‖z‖) • (‖z‖⁻¹^d • (realModeCoefficient ⟨d,Y⟩ (fun x : Phys =>
            ∑ j, (x j/‖x‖) • g j x) ‖z‖ - ((d:ℝ)/‖z‖) • realModeCoefficient ⟨d,Y⟩ u ‖z‖)) := by
  obtain ⟨H,gn,ip,cm,sep,I,P,left⟩ := complex_retract (F:=F)
  let : NormedAddCommGroup H := gn
  let : InnerProductSpace ℂ H := ip
  let : CompleteSpace H := cm
  let : TopologicalSpace.SeparableSpace H := sep
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  obtain ⟨w,htr,_,grad⟩ := exists_physical_mode_energy I d Y u (fun i => I.compLpL 2 volume (g i))
    (weak_map_column I u g weak)
  let z := energyValue I w
  let k := fun j => energyGradient I j w
  refine ⟨fun j => P.compLpL 2 volume (k j),?_,?_⟩
  · refine weakGradient_congr_ae
      (weak_map_column P z k (energyValue_gradient I w)) ?_ (fun _ => ae_eq_refl _)
    have repr : ⇑(jetColumn (normalizedRealMode d Y u)) =ᵐ[volume] normalizedRealMode d Y u :=
      jetColumn_ae (realMode_form_mass d Y u).1
    have zrep := I.coeFn_compLpL (energyTransverse I w)
    change ⇑z =ᵐ[volume] _ at zrep
    filter_upwards [P.coeFn_compLpL z,zrep,htr,repr] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,left,h₃,h₄]
    rfl


  · let Hgrad := fun j : Fin 3 => I.compLpL 2 volume (g j)
    let R := radialGradientField (fun j => Hgrad j)
    let R₀ := fun x : Phys => ∑ j, (x j/‖x‖) • g j x
    have mR : MemLp R 2 volume := radialGradientField_memLp (fun j => Lp.memLp (Hgrad j))
    let Rcol := mR.toLp R
    have hsum : (fun x => P (R x)) =ᵐ[volume] R₀ := by
      filter_upwards [ae_all_iff.mpr (fun j : Fin 3 => I.coeFn_compLpL (g j))] with x hj
      change P (∑ j, (x j/‖x‖) • Hgrad j x)=_
      simp only [map_sum,map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [show Hgrad j x=I (g j x) from hj j,left]
    have hc : ⇑Rcol=ᵐ[volume] R := mR.coeFn_toLp
    have hcP : ⇑(P.compLpL 2 volume Rcol) =ᵐ[volume] R₀ :=
      (P.coeFn_compLpL Rcol).trans ((hc.fun_comp P).trans hsum)
    let k₀ : SphIdx := ⟨d,Y⟩
    have co {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {f h : Phys → X}
        (a : f=ᵐ[volume] h) : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), realModeCoefficient k₀ f r=realModeCoefficient k₀ h r := by
      filter_upwards [ae_sphere_of_ae a] with r hr
      apply integral_congr_ae
      filter_upwards [hr] with ω eq
      rw [eq]
    have hrad : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P (realModeCoefficient k₀ R r)=realModeCoefficient k₀ R₀ r := by
      filter_upwards [co hc,co hcP,realModeCoefficient_map P k₀ Rcol] with r h₁ h₂ h₃
      rw [←h₁,←h₃,h₂]
    intro j
    filter_upwards [P.coeFn_compLpL (k j),grad j,ae_lifted_radius d hrad,
      ae_lifted_radius d (realModeCoefficient_map I k₀ u)] with x hp hg hr hv
    rw [hp]
    change P (energyGradient I j w x)=_
    rw [hg]
    change P ((x j/‖x‖) • (‖x‖⁻¹^d • (realModeCoefficient k₀ R ‖x‖-
      ((d:ℝ)/‖x‖) • realModeCoefficient k₀ (I.compLpL 2 volume u) ‖x‖)))=_
    simp only [map_smul,map_sub,hr,hv,left]
    rfl

end ThermalCrystals.Ground.LiftRegularity
