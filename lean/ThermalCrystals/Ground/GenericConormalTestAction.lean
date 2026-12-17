import ThermalCrystals.Ground.GenericConormalOriginalWordEquation
import ThermalCrystals.Ground.GenericAngularOriginalAction

/-! # The true product graph test for the distributional tagged Hamiltonian -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace Laplacian
namespace ThermalCrystals.Ground.ColumnEngine
open private lap_sum e direction partial_smooth from ThermalCrystals.Ground.GenericConormalLaplacian
open private tag_pair_eq tagPolePair tagLapPair from ThermalCrystals.Ground.GenericConormalCoulombSource
open private weakGradient_comp from ThermalCrystals.Ground.GenericConormalTagFormEquation
variable {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "μ" => (volume : Measure Phys)

/-- On a real scalar probe, the original distributional Hamiltonian is precisely
the weak first-gradient form minus the signed point-pole action. -/
theorem conormalTagPair_first_gradient {v : Phys → ℂ} {g : Fin 3 → Phys → ℂ} (Z : ℝ)
    (hv : MemLp v 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) (weak : HasHilbertWeakGradient v g)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    conormalTagPair Z φ v = (1/2:ℝ) • (∑ i : Fin 3, ∫ x : Phys, fderiv ℝ φ x (EuclideanSpace.single i 1) • g i x) - conormalPolePair Z φ v := by
  let d := fun (i : Fin 3) (f : Phys → ℝ) x => fderiv ℝ f x (EuclideanSpace.single i 1)
  have ip (i : Fin 3) : (∫ x, d i (d i φ) x • v x) = -∫ x, d i φ x • g i x := by
    have r := weak (d i φ) (partial_smooth hs _) (hc.fderiv_apply ℝ _) (EuclideanSpace.single i 1)
    simpa only [d,PiLp.single_apply,Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using r
  have lap : tagLapPair φ v = -(∑ i : Fin 3, ∫ x, d i φ x • g i x) := by
    unfold tagLapPair
    rw [lap_sum hs]
    have hi (i : Fin 3) : Integrable (fun x => d i (d i φ) x • v x) μ := (hv.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (partial_smooth (partial_smooth hs (e i)) (e i)).continuous ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _)
    simp only [Finset.sum_apply,Finset.sum_smul]
    change (∫ x, ∑ i : Fin 3, d i (d i φ) x • v x) = _
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [ip,Finset.sum_neg_distrib]
  have h := tag_pair_eq Z hs hc (hv.locallyIntegrable (by norm_num)) ((column_div_radius_memLp hv hg weak).locallyIntegrable (by norm_num))
  change conormalTagPair Z φ v = (-(1/2):ℝ) • tagLapPair φ v - conormalPolePair Z φ v at h
  rw [h,lap,neg_smul,smul_neg,neg_neg]

/-- The real product test embedded into the complex chart graph. -/
def realChartTensor (E : Q →L[ℂ] H) {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : Q →L[ℂ] ProductChartGraph 3 Q H :=
  productChartTensor E (Complex.ofRealCLM.contDiff.comp hs) (hc.comp_left rfl)

omit [CompleteSpace H] in
/-- The value and all three genuine derivative components of the real elementary tensor. -/
theorem realChartTensor_spec (E : Q →L[ℂ] H) {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : Q) :
    let p := realChartTensor E hs hc a
    (⇑p.1 =ᵐ[μ] fun x => φ x • a) ∧ ∀ j : Fin 3, ⇑(p.2 j) =ᵐ[μ] fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) • E a := by
  intro p
  obtain ⟨value,jet⟩ := productChartTensor_spec E (Complex.ofRealCLM.contDiff.comp hs) (hc.comp_left rfl) a
  refine ⟨?_,?_⟩
  · exact value.mono fun x hx => hx.trans (Complex.coe_smul _ _)
  · intro j
    filter_upwards [jet j] with x h
    rw [show p.2 j x = _ from h,fderiv_comp x Complex.ofRealCLM.differentiableAt (hs.differentiable (by simp) x),Complex.ofRealCLM.fderiv,
      ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.coe_smul]

/-- Both projected pairings from the word-source distribution agree with the actual
native energy action on the original unprojected column and derivative graph. -/
theorem conormalTagPair_realChart (E : Q →L[ℂ] H) (Z : ℝ) (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient (fun x => E (u x)) (fun j => du j)) {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (a : Q) :
    let p := realChartTensor E hs hc a
    let z := fun x => inner ℂ (E a) (E (u x))
    let po := (Z:ℂ)*(∫ x : Phys, ‖x‖⁻¹ • inner ℂ (E.compLp p.1 x) (E.compLp u x))
    conormalTagPair Z φ z=(2:ℂ)⁻¹*(∑ j, inner ℂ (p.2 j) (du j))-po ∧ conormalPolePair Z φ z=po := by
  intro p z po
  let L := innerSL ℂ (E a)
  have hw := weakGradient_comp L (E.comp_memLp u) (fun j => Lp.memLp (du j)) weak
  have h := conormalTagPair_first_gradient Z (L.comp_memLp' (E.comp_memLp u)) (fun j => L.comp_memLp (du j)) hw φ hs hc
  obtain ⟨val,deriv⟩ := realChartTensor_spec E hs hc a
  have pole : conormalPolePair Z φ z=po := by
    change (Z:ℝ) • _ = _
    rw [←Complex.coe_smul,smul_eq_mul]
    apply congrArg ((Z:ℂ)*·)
    apply integral_congr_ae
    filter_upwards [E.coeFn_compLp p.1,E.coeFn_compLp u,val] with x hp hu hx
    change φ x • (‖x‖⁻¹ • inner ℂ (E a) (E (u x))) = _
    rw [hp,hu,hx,E.map_smul_of_tower]
    simp only [←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,smul_eq_mul]
    ring
  have kin (j : Fin 3) : (∫ x : Phys, fderiv ℝ φ x (EuclideanSpace.single j 1) • L (du j x))=inner ℂ (p.2 j) (du j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [deriv j] with x hx
    rw [hx]
    simp only [←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,smul_eq_mul];rfl
  refine ⟨?_,pole⟩
  change conormalTagPair Z φ z = (1/2:ℝ) • (∑ i : Fin 3, ∫ x : Phys, fderiv ℝ φ x (EuclideanSpace.single i 1) • L (du i x)) - conormalPolePair Z φ z at h
  rw [h,pole,Finset.sum_congr rfl (fun i _ => kin i)]
  congr 1
  rw [←Complex.coe_smul,smul_eq_mul]
  norm_num

end ThermalCrystals.Ground.ColumnEngine
