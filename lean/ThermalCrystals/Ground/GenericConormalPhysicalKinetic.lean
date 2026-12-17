import ThermalCrystals.Ground.GenericConormalPhysicalPole
import ThermalCrystals.Ground.GenericAngularKineticSection

/-! # The mixed kinetic source on the original squared angular test -/

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
open private cutDerivative_mem from ThermalCrystals.Ground.GenericAngularRadialCost
variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {n k : ℕ} {A : AngularEnergyFibre H Q n} {a δ : ℝ}
local notation "μ" => (volume : Measure Phys)
local notation "K" => Lp H 2 μ

namespace AngularEnergySection

/-- The full IMS cost of the radial scalar for this section. -/
def xCutCost (D : AngularEnergySection A k a δ) :=
  radialCutCost (fun x => D.J (angularTail k D.u x)) (fun r => angularWeight a δ r*D.χ r)

private theorem jet_bounds (D : AngularEnergySection A k a δ) (g : ℝ → ℝ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => g ‖x‖)) (compact : HasCompactSupport (fun x : Phys => g ‖x‖))
    (weight : ∀ r, g r=angularWeight a δ r*D.χ r) :
    let dg := fun (j : Fin 3) (x : Phys) => fderiv ℝ (fun y : Phys => g ‖y‖) x (EuclideanSpace.single j 1)
    let v := fun x => D.J (angularTail k D.u x)
    ∀ j : Fin 3, ∃ d c : K, (⇑d =ᵐ[μ] D.dx j) ∧ (⇑c =ᵐ[μ] fun x => dg j x • v x) ∧
      ‖d‖≤Real.sqrt D.xEnergy ∧ ‖c‖≤Real.sqrt D.xCutCost := by
  intro dg v j
  let f := fun i x => dg i x • v x
  have mf (i : Fin 3) : MemLp (f i) 2 μ := (cutDerivative_mem smooth compact i).smul (r:=2) (D.J.comp_memLp (angularTail k D.u))
  refine ⟨(D.dx_mem j).toLp _,(mf j).toLp _,(D.dx_mem j).coeFn_toLp,(mf j).coeFn_toLp,?_,?_⟩
  · rw [angular_toLp_norm,xEnergy,integral_finsetSum _ (fun i _ => (memLp_two_iff_integrable_sq_norm (D.dx_mem i).aestronglyMeasurable).mp (D.dx_mem i))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f:=fun i => ∫ x, ‖D.dx i x‖^2) (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ j))
  · rw [angular_toLp_norm]
    apply Real.sqrt_le_sqrt
    have eg : g=(fun r => angularWeight a δ r*D.χ r) := funext weight
    change _≤radialCutCost v _
    rw [←eg]
    exact Finset.single_le_sum (f:=fun i => ∫ x, ‖f i x‖^2) (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ j)

private theorem weighted_derivative (P : AngularEnergySection A k a δ) (J : H →L[ℂ] H) (gate : P.J=J)
    (g : ℝ → ℝ) (weight : ∀ r, g r=angularWeight a δ r*P.χ r)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => g ‖x‖)) (compact : HasCompactSupport (fun x : Phys => g ‖x‖))
    (dv : Fin 3 → K) (weak : HasHilbertWeakGradient (angularTail k P.u) (fun j => dv j)) :
    ∀ j : Fin 3, P.dx j =ᵐ[μ] fun x => fderiv ℝ (fun y : Phys => g ‖y‖) x (EuclideanSpace.single j 1) • J (angularTail k P.u x) + g ‖x‖ • J (dv j x) := by
  let v := angularTail k P.u
  have mv := J.comp_memLp v
  have mdv (j : Fin 3) := J.comp_memLp (dv j)
  have h := (chartWeak_map J (Lp.memLp v) (fun i => Lp.memLp (dv i)) weak).smooth_smul
    (mv.locallyIntegrable (by norm_num)) (fun i => (mdv i).locallyIntegrable (by norm_num)) smooth
  have eq : P.weighted =ᵐ[μ] fun x => g ‖x‖ • J (v x) := by simpa only [weight,gate] using P.weighted_read
  intro j
  apply weakGradientN_unique eq (fun i => (P.dx_mem i).locallyIntegrable (by norm_num)) _ P.dx_weak h j
  exact fun i => (((cutDerivative_mem smooth compact i).smul (r:=2) mv).add ((smooth.continuous.memLp_top_of_hasCompactSupport compact volume).smul (mdv i))).locallyIntegrable (by norm_num)

private theorem squared_derivative (D : AngularEnergySection A k a δ) (g : ℝ → ℝ)
    (weight : ∀ r, g r=angularWeight a δ r*D.χ r)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => g ‖x‖)) (compact : HasCompactSupport (fun x : Phys => g ‖x‖))
    (w : K) (dw : Fin 3 → K) (weak : HasHilbertWeakGradient w (fun i => dw i))
    (test : ⇑w =ᵐ[μ] fun x => (g ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x))) :
    ∀ j : Fin 3, ⇑(dw j) =ᵐ[μ] fun x => fderiv ℝ (fun y : Phys => g ‖y‖) x (EuclideanSpace.single j 1) • D.J.adjoint (D.weighted x) + g ‖x‖ • D.J.adjoint (D.dx j x) := by
  have mw := D.J.adjoint.comp_memLp' D.weighted_mem
  have mx (i : Fin 3) := D.J.adjoint.comp_memLp' (D.dx_mem i)
  have h := (chartWeak_map D.J.adjoint D.weighted_mem D.dx_mem D.dx_weak).smooth_smul
    (mw.locallyIntegrable (by norm_num)) (fun i => (mx i).locallyIntegrable (by norm_num)) smooth
  have eq : ⇑w =ᵐ[μ] fun x => g ‖x‖ • D.J.adjoint (D.weighted x) := by
    filter_upwards [test,D.weighted_read] with x ht hd
    rw [ht,hd,D.J.adjoint.map_smul_of_tower,smul_smul,weight,pow_two]
  intro j
  apply weakGradientN_unique eq (fun i => (Lp.memLp (dw i)).locallyIntegrable (by norm_num)) _ weak h j
  exact fun i => (((cutDerivative_mem smooth compact i).smul (r:=2) mw).add ((smooth.continuous.memLp_top_of_hasCompactSupport compact volume).smul (mx i))).locallyIntegrable (by norm_num)

private theorem kinetic_mixed_point (J : H →L[ℂ] H) (u v d : H) (g dg : ℝ) :
    inner ℂ (dg • J.adjoint (g • J u) + g • J.adjoint d) v = inner ℂ (d + dg • J u) (g • J v) := by
  rw [J.adjoint.map_smul_of_tower,smul_smul]
  simp only [←Complex.coe_smul,inner_add_left,inner_smul_left,inner_smul_right,Complex.conj_ofReal,J.adjoint_inner_left]
  simp only [Complex.ofReal_mul]
  ring

/-- For the genuine original angular test, the mixed kinetic source only needs the
first x-derivative of the preceding word. Both sides retain the actual radial IMS
loss, which `radial_cost_physical` controls uniformly in the regularization. -/
theorem original_mixed_kinetic [TopologicalSpace.SeparableSpace H] (D P : AngularEnergySection A k a δ)
    (cut : P.χ=D.χ) (gate : P.J=D.J) (hδ : 0<δ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => D.χ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => D.χ ‖x‖))
    (w : K) (dw dp : Fin 3 → K) (wweak : HasHilbertWeakGradient w (fun j => dw j))
    (pweak : HasHilbertWeakGradient P.u (fun j => dp j))
    (test : ⇑w =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x))) :
    ‖∑ j, inner ℂ (dw j) (dp j)‖ ≤ 3*(Real.sqrt D.xEnergy+Real.sqrt D.xCutCost)*(Real.sqrt P.xEnergy+Real.sqrt P.xCutCost) := by
  let g := fun r => angularWeight a δ r*D.χ r
  let dg := fun (j : Fin 3) (x : Phys) => fderiv ℝ (fun y : Phys => g ‖y‖) x (EuclideanSpace.single j 1)
  have sg : ContDiff ℝ ∞ (fun x : Phys => g ‖x‖) := (contDiff_physicalAngularWeight a hδ).mul smooth
  have cg : HasCompactSupport (fun x : Phys => g ‖x‖) := compact.mul_left
  have wg : ∀ r, g r=angularWeight a δ r*P.χ r := fun r => by rw [cut]
  obtain ⟨dv,hv,_⟩ := angularTail_H1_contraction k P.u dp pweak
  have fix := angularTail_fixed_of_radial k D.u w (D.J.adjoint.comp D.J) (fun r => (g r)^2) test
  have wfix : HasHilbertWeakGradient (angularTail k w) (fun j => dw j) := by rw [fix];exact wweak
  have eq := angularTail_dirichlet k w P.u dw dp dw dv wweak pweak wfix hv
  have wgrad := D.squared_derivative g (fun _ => rfl) sg cg w dw wweak test
  have pgrad := P.weighted_derivative D.J gate g wg sg cg dv hv
  let L := Real.sqrt D.xEnergy+Real.sqrt D.xCutCost
  let R := Real.sqrt P.xEnergy+Real.sqrt P.xCutCost
  have each (j : Fin 3) : ‖inner ℂ (dw j) (dv j)‖ ≤ L*R := by
    obtain ⟨d,c,hd,hc,db,cb⟩ := D.jet_bounds g sg cg (fun _ => rfl) j
    obtain ⟨p,t,hp,ht,pb,tb⟩ := P.jet_bounds g sg cg wg j
    have pairing : inner ℂ (dw j) (dv j)=inner ℂ (d+c) (p-t) := by
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [wgrad j,pgrad j,hd,hc,hp,ht,D.weighted_read,Lp.coeFn_add d c,Lp.coeFn_sub p t] with x hw hv hd hc hp ht hx ha hs
      rw [ha,hs]
      dsimp only [Pi.add_apply,Pi.sub_apply]
      rw [hw,hd,hc,hp,ht,gate,hv,add_sub_cancel_left,hx]
      exact kinetic_mixed_point D.J _ _ _ _ _
    rw [pairing]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ((norm_add_le _ _).trans (add_le_add db cb))
      ((norm_sub_le _ _).trans (add_le_add pb tb)) (norm_nonneg _) (by dsimp [L];positivity))
  rw [eq]
  calc ‖∑ j, inner ℂ (dw j) (dv j)‖ ≤ ∑ j, ‖inner ℂ (dw j) (dv j)‖ := norm_sum_le _ _
       _ ≤ ∑ _j : Fin 3, L*R := Finset.sum_le_sum fun j _ => each j
       _ = _ := by simp [L,R];ring

end AngularEnergySection
end ThermalCrystals.Ground.ColumnEngine
