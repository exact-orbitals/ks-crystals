import ThermalCrystals.Ground.GenericAngularRadialCost
import ThermalCrystals.Ground.PartialWaveGradientLinearity

/-! # The original weak x pairing for a regularized angular energy section -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

variable {H Q F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {ny k : ℕ} {A : AngularEnergyFibre H Q ny} {a δ : ℝ}

/-- From the input column and its actual form representative, recover the original
Dirichlet pairing with the compact squared angular test and its sharp IMS bound,
using the Cartesian x-energy of the same section. -/
theorem AngularEnergySection.original_x_test [TopologicalSpace.SeparableSpace H]
    (D : AngularEnergySection A k a δ) (ha : 0≤a) (hab : a < (k:ℝ)+1/2) (hδ : 0<δ)
    (E : F →L[ℂ] H) (B : F →L[ℂ] F) (preserves : ∀ v, E (B v)=D.J.adjoint (D.J (E v)))
    {U : Set Phys} (openU : IsOpen U) {domain : F → Prop} (dense : Dense {v | domain v})
    (smooth : ContDiff ℝ ∞ (fun x : Phys => D.χ ‖x‖))
    (compact : HasCompactSupport (fun x : Phys => D.χ ‖x‖)) (inside : tsupport (fun x : Phys => D.χ ‖x‖) ⊆ U)
    (diff : ∀ r : ℝ, 0<r → DifferentiableAt ℝ D.χ r)
    (u : Lp F 2 (volume : Measure Phys)) (rep : E.compLp u=D.u)
    (du : Fin 3 → Lp H 2 (volume : Measure Phys)) (weak : HasHilbertWeakGradient D.u (fun j => du j)) :
    let v := fun x : Phys => D.J (angularTail k D.u x)
    let g := fun r => angularWeight a δ r * D.χ r
    ∃ w : ProductChartGraph 3 F H, w ∈ productChartCore E U domain ∧
      (⇑w.1 =ᵐ[volume] fun x => (g ‖x‖)^2 • B (angularTail k u x)) ∧
      (⇑(E.compLp w.1) =ᵐ[volume] fun x => (g ‖x‖)^2 • D.J.adjoint (v x)) ∧
      HasHilbertWeakGradient (E.compLp w.1) (fun j => w.2 j) ∧
      (∑ j, (inner ℂ (w.2 j) (du j)).re)/2 = D.xEnergy/2 - radialCutCost v g/2 ∧
      radialCutCost v g ≤ a*((k:ℝ)+1/2)*D.invEnergy +
        ((k:ℝ)+1/2)/((k:ℝ)+1/2-a)*radialTransitionCost v a δ D.χ := by
  intro v g
  have weightedSmooth : ContDiff ℝ ∞ (fun x : Phys => g ‖x‖) := (contDiff_physicalAngularWeight a hδ).mul smooth
  have weightedCompact : HasCompactSupport (fun x : Phys => g ‖x‖) := compact.mul_left
  have weightedInside : tsupport (fun x : Phys => g ‖x‖) ⊆ U := tsupport_mul_subset_right.trans inside
  have h := angularChart_kinetic_test E D.J B preserves openU dense k g weightedSmooth weightedCompact weightedInside u du (rep ▸ weak)
  dsimp only at h
  rw [rep] at h
  obtain ⟨dv,_,w,mem,formval,val,grad,mj,wj,pair⟩ := h
  refine ⟨w,mem,formval,val,grad,?_,D.radial_cost_physical ha hab hδ smooth compact diff⟩
  let dj := fun (j : Fin 3) (x : Phys) => fderiv ℝ (fun z : Phys => g ‖z‖) x (EuclideanSpace.single j 1) • v x +
    g ‖x‖ • D.J (dv j x)
  have same : (fun x : Phys => g ‖x‖ • v x) =ᵐ[volume] D.weighted := by
    filter_upwards [D.J.coeFn_compLp (angularTail k D.u)] with x hx
    simp only [v,g,AngularEnergySection.weighted,localizedTail,hx,Complex.coe_smul]
  have deq (j : Fin 3) : dj j =ᵐ[volume] D.dx j := weakGradientN_unique same
    (fun t => (mj t).locallyIntegrable (by norm_num)) (fun t => (D.dx_mem t).locallyIntegrable (by norm_num)) wj D.dx_weak j
  have ex : (∑ j, ∫ x, ‖dj j x‖^2) = D.xEnergy := by
    unfold xEnergy
    rw [integral_finsetSum _ (fun j _ => (memLp_two_iff_integrable_sq_norm (D.dx_mem j).aestronglyMeasurable).mp (D.dx_mem j))]
    exact Finset.sum_congr rfl fun j _ => integral_congr_ae ((deq j).mono fun _ e => by simp only [e])
  change _ = (∑ j, ∫ x, ‖dj j x‖^2) - radialCutCost v g at pair
  rw [pair,ex,sub_div]

end ThermalCrystals.Ground.ColumnEngine
