module

public import ThermalCrystals.Ground.AngularTestKinetic
public import ThermalCrystals.EuclideanCalculus

/-! # Sharp Cartesian cost of the regularized angular test -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

private theorem radial_coordinate_sq {φ : ℝ → ℝ} {x : Phys} (hx : x≠0)
    (diff : DifferentiableAt ℝ φ ‖x‖) :
    (∑ j, (fderiv ℝ (fun z : Phys => φ ‖z‖) x (EuclideanSpace.single j 1))^2) =
      (deriv φ ‖x‖)^2 := by
  have h := diff.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_euclidean_norm hx)
  change HasFDerivAt (fun z : Phys => φ ‖z‖) _ x at h
  have ej (j : Fin 3) : fderiv ℝ (fun z : Phys => φ ‖z‖) x (EuclideanSpace.single j 1) =
      (deriv φ ‖x‖ / ‖x‖) * x j := by
    rw [h.fderiv]
    simp [EuclideanSpace.inner_single_right, div_eq_mul_inv, mul_assoc]
  simp only [ej,mul_pow,←Finset.mul_sum,←EuclideanSpace.real_norm_sq_eq,div_pow]
  field_simp [norm_ne_zero_iff.mpr hx]

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny k : ℕ} {A : AngularEnergyFibre H Q ny} {a δ : ℝ}

/-- The localization cost of multiplying the angular tail by the scalar
radial profile. -/
def radialCutCost (v : Phys → H) (χ : ℝ → ℝ) : ℝ :=
  ∑ j : Fin 3, ∫ x : Phys, ‖fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1) • v x‖^2

/-- In the transition cost the regularization multiplies the differentiated cutoff.
No derivative of the weight occurs in this term. -/
def radialTransitionCost (v : Phys → H) (a δ : ℝ) (χ : ℝ → ℝ) : ℝ :=
  ∑ j : Fin 3, ∫ x : Phys, ‖(angularWeight a δ ‖x‖ *
    fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1)) • v x‖^2

theorem cutDerivative_mem {φ : ℝ → ℝ} (s : ContDiff ℝ ∞ (fun x : Phys => φ ‖x‖))
    (c : HasCompactSupport (fun x : Phys => φ ‖x‖)) (j : Fin 3) :
    MemLp (fun x : Phys => fderiv ℝ (fun z : Phys => φ ‖z‖) x (EuclideanSpace.single j 1)) ∞ volume :=
  ((s.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
    (c.fderiv_apply ℝ _) volume

/-- The Cartesian loss of the squared weak test is bounded by the inverse-square
energy with coefficient exactly a(k+1/2) and an explicit physical transition integral.
Both sides are finite at every positive regularization, including the unweighted base. -/
theorem AngularEnergySection.radial_cost [TopologicalSpace.SeparableSpace H]
    (D : AngularEnergySection A k a δ) (ha : 0≤a) (hab : a < (k:ℝ)+1/2) (hδ : 0<δ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => D.χ ‖x‖))
    (compact : HasCompactSupport (fun x : Phys => D.χ ‖x‖))
    (diff : ∀ r : ℝ, 0<r → DifferentiableAt ℝ D.χ r) :
    let v := fun x : Phys => D.J (angularTail k D.u x)
    radialCutCost v (fun r => angularWeight a δ r * D.χ r) ≤
      a*((k:ℝ)+1/2)*D.invEnergy +
      ((k:ℝ)+1/2)/((k:ℝ)+1/2-a)*radialTransitionCost v a δ D.χ := by
  intro v
  let b := (k:ℝ)+1/2
  let w := angularWeight a δ
  let g := fun r => w r * D.χ r
  let radD := fun (φ : ℝ → ℝ) (i : Fin 3) (x : Phys) =>
    fderiv ℝ (fun z : Phys => φ ‖z‖) x (EuclideanSpace.single i 1)
  let U := fun x : Phys => ‖D.weighted x‖^2/‖x‖^2
  let K := fun (i : Fin 3) (x : Phys) => ‖radD g i x • v x‖^2
  let T := fun (i : Fin 3) (x : Phys) => ‖(w ‖x‖ * radD D.χ i x) • v x‖^2
  have hg : ContDiff ℝ ∞ (fun x : Phys => g ‖x‖) := (contDiff_angularWeight a hδ).mul smooth
  have hc : HasCompactSupport (fun x : Phys => g ‖x‖) := compact.mul_left
  have hv : MemLp v 2 (volume : Measure Phys) := D.J.comp_memLp (angularTail k D.u)
  have ik (i : Fin 3) : Integrable (K i) := by
    have hm := (cutDerivative_mem hg hc i).smul (r:=2) hv
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have it (i : Fin 3) : Integrable (T i) := by
    have hm := (memLp_top_angularWeight ha hδ).smul (r:=2)
      ((cutDerivative_mem smooth compact i).smul (r:=2) hv)
    have eq : (fun x : Phys => ‖w ‖x‖ • (radD D.χ i x • v x)‖^2) = T i :=
      funext fun x => by simp only [T,mul_smul]
    rw [←eq]
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have iu : Integrable U := (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).1
  change (∑ i, ∫ x, K i x) ≤ a*b*(∫ x, U x) + b/(b-a)*(∑ i, ∫ x, T i x)
  rw [←integral_finsetSum _ (fun i _ => ik i),←integral_finsetSum _ (fun i _ => it i),
    ←integral_const_mul,←integral_const_mul,←integral_add (iu.const_mul _) ((integrable_finsetSum _ (fun i _ => it i)).const_mul _)]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => ik i))
    ((iu.const_mul _).add ((integrable_finsetSum _ (fun i _ => it i)).const_mul _))
  filter_upwards [volume.ae_ne (0:Phys),D.J.coeFn_compLp (angularTail k D.u)] with x hx hj
  have hr := norm_pos_iff.mpr hx
  have dχ := diff ‖x‖ hr
  have dg : DifferentiableAt ℝ g ‖x‖ := (angularWeight_deriv a hδ _).differentiableAt.mul dχ
  have eq (φ : ℝ → ℝ) (hd : DifferentiableAt ℝ φ ‖x‖) : (∑ j, (radD φ j x)^2) = (deriv φ ‖x‖)^2 :=
    radial_coordinate_sq hx hd
  have h := mul_le_mul_of_nonneg_right (angularWeight_cutoff_deriv_sq (b:=b) ha hab hδ hr dχ) (sq_nonneg ‖v x‖)
  simp only [Pi.add_apply,K,T,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←Finset.sum_mul,←Finset.mul_sum,eq g dg,eq D.χ dχ]
  have hu : U x = (w ‖x‖*D.χ ‖x‖)^2 * ‖v x‖^2 / ‖x‖^2 := by
    simp only [U,AngularEnergySection.weighted,localizedTail,hj,Complex.coe_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,w,v]
  rw [hu]
  dsimp only [g,w]
  convert h using 1
  ring

end ThermalCrystals.Ground.ColumnRegularity
