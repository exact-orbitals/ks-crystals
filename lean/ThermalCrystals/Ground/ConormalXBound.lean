module

public import ThermalCrystals.Ground.ConormalXSource
public import ThermalCrystals.Ground.AngularTestGradient

/-! # Uniform mixed x-source bound on members of the product chart core -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity.AngularEnergySection
variable {H Q F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup F] [NormedSpace ℂ F] {n k : ℕ} {A : AngularEnergyFibre H Q n} {a δ : ℝ}
local notation "μ" => (volume : Measure Phys)

/-- Four angular energies and the cutoff and exterior terms required by a mixed x source. -/
def xSourceEnergy (D : AngularEnergySection A k a δ) := D.energy + D.outerMass 1 +
  radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ D.χ

private theorem xSource_terms [TopologicalSpace.SeparableSpace H] (D : AngularEnergySection A k a δ)
    (ha : 0≤a) (hab : a<(k:ℝ)+1/2) (hδ : 0<δ) (smooth : ContDiff ℝ ∞ (fun x : Phys => D.χ ‖x‖))
    (compact : HasCompactSupport (fun x : Phys => D.χ ‖x‖)) (diff : ∀ r>0, DifferentiableAt ℝ D.χ r) :
    let b := (k:ℝ)+1/2
    0≤D.xSourceEnergy ∧ D.mass≤D.xSourceEnergy ∧ D.invEnergy≤D.xSourceEnergy ∧
    Real.sqrt D.xEnergy+Real.sqrt D.radialCutoffCost ≤ (1+Real.sqrt (a*b+b/(b-a)))*Real.sqrt D.xSourceEnergy := by
  intro b
  let T := radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ D.χ
  have hx : 0≤D.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0≤D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy : 0≤D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0≤D.formEnergy := integral_nonneg fun _ => sq_nonneg _
  have ho : 0≤D.outerMass 1 := integral_nonneg fun _ => sq_nonneg _
  have ht : 0≤T := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hm := D.mass_split ha hδ (by norm_num : (0:ℝ)<1)
  simp only [one_pow,Real.one_rpow,one_mul] at hm
  have defn : D.xSourceEnergy=D.xEnergy+D.invEnergy+D.yEnergy+D.formEnergy+D.outerMass 1+T := rfl
  have XB : D.xEnergy≤D.xSourceEnergy := by linarith only [defn,hp,hy,hq,ho,ht]
  have PB : D.invEnergy≤D.xSourceEnergy := by linarith only [defn,hx,hy,hq,ho,ht]
  have TB : T≤D.xSourceEnergy := by linarith only [defn,hx,hp,hy,hq,ho]
  refine ⟨hx.trans XB,by linarith only [hm,defn,hx,hy,hq,ht],PB,?_⟩
  have bc : 0≤a*b := mul_nonneg ha (by dsimp [b];positivity)
  have bd : 0≤b/(b-a) := div_nonneg (by dsimp [b];positivity) (sub_nonneg.mpr hab.le)
  have rc : D.radialCutoffCost≤(a*b+b/(b-a))*D.xSourceEnergy := by
    rw [add_mul]
    exact (D.radial_cost ha hab hδ smooth compact diff).trans
      (add_le_add (mul_le_mul_of_nonneg_left PB bc) (mul_le_mul_of_nonneg_left TB bd))
  rw [add_mul,one_mul,←Real.sqrt_mul (add_nonneg bc bd)]
  exact add_le_add (Real.sqrt_le_sqrt XB) (Real.sqrt_le_sqrt rc)

/-- The tested Hamiltonian of an arbitrary preceding column and the full signed
dilation source are bounded by a uniform coefficient times the square roots of the energies
of that column and the target. The harmonic cutoff and all three x derivatives are
those of the original graph test, and the charges may vary between systems. -/
theorem uniform_mixed_x_sources (k : ℕ) {a Zmax : ℝ}
    (ha : 0≤a) (hab : a<(k:ℝ)+1/2) (hZmax : 0≤Zmax) :
    ∃ C : ℝ, 0≤C ∧ ∀ {H Q F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup F] [NormedSpace ℂ F]
      {n : ℕ} {A : AngularEnergyFibre H Q n} {δ : ℝ} (_hδ : 0<δ) (D P : AngularEnergySection A k a δ), P.χ=D.χ → P.J=D.J →
      ContDiff ℝ ∞ (fun x : Phys => D.χ ‖x‖) → HasCompactSupport (fun x : Phys => D.χ ‖x‖) →
      (∀ r>0, DifferentiableAt ℝ D.χ r) →
      ∀ (E : F →L[ℂ] H) {U : Set Phys} {domain : F → Prop} (w : ProductChartGraph 3 F H), w∈productChartCore E U domain →
      ∀ dp : Fin 3 → Lp H 2 μ, HasHilbertWeakGradient P.u (fun j => dp j) →
      (⇑(E.compLp w.1) =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x))) →
      ∀ Z : ℝ, |Z| ≤ Zmax →
      let K := ∑ j, inner ℂ (w.2 j) (dp j)
      let p := (Z:ℂ) * ∫ x : Phys, ‖x‖⁻¹ • inner ℂ (E.compLp w.1 x) (P.u x)
      let L := K/2-p
      let M := C*Real.sqrt D.xSourceEnergy*Real.sqrt P.xSourceEnergy
      ‖L‖≤M ∧ ‖2*L+p‖≤M ∧ ‖p‖≤M := by
  let b := (k:ℝ)+1/2
  let c := 1+Real.sqrt (a*b+b/(b-a))
  have c0 : 0≤c := by dsimp [c]; positivity
  refine ⟨3*c*c+Zmax,by positivity,?_⟩
  intro H Q F _ _ _ _ _ _ _ _ n A δ hδ D P cut gate smooth compact diff E U domain w hw dp hd test Z hZ K p L M
  obtain ⟨D0,Dm,_,Dx⟩ := D.xSource_terms ha hab hδ smooth compact diff
  obtain ⟨P0,_,Pi,Px⟩ := P.xSource_terms ha hab hδ (cut ▸ smooth) (cut ▸ compact) (cut ▸ diff)
  have pair := D.original_mixed_x_sources P cut gate hδ smooth compact (E.compLp w.1) w.2 dp
    (productChartCore_weakGradient E hw) hd test Z
  dsimp only at pair
  let Dxs := Real.sqrt D.xEnergy+Real.sqrt D.radialCutoffCost
  let Pxs := Real.sqrt P.xEnergy+Real.sqrt P.radialCutoffCost
  have kin : 3*Dxs*Pxs ≤ 3*c*c*Real.sqrt D.xSourceEnergy*Real.sqrt P.xSourceEnergy := by
    have h := mul_le_mul Dx Px (by positivity) (by change 0≤c*_; positivity)
    calc _ = 3*(Dxs*Pxs) := by ring
         _ ≤ 3*((c*Real.sqrt D.xSourceEnergy)*(c*Real.sqrt P.xSourceEnergy)) := mul_le_mul_of_nonneg_left h (by norm_num)
         _ = _ := by ring
  have pole : |Z| * Real.sqrt D.mass*Real.sqrt P.invEnergy ≤ Zmax*Real.sqrt D.xSourceEnergy*Real.sqrt P.xSourceEnergy := by
    exact mul_le_mul (mul_le_mul hZ (Real.sqrt_le_sqrt Dm) (Real.sqrt_nonneg _) hZmax) (Real.sqrt_le_sqrt Pi) (Real.sqrt_nonneg _) (by positivity)
  have bound : 3*Dxs*Pxs + |Z| * Real.sqrt D.mass*Real.sqrt P.invEnergy ≤ M := by
    exact (add_le_add kin pole).trans_eq (by dsimp [M];ring)
  have nonneg : 0≤3*Dxs*Pxs := by dsimp [Dxs,Pxs];positivity
  exact ⟨pair.1.trans (by linarith only [nonneg,bound]),pair.2.1.trans bound,pair.2.2.trans (by linarith only [nonneg,bound])⟩

end ThermalCrystals.Ground.ColumnRegularity.AngularEnergySection
