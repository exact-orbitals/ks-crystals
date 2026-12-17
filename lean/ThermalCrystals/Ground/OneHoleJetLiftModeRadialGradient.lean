import ThermalCrystals.Ground.OneHoleJetLiftModeStep
import ThermalCrystals.Ground.OneHoleJetLiftPoleStep
import ThermalCrystals.Ground.PhysicalModeRadialMultiplier

/-! # Radial test from the physical first derivative

The lifted radial derivative is exactly the raw mode of the radial
Cartesian derivative minus the degree times the original pole. The
distributional test stays on positive radii, including the normalization.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private dirCoeff_memLp from ThermalCrystals.Ground.AngularHardyFields
open private realModeCoefficient_sub from ThermalCrystals.Ground.PhysicalModeRadialMultiplier

private theorem radial_jet_of_ae {n : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {f h : Space n → K} {A : ℝ}
    (mf : MemLp f 2 volume) (same : f =ᵐ[volume] h) (cap : ‖jetColumn f‖ ≤ A) :
    MemLp h 2 volume ∧ ‖jetColumn h‖ ≤ A := by
  have mh : MemLp h 2 volume := (memLp_congr_ae same).mp mf
  have read : jetColumn h = jetColumn f := by
    apply Lp.ext
    filter_upwards [jetColumn_ae mh,same,jetColumn_ae mf] with x a e b
    exact a.trans (e.symm.trans b.symm)
  exact ⟨mh,(congrArg norm read).le.trans cap⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

private theorem radial_column (g : Fin 3 → Column 3 H) {B : ℝ} (hg : ∀ i, ‖g i‖ ≤ B) :
    ∃ v : Column 3 H, ⇑v =ᵐ[volume] radialGradientField (fun j => g j) ∧ ‖v‖ ≤ 3*B := by
  let f := fun j (x : Phys) => (x j/‖x‖) • g j x
  have mem (j : Fin 3) : MemLp (f j) 2 volume := dirCoeff_memLp j (Lp.memLp (g j))
  let t := fun j => jetColumn (f j)
  have cap (j : Fin 3) : ‖t j‖ ≤ B := by
    refine le_trans ?_ (hg j)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [jetColumn_ae (mem j)] with x hx
    change ‖jetColumn (f j) x‖ ≤ _
    rw [hx]
    unfold f
    rw [norm_smul,norm_div,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (div_le_one_of_le₀ (PiLp.norm_apply_le x j) (norm_nonneg x))
  refine ⟨∑ j, t j,?_,?_⟩
  · filter_upwards [Lp.coeFn_finsetSum Finset.univ t,ae_all_iff.mpr (fun j => jetColumn_ae (mem j))]
      with x e h
    rw [e,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => h j
  · refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) (fun j _ => cap j)

def oneHoleRadialGradientCost (d : ℕ) (B : ℝ) : ℝ :=
  Real.sqrt ((partialWaveArea d).toReal * (3*B + oneHoleHardyCost d B)^2)

private theorem radial_coefficient (d : ℕ) (k : SphIdx) (u v p : Column 3 H) (G : Phys → H)
    (rv : ⇑v =ᵐ[volume] G) (pole : ⇑p =ᵐ[volume] fun x : Phys => ((d:ℝ)/‖x‖) • u x) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r⁻¹^d • realModeCoefficient k (v-p : Column 3 H) r =
      partialWaveDerivative d (angCoeff k u) (angCoeff k G) r := by
  filter_upwards [realModeCoefficient_sub k v p,
    realModeCoefficient_radial_mul k (fun r => (d:ℝ)/r) p u pole,
    ae_sphere_of_ae rv] with r sub hp ev
  have hv : realModeCoefficient k v r = angCoeff k G r := by
    apply integral_congr_ae
    filter_upwards [ev] with ω e
    exact congrArg (Yk k ω • ·) e
  rw [sub,hp,hv] <;> rfl

private theorem radial_lift_bound (d : ℕ) (a : Fin (2*d+1)) (q : Column 3 H)
    (b : ℝ → H) {A : ℝ} (cap : ‖q‖ ≤ A)
    (eq : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r⁻¹^d • realModeCoefficient ⟨d,a⟩ q r = b r) :
    MemLp (fun X : PartialWaveSpace d => b ‖X‖) 2 volume ∧
      ‖jetColumn (fun X : PartialWaveSpace d => b ‖X‖)‖ ≤
        Real.sqrt ((partialWaveArea d).toReal * A^2) := by
  let f := fun X : PartialWaveSpace d => ‖X‖⁻¹^d • realModeCoefficient ⟨d,a⟩ q ‖X‖
  have mf : MemLp f 2 volume := (realMode_form_mass d a q).1
  have lifted : f =ᵐ[volume] fun X : PartialWaveSpace d => b ‖X‖ := ae_lifted_radius d eq
  exact radial_jet_of_ae mf lifted (oneHole_raw_mode_norm d a q cap)

variable [TopologicalSpace.SeparableSpace H]

/-- Any column with a controlled weak Cartesian gradient passes the actual
radial test. No extra condition on its value at the origin is needed. -/
theorem oneHole_mode_radial_gradient (d : ℕ) (a : Fin (2*d+1)) (u : Column 3 H)
    {B : ℝ} (paid : OneHoleGradient u B) :
    OneHoleModeRadialTest d a u (oneHoleRadialGradientCost d B) := by
  have hardy := oneHole_primary_hardy d u paid
  obtain ⟨g,weak,bound⟩ := paid
  obtain ⟨v,rv,cap⟩ := radial_column g bound
  let p := parentPrimaryPole d u
  let k : SphIdx := ⟨d,a⟩
  let G := radialGradientField (fun j => g j)
  let b := partialWaveDerivative d (angCoeff k u) (angCoeff k G)
  have pole : ⇑p =ᵐ[volume] fun x : Phys => ((d:ℝ)/‖x‖) • u x := by
    filter_upwards [parentPrimaryPole_ae d u g weak] with x e
    exact e.trans (by rw [smul_smul,div_eq_mul_inv])
  have jet := radial_lift_bound d a (v-p) b ((norm_sub_le v p).trans (add_le_add cap hardy))
    (radial_coefficient d k u v p G rv pole)
  refine ⟨b,jet.1,jet.2,?_⟩
  intro φ sm cp inside
  exact partialWave_radial_weak_derivative d a (Lp.memLp u) (fun i => Lp.memLp (g i))
    (hasHilbertWeakGradientN_three_iff.mp weak) sm cp inside

end ThermalCrystals.Ground.LiftRegularity
