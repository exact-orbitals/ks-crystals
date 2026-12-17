import ThermalCrystals.SharedCountPhysicalGate
import ThermalCrystals.SharedCountReferenceBlob
import ThermalCrystals.GibbsRadialDilutionScale
import ThermalCrystals.GibbsRadialBoundaryTrial

/-! # Signed core gain under the positive lower count gate

The soft lower gate has positive weight below the target count. The estimate
therefore pays its absolute leakage before normalization. Each crowded pair
contributes its genuine old-minus-smeared energy under the original canonical
measure. The conducting mean is absorbed per pair as the volume increases.
-/
noncomputable section
open MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate BlobBudget GateKinetic

theorem soft_core_pairs {K : ℝ} {n : ℕ} (hK : 4≤K) (hn : K/2 ≤ (n:ℝ)) :
    K^2/16 ≤ (n.choose 2:ℝ) := by
  have two : (2:ℝ) ≤ n := by linarith
  have h := pow_le_pow_left₀ (by linarith : 0≤K/2) hn 2
  rw [Nat.cast_choose_two]
  nlinarith [mul_nonneg (sub_nonneg.mpr two) (Nat.cast_nonneg n : (0:ℝ)≤n)]

/-- Core dilution and its unnormalized signed gain for every smooth restriction
of the common physical gate. -/
def SoftCoreGain (u : Phys → ℝ) (W : ℝ) : Prop :=
    ∀ r (hr : 0<r), ∃ ζ : NeutralSmear, GreenSmear (W*r) ζ.profile ∧
      (∀ (z y : Phys) (t : ℝ), ‖y-z‖≤2*r → (2*W+2)*r≤t →
        ∀ q, (blobRoot u (clippedRadius z t W r y) y q)^2=ζ.profile (q-y)) ∧
      ∀ Λ : Lattice, ∀ᶠ l : ℕ in atTop, ∀ (hl : 1≤l) (M : NeutralMotif Λ) (β : ℝ)
        (B : GibbsCell M β l hl) (z : Phys) (K α b : ℝ), 4≤K →
        let S := Λ.supercell l hl
        2*r < greenInjectivityRadius S →
        ∀ (ξ ρ : WardPilot.Profile S) (f : Rep (M.q*l^3)),
        (∀ x, (f x)^2 ≤ (gate K α b (physicalCountProfile S z hr) ξ ρ x)^2) →
        let U := radialCoreBall S z (2*r)
        let d := fun x : SectorConfig (M.q*l^3) => ∑ p ∈ radialCorePairs U x,
          (B.green ((x p.2).1-(x p.1).1)-radialBlobPair S B.green ζ (x p.2).1 (x p.1).1)
        (∀ᵐ x ∂B.configurationLaw, 0≤d x) ∧
          ENNReal.ofReal ((K^2/(256*r))*((∫ x, (f x)^2 ∂B.configurationLaw)-
            Real.exp (-(1/2:ℝ)*K^(1+α)))) ≤
          ∫⁻ x, ENNReal.ofReal ((f x)^2*d x) ∂B.configurationLaw

/-- The normalized square of the chosen orbital root is the radial reference
for both core and noncore Coulomb comparisons. -/
theorem physical_calibrated_core_gain (hN : NewtonEnclosedMassLaw) :
    ∃ (u : Phys → ℝ) (Umax W : ℝ), UnitBlob u ∧ (∀ x, |u x|≤Umax) ∧
      GreenSmear 1 (fun x => u x^2) ∧ 8≤W ∧ SoftCoreGain u W := by
  classical
  obtain ⟨u,Umax,η,unit,ub,_,hη,square⟩ := bounded_radial_unit_root
  obtain ⟨W,hW,profiles⟩ := radial_dilution_profile_shape η hη
  refine ⟨u,Umax,W,unit,ub,(funext square) ▸ hη,hW,?_⟩
  intro r hr
  obtain ⟨ζ,hs,shape,core⟩ := profiles r hr
  refine ⟨ζ,by simpa using hs,?_,?_⟩
  · intro z y t close wide q
    have hw : 0<W := by linarith
    rw [clippedRadius_core close wide,shape,square]
    unfold blobRoot
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  intro Λ
  have lim : Tendsto (fun l : ℕ => (shortKernelMass ζ.profile/Λ.vol)/((l:ℝ)^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3≠0)).comp tendsto_natCast_atTop_atTop)
  let c := (1/16:ℝ)/r
  have hc : 0<c := by dsimp [c]; positivity
  filter_upwards [lim.eventually_lt_const hc] with l hlm
  intro hl M β B z K α b hK S fit ξ ρ f sub U d
  have mean : shortKernelMass ζ.profile / S.vol ≤ c := by
    simpa [S,supercell_volume,div_div,mul_comm] using hlm.le
  have ae := physical_configuration_core_gain ζ hs hN (a:=2*r)
    (fun y hy h => core y hy (by linarith)) B z
  let E := {x : SectorConfig (M.q*l^3) | taggedCount U x≤K/2}
  have mE : MeasurableSet E := measurableSet_le
    (measurable_taggedCount (measurableSet_radialCoreBall S z (2*r))) measurable_const
  let a := K^2/(256*r)
  have apos : 0≤a := div_nonneg (sq_nonneg _) (by positivity)
  have bound : ∀ᵐ x ∂B.configurationLaw, 0≤d x ∧ (x∉E → a≤d x) := by
    filter_upwards [ae] with x each
    have pair : ((radialCorePairs U x).card:ℝ)*c ≤ d x := by
      calc
        _ = ∑ _p ∈ radialCorePairs U x, c := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          apply sum_le_sum
          intro p hp
          have one := each p hp
          change (1/8:ℝ)/r ≤ _ at one
          have two : (1/8:ℝ)/r=c+c := by dsimp [c]; ring
          rw [two] at one
          linarith
    refine ⟨(mul_nonneg (Nat.cast_nonneg _) hc.le).trans pair,?_⟩
    intro large
    have enough : K/2 ≤ ((radialCoreLabels U x).card:ℝ) := le_of_lt (lt_of_not_ge large)
    have cnt : (radialCorePairs U x).card=(radialCoreLabels U x).card.choose 2 := Finset.card_product_filter_lt
    rw [cnt] at pair
    have eqn : a=(K^2/16)*c := by dsimp [a,c]; ring
    rw [eqn]
    exact (mul_le_mul_of_nonneg_right (soft_core_pairs hK enough) hc.le).trans pair
  refine ⟨bound.mono (fun _ h => h.1),?_⟩
  let ν := B.configurationLaw
  let g := gate (N:=M.q*l^3) K α b (physicalCountProfile S z hr) ξ ρ
  let w := fun x => (f x)^2
  have iw : Integrable w ν := (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ig : Integrable (fun x => (g x)^2) ν := (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have low := (setIntegral_mono_on iw.integrableOn ig.integrableOn mE (fun x _ => sub x)).trans
    (physical_gate_low_count_mass B z hr fit K α b hK ξ ρ)
  have split := integral_add_compl mE iw
  let h := Eᶜ.indicator (fun x => a*w x)
  have ih : Integrable h ν := (iw.const_mul a).indicator mE.compl
  have hm : a*((∫ x,w x ∂ν)-Real.exp (-(1/2:ℝ)*K^(1+α))) ≤ ∫ x,h x ∂ν := by
    rw [show (∫ x,h x ∂ν)=a*∫ x in Eᶜ,w x ∂ν by
      dsimp only [h]; rw [integral_indicator mE.compl,integral_const_mul]]
    apply mul_le_mul_of_nonneg_left _ apos
    linarith
  calc
    _ ≤ ENNReal.ofReal (∫ x,h x ∂ν) := ENNReal.ofReal_le_ofReal hm
    _ = ∫⁻ x, ENNReal.ofReal (h x) ∂ν := ofReal_integral_eq_lintegral_ofReal ih (ae_of_all _ fun x =>
      indicator_nonneg (fun y _ => mul_nonneg apos (sq_nonneg _)) x)
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [bound] with x hx
      apply ENNReal.ofReal_le_ofReal
      by_cases low : x ∈ E
      · rw [show h x=0 from indicator_of_notMem (by simpa using low) _]
        exact mul_nonneg (sq_nonneg _) hx.1
      · rw [show h x=a*w x from indicator_of_mem low _]
        simpa [w,mul_comm] using mul_le_mul_of_nonneg_right (hx.2 low) (sq_nonneg (f x))

end ThermalCrystals.PhysicalBoundary
