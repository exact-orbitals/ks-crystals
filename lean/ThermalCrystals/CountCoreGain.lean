module

public import ThermalCrystals.CountCutoffOnBall
public import ThermalCrystals.CountReferenceBump
public import ThermalCrystals.GibbsRadialDilutionScale
public import ThermalCrystals.GibbsRadialBoundaryTrial

/-! # Gain in repulsion from the inner ball

Where many electrons are in the inner ball, replacing them by smeared charges lowers their
repulsion. The cutoff has a small positive weight at low counts, and this weight is subtracted.
Each pair contributes the difference of the point and the smeared interaction; the constant in the
Green function is absorbed for large supercells. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Finset
open scoped ENNReal Topology
namespace ThermalCrystals.Interacting
open RadialCountCutoff Crowding SmoothMultiplier

/-- For at least `K/2` electrons and `K ≥ 4` there are at least `K²/16` pairs. -/
theorem choose_two_lower_bound {K : ℝ} {n : ℕ} (hK : 4≤K) (hn : K/2 ≤ (n:ℝ)) :
    K^2/16 ≤ (n.choose 2:ℝ) := by
  have two : (2:ℝ) ≤ n := by linarith
  have h := pow_le_pow_left₀ (by linarith : 0≤K/2) hn 2
  rw [Nat.cast_choose_two]
  nlinarith [mul_nonneg (sub_nonneg.mpr two) (Nat.cast_nonneg n : (0:ℝ)≤n)]

/-- If `d ≥ 0`, and `d ≥ a` outside a set where the weight `w` has mass at most `ε`, then the
integral of `w d` is at least `a` times the mass of `w` minus `ε`. -/
theorem ofReal_mul_mass_sub_le_lintegral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w d : X → ℝ} {E : Set X} (mE : MeasurableSet E) (iw : Integrable w ν) (w0 : ∀ x, 0 ≤ w x)
    {a ε : ℝ} (ha : 0 ≤ a) (low : (∫ x in E, w x ∂ν) ≤ ε)
    (hd : ∀ᵐ x ∂ν, 0 ≤ d x ∧ (x ∉ E → a ≤ d x)) :
    ENNReal.ofReal (a * ((∫ x, w x ∂ν) - ε)) ≤ ∫⁻ x, ENNReal.ofReal (w x * d x) ∂ν := by
  have split := integral_add_compl mE iw
  let h := Eᶜ.indicator (fun x => a * w x)
  have ih : Integrable h ν := (iw.const_mul a).indicator mE.compl
  have hm : a * ((∫ x, w x ∂ν) - ε) ≤ ∫ x, h x ∂ν := by
    rw [show (∫ x, h x ∂ν) = a * ∫ x in Eᶜ, w x ∂ν by
      dsimp only [h]; rw [integral_indicator mE.compl, integral_const_mul]]
    apply mul_le_mul_of_nonneg_left _ ha
    linarith
  calc
    _ ≤ ENNReal.ofReal (∫ x, h x ∂ν) := ENNReal.ofReal_le_ofReal hm
    _ = ∫⁻ x, ENNReal.ofReal (h x) ∂ν := ofReal_integral_eq_lintegral_ofReal ih (ae_of_all _ fun x =>
      indicator_nonneg (fun y _ => mul_nonneg ha (w0 y)) x)
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hd] with x hx
      apply ENNReal.ofReal_le_ofReal
      by_cases low : x ∈ E
      · rw [show h x = 0 from indicator_of_notMem (by simpa using low) _]
        exact mul_nonneg (w0 x) hx.1
      · rw [show h x = a * w x from indicator_of_mem low _]
        exact (mul_le_mul_of_nonneg_right (hx.2 low) (w0 x)).trans_eq (mul_comm _ _)

/-- **The gain in the inner ball.** For a suitable normalized radial orbital the smeared charges in
the inner ball have one common profile. For almost every configuration the repulsion there
decreases, and by at least `K²/(256 r)` if the ball contains more than `K/2` electrons. -/
theorem exists_calibrated_inner_ball_gain :
    ∃ (u : Phys → ℝ) (Umax W : ℝ), UnitBump u ∧ (∀ x, |u x| ≤ Umax) ∧
      GreenSmear 1 (fun x => u x^2) ∧ 8 ≤ W ∧
      ∀ r, 0 < r → ∃ ζ : NeutralSmear, GreenSmear (W*r) ζ.profile ∧
        (∀ (z y : Phys) (t : ℝ), ‖y-z‖ ≤ 2*r → (2*W+2)*r ≤ t →
          ∀ q, (bumpRoot u (clippedRadius z t W r y) y q)^2 = ζ.profile (q-y)) ∧
        ∀ Λ : Lattice, ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (M : NeutralMotif Λ) (β : ℝ)
          (B : GibbsCell M β l hl) (z : Phys) (K : ℝ), 4 ≤ K →
          let S := Λ.supercell l hl
          let U := torusBall S z (2*r)
          ∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3),
            let d := ∑ p ∈ radialCorePairs U x,
              (B.green ((x p.2).1-(x p.1).1)-radialBumpPair S B.green ζ (x p.2).1 (x p.1).1)
            0 ≤ d ∧ (K/2 < electronCount U x → K^2/(256*r) ≤ d) := by
  classical
  obtain ⟨u,Umax,η,unit,ub,hη,square⟩ := bounded_unit_root
  obtain ⟨W,hW,profiles⟩ := radial_dilution_profile_shape η hη
  refine ⟨u,Umax,W,unit,ub,(funext square) ▸ hη,hW,?_⟩
  intro r hr
  obtain ⟨ζ,hs,shape,core⟩ := profiles r hr
  refine ⟨ζ,by simpa using hs,?_,?_⟩
  · intro z y t close wide q
    have hw : 0<W := by linarith
    rw [clippedRadius_core close wide,shape,square]
    unfold bumpRoot
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  intro Λ
  have lim : Tendsto (fun l : ℕ => (shortKernelMass ζ.profile/Λ.vol)/((l:ℝ)^3)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3≠0)).comp tendsto_natCast_atTop_atTop)
  let c := (1/16:ℝ)/r
  have hc : 0<c := by dsimp [c]; positivity
  filter_upwards [lim.eventually_lt_const hc] with l hlm
  intro hl M β B z K hK
  let S := Λ.supercell l hl
  let U := torusBall S z (2*r)
  have mean : shortKernelMass ζ.profile / S.vol ≤ c := by
    simpa [S,supercell_volume,div_div,mul_comm] using hlm.le
  have ae := configuration_inner_ball_gain ζ hs (a:=2*r)
    (fun y hy h => core y hy (by linarith)) B z
  filter_upwards [ae] with x each d
  have pair : ((radialCorePairs U x).card:ℝ)*c ≤
      d := by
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
  have enough : K/2 ≤ ((radialCoreLabels U x).card:ℝ) := large.le
  have cnt : (radialCorePairs U x).card=(radialCoreLabels U x).card.choose 2 := Finset.card_product_filter_lt
  rw [cnt] at pair
  have eqn : K^2/(256*r)=(K^2/16)*c := by dsimp [c]; field_simp; ring
  rw [eqn]
  exact (mul_le_mul_of_nonneg_right (choose_two_lower_bound hK enough) hc.le).trans pair

end ThermalCrystals.Interacting
