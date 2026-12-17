import ThermalCrystals.SharedCountCalibratedReplacement

/-! # One radial calibration for all ground levels

The same orbital root sets the prepared blob profile and the core pair gain.
The pointwise inequality holds under physical configuration volume, so it
applies to every original eigenket with its own probability law. -/

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary BlobBudget RadialCountGate GateKinetic
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
private theorem sector_configuration_core_gain (η : NeutralSmear) {r : ℝ}
    (hr : GreenSmear r η.profile) (hN : NewtonEnclosedMassLaw) {gain a : ℝ}
    (core : ∀ y : Phys, 0 < ‖y‖ → ‖y‖ ≤ 2*a → gain ≤ shortKernel η.profile y)
    (B : GibbsCell M β l hl) (z : Phys) :
    let S := Λ.supercell l hl
    let U := radialCoreBall S z a
    ∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3), ∀ p ∈ radialCorePairs U x,
      gain ≤ B.green ((x p.2).1-(x p.1).1) - radialBlobPair S B.green η (x p.2).1 (x p.1).1 +
        shortKernelMass η.profile/S.vol := by
  classical
  intro S U
  have null : μcell ({0} : Set Cell) = 0 := by
    by_contra hn
    exact (measure_ne_top μcell Set.univ) (Set.infinite_univ.meas_eq_top ⟨μcell ({0} : Set Cell),hn,fun x _ =>
      le_of_eq (by simp)⟩)
  have off : (fun θ : Cell => if θ=0 then (1:ℝ) else 0) =ᵐ[μcell] (fun _ => 0) := by
    filter_upwards [compl_mem_ae_iff.mpr null] with θ hθ
    simp [show θ ≠ 0 from hθ]
  let w : Cell → ℝ := positiveShort S η
  let m := shortKernelMass η.profile / S.vol
  have eqn : B.green =ᵐ[μcell] fun θ => symmetricSmearPair S B.green η θ + w θ - m := by
    filter_upwards [green_smear_split hN euclidean_newton_poisson hr B.green_eq,positiveShort_eq_ae S η hr hN]
      with θ h hw
    rw [symmetricSmearPair_eq_greenPhysicalConvolution S B.green_eq η hr]
    simpa only [w,hw,m] using h
  filter_upwards [radial_kernel_arguments M l hl eqn,
    radial_kernel_arguments M l hl off] with x heq hoff
  intro p hp
  obtain ⟨pU,plt⟩ := Finset.mem_filter.mp hp
  obtain ⟨hb,ha⟩ := Finset.mem_product.mp pU
  have hn : (x p.2).1 ≠ (x p.1).1 := by
    intro e
    have h := hoff.1 p.2 p.1 plt
    simp [e] at h
  obtain ⟨v,ha',ea⟩ := (show (x p.2).1 ∈ radialCoreBall S z a from (Finset.mem_filter.mp ha).2)
  obtain ⟨u,hb',eb⟩ := (show (x p.1).1 ∈ radialCoreBall S z a from (Finset.mem_filter.mp hb).2)
  have lift : toCell (toCoord S (v-u)) = (x p.2).1-(x p.1).1 := by
    rw [← ea,← eb,show toCoord S (v-u) = toCoord S v-toCoord S u from Matrix.mulVec_sub _ _ _]
    rfl
  have hne := lift.trans_ne (sub_ne_zero.mpr hn)
  have hab : v ≠ u := by rintro rfl; exact hn (ea.symm.trans eb)
  have small : ‖v-u‖ ≤ 2*a := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right v u z,Metric.mem_closedBall.mp ha',Metric.mem_closedBall.mp hb']
  have h := (core (v-u) (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) small).trans
    (radial_defect_ge_lift S η hr hN (v-u) hne)
  rw [lift] at h
  rw [radialBlobPair_eq S B.green_eq,heq.1 p.2 p.1 plt]
  change gain ≤ (symmetricSmearPair S B.green η _ + w _ - m) - symmetricSmearPair S B.green η _ + m
  change gain ≤ w _ at h
  linarith


/-- Calibrate the actual replacement blob and the high-count lower bound
simultaneously, with a full-measure set in the unweighted sector volume. -/
theorem ground_calibrated_core_shapes :
    ∃ (u : Phys → ℝ) (Umax W : ℝ), UnitBlob u ∧ (∀ x, |u x| ≤ Umax) ∧
      GreenSmear 1 (fun x => u x^2) ∧ 8 ≤ W ∧
      ∀ r, 0 < r → ∃ ζ : NeutralSmear, GreenSmear (W*r) ζ.profile ∧
        (∀ (z y : Phys) (t : ℝ), ‖y-z‖ ≤ 2*r → (2*W+2)*r ≤ t →
          ∀ q, (blobRoot u (clippedRadius z t W r y) y q)^2 = ζ.profile (q-y)) ∧
        ∀ Λ : Lattice, ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (M : NeutralMotif Λ) (β : ℝ)
          (B : GibbsCell M β l hl) (z : Phys) (K : ℝ), 4 ≤ K →
          let S := Λ.supercell l hl
          let U := radialCoreBall S z (2*r)
          ∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3),
            0 ≤ corePairReadout S B.green ζ (radialCoreLabels U x) x ∧
              (K/2 < taggedCount U x → K^2/(256*r) ≤ corePairReadout S B.green ζ (radialCoreLabels U x) x) := by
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
  have lim : Tendsto (fun l : ℕ => (shortKernelMass ζ.profile/Λ.vol)/((l:ℝ)^3)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3≠0)).comp tendsto_natCast_atTop_atTop)
  let c := (1/16:ℝ)/r
  have hc : 0<c := by dsimp [c]; positivity
  filter_upwards [lim.eventually_lt_const hc] with l hlm
  intro hl M β B z K hK
  let S := Λ.supercell l hl
  let U := radialCoreBall S z (2*r)
  have mean : shortKernelMass ζ.profile / S.vol ≤ c := by
    simpa [S,supercell_volume,div_div,mul_comm] using hlm.le
  have ae := sector_configuration_core_gain ζ hs newtonEnclosedMassLaw (a:=2*r)
    (fun y hy h => core y hy (by linarith)) B z
  filter_upwards [ae] with x each
  have pair : ((radialCorePairs U x).card:ℝ)*c ≤
      corePairReadout S B.green ζ (radialCoreLabels U x) x := by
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
  exact (mul_le_mul_of_nonneg_right (PhysicalBoundary.soft_core_pairs hK enough) hc.le).trans pair

end ThermalCrystals.Ground
