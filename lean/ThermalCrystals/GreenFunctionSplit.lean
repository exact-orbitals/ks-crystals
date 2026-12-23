module

public import ThermalCrystals.CountReplacementCoulomb
public import ThermalCrystals.NewtonShellLaw
public import ThermalCrystals.NewtonPoint
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.EuclideanCalculus

/-! # The Green function minus a smeared Coulomb potential

The periodic Green function is split into the potential of a smeared charge and a nonnegative
short-range part, minus a constant. There is one representative of `G` for which the splitting
holds at every point and for every charge: two such splittings differ by a continuous function that
vanishes almost everywhere. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped Convolution ENNReal ContDiff

namespace ThermalCrystals

/-! ### One representative for all smeared charges -/

theorem toCell_add_int (x : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    toCell (x + fun i => (m i : ℝ)) = toCell x := by
  funext i
  have h0 : (((m i : ℤ) : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨m i, by simp⟩
  show (((x i + (m i : ℝ)) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add, h0, add_zero]

/-- The two definitions of the sum over lattice translates agree. -/
theorem greenPeriodize_eq_periodizedSmear (Λ : Lattice) (f : Phys → ℝ) :
    greenPeriodize Λ f = periodizedSmear Λ f := by
  funext θ
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  rw [periodizedSmear_toCell]
  let c : Fin 3 → ℤ := fun i => ⌈x i⌉ - 1
  show ∑' j : Fin 3 → ℤ, f (fromCoord Λ ((UnitAddTorus.measurableEquivPiIoc
      (fun i => (j i : ℝ)) (toCell x)).val)) = _
  rw [← (Equiv.addRight c).tsum_eq]
  congr 1
  funext m
  congr 2
  let e := UnitAddTorus.measurableEquivPiIoc (fun i => (((Equiv.addRight c) m) i : ℝ))
  have mem : ∀ i, (x + fun i => (m i : ℝ)) i ∈
      Ioc (((Equiv.addRight c) m i : ℤ) : ℝ) ((((Equiv.addRight c) m i : ℤ) : ℝ) + 1) := by
    intro i
    simp only [Equiv.coe_addRight, Pi.add_apply, c, Int.cast_add, Int.cast_sub, Int.cast_one]
    constructor
    · linarith [Int.ceil_lt_add_one (x i)]
    · linarith [Int.le_ceil (x i)]
  have h : e.symm ⟨_, mem⟩ = toCell x := by
    rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply]
    exact toCell_add_int x m
  change (e (toCell x)).val = _
  rw [← h, e.apply_symm_apply]
  rfl

theorem IsSmoothCell.continuous' {f : Cell → ℝ} (hf : IsSmoothCell f) : Continuous f :=
  isOpenQuotientMap_toCell.isQuotientMap.continuous_iff.mpr hf.continuous

/-- The periodization of a smooth compactly supported function is continuous. -/
theorem greenPeriodize_continuous (Λ : Lattice) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Continuous (greenPeriodize Λ f) := by
  rw [greenPeriodize_eq_periodizedSmear]
  exact (periodizedSmear_smooth Λ hf hc).continuous'

/-- The convolution of the Green function with a continuous periodic density is continuous. -/
theorem greenConvolution_continuous (Λ : Lattice) {G φ : Cell → ℝ} (hG : Integrable G μcell)
    (hφ : Continuous φ) : Continuous (greenConvolution Λ G φ) := by
  have e : greenConvolution Λ G φ =
      fun θ => (ENNReal.ofReal Λ.vol).toReal • (G ⋆[mulR, μcell] φ) θ := by
    funext θ
    show (∫ ζ, G (θ - ζ) * φ ζ ∂(ENNReal.ofReal Λ.vol • μcell)) = _
    rw [integral_smul_measure, convolution_eq_swap]
    rfl
  rw [e]
  exact ((HasCompactSupport.of_compactSpace φ).continuous_convolution_right mulR
    hG.locallyIntegrable hφ).const_smul ((ENNReal.ofReal Λ.vol).toReal)

/-- Only finitely many lattice translates of a point meet a bounded set. -/
theorem translates_finite (Λ : Lattice) (x : Fin 3 → ℝ) (R : ℝ) :
    {m : Fin 3 → ℤ | ‖fromCoord Λ (x + fun i => (m i : ℝ))‖ ≤ R}.Finite := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0:Phys) R).image ((Matrix.toLin' Λ.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous : Continuous (toCoord Λ))).isBounded.subset_closedBall
    (0 : Fin 3 → ℝ)
  obtain ⟨M, hM⟩ := exists_int_gt (C + ‖x‖)
  apply (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-M) M)).finite_toSet.subset
  intro m hm
  have hy : toCoord Λ (fromCoord Λ (x + fun i => (m i : ℝ))) ∈ closedBall (0 : Fin 3 → ℝ) C :=
    hC ⟨_, mem_closedBall_zero_iff.mpr hm, rfl⟩
  rw [toCoord_fromCoord, mem_closedBall_zero_iff] at hy
  have hiNorm : ‖(fun i => (m i : ℝ))‖ ≤ C + ‖x‖ := by
    calc _ = ‖(x + fun i => (m i : ℝ)) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + fun i => (m i : ℝ)‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  apply Finset.mem_coe.mpr
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  have hcoord : |(m i : ℝ)| ≤ ‖(fun i => (m i : ℝ))‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun i => (m i : ℝ)) i
  have habs : |(m i : ℝ)| ≤ C + ‖x‖ := hcoord.trans hiNorm
  constructor
  · exact_mod_cast (show -(M : ℝ) ≤ (m i : ℝ) by linarith [(abs_le.mp habs).1])
  · exact_mod_cast (show (m i : ℝ) ≤ (M : ℝ) by linarith [(abs_le.mp habs).2])

/-- Periodization is additive on functions with bounded support. -/
theorem greenPeriodize_sub (Λ : Lattice) {f g : Phys → ℝ} {R : ℝ}
    (hf : Function.support f ⊆ closedBall 0 R) (hg : Function.support g ⊆ closedBall 0 R) (θ : Cell) :
    greenPeriodize Λ (fun y => f y - g y) θ = greenPeriodize Λ f θ - greenPeriodize Λ g θ := by
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  simp only [greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  have fin := translates_finite Λ x R
  have sf : Summable (fun m : Fin 3 → ℤ => f (fromCoord Λ (x + fun i => (m i : ℝ)))) := by
    apply summable_of_ne_finset_zero (s := fin.toFinset)
    intro m hm
    by_contra hne
    exact hm (fin.mem_toFinset.mpr (mem_closedBall_zero_iff.mp (hf hne)))
  have sg : Summable (fun m : Fin 3 → ℤ => g (fromCoord Λ (x + fun i => (m i : ℝ)))) := by
    apply summable_of_ne_finset_zero (s := fin.toFinset)
    intro m hm
    by_contra hne
    exact hm (fin.mem_toFinset.mpr (mem_closedBall_zero_iff.mp (hg hne)))
  exact sf.tsum_sub sg

end ThermalCrystals

namespace ThermalCrystals
open Interacting

/-- The right side of the splitting of `G` for the smeared charge `ρ`. -/
def pointSplitRhs (S : Lattice) (G : Cell → ℝ) (ρ : Phys → ℝ) (θ : Cell) : ℝ :=
  smearPotential S G ρ θ + greenPeriodize S (pointShort ρ) θ - pointShortMass ρ / S.vol

/-- **The splitting does not depend on the charge, at any point.** The two right sides differ by a
continuous function that vanishes almost everywhere. -/
theorem pointSplitRhs_eq {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ) (hσ : GreenSmear b σ) :
    pointSplitRhs S G ρ = pointSplitRhs S G σ := by
  let R := max a b
  let h : Phys → ℝ := fun y => pointShort ρ y - pointShort σ y
  have hsupρ : Function.support (pointShort ρ) ⊆ closedBall 0 R :=
    (pointShort_support hρ).trans (closedBall_subset_closedBall (le_max_left _ _))
  have hsupσ : Function.support (pointShort σ) ⊆ closedBall 0 R :=
    (pointShort_support hσ).trans (closedBall_subset_closedBall (le_max_right _ _))
  have hheq : h = fun y => (greenBareCoulomb ⋆[mulR, volume] σ) y - (greenBareCoulomb ⋆[mulR, volume] ρ) y := by
    funext y; simp only [h, pointShort]; ring
  have hsmooth : ContDiff ℝ ∞ h := by
    rw [hheq]; exact (bare_smear_smooth hσ).sub (bare_smear_smooth hρ)
  have hcomp : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Phys) R)
    intro y hy
    by_contra hout
    apply hy
    have e1 : pointShort ρ y = 0 := Function.notMem_support.mp fun hh => hout (hsupρ hh)
    have e2 : pointShort σ y = 0 := Function.notMem_support.mp fun hh => hout (hsupσ hh)
    simp only [h, e1, e2, sub_zero]
  let D : Cell → ℝ := fun θ =>
    greenConvolution S G (greenPeriodize S ρ) θ - greenConvolution S G (greenPeriodize S σ) θ +
      greenPeriodize S h θ - (pointShortMass ρ / S.vol - pointShortMass σ / S.vol)
  have hD : ∀ θ, pointSplitRhs S G ρ θ - pointSplitRhs S G σ θ = D θ := by
    intro θ
    have e := greenPeriodize_sub S hsupρ hsupσ θ
    simp only [pointSplitRhs, D, smearPotential]
    rw [show greenPeriodize S h θ = greenPeriodize S (pointShort ρ) θ - greenPeriodize S (pointShort σ) θ from e]
    ring
  have Dcont : Continuous D :=
    (((greenConvolution_continuous S hG.1
      (greenPeriodize_continuous S hρ.smooth hρ.hasCompactSupport)).sub
      (greenConvolution_continuous S hG.1
      (greenPeriodize_continuous S hσ.smooth hσ.hasCompactSupport))).add
      (greenPeriodize_continuous S hsmooth hcomp)).sub continuous_const
  have Dae : D =ᵐ[μcell] fun _ => 0 := by
    filter_upwards [green_point_split hρ hG, green_point_split hσ hG] with θ h1 h2
    rw [← hD]
    simp only [pointSplitRhs, smearPotential]
    linarith
  have D0 := (Dcont.ae_eq_iff_eq μcell continuous_const).mp Dae
  funext θ
  have := hD θ
  rw [D0] at this
  linarith

/-- Every periodic Green function has a representative for which the splitting holds at every
point for every smeared charge. -/
theorem greenPointSplitRep_exists {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) :
    ∃ Ĝ, GreenPointSplitRep S G Ĝ := by
  by_cases hex : ∃ (a : ℝ) (ρ : Phys → ℝ), GreenSmear a ρ
  · obtain ⟨a₀, ρ₀, h₀⟩ := hex
    refine ⟨pointSplitRhs S G ρ₀, green_point_split h₀ hG, ?_⟩
    intro a ρ hρ θ _
    exact (congrFun (pointSplitRhs_eq hG hρ h₀) θ).symm
  · exact ⟨G, ae_eq_refl _, fun a ρ hρ => (hex ⟨a, ρ, hρ⟩).elim⟩

end ThermalCrystals
