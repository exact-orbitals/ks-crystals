import ThermalCrystals.Ground.TwoHoleAmplitudeEwald

/-! # Bounded fields of the removed smears on a fixed physical two-tag chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private singleton_smearPotential from ThermalCrystals.Ground.TwoHoleAmplitudeEwald

/-- The actual electron field, including its sign, is the gradient of the positive smeared
Green potential. -/
theorem twoHoleElectronKernel_eq_gradient (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) :
    twoHoleElectronKernel S G η = gradient (S.lift (smearPotential S G η.profile)) := by
  let P := S.lift (smearPotential S G η.profile)
  have hneg : S.lift (smearedPotential S G η [(-1,0)]) = -P := by
    funext z
    change smearedPotential S G η [(-1,0)] (greenProjection S z) = -smearPotential S G η.profile (greenProjection S z)
    rw [smearedPotential_sources S hG]
    simp [singleton_smearPotential S G η]
  funext z
  have hg : gradient (S.lift (smearedPotential S G η [(-1,0)])) z = -twoHoleElectronKernel S G η z := by
    have e := smeared_chart_gradient S hG η [(-1,0)] 0 z
    simp only [zero_add] at e
    exact e
  have hd := congrArg (InnerProductSpace.toDual ℝ Phys) hg
  rw [hneg,toDual_gradient,map_neg,fderiv_neg,neg_inj] at hd
  apply (InnerProductSpace.toDual ℝ Phys).injective
  rw [toDual_gradient]
  exact hd.symm

/-- On the injectivity ball the exact restoration of the own-nuclear field subtracts
the fixed Euclidean smeared Coulomb force from the positive smeared Green gradient. -/
theorem twoHole_own_field_restore {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G) (η : NeutralSmear) {r : ℝ} (hη : GreenSmear r η.profile)
    (hr : r < greenInjectivityRadius S) {z : Phys} (hz : z ∈ ball 0 (greenInjectivityRadius S)) :
    twoHoleElectronKernel S G η z = gradient (twoHoleOwnRegular g) z +
      gradient (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile) z := by
  let P := S.lift (smearPotential S G η.profile)
  let F := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile
  have eqn : P =ᶠ[𝓝 z] fun x => (twoHoleOwnRegular g + F) x + pointShortMass η.profile / S.vol :=
    by
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact twoHole_smearPotential_own hG g hη hr hx
  rw [twoHoleElectronKernel_eq_gradient S hG η]
  apply (InnerProductSpace.toDual ℝ Phys).injective
  simp only [map_add,toDual_gradient]
  change fderiv ℝ P z = _
  rw [eqn.fderiv_eq, fderiv_add_const, fderiv_add]
  · exact (((twoHoleOwnRegular_smooth g).differentiableOn (by simp)) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  · exact (bare_smear_smooth hη).differentiable (by simp) _

private theorem grad_scale (a : ℝ) (f : Phys → ℝ) (x : Phys) :
    fderiv ℝ (fun z => a * f (a • z)) x = a^2 • fderiv ℝ f (a • x) := by
  change fderiv ℝ (a • fun z : Phys => f (a • z)) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,smul_smul,pow_two]

/-- Uniform control of the restored own field and both removed electronic contributions
over any fixed physical displacement range, including displacements zero. -/
theorem twoHole_restored_field_on_ball (Λ : Lattice) (η : NeutralSmear) {r : ℝ}
    (hη : GreenSmear r η.profile) (B : ℝ) :
    ∃ C ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) {H : Cell → ℝ}
      (_hH : IsPeriodicGreen (Λ.supercell l hl) H) (k : GreenLocalRepresentative (Λ.supercell l hl) H),
      ∀ z : Phys, ‖z‖ ≤ B → ‖twoHoleElectronKernel (Λ.supercell l hl) H η z‖ ≤ C ∧
        ‖gradient (twoHoleOwnRegular k) z‖ ≤ C := by
  let δ := greenInjectivityRadius Λ / 2
  have hδ : 0 < δ := half_pos (greenInjectivityRadius_spec Λ).1
  have hs : δ < greenInjectivityRadius Λ := half_lt_self (greenInjectivityRadius_spec Λ).1
  obtain ⟨G,hG,_,_⟩ := periodicGreen_exists Λ
  obtain ⟨g⟩ := green_local_regular green_euclidean_regularity hG
  let R := twoHoleOwnRegular g
  let F := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile
  have hR : ContinuousOn (fun z : Phys => ‖fderiv ℝ R z‖) (closedBall 0 δ) :=
    (((twoHoleOwnRegular_smooth g).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).norm).mono
      (closedBall_subset_ball hs)
  have hF : Continuous (fun z : Phys => ‖gradient F z‖) :=
    ((InnerProductSpace.toDual ℝ Phys).symm.continuous.comp ((bare_smear_smooth hη).continuous_fderiv (by simp))).norm
  obtain ⟨P,hP⟩ := (isCompact_closedBall (0:Phys) δ).bddAbove_image hR
  obtain ⟨Q,hQ⟩ := (isCompact_closedBall (0:Phys) B).bddAbove_image hF.continuousOn
  obtain ⟨L,hL⟩ := exists_nat_gt (max r B / δ)
  refine ⟨max 0 P + max 0 Q,by positivity,L,?_⟩
  intro l hLl hl H hH k z hz
  let S := Λ.supercell l hl
  let a := (l:ℝ)⁻¹
  have hl1 : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hlp : 0 < (l:ℝ) := zero_lt_one.trans_le hl1
  have ha : 0 < a := inv_pos.mpr hlp
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ hl1
  have ht : max r B < (l:ℝ)*δ := (div_lt_iff₀ hδ).mp (hL.trans_le (Nat.cast_le.mpr hLl))
  have ht' : max r B < greenInjectivityRadius S := by
    rw [BlobBudget.window_supercell_injectivity]
    exact ht.trans (mul_lt_mul_of_pos_left hs hlp)
  have hz' : z ∈ ball (0:Phys) (greenInjectivityRadius S) :=
    mem_ball_zero_iff.mpr ((hz.trans (le_max_right r B)).trans_lt ht')
  have hw : a • z ∈ closedBall (0:Phys) δ := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg ha.le]
    change (l:ℝ)⁻¹ * ‖z‖ ≤ δ
    rw [← div_eq_inv_mul, div_le_iff₀ hlp, mul_comm]
    exact (hz.trans (le_max_right r B)).trans ht.le
  have eqn : twoHoleOwnRegular k =ᶠ[𝓝 z] fun x => a * R (a • x) :=
    by
    filter_upwards [isOpen_ball.mem_nhds hz'] with x hx
    exact twoHole_regular_scale hG g l hl hH k hx
  have bR : ‖gradient (twoHoleOwnRegular k) z‖ ≤ max 0 P := by
    rw [← (InnerProductSpace.toDual ℝ Phys).norm_map, toDual_gradient,eqn.fderiv_eq,grad_scale,norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.le ha₁)).trans
      ((hP (mem_image_of_mem _ hw)).trans (le_max_right 0 P))
  have bF : ‖gradient F z‖ ≤ max 0 Q :=
    (hQ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hz))).trans (le_max_right 0 Q)
  exact ⟨(twoHole_own_field_restore hH k η hη ((le_max_left r B).trans_lt ht') hz' ▸
    (norm_add_le _ _).trans (add_le_add bR bF)),
    bR.trans (le_add_of_nonneg_right (le_max_left 0 Q))⟩

end ThermalCrystals.Ground
