import ThermalCrystals.Ground.TwoHoleAmplitudeHessian
import ThermalCrystals.Ground.TwoHoleAmplitudeImages
import ThermalCrystals.BoundaryPeriodicGreen
import ThermalCrystals.OrientedWardIncrement

/-! # Supercell-uniform spatial decay of the physical smeared Ewald Hessian -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Convolution

namespace ThermalCrystals.Ground
open PhysicalBoundary
open private hessian_congr hessian_scale hessian_continuousOn from ThermalCrystals.Ground.TwoHoleAmplitudeHessian
open private GreenLocalRepresentative.pointwise_scale greenProjection_supercell isOpen_greenOffPole
  greenProjection_add greenProjection_sub green_ball_offPole from ThermalCrystals.GreenLocalRepresentative

private theorem singleton_smearPotential (S : Lattice) (G : Cell → ℝ)
    (η : NeutralSmear) (θ : Cell) :
    smearedPotential S G η [(1,0)] θ = smearPotential S G η.profile θ := by
  let : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  simp only [smearedPotential, smearedCharge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    one_mul, sub_zero, add_zero, smearPotential, greenPhysicalConvolution, greenPeriodize_eq_periodizedSmear,
    cellMeasure, integral_smul_measure]
  congr 1
  rw [← integral_sub_left_eq_self (fun z => G z * periodizedSmear S η.profile (θ-z)) μcell θ]
  simp only [sub_sub_cancel]

/-- The derivative of the physical field is isometric to the Hessian of the positive
one-electron smeared potential. The sign is fixed by the charge `−1` and `E=−∇φ`. -/
theorem twoHoleElectronKernel_fderiv_norm (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (x : Phys) :
    ‖fderiv ℝ (twoHoleElectronKernel S G η) x‖ =
      ‖twoHoleHessian (S.lift (smearPotential S G η.profile)) x‖ := by
  let K := twoHoleElectronKernel S G η
  let P := S.lift (smearPotential S G η.profile)
  have hneg : S.lift (smearedPotential S G η [(-1,0)]) = -P := by
    funext z
    change smearedPotential S G η [(-1,0)] (greenProjection S z) = -smearPotential S G η.profile (greenProjection S z)
    rw [smearedPotential_sources S hG]
    simp [singleton_smearPotential S G η]
  let D := InnerProductSpace.toDual ℝ Phys
  have deriv : fderiv ℝ P = D ∘ K := by
    funext z
    have hg : gradient (S.lift (smearedPotential S G η [(-1,0)])) z = -K z := by
      have e := smeared_chart_gradient S hG η [(-1,0)] 0 z
      simp only [zero_add] at e
      exact e
    have hd := congrArg D hg
    rw [hneg, show D (gradient (-P) z) = fderiv ℝ (-P) z from toDual_gradient,
      map_neg, fderiv_neg, neg_inj] at hd
    exact hd
  have hK : Differentiable ℝ K := (twoHole_smearField_smooth S hG η [(-1,0)]).differentiable (by simp)
  change ‖fderiv ℝ K x‖ = ‖fderiv ℝ (fderiv ℝ P) x‖
  rw [deriv]
  have d : fderiv ℝ (D ∘ K) x = D.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ K x) :=
    (D.toContinuousLinearEquiv.hasFDerivAt.comp x (hK x).hasFDerivAt).fderiv
  rw [d]
  exact (D.toLinearIsometry.norm_toContinuousLinearMap_comp (g := fderiv ℝ K x)).symm

private theorem hessian_add_const (f : Phys → ℝ) (k : ℝ) (x : Phys) :
    twoHoleHessian (fun z => f z+k) x = twoHoleHessian f x := by
  unfold twoHoleHessian
  congr 1
  funext y
  exact fderiv_add_const k

private theorem hessian_add {f g : Phys → ℝ} {U : Set Phys} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : Phys} (hx : x ∈ U) :
    twoHoleHessian (f+g) x = twoHoleHessian f x + twoHoleHessian g x := by
  have eqn : fderiv ℝ (f+g) =ᶠ[𝓝 x] (fderiv ℝ f + fderiv ℝ g) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_add ((hf.differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy))
      ((hg.differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy))
  unfold twoHoleHessian
  rw [eqn.fderiv_eq]
  exact fderiv_add (((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))
    (((hg.fderiv_of_isOpen hU (m := ∞) (by simp)).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx))

private theorem bound_hessian_on_compact {f : Phys → ℝ} {U K : Set Phys} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K) (hsub : K ⊆ U) :
    ∃ B ≥ (0:ℝ), ∀ x ∈ K, ‖twoHoleHessian f x‖ ≤ B := by
  have hc : ContinuousOn (fun x : Phys => ‖twoHoleHessian f x‖) K :=
    ((@continuous_norm (Phys →L[ℝ] (Phys →L[ℝ] ℝ)) _).comp_continuousOn (hessian_continuousOn hf hU)).mono hsub
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc
  exact ⟨max 0 B, le_max_left _ _, fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

/-- The regular Ewald remainder scales through the origin, where the arbitrary value of
the original point Green is immaterial. -/
theorem twoHole_regular_scale {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (g : GreenLocalRepresentative Λ G) (l : ℕ) (hl : 1 ≤ l) {H : Cell → ℝ}
    (hH : IsPeriodicGreen (Λ.supercell l hl) H) (k : GreenLocalRepresentative (Λ.supercell l hl) H)
    {x : Phys} (hx : x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl))) :
    twoHoleOwnRegular k x = (l:ℝ)⁻¹ * twoHoleOwnRegular g ((l:ℝ)⁻¹ • x) := by
  let S := Λ.supercell l hl
  let U := ball (0:Phys) (greenInjectivityRadius S)
  have hlp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have scaled {z : Phys} (hz : z ∈ U) : (l:ℝ)⁻¹ • z ∈ ball 0 (greenInjectivityRadius Λ) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlp).le, ← div_eq_inv_mul, div_lt_iff₀ hlp]
    simpa only [U, S, mem_ball_zero_iff, BlobBudget.window_supercell_injectivity, mul_comm] using hz
  let T : Phys →L[ℝ] Phys := (l:ℝ)⁻¹ • ContinuousLinearMap.id ℝ Phys
  have hMap : MapsTo T U (ball (0:Phys) (greenInjectivityRadius Λ)) := fun _ h => scaled h
  have cont : ContinuousOn ((twoHoleOwnRegular g) ∘ T) U :=
    (twoHoleOwnRegular_smooth g).continuousOn.comp T.continuous.continuousOn hMap
  have rhs : ContinuousOn (fun z => (l:ℝ)⁻¹ * twoHoleOwnRegular g ((l:ℝ)⁻¹ • z)) U :=
    cont.const_mul ((l:ℝ)⁻¹)
  have ae : twoHoleOwnRegular k =ᵐ[volume.restrict U] fun z => (l:ℝ)⁻¹ * twoHoleOwnRegular g ((l:ℝ)⁻¹ • z) := by
    have hn : ∀ᵐ z ∂(volume : Measure Phys), z ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [ae_restrict_mem (s := U) measurableSet_ball, ae_restrict_of_ae hn] with z hz hne
    have eqn := GreenLocalRepresentative.pointwise_scale hG g l hl hH k (green_ball_offPole S hz hne)
    rw [twoHoleOwnRegular_expansion k hz hne, twoHoleOwnRegular_expansion g (scaled hz) (smul_ne_zero (inv_ne_zero hlp.ne') hne),
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlp).le, mul_inv_rev, inv_inv] at eqn
    have hlin : (l:ℝ)⁻¹ * (‖z‖⁻¹ * l) = ‖z‖⁻¹ := by field_simp
    rw [mul_add, hlin] at eqn
    exact add_left_cancel eqn
  exact volume.eqOn_open_of_ae_eq ae isOpen_ball (twoHoleOwnRegular_smooth k).continuousOn rhs hx


/-- Near the selected image the physical Hessian is bounded by the inverse-cube
supercell scaling of the smooth primitive remainder and the fixed Euclidean smear. -/
private theorem near_hessian {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (g : GreenLocalRepresentative Λ G) (l : ℕ) (hl : 1 ≤ l) {H : Cell → ℝ}
    (hH : IsPeriodicGreen (Λ.supercell l hl) H) (k : GreenLocalRepresentative (Λ.supercell l hl) H)
    (η : NeutralSmear) {r : ℝ} (hη : GreenSmear r η.profile)
    (hr : r < greenInjectivityRadius (Λ.supercell l hl)) {x : Phys}
    (hx : x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl))) :
    ‖fderiv ℝ (twoHoleElectronKernel (Λ.supercell l hl) H η) x‖ ≤
      (l:ℝ)⁻¹^3 * ‖twoHoleHessian (twoHoleOwnRegular g) ((l:ℝ)⁻¹ • x)‖ +
      ‖twoHoleHessian (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile) x‖ := by
  let S := Λ.supercell l hl
  let U := ball (0:Phys) (greenInjectivityRadius S)
  let a := (l:ℝ)⁻¹
  let f := fun y : Phys => a * twoHoleOwnRegular g (a • y)
  let F := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile
  let P := S.lift (smearPotential S H η.profile)
  let m := pointShortMass η.profile / S.vol
  have hLp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have ha : 0 ≤ a := (inv_pos.mpr hLp).le
  have scaled (z : Phys) (hz : z ∈ U) : a • z ∈ ball 0 (greenInjectivityRadius Λ) := by
    have hraw := mem_ball_zero_iff.mp hz
    change ‖z‖ < greenInjectivityRadius (Λ.supercell l hl) at hraw
    rw [BlobBudget.window_supercell_injectivity] at hraw
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ha]
    change (l:ℝ)⁻¹ * ‖z‖ < greenInjectivityRadius Λ
    rw [← div_eq_inv_mul, div_lt_iff₀ hLp]
    exact hraw.trans_eq (mul_comm _ _)
  let T : Phys →L[ℝ] Phys := a • ContinuousLinearMap.id ℝ Phys
  have hmap : MapsTo T U (ball (0:Phys) (greenInjectivityRadius Λ)) := scaled
  have sf : ContDiffOn ℝ ∞ (twoHoleOwnRegular g ∘ T) U :=
    (twoHoleOwnRegular_smooth g).comp T.contDiff.contDiffOn hmap
  have fs : ContDiffOn ℝ ∞ f U := contDiffOn_const.mul sf
  have eqn : P =ᶠ[𝓝 x] fun z => (f+F) z + m := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact (twoHole_smearPotential_own hH k hη hr hz).trans (by
      rw [twoHole_regular_scale hG g l hl hH k hz]; rfl)
  rw [twoHoleElectronKernel_fderiv_norm S hH η x]
  change ‖twoHoleHessian P x‖ ≤ _
  rw [hessian_congr eqn, hessian_add_const, hessian_add (U := U) isOpen_ball fs (bare_smear_smooth hη).contDiffOn hx]
  refine (ContinuousLinearMap.opNorm_add_le (twoHoleHessian f x) (twoHoleHessian F x)).trans (add_le_add ?_ le_rfl)
  dsimp only [f]
  rw [hessian_scale]
  exact (ContinuousLinearMap.opNorm_smul_le (a^3) _).trans_eq (by rw [Real.norm_of_nonneg (pow_nonneg ha _)])

private theorem far_hessian {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (g : GreenLocalRepresentative Λ G) (l : ℕ) (hl : 1 ≤ l) {H : Cell → ℝ}
    (hH : IsPeriodicGreen (Λ.supercell l hl) H) (k : GreenLocalRepresentative (Λ.supercell l hl) H)
    (η : NeutralSmear) {r : ℝ} (hη : GreenSmear r η.profile)
    {x : Phys} (nearest : TorusDistGe (Λ.supercell l hl) ‖x‖ (greenProjection (Λ.supercell l hl) x))
    (hr : r < ‖x‖) :
    ‖fderiv ℝ (twoHoleElectronKernel (Λ.supercell l hl) H η) x‖ ≤
      (l:ℝ)⁻¹^3 * ‖twoHoleHessian (Λ.lift g.value) ((l:ℝ)⁻¹ • x)‖ := by
  let S := Λ.supercell l hl
  let a := (l:ℝ)⁻¹
  let P := S.lift (smearPotential S H η.profile)
  let m := (2*Real.pi/(3*S.vol)) * ∫ v, η.profile v * ‖v‖^2
  have eqn : P =ᶠ[𝓝 x] fun z => a * Λ.lift g.value (a • z) + m := by
    filter_upwards [twoHole_clearance_near nearest hr] with z hz
    have gp := GreenLocalRepresentative.pointwise_scale hG g l hl hH k (x := z) (hz.ne_zero hη.radius_pos)
    exact (twoHole_smearPotential_exterior hH k hη hz).trans (congrArg (·+m) gp)
  rw [twoHoleElectronKernel_fderiv_norm S hH η x]
  change ‖twoHoleHessian P x‖ ≤ _
  rw [hessian_congr eqn, hessian_add_const, hessian_scale]
  exact (ContinuousLinearMap.opNorm_smul_le (a^3) _).trans_eq (by rw [Real.norm_of_nonneg (by dsimp [a]; positivity)])


private theorem electronKernel_periodic_deriv (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    {x y : Phys} (h : greenProjection S x = greenProjection S y) :
    fderiv ℝ (twoHoleElectronKernel S G η) x = fderiv ℝ (twoHoleElectronKernel S G η) y := by
  let K := twoHoleElectronKernel S G η
  have trans : (fun z => K (z+(x-y))) = K := by
    funext z
    change neutralField S G η [(-1,0)] (greenProjection S (z+(x-y))) = _
    rw [greenProjection_add, greenProjection_sub, h, sub_self, add_zero]; rfl
  have ht := fderiv_comp_add_right (𝕜 := ℝ) (f := K) (x := y) (x-y)
  rw [trans, show y+(x-y) = x by abel] at ht
  exact ht.symm

/-- A single bound, independent of supercell, Green representative and displacement, for
the actual physical electron-field derivative. The selected image has minimum length. -/
theorem twoHoleElectronKernel_uniform_tail (Λ : Lattice) (η : NeutralSmear) {r : ℝ}
    (hη : GreenSmear r η.profile) :
    ∃ C ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) {H : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) H → ∀ x : Phys, ∃ v : Phys,
      greenProjection (Λ.supercell l hl) v = greenProjection (Λ.supercell l hl) x ∧
      TorusDistGe (Λ.supercell l hl) ‖v‖ (greenProjection (Λ.supercell l hl) x) ∧
      ‖fderiv ℝ (twoHoleElectronKernel (Λ.supercell l hl) H η) x‖^2 ≤
        C * (((l:ℝ)⁻¹)^6 + ((1+‖v‖^2)⁻¹)^3) := by
  let δ := greenInjectivityRadius Λ / 2
  have hδ : 0 < δ := half_pos (greenInjectivityRadius_spec Λ).1
  have hδsmall : δ < greenInjectivityRadius Λ := half_lt_self (greenInjectivityRadius_spec Λ).1
  obtain ⟨G, hG, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨g⟩ := green_local_regular green_euclidean_regularity hG
  obtain ⟨B, _, nearest⟩ := twoHole_nearest_lifts Λ
  let A := (closedBall (0:Phys) B ∩ twoHoleVoronoi Λ) \ ball 0 δ
  have off : A ⊆ greenOffPole Λ := by
    intro u hu
    apply twoHoleVoronoi_offPole Λ hu.1.2
    rintro rfl
    exact hu.2 (mem_ball_self hδ)
  obtain ⟨P,hP,pbound⟩ := bound_hessian_on_compact (isOpen_greenOffPole Λ) g.smooth
    (isCompact_twoHoleVoronoi_annulus Λ B δ) off
  obtain ⟨Q,hQ,qbound⟩ := bound_hessian_on_compact isOpen_ball (twoHoleOwnRegular_smooth g)
    (isCompact_closedBall (0:Phys) δ) (closedBall_subset_ball hδsmall)
  obtain ⟨D,hD,dBound⟩ := twoHole_euclideanSmear_hessian hη
  obtain ⟨L, hL⟩ := exists_nat_gt (r/δ)
  let C := 2*(P^2+Q^2+D)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,L,?_⟩
  intro l hLl hl H hH x
  let S := Λ.supercell l hl
  let a := (l:ℝ)⁻¹
  have hLp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have ha : 0 < a := inv_pos.mpr hLp
  have fit : r < (l:ℝ)*δ := (div_lt_iff₀ hδ).mp (hL.trans_le (Nat.cast_le.mpr hLl))
  have hr : r < greenInjectivityRadius S := by
    rw [BlobBudget.window_supercell_injectivity]
    exact fit.trans (mul_lt_mul_of_pos_left hδsmall hLp)
  obtain ⟨k⟩ := green_local_regular green_euclidean_regularity hH
  obtain ⟨u, hu, _, hv, hm⟩ := nearest l hl (greenProjection S x)
  let v := (l:ℝ) • u
  have hnorm : ‖v‖ = (l:ℝ)*‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hLp.le]
  have cancel : a • v = u := by rw [smul_smul, inv_mul_cancel₀ hLp.ne', one_smul]
  have hW : 0 ≤ ((1+‖v‖^2)⁻¹)^3 := by positivity
  have ha6 : 0 ≤ a^6 := by positivity
  refine ⟨v, hv, hm, ?_⟩
  rw [electronKernel_periodic_deriv S H η hv.symm]
  change ‖fderiv ℝ (twoHoleElectronKernel S H η) v‖^2 ≤ C * (a^6 + ((1+‖v‖^2)⁻¹)^3)
  by_cases hnear : ‖u‖ ≤ δ
  · have hin : v ∈ ball 0 (greenInjectivityRadius S) := by
      rw [mem_ball_zero_iff, hnorm, BlobBudget.window_supercell_injectivity]
      exact mul_lt_mul_of_pos_left (hnear.trans_lt hδsmall) hLp
    have N := near_hessian hG g l hl hH k η hη hr hin
    change _ ≤ a^3 * ‖twoHoleHessian (twoHoleOwnRegular g) (a • v)‖ + _ at N
    rw [cancel] at N
    let T := ‖twoHoleHessian (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile) v‖
    have b : ‖fderiv ℝ (twoHoleElectronKernel S H η) v‖ ≤ a^3*Q+T :=
      N.trans (add_le_add (mul_le_mul_of_nonneg_left (qbound u (mem_closedBall_zero_iff.mpr hnear)) (by positivity)) le_rfl)
    calc
      _ ≤ (a^3*Q+T)^2 := pow_le_pow_left₀ (norm_nonneg _) b 2
      _ ≤ 2*((a^3*Q)^2+T^2) := add_sq_le
      _ ≤ 2*(a^6*Q^2 + D*((1+‖v‖^2)⁻¹)^3) := by
        rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (dBound v)) (by norm_num)
      _ ≤ _ := by
        dsimp only [C]; nlinarith [mul_nonneg (sq_nonneg P) ha6,
          mul_nonneg (sq_nonneg P) hW, mul_nonneg (sq_nonneg Q) hW, mul_nonneg hD ha6]
  · have hfar : r < ‖v‖ := by rw [hnorm]; exact fit.trans (mul_lt_mul_of_pos_left (lt_of_not_ge hnear) hLp)
    have hvmin : TorusDistGe S ‖v‖ (greenProjection S v) := hv.symm ▸ hm
    have uA : u ∈ A := ⟨hu, fun m => hnear (mem_ball_zero_iff.mp m).le⟩
    have N := far_hessian hG g l hl hH k η hη hvmin hfar
    change _ ≤ a^3 * ‖twoHoleHessian (Λ.lift g.value) (a • v)‖ at N
    rw [cancel] at N
    have b := N.trans (mul_le_mul_of_nonneg_left (pbound u uA) (by positivity : 0 ≤ a^3))
    calc
      _ ≤ (a^3*P)^2 := pow_le_pow_left₀ (norm_nonneg _) b 2
      _ = a^6*P^2 := by ring
      _ ≤ _ := by
        dsimp only [C]; nlinarith [mul_nonneg (sq_nonneg P) ha6, mul_nonneg (sq_nonneg Q) ha6,
          mul_nonneg (sq_nonneg P) hW, mul_nonneg (sq_nonneg Q) hW, mul_nonneg hD ha6, mul_nonneg hD hW]

end ThermalCrystals.Ground
