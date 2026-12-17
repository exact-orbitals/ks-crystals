import ThermalCrystals.PhysicalSpectatorLocalDonorGeometry
import ThermalCrystals.PhysicalSpectatorLocalDonorUnit

/-! The norm difference between two nearby packet centres is the same
Euclidean integral in every supercell. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
namespace ThermalCrystals.PhysicalSpectator

private def greenEquiv (S : Lattice) : (Fin 3 → ℝ) ≃ₜ Phys := {
  toFun := fromCoord S, invFun := toCoord S
  left_inv := toCoord_fromCoord S, right_inv := fromCoord_toCoord S
  continuous_toFun := continuous_fromCoord S
  continuous_invFun := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous }

private theorem series (S : Lattice) {f : Phys → ℝ} (hc : HasCompactSupport f) (u : Fin 3 → ℝ) :
    Summable (fun m : Fin 3 → ℤ => f (fromCoord S (u + fun i => (m i : ℝ)))) := by
  have emb : IsClosedEmbedding (fun m : Fin 3 → ℤ => fun i => (m i : ℝ)) :=
    IsClosedEmbedding.piMap fun _ => Real.isClosedEmbedding_intCast
  have h := ((hc.comp_homeomorph (greenEquiv S)).comp_homeomorph (Homeomorph.addLeft u)).comp_isClosedEmbedding emb
  exact summable_of_hasFiniteSupport (h.isCompact.finite_of_discrete.subset (subset_tsupport _))

theorem donor_projection_add (S : Lattice) (x y : Phys) :
    greenProjection S (x+y) = greenProjection S x + greenProjection S y := by
  change toCell (toCoord S (x+y)) = _
  rw [show toCoord S (x+y) = toCoord S x + toCoord S y from Matrix.mulVec_add _ _ _]
  rfl

theorem donor_shift_difference (S : Lattice) {f : Phys → ℝ} (hc : HasCompactSupport f)
    (θ : Cell) (t : Phys) :
    periodizedSmear S (fun r => f r - f (r+t)) θ =
    periodizedSmear S f θ - periodizedSmear S f (θ+greenProjection S t) := by
  obtain ⟨x,rfl⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
    ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective θ
  change periodizedSmear S (fun r => f r - f (r+t)) (toCell x) = periodizedSmear S f (toCell x) - periodizedSmear S f (toCell x+greenProjection S t)
  have add : toCell x + greenProjection S t = toCell (x+toCoord S t) := by
    funext i; exact (AddCircle.coe_add 1 _ _).symm
  rw [add]
  simp only [periodizedSmear_toCell]
  refine (tsum_congr ?_).trans ((series S hc x).tsum_sub (series S hc (x+toCoord S t)))
  intro m
  congr 2
  let e : Fin 3 → ℝ := fun i => (m i : ℝ)
  change fromCoord S (x+e) + t = fromCoord S ((x+toCoord S t)+e)
  have hAdd (v w : Fin 3 → ℝ) : fromCoord S (v+w)=fromCoord S v+fromCoord S w := by
    simp [fromCoord, Matrix.mulVec_add, WithLp.toLp_add]
  rw [show (x+toCoord S t)+e = (x+e)+toCoord S t by abel,
    hAdd (x+e) (toCoord S t), fromCoord_toCoord]

private theorem shift_support {f : Phys → ℝ} {a : ℝ} (supp : Function.support f ⊆ closedBall 0 a)
    {t : Phys} (hd : ‖t‖≤a) : Function.support (fun x => f x - f (x+t)) ⊆ closedBall 0 (2*a) := by
  intro x hx
  have ha := (norm_nonneg t).trans hd
  by_cases h : f x=0
  · have hn : f (x+t)≠0 := fun z => hx (by simp [h,z])
    have dist : ‖x+t‖≤a := by simpa using mem_closedBall.mp (supp hn)
    have tr := norm_sub_le (x+t) t
    simp only [add_sub_cancel_right] at tr
    simp only [mem_closedBall,dist_zero_right]
    linarith
  · apply mem_closedBall.mpr
    exact (mem_closedBall.mp (supp h)).trans (by linarith)

theorem donor_nearby_distance (S : Lattice) {f : Phys → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {a : ℝ} (supp : Function.support f ⊆ closedBall 0 a)
    (radius : 2*a < greenInjectivityRadius S) {c d : Phys} (hd : ‖d-c‖≤a)
    (U : DonorProfile) (profile : ∀ θ, U θ=(periodizedSmear S f θ : ℂ)) (s : Fin 2) :
    ‖donorSpinLift S s (donorTranslate U (greenProjection S c)) -
      donorSpinLift S s (donorTranslate U (greenProjection S d))‖^2 =
    ∫ x, (f x-f (x+(d-c)))^2 := by
  rw [←map_sub,donorSpinLift_norm]
  let t := d-c
  let D x := f x - f (x+t)
  have press : greenProjection S d = greenProjection S c + greenProjection S t := by
    rw [←donor_projection_add]
    congr 1
    dsimp [t]
    abel
  have form θ : ‖(donorTranslate U (greenProjection S c) - donorTranslate U (greenProjection S d)) θ‖^2 =
      (periodizedSmear S D (greenProjection S c-θ))^2 := by
    rw [donor_shift_difference S hc (greenProjection S c-θ) t]
    change ‖U (greenProjection S c-θ) - U (greenProjection S d-θ)‖^2 = _
    rw [profile,profile,show greenProjection S d-θ = (greenProjection S c-θ)+greenProjection S t by
      rw [press]; abel]
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [form]
  haveI : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  haveI : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  have fold := donor_periodized_squared S (hs.sub (hs.comp (contDiff_id.add contDiff_const)))
    (hc.sub (hc.comp_homeomorph (Homeomorph.addRight t))) radius (shift_support supp hd)
  change (∫ θ, (periodizedSmear S D θ)^2 ∂cellMeasure S) = _ at fold
  rw [cellMeasure,integral_smul_measure] at fold ⊢
  rw [integral_sub_left_eq_self (fun θ => (periodizedSmear S D θ)^2) μcell (greenProjection S c)]
  exact fold

/-- Uniform Euclidean translation modulus for the single fixed compact physical root. -/
theorem donor_euclidean_modulus {f : Phys → ℝ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {a : ℝ} (ha : 0<a) (supp : Function.support f ⊆ closedBall 0 a) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, δ≤a ∧ ∀ t : Phys, ‖t‖<δ → ∫ x, (f x-f (x+t))^2 ≤ ε^2 := by
  let K := closedBall (0:Phys) (2*a)
  let V := volume.real K
  let η := ε/(Real.sqrt V+1)
  have hV : 0≤V := ENNReal.toReal_nonneg
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨d,hd,uniform⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hs.continuous) η hη
  refine ⟨min a d,lt_min ha hd,min_le_left _ _,fun t ht => ?_⟩
  have hd' : ‖t‖≤a := ht.le.trans (min_le_left _ _)
  let g x := (f x-f (x+t))^2
  have cg : Continuous g := (hs.continuous.sub (hs.continuous.comp (continuous_id.add continuous_const))).pow 2
  have hc' : HasCompactSupport (fun x => f x-f (x+t)) := hc.sub (hc.comp_homeomorph (Homeomorph.addRight t))
  have cg' : HasCompactSupport g := hc'.comp_left (g:=fun u:ℝ=>u^2) (by norm_num)
  have hi := cg.integrable_of_hasCompactSupport (μ:=volume) cg'
  have zero x (hx : x∉K) : g x = 0 := by
    have hx₁ : f x=0 := by
      by_contra hn
      exact hx (closedBall_subset_closedBall (by linarith : a ≤ 2*a) (supp hn))
    have hx₂ : f (x+t)=0 := by
      by_contra hn
      have h := mem_closedBall.mp (supp hn)
      have tr := norm_sub_le (x+t) t
      simp only [add_sub_cancel_right] at tr
      exact hx (mem_closedBall.mpr (by simpa only [dist_zero_right] using (show ‖x‖≤2*a by
        rw [dist_zero_right] at h; linarith)))
    simp [g,hx₁,hx₂]
  have point x : g x ≤ η^2 := by
    have h := uniform (show dist x (x+t)<d by simpa using ht.trans_le (min_le_right _ _))
    simpa only [g,Real.dist_eq, sq_abs] using (sq_le_sq₀ (abs_nonneg _) hη.le).mpr h.le
  change ∫ x, g x ≤ ε^2
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  calc
    _ ≤ ∫ _ in K, η^2 := setIntegral_mono_on hi.integrableOn (integrableOn_const (isCompact_closedBall (0:Phys) (2*a)).measure_lt_top.ne) isClosed_closedBall.measurableSet (fun x _ => point x)
    _ = V*η^2 := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ _ := by
      rw [←Real.sq_sqrt hV,←mul_pow]
      apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hη.le) hε.le).mpr
      dsimp only [η]
      rw [mul_div_assoc']
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hε.le])

end ThermalCrystals.PhysicalSpectator
