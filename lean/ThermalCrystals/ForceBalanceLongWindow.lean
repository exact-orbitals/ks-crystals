module

public import ThermalCrystals.ForceBalanceGibbsLongField
public import ThermalCrystals.GreenSmearing
public import ThermalCrystals.CellCoordinates

/-! # The long-range force near a point

The long-range force on the electrons near a point is bounded by the fourth moment of the smooth
count and the field energy near this point. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

/-- The smearing function on the supercell is nonnegative. -/
theorem window_nonneg (S : Lattice) (η : NeutralSmear) (θ : Cell) :
    0 ≤ periodizedSmear S η.profile θ := by
  obtain ⟨y,rfl⟩ := toCell_surjective θ
  rw [periodizedSmear_toCell]
  exact tsum_nonneg fun _ => η.nonneg _

/-- Where the smearing function on the supercell does not vanish, the point is the projection of a
point in the support of `η`. -/
theorem window_support (S : Lattice) (η : NeutralSmear) (θ : Cell)
    (nz : periodizedSmear S η.profile θ ≠ 0) :
    ∃ u ∈ Function.support η.profile, toCell (toCoord S u) = θ := by
  obtain ⟨y,rfl⟩ := toCell_surjective θ
  rw [periodizedSmear_toCell] at nz
  let point (m : Fin 3 → ℤ) := fromCoord S (y + fun i => (m i:ℝ))
  change (∑' m, η.profile (point m)) ≠ 0 at nz
  obtain ⟨m,hm⟩ : ∃ m, η.profile (point m) ≠ 0 := by
    by_contra! h
    exact nz (by simp [h])
  refine ⟨_,hm,?_⟩
  rw [show toCoord S (point m) = _ from toCoord_fromCoord S _]
  funext i
  change ((y i + (m i:ℝ) : ℝ) : UnitAddCircle) = _
  rw [AddCircle.coe_add]
  have h : (((m i:ℝ):ℝ):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mpr ⟨m i,by simp [zsmul_eq_mul]⟩
  simp [h,toCell]

/-- The number of electrons near `p`, weighted with the smearing function. -/
def smearWindowCount (S : Lattice) (η : NeutralSmear) {n : ℕ} (p : Cell) (x : SectorConfig n) : ℝ :=
  ∑ i, periodizedSmear S η.profile (p-(x i).1)

/-- The `3/2` moment of the long-range force on the electrons near a point is bounded by the
fourth moment of the smooth count and the mean field energy. -/
theorem StateMixture.restoredForce_local_moment (B : StateMixture M β l hl) (η : NeutralSmear)
    {a : ℝ} (hη : GreenSmear a η.profile) (p : Fin 3 → ℝ) :
    let S := Λ.supercell l hl
    let w := periodizedSmear S η.profile
    let count := smearWindowCount (n:=N) S η (toCell p)
    let O := closedBall (0:Phys) (2*a)
    let E := fun x => CubePartition.fieldEnergy O (fullSmearChart B.toGibbsCell η x p)
    let c := Real.sqrt (∫ r, ‖η.profile r‖^2)
    (∫ x, ∑ i, w (toCell p-(x i).1)*‖B.restoredForce η i x‖^(3/2:ℝ) ∂B.configurationLaw) ≤
      c^(3/2:ℝ) * ((∫ x, count x^4 ∂B.configurationLaw)^(1/4:ℝ) *
        (∫ x, E x ∂B.configurationLaw)^(3/4:ℝ)) := by
  intro S w count O E c
  let e x := Real.sqrt (E x)
  have hO : IsCompact O := isCompact_closedBall _ _
  have e0 (x) : 0 ≤ E x := integral_nonneg fun _ => sq_nonneg _
  have ecap x : e x ^ 2 = E x := Real.sq_sqrt (e0 x)
  have w0 := window_nonneg S η
  have cw : Continuous w := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have cp (i : Fin N) : Continuous (fun x : SectorConfig N => toCell p - (x i).1) := by fun_prop
  have ct : Continuous count := continuous_finsetSum _ (fun i _ => cw.comp (cp i))
  have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  have cc : Continuous (fun y => toCell (p+toCoord S y)) :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add red)
  have cE : Continuous E := by
    let t (x : SectorConfig N) (r : Phys) := ‖neutralField S B.green η (chargeList M hl x) (toCell (p+toCoord S r))‖^2
    have f : Continuous t.uncurry := ((B.continuous_configurationField η).comp
      ((cc.comp continuous_snd).prodMk continuous_fst)).norm.pow 2
    exact (continuous_parametric_integral_of_continuous (f:=t) f hO).congr fun x => (fullSmearChart_energy B.toGibbsCell η x p O).symm
  have moment := ForceBalance.count_field_moment B.configurationLaw
    (show ∀ᵐ x ∂B.configurationLaw, 0 ≤ count x from ae_of_all _ fun x => Finset.sum_nonneg fun _ _ => w0 _)
    (show ∀ x, 0 ≤ e x from fun _ => Real.sqrt_nonneg _)
    (ct.memLp_of_hasCompactSupport (.of_compactSpace _))
    (cE.sqrt.memLp_of_hasCompactSupport (.of_compactSpace _))
  have hsupport : tsupport η.profile ⊆ closedBall (0:Phys) a :=
    closure_minimal (hη.support_ball.trans ball_subset_closedBall) isClosed_closedBall
  have per (x : SectorConfig N) (i : Fin N) :
      w (toCell p-(x i).1) * ‖B.restoredForce η i x‖^(3/2:ℝ) ≤
        w (toCell p-(x i).1) * (c*e x)^(3/2:ℝ) := by
    by_cases z : w (toCell p-(x i).1) = 0
    · simp [z]
    obtain ⟨u,hu,rep⟩ := window_support S η _ z
    have gu : ‖u‖ ≤ a := mem_closedBall_zero_iff.mp (hsupport (subset_tsupport _ hu))
    have chart : (x i).1 = toCell (p+toCoord S (-u)) := by
      have hn : toCoord S (-u) = -toCoord S u := Matrix.mulVec_neg _ _
      have hcell : toCell (p+toCoord S (-u)) = toCell p - toCell (toCoord S u) := by
        rw [hn]
        funext j
        change ((p j + -(toCoord S u j):ℝ):UnitAddCircle) = _
        simp [toCell,sub_eq_add_neg]
      rw [hcell,rep,sub_sub_cancel]
    apply mul_le_mul_of_nonneg_left _ (w0 _)
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
    apply B.restoredForce_patch_bound η i x p (-u) hO _ chart
    intro r hr
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖-u-r‖ ≤ ‖-u‖+‖r‖ := norm_sub_le _ _
      _ ≤ 2*a := by rw [norm_neg]; linarith [mem_closedBall_zero_iff.mp (hsupport hr)]
  have point (x) := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per x i)
  have cq i : Continuous (fun x => w (toCell p-(x i).1) * ‖B.restoredForce η i x‖^(3/2:ℝ)) :=
    (cw.comp (cp i)).mul
      ((B.continuous_restoredFieldMark η i).norm.rpow_const fun _ => Or.inr (by norm_num))
  have int := integral_mono (μ:=B.configurationLaw)
    ((continuous_finsetSum _ fun i _ => cq i).integrable_of_hasCompactSupport (.of_compactSpace _))
    (moment.1.const_mul (c^(3/2:ℝ))) (fun x => (point x).trans_eq (by
      rw [← Finset.sum_mul,Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
      change count x * _ = _
      ring))
  rw [integral_const_mul] at int
  apply int.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  simpa only [ecap] using moment.2

end ThermalCrystals.Interacting
