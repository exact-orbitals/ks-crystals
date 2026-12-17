import ThermalCrystals.Ground.TransportChart

/-!
# Local neutrality: Gauss' law against a cutoff (configuration level)

For a supercell lattice `S`, a periodic Green function `G`, a smear `η` and a signed charge list
`X`, the chart potential `φ = smearChart S G η X (toCoord S c)` is smooth, its gradient is minus
the library field (`smeared_chart_gradient`) and its Laplacian is `-4π` times the smeared charge
with the constant background removed (`smearedPoisson_centered`). A cutoff `ψ : Phys → ℝ` is a
function of the displacement from the centre `c`, as the set `O` of `fieldBudget`.

* `gauss_cutoff_identity`, `gauss_cutoff`: integration by parts on `ℝ³` and Cauchy–Schwarz bound
  the cutoff-weighted smeared charge by `(4π)⁻¹ ‖∇ψ‖₂` times the square root of the chart field
  energy on any bounded set that contains the support of `∇ψ`.
* `smear_cutoff_point`, `smear_cutoff_list`: when the support ball of `ψ`, enlarged by the smear
  radius, fits in the chart, replacing a smeared unit charge by a point charge changes its
  cutoff weight by at most the smear radius times a Lipschitz constant of `ψ`, and only for
  charges within the enlarged ball.
* `cutoffCharge_gauss`, `cutoffCharge_gauss_ball`: the resulting bound for the cutoff-weighted
  point charge `cutoffCharge` of an arbitrary signed charge list.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff Laplacian InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

/-! ## Definitions -/

/-- The cutoff-weighted point charge `∑ q ψ(y - c)` of a signed charge list, where `y` is the
representative of the charge position in the chart centred at `c`. The cutoff `ψ` is a function
of the displacement from `c`. -/
def cutoffCharge (S : Lattice) (c : Phys) (ψ : Phys → ℝ) (X : List (ℝ × Cell)) : ℝ :=
  (X.map fun q => q.1 * ψ (chartPoint S c q.2 - c)).sum

/-- The number of charges of a list in the projected closed ball of radius `R` about `c`, each
weighted by the absolute value of its charge. -/
def chargeCount (S : Lattice) (c : Phys) (R : ℝ) (X : List (ℝ × Cell)) : ℝ :=
  (X.map fun q => |q.1| * (radialCoreBall S c R).indicator (fun _ => (1 : ℝ)) q.2).sum

/-- The cutoff-weighted point charge is additive under concatenation. -/
theorem cutoffCharge_append (S : Lattice) (c : Phys) (ψ : Phys → ℝ) (X Y : List (ℝ × Cell)) :
    cutoffCharge S c ψ (X ++ Y) = cutoffCharge S c ψ X + cutoffCharge S c ψ Y := by
  simp [cutoffCharge]

/-- The weighted count is additive under concatenation. -/
theorem chargeCount_append (S : Lattice) (c : Phys) (R : ℝ) (X Y : List (ℝ × Cell)) :
    chargeCount S c R (X ++ Y) = chargeCount S c R X + chargeCount S c R Y := by
  simp [chargeCount]

theorem chargeCount_nonneg (S : Lattice) (c : Phys) (R : ℝ) (X : List (ℝ × Cell)) :
    0 ≤ chargeCount S c R X := by
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- For the electrons of a configuration the cutoff-weighted point charge is minus the sum of
the cutoff over the chart representatives of the electrons. -/
theorem cutoffCharge_electronCharges {n : ℕ} (S : Lattice) (c : Phys) (ψ : Phys → ℝ)
    (x : Fin n → Cell × Fin 2) :
    cutoffCharge S c ψ (electronCharges x) = -∑ i, ψ (chartPoint S c (x i).1 - c) := by
  simp [cutoffCharge, electronCharges, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- For the electrons of a configuration the weighted count is the library count of the
projected ball. -/
theorem chargeCount_electronCharges {n : ℕ} (S : Lattice) (c : Phys) (R : ℝ)
    (x : Fin n → Cell × Fin 2) :
    chargeCount S c R (electronCharges x) = taggedCount (radialCoreBall S c R) x := by
  classical
  simp [chargeCount, electronCharges, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]

/-! ## Chart helpers -/

private theorem toCoord_add_neu (S : Lattice) (x y : Phys) :
    toCoord S (x + y) = toCoord S x + toCoord S y :=
  Matrix.mulVec_add _ _ _

private theorem toCoord_sub_neu (S : Lattice) (x y : Phys) :
    toCoord S (x - y) = toCoord S x - toCoord S y :=
  Matrix.mulVec_sub _ _ _

private theorem continuous_cellPoint (S : Lattice) : Continuous (cellPoint S) := by
  have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  exact (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
    red

private theorem cellPoint_sub_neu (S : Lattice) (x y : Phys) :
    cellPoint S (x - y) = cellPoint S x - cellPoint S y := by
  have h := cellPoint_add S (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The chart of the smeared potential centred at `c` is the potential at the projected point. -/
private theorem smearChart_apply (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (c v : Phys) :
    smearChart S G η X (toCoord S c) v = smearedPotential S G η X (cellPoint S (c + v)) := by
  unfold smearChart cellPoint
  rw [toCoord_add_neu]

/-! ## Gauss' law against a cutoff -/

private theorem laplacian_comp_add_left (f : Phys → ℝ) (c v : Phys) :
    Δ (fun z => f (c + z)) v = Δ f (c + v) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_add_left]

/-- The mean of the smeared charge over the torus is the total charge per volume. -/
private theorem smearedCharge_mean (S : Lattice) (η : NeutralSmear) (X : List (ℝ × Cell)) :
    (∫ θ, smearedCharge S η X θ ∂μcell) = (X.map Prod.fst).sum / S.vol := by
  have h := smearedCharge_integral S η X
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le, smul_eq_mul] at h
  rw [eq_div_iff (vol_pos S).ne', mul_comm]
  exact h

/-- **Poisson's equation in the chart.** The Laplacian of the chart potential is `-4π` times the
smeared charge at the projected point with the constant background removed. -/
private theorem smearChart_laplacian (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (c v : Phys) :
    Δ (smearChart S G η X (toCoord S c)) v =
      -(4 * Real.pi * (smearedCharge S η X (cellPoint S (c + v)) -
        (X.map Prod.fst).sum / S.vol)) := by
  have hfun : smearChart S G η X (toCoord S c) =
      fun z => S.lift (smearedPotential S G η X) (c + z) := by
    funext z
    exact smearChart_apply S G η X c z
  rw [hfun, laplacian_comp_add_left]
  have hp := smearedPoisson_centered hG η X (c + v)
  rw [smearedCharge_mean] at hp
  have hl : S.lift (smearedCharge S η X) (c + v) = smearedCharge S η X (cellPoint S (c + v)) :=
    rfl
  rw [hl] at hp
  linarith

/-- Green's first identity for a compactly supported `C¹` function against a smooth one. -/
private theorem integral_mul_laplacian {ψ φ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hφ : ContDiff ℝ ∞ φ) :
    ∫ v, ψ v * Δ φ v = -∫ v, ⟪gradient ψ v, gradient φ v⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let g := fun (i : Fin 3) (y : Phys) => fderiv ℝ φ y (e i)
  have hg (i : Fin 3) : ContDiff ℝ ∞ (g i) := CoulombSystems.LocalH1.contDiff_dir hφ (e i)
  have hdψ (i : Fin 3) : Continuous fun x => fderiv ℝ ψ x (e i) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg (i : Fin 3) : Continuous fun x => fderiv ℝ (g i) x (e i) :=
    ((hg i).continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 (i : Fin 3) : Integrable (fun x => fderiv ℝ ψ x (e i) * g i x) volume :=
    ((hdψ i).mul (hg i).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (e i)).mul_right
  have i2 (i : Fin 3) : Integrable (fun x => ψ x * fderiv ℝ (g i) x (e i)) volume :=
    (hψ.continuous.mul (hdg i)).integrable_of_hasCompactSupport hc.mul_right
  have i3 (i : Fin 3) : Integrable (fun x => ψ x * g i x) volume :=
    (hψ.continuous.mul (hg i).continuous).integrable_of_hasCompactSupport hc.mul_right
  have parts (i : Fin 3) :
      ∫ x, ψ x * fderiv ℝ (g i) x (e i) = -∫ x, fderiv ℝ ψ x (e i) * g i x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 i) (i2 i) (i3 i)
      (fun x _ => (hψ.differentiable (by simp)) x)
      (fun x _ => ((hg i).differentiable (by simp)) x)
  simp_rw [CoulombSystems.LocalH1.laplacian_eq_sum_dir (hφ.of_le (by simp)),
    CoulombSystems.LocalH1.inner_gradient_eq_sum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => i2 i), integral_finsetSum _ (fun i _ => i1 i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => parts i

/-- **Gauss' law against a cutoff, identity form.** For a compactly supported `C¹` cutoff `ψ` of
the displacement from `c`, `4π` times the cutoff-weighted smeared charge, with the constant
background `Q/|Ω|` removed, is the pairing of `∇ψ` with the gradient of the chart potential.
No relation between the support of `ψ` and the supercell is needed. -/
theorem gauss_cutoff_identity (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (c : Phys) {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    4 * Real.pi * ∫ v, ψ v * (smearedCharge S η X (cellPoint S (c + v)) -
        (X.map Prod.fst).sum / S.vol) =
      ∫ v, ⟪gradient ψ v, gradient (smearChart S G η X (toCoord S c)) v⟫_ℝ := by
  have h := integral_mul_laplacian hψ hc (smearChart_contDiff S hG η X (toCoord S c))
  simp_rw [smearChart_laplacian S hG η X c] at h
  rw [← integral_const_mul, ← neg_inj, ← h, ← integral_neg]
  congr 1
  funext v
  ring

/-- **Gauss' law against a cutoff.** The cutoff-weighted smeared charge of a signed charge list,
with the constant background removed, is at most `(4π)⁻¹ ‖∇ψ‖₂` times the square root of the
chart field energy on `O`, for every bounded set `O` of displacements outside which `∇ψ`
vanishes. -/
theorem gauss_cutoff (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (c : Phys) {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) {O : Set Phys} (hOb : Bornology.IsBounded O)
    (hgrad : ∀ v, v ∉ O → gradient ψ v = 0) :
    |∫ v, ψ v * (smearedCharge S η X (cellPoint S (c + v)) - (X.map Prod.fst).sum / S.vol)| ≤
      (4 * Real.pi)⁻¹ * Real.sqrt (∫ v, ‖gradient ψ v‖ ^ 2) *
        Real.sqrt (WardShell.fieldEnergy O (smearChart S G η X (toCoord S c))) := by
  set φ := smearChart S G η X (toCoord S c) with hφdef
  have hφ : ContDiff ℝ ∞ φ := smearChart_contDiff S hG η X _
  have hid := gauss_cutoff_identity S hG η X c hψ hc
  rw [← hφdef] at hid
  have hgψ : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  have hgφ : Continuous (gradient φ) := CoulombSystems.LocalH1.continuous_gradient hφ
  have hcg : HasCompactSupport (gradient ψ) := CoulombSystems.LocalH1.hasCompactSupport_gradient hc
  have hrestrict : ∫ v, ⟪gradient ψ v, gradient φ v⟫_ℝ =
      ∫ v in O, ⟪gradient ψ v, gradient φ v⟫_ℝ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
      rw [hgrad v hv, inner_zero_left]).symm
  obtain ⟨r, hr⟩ := hOb.subset_closedBall (0 : Phys)
  have mψ : MemLp (fun v => ‖gradient ψ v‖) (ENNReal.ofReal 2) (volume.restrict O) := by
    simpa using ((hgψ.memLp_of_hasCompactSupport hcg (p := 2)).restrict O).norm
  have mφ : MemLp (fun v => ‖gradient φ v‖) (ENNReal.ofReal 2) (volume.restrict O) := by
    have hball : MemLp (gradient φ) 2 (volume.restrict (closedBall (0 : Phys) r)) :=
      (memLp_two_iff_integrable_sq_norm hgφ.aestronglyMeasurable).mpr
        ((hgφ.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    simpa using (hball.mono_measure (Measure.restrict_mono hr le_rfl)).norm
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := volume.restrict O) (ae_of_all _ fun v => norm_nonneg (gradient ψ v))
    (ae_of_all _ fun v => norm_nonneg (gradient φ v)) mψ mφ
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at holder
  have iprod : Integrable (fun v => ‖gradient ψ v‖ * ‖gradient φ v‖) volume :=
    (hgψ.norm.mul hgφ.norm).integrable_of_hasCompactSupport hcg.norm.mul_right
  have isq : Integrable (fun v => ‖gradient ψ v‖ ^ 2) volume :=
    (hgψ.norm.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using hcg.norm.mul_right (f' := fun v => ‖gradient ψ v‖))
  have hcs : |∫ v in O, ⟪gradient ψ v, gradient φ v⟫_ℝ| ≤
      ∫ v in O, ‖gradient ψ v‖ * ‖gradient φ v‖ := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun v => abs_nonneg _) iprod.integrableOn (ae_of_all _ fun v => ?_))
    exact abs_real_inner_le_norm _ _
  have hsq : Real.sqrt (∫ v in O, ‖gradient ψ v‖ ^ 2) ≤ Real.sqrt (∫ v, ‖gradient ψ v‖ ^ 2) :=
    Real.sqrt_le_sqrt (setIntegral_le_integral isq (ae_of_all _ fun v => sq_nonneg _))
  have hpi : 0 < 4 * Real.pi := by positivity
  have hval : (∫ v, ψ v * (smearedCharge S η X (cellPoint S (c + v)) -
      (X.map Prod.fst).sum / S.vol)) =
        (4 * Real.pi)⁻¹ * ∫ v in O, ⟪gradient ψ v, gradient φ v⟫_ℝ := by
    rw [← hrestrict, ← hid, ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]
  rw [hval, abs_mul, abs_of_pos (inv_pos.mpr hpi), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hpi).le
  calc |∫ v in O, ⟪gradient ψ v, gradient φ v⟫_ℝ|
      ≤ ∫ v in O, ‖gradient ψ v‖ * ‖gradient φ v‖ := hcs
    _ ≤ Real.sqrt (∫ v in O, ‖gradient ψ v‖ ^ 2) * Real.sqrt (∫ v in O, ‖gradient φ v‖ ^ 2) :=
      holder
    _ ≤ Real.sqrt (∫ v, ‖gradient ψ v‖ ^ 2) * Real.sqrt (WardShell.fieldEnergy O φ) :=
      mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)

/-! ## Smeared against point charges -/

/-- A Lipschitz bound in the form used for cutoffs has a nonnegative constant. -/
theorem cutoffLipschitz_nonneg {ψ : Phys → ℝ} {K : ℝ}
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) : 0 ≤ K := by
  have h := hK (EuclideanSpace.single 0 1) 0
  have hn : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Phys)‖ = 1 := by simp
  rw [sub_zero, hn, mul_one] at h
  exact (abs_nonneg _).trans h

private theorem lipschitzWith_of_bound {ψ : Phys → ℝ} {K : ℝ}
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) :
    LipschitzWith ⟨K, cutoffLipschitz_nonneg hK⟩ ψ :=
  LipschitzWith.of_dist_le_mul fun u v => by
    rw [Real.dist_eq, dist_eq_norm]
    exact hK u v

/-- A function that vanishes outside a closed ball about the origin has compact support. -/
theorem cutoffSupport_compact {ψ : Phys → ℝ} {R : ℝ}
    (hsupp : ∀ v, R < ‖v‖ → ψ v = 0) : HasCompactSupport ψ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun v hv => by
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    exact hv (hsupp v (not_le.mp h))

private theorem integrable_cutoff_cell (S : Lattice) (c : Phys) {ψ : Phys → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) {f : Cell → ℝ} (hf : Continuous f) :
    Integrable (fun v => ψ v * f (cellPoint S (c + v))) volume :=
  (hψ.mul (hf.comp ((continuous_cellPoint S).comp
    (continuous_const.add continuous_id)))).integrable_of_hasCompactSupport hc.mul_right

private theorem continuous_periodizedSmear_sub (S : Lattice) (η : NeutralSmear) (θ : Cell) :
    Continuous fun ϑ : Cell => periodizedSmear S η.profile (ϑ - θ) :=
  (continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)).comp
    (continuous_id.sub continuous_const)

/-- In a chart that fits the support ball enlarged by the smear radius, only one lattice
translate of the smear about a charge meets the support ball: the one about the chart
representative of the charge. -/
private theorem periodizedSmear_chart (S : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) {ρ R : ℝ} (hfit : ChartFits S ρ) (hR : R + a ≤ 2 * ρ)
    (c : Phys) (θ : Cell) {v : Phys} (hv : ‖v‖ ≤ R) :
    periodizedSmear S η.profile (cellPoint S (c + v) - θ) =
      η.profile (v - (chartPoint S c θ - c)) := by
  set z := chartPoint S c θ - c with hz
  have hθ : θ = cellPoint S (c + z) := by
    rw [hz, add_sub_cancel, cellPoint_chartPoint]
  have hdiff : cellPoint S (c + v) - θ = toCell (toCoord S (v - z)) := by
    rw [hθ, ← cellPoint_sub_neu, add_sub_add_left_eq_sub]
    rfl
  have hper : periodizedSmear S η.profile (toCell (toCoord S (v - z))) =
      ∑' m : Fin 3 → ℤ, η.profile (fromCoord S (toCoord S (v - z) + fun i => (m i : ℝ))) :=
    periodizedSmear_toCell S η.profile _
  rw [hdiff, hper, tsum_eq_single (0 : Fin 3 → ℤ)]
  · have hzero : (toCoord S (v - z) + fun i => (((0 : Fin 3 → ℤ) i : ℤ) : ℝ)) =
        toCoord S (v - z) := by
      funext i
      simp
    rw [hzero, fromCoord_toCoord]
  · intro m hm
    by_contra hne
    set w := fromCoord S (toCoord S (v - z) + fun i => (m i : ℝ)) with hw
    have hin : w ∈ ball (0 : Phys) a := hη.support_ball hne
    rw [mem_ball, dist_zero_right] at hin
    have hu : ‖v - w‖ ≤ 2 * ρ := by
      have := norm_sub_le v w
      linarith
    have hcoord (d : Fin 3) : toCoord S (v - w) d = toCoord S z d - (m d : ℝ) := by
      rw [toCoord_sub_neu, hw, toCoord_fromCoord, toCoord_sub_neu]
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    have hreg := (mem_chartRegion_iff S c (chartPoint S c θ)).mp
      (chartPoint_mem_chartRegion S c θ)
    apply hm
    funext d
    have h1 := chartFits_abs_lt_half hfit hu d
    rw [hcoord d, abs_lt] at h1
    have h2 : toCoord S z d ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) := hreg d
    have hlt : (m d : ℝ) < 1 := by linarith [h2.2]
    have hgt : (-1 : ℝ) < m d := by linarith [h2.1]
    have hlt' : m d < 1 := by exact_mod_cast hlt
    have hgt' : -1 < m d := by exact_mod_cast hgt
    change m d = 0
    omega

/-- **Smeared against a point charge.** Let `ψ` be `K`-Lipschitz and vanish outside the closed
ball of radius `R`, and let the ball of radius `R + a` fit in the chart (`R + a ≤ 2ρ` with
`ChartFits S ρ`), where `a` is the smear radius. Then the cutoff weight of the smeared unit
charge at `θ` differs from the value of `ψ` at the chart representative of `θ` by at most
`a K`, and not at all unless `θ` is in the projected ball of radius `R + a`. -/
theorem smear_cutoff_point (S : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) {ρ R K : ℝ} (hfit : ChartFits S ρ) (hR : R + a ≤ 2 * ρ)
    (c : Phys) {ψ : Phys → ℝ} (hsupp : ∀ v, R < ‖v‖ → ψ v = 0)
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) (θ : Cell) :
    |(∫ v, ψ v * periodizedSmear S η.profile (cellPoint S (c + v) - θ)) -
        ψ (chartPoint S c θ - c)| ≤
      a * K * (radialCoreBall S c (R + a)).indicator (fun _ => (1 : ℝ)) θ := by
  have hK0 := cutoffLipschitz_nonneg hK
  have hψc : Continuous ψ := (lipschitzWith_of_bound hK).continuous
  set z := chartPoint S c θ - c with hz
  have hpt (v : Phys) : ψ v * periodizedSmear S η.profile (cellPoint S (c + v) - θ) =
      ψ v * η.profile (v - z) := by
    by_cases hv : ‖v‖ ≤ R
    · rw [periodizedSmear_chart S η hη hfit hR c θ hv]
    · rw [hsupp v (not_le.mp hv), zero_mul, zero_mul]
  simp_rw [hpt]
  have hηc : Continuous fun v : Phys => η.profile (v - z) :=
    η.smooth.continuous.comp (continuous_id.sub continuous_const)
  have hηi : Integrable (fun v : Phys => η.profile (v - z)) volume :=
    hη.integrable.comp_sub_right z
  have hmass : ∫ v, η.profile (v - z) = 1 := by
    rw [integral_sub_right_eq_self (fun v => η.profile v) z]
    exact η.mass
  by_cases hfar : R + a < ‖z‖
  · have hz0 : ψ z = 0 := hsupp z (by linarith [hη.radius_pos])
    have hzero (v : Phys) : ψ v * η.profile (v - z) = 0 := by
      by_cases hv : ‖v‖ ≤ R
      · have h0 : η.profile (v - z) = 0 := by
          by_contra hne
          have hin := hη.support_ball hne
          rw [mem_ball, dist_zero_right] at hin
          have := norm_sub_norm_le z v
          rw [norm_sub_rev z v] at this
          linarith
        rw [h0, mul_zero]
      · rw [hsupp v (not_le.mp hv), zero_mul]
    simp_rw [hzero, integral_zero, hz0, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hη.radius_pos.le hK0)
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  · have hmem : θ ∈ radialCoreBall S c (R + a) := by
      refine ⟨chartPoint S c θ, ?_, cellPoint_chartPoint S c θ⟩
      rw [mem_closedBall, dist_eq_norm]
      exact not_lt.mp hfar
    have hprod : Integrable (fun v => ψ v * η.profile (v - z)) volume :=
      (hψc.mul hηc).integrable_of_hasCompactSupport (cutoffSupport_compact hsupp).mul_right
    have hsub : (∫ v, ψ v * η.profile (v - z)) - ψ z =
        ∫ v, (ψ v - ψ z) * η.profile (v - z) := by
      have e : (fun v => (ψ v - ψ z) * η.profile (v - z)) =
          fun v => ψ v * η.profile (v - z) - ψ z * η.profile (v - z) := by
        funext v
        ring
      rw [e, integral_sub hprod (hηi.const_mul _), integral_const_mul, hmass, mul_one]
    have hbound (v : Phys) : ‖(ψ v - ψ z) * η.profile (v - z)‖ ≤ a * K * η.profile (v - z) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (η.nonneg _)]
      by_cases hne : η.profile (v - z) = 0
      · rw [hne, mul_zero, mul_zero]
      · have hin := hη.support_ball hne
        rw [mem_ball, dist_zero_right] at hin
        refine mul_le_mul_of_nonneg_right ?_ (η.nonneg _)
        calc |ψ v - ψ z| ≤ K * ‖v - z‖ := hK v z
          _ ≤ K * a := mul_le_mul_of_nonneg_left hin.le hK0
          _ = a * K := mul_comm _ _
    rw [indicator_of_mem hmem, mul_one, hsub]
    calc |∫ v, (ψ v - ψ z) * η.profile (v - z)|
        = ‖∫ v, (ψ v - ψ z) * η.profile (v - z)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ v, a * K * η.profile (v - z) :=
        norm_integral_le_of_norm_le (hηi.const_mul _) (ae_of_all _ hbound)
      _ = a * K := by rw [integral_const_mul, hmass, mul_one]

/-- **Smeared against point charges, for a list.** Under the hypotheses of
`smear_cutoff_point`, the cutoff-weighted smeared charge of a signed charge list differs from
its cutoff-weighted point charge by at most `a K` times the weighted number of charges in the
projected ball of radius `R + a`. -/
theorem smear_cutoff_list (S : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) {ρ R K : ℝ} (hfit : ChartFits S ρ) (hR : R + a ≤ 2 * ρ)
    (c : Phys) {ψ : Phys → ℝ} (hsupp : ∀ v, R < ‖v‖ → ψ v = 0)
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) (X : List (ℝ × Cell)) :
    |(∫ v, ψ v * smearedCharge S η X (cellPoint S (c + v))) - cutoffCharge S c ψ X| ≤
      a * K * chargeCount S c (R + a) X := by
  have hψc : Continuous ψ := (lipschitzWith_of_bound hK).continuous
  have hc := cutoffSupport_compact hsupp
  induction X with
  | nil => simp [smearedCharge, cutoffCharge, chargeCount]
  | cons q X ih =>
    have hsplit : (∫ v, ψ v * smearedCharge S η (q :: X) (cellPoint S (c + v))) =
        q.1 * (∫ v, ψ v * periodizedSmear S η.profile (cellPoint S (c + v) - q.2)) +
          ∫ v, ψ v * smearedCharge S η X (cellPoint S (c + v)) := by
      rw [← integral_const_mul, ← integral_add
        ((integrable_cutoff_cell S c hψc hc (continuous_periodizedSmear_sub S η q.2)).const_mul _)
        (integrable_cutoff_cell S c hψc hc
          (continuous_of_isSmoothCell (smearedCharge_smooth S η X)))]
      congr 1
      funext v
      change ψ v * (q.1 * periodizedSmear S η.profile (cellPoint S (c + v) - q.2) +
        smearedCharge S η X (cellPoint S (c + v))) = _
      ring
    have hpoint := smear_cutoff_point S η hη hfit hR c hsupp hK q.2
    have hcut : cutoffCharge S c ψ (q :: X) =
        q.1 * ψ (chartPoint S c q.2 - c) + cutoffCharge S c ψ X := rfl
    have hcount : chargeCount S c (R + a) (q :: X) =
        |q.1| * (radialCoreBall S c (R + a)).indicator (fun _ => (1 : ℝ)) q.2 +
          chargeCount S c (R + a) X := rfl
    rw [hsplit, hcut, hcount, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, mul_add]
    refine add_le_add ?_ ih
    calc |q.1| * |(∫ v, ψ v * periodizedSmear S η.profile (cellPoint S (c + v) - q.2)) -
          ψ (chartPoint S c q.2 - c)|
        ≤ |q.1| * (a * K * (radialCoreBall S c (R + a)).indicator (fun _ => (1 : ℝ)) q.2) :=
          mul_le_mul_of_nonneg_left hpoint (abs_nonneg _)
      _ = _ := by ring

/-! ## The configuration form -/

/-- **Configuration form of local neutrality (C3).** For every signed charge list `X`, the
cutoff-weighted point charge differs from the cutoff integral of the uniform background
`Q/|Ω|` by at most the Gauss term, `(4π)⁻¹ ‖∇ψ‖₂` times the square root of the chart field
energy on `O`, plus `a K` times the weighted number of charges in the projected ball of radius
`R + a`. Here `ψ` is `C¹`, `K`-Lipschitz and vanishes outside the closed ball of radius `R`,
the ball of radius `R + a` fits in the chart, and `O` is any bounded set outside which `∇ψ`
vanishes. For a neutral list the background term is zero. -/
theorem cutoffCharge_gauss (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) {ρ R K : ℝ}
    (hfit : ChartFits S ρ) (hR : R + a ≤ 2 * ρ) (X : List (ℝ × Cell)) (c : Phys)
    {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : ∀ v, R < ‖v‖ → ψ v = 0)
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) {O : Set Phys} (hOb : Bornology.IsBounded O)
    (hgrad : ∀ v, v ∉ O → gradient ψ v = 0) :
    |cutoffCharge S c ψ X - (X.map Prod.fst).sum / S.vol * ∫ v, ψ v| ≤
      (4 * Real.pi)⁻¹ * Real.sqrt (∫ v, ‖gradient ψ v‖ ^ 2) *
          Real.sqrt (WardShell.fieldEnergy O (smearChart S G η X (toCoord S c))) +
        a * K * chargeCount S c (R + a) X := by
  have hc := cutoffSupport_compact hsupp
  have hgauss := gauss_cutoff S hG η X c hψ hc hOb hgrad
  have hlist := smear_cutoff_list S η hη hfit hR c hsupp hK X
  have hsplit : (∫ v, ψ v * (smearedCharge S η X (cellPoint S (c + v)) -
        (X.map Prod.fst).sum / S.vol)) =
      (∫ v, ψ v * smearedCharge S η X (cellPoint S (c + v))) -
        (X.map Prod.fst).sum / S.vol * ∫ v, ψ v := by
    rw [← integral_const_mul, ← integral_sub
      (integrable_cutoff_cell S c hψ.continuous hc
        (continuous_of_isSmoothCell (smearedCharge_smooth S η X)))
      ((hψ.continuous.integrable_of_hasCompactSupport hc).const_mul _)]
    congr 1
    funext v
    ring
  rw [hsplit] at hgauss
  have e : cutoffCharge S c ψ X - (X.map Prod.fst).sum / S.vol * ∫ v, ψ v =
      ((∫ v, ψ v * smearedCharge S η X (cellPoint S (c + v))) -
          (X.map Prod.fst).sum / S.vol * ∫ v, ψ v) -
        ((∫ v, ψ v * smearedCharge S η X (cellPoint S (c + v))) - cutoffCharge S c ψ X) := by
    ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add hgauss hlist)

/-- The gradient of a Lipschitz function is bounded by the Lipschitz constant. -/
private theorem norm_gradient_le {ψ : Phys → ℝ} {K : ℝ}
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) (v : Phys) : ‖gradient ψ v‖ ≤ K := by
  have h := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_of_bound hK) (x₀ := v)
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact h

/-- The gradient vanishes where the function vanishes on a neighbourhood. -/
private theorem gradient_eq_zero_of_far {ψ : Phys → ℝ} {R : ℝ}
    (hsupp : ∀ v, R < ‖v‖ → ψ v = 0) {v : Phys} (hv : v ∉ closedBall (0 : Phys) R) :
    gradient ψ v = 0 := by
  have hv' : R < ‖v‖ := by
    rw [mem_closedBall, dist_zero_right] at hv
    exact not_le.mp hv
  have hopen : IsOpen {u : Phys | R < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have hev : ψ =ᶠ[nhds v] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hv') fun u hu => hsupp u hu
  rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]

private theorem gradient_sq_integral_le {ψ : Phys → ℝ} {R K : ℝ}
    (hsupp : ∀ v, R < ‖v‖ → ψ v = 0) (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) :
    ∫ v, ‖gradient ψ v‖ ^ 2 ≤ K ^ 2 * volume.real (closedBall (0 : Phys) R) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : Phys) R)
    fun v hv => by rw [gradient_eq_zero_of_far hsupp hv, norm_zero, zero_pow two_ne_zero]]
  calc ∫ v in closedBall (0 : Phys) R, ‖gradient ψ v‖ ^ 2
      ≤ ∫ _v in closedBall (0 : Phys) R, K ^ 2 :=
        integral_mono_of_nonneg (ae_of_all _ fun v => sq_nonneg _)
          (integrableOn_const measure_closedBall_lt_top.ne)
          (ae_of_all _ fun v => pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_le hK v) 2)
    _ = K ^ 2 * volume.real (closedBall (0 : Phys) R) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Configuration form on the support ball.** The bound of `cutoffCharge_gauss` with
`O = closedBall 0 R` and `‖∇ψ‖₂ ≤ K |B_R|^{1/2}`: everything is a multiple of the Lipschitz
constant `K` of the cutoff. -/
theorem cutoffCharge_gauss_ball (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) {ρ R K : ℝ}
    (hfit : ChartFits S ρ) (hR : R + a ≤ 2 * ρ) (X : List (ℝ × Cell)) (c : Phys)
    {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : ∀ v, R < ‖v‖ → ψ v = 0)
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) :
    |cutoffCharge S c ψ X - (X.map Prod.fst).sum / S.vol * ∫ v, ψ v| ≤
      K * ((4 * Real.pi)⁻¹ * Real.sqrt (volume.real (closedBall (0 : Phys) R) *
          WardShell.fieldEnergy (closedBall 0 R) (smearChart S G η X (toCoord S c))) +
        a * chargeCount S c (R + a) X) := by
  have hK0 := cutoffLipschitz_nonneg hK
  have h := cutoffCharge_gauss S hG η hη hfit hR X c hψ hsupp hK
    (isBounded_closedBall (x := (0 : Phys)) (r := R))
    (fun v hv => gradient_eq_zero_of_far hsupp hv)
  have hV : 0 ≤ volume.real (closedBall (0 : Phys) R) := measureReal_nonneg
  have hsq : Real.sqrt (∫ v, ‖gradient ψ v‖ ^ 2) ≤
      K * Real.sqrt (volume.real (closedBall (0 : Phys) R)) := by
    calc Real.sqrt (∫ v, ‖gradient ψ v‖ ^ 2)
        ≤ Real.sqrt (K ^ 2 * volume.real (closedBall (0 : Phys) R)) :=
          Real.sqrt_le_sqrt (gradient_sq_integral_le hsupp hK)
      _ = K * Real.sqrt (volume.real (closedBall (0 : Phys) R)) := by
          rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK0]
  have hpi : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
  refine h.trans ?_
  rw [Real.sqrt_mul hV, mul_add]
  refine add_le_add ?_ (le_of_eq (by ring))
  calc (4 * Real.pi)⁻¹ * Real.sqrt (∫ v, ‖gradient ψ v‖ ^ 2) *
        Real.sqrt (WardShell.fieldEnergy (closedBall 0 R) (smearChart S G η X (toCoord S c)))
      ≤ (4 * Real.pi)⁻¹ * (K * Real.sqrt (volume.real (closedBall (0 : Phys) R))) *
        Real.sqrt (WardShell.fieldEnergy (closedBall 0 R)
          (smearChart S G η X (toCoord S c))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hpi) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Transport

end ThermalCrystals.Ground
