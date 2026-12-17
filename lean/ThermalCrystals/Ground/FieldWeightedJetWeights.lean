import ThermalCrystals.Ground.FieldWeightedJetUniqueTag
import ThermalCrystals.Ground.GroundLocalBudgetCover
import ThermalCrystals.SharedCountConfigurationGate
import ThermalCrystals.EuclideanWeyl

/-!
# Smooth count bumps, physical derivatives, Green derivative decay and lattice-cover sums

Inside `ThermalCrystals.Ground.FieldWeightedJets`:

1. **Smooth radial bumps:** `unitCountBump` and `scaledCountBump`, with `ContDiff ℝ ∞`
   (`scaledCountBump_smooth`), values in `[0, 1]` (`scaledCountBump_mem_Icc`), the value `1`
   near the centre (`scaledCountBump_one_of_le`) and their support (`scaledCountBump_support_subset`).
2. **Physical partial derivatives:** `physPartial` and `physCartesianDeriv` under constant
   multiples, dilations and translations, smoothness on open sets, and agreement on open sets.
3. **Supercell Green derivative decay and `ℤ³` lattice-cover summation:**
   - `supercell_green_partial_physCartesianDeriv_bound`: uniform `l`-independent decay of the
     Cartesian derivatives of `S.lift g.value` across all supercells `S = Λ.supercell l hl`, for
     `w ≠ 0` in the extended fundamental chart `∀ j, |toCoord S w j| ≤ 3 / 4`;
   - `physGrid`, covering `Phys` at any ball radius `r > 0` (`exists_physGrid_mem_closedBall`),
     and the summable majorants `sum_inv_one_add_norm_pow_six_le_grid_cover` and
     `sum_inv_one_add_norm_pow_six_le_physGrid`.
4. **Single-electron field:** `singleElectronFieldLift`, its identification with the neutral
   field (`singleElectronFieldLift_eq_neg_neutralField`), and `smearChart_singleton_eq_lift_integral`,
   `smearChart_singleton_second_partial_bound`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators Convolution

namespace ThermalCrystals.Ground.FieldWeightedJets

open PhysicalBoundary GateKinetic Transport

open private greenProjection_openQuotient greenProjection_zero isOpen_greenOffPole
  greenProjection_eq_zero_iff green_ball_offPole
  from ThermalCrystals.GreenLocalRepresentative
open private physPartial_smooth physPartial_const_outside continuous_cellPoint
  isClosed_radialCoreBall forall_notMem_of_taggedCount_eq_zero
  from ThermalCrystals.Ground.FieldWeightedJetMaskAndEval
open private cellPoint_sub_eq mem_radialCoreBall_of_mem_closedBall
  physPartial_smear_shift
  from ThermalCrystals.Ground.FieldWeightedJetUniqueTag
open private toCoord_add' toCoord_sub' toCoord_smul'
  from ThermalCrystals.Ground.TransportChart
open private K_loc from ThermalCrystals.EuclideanWeyl

/-! ## 1. Smooth translated count weights `b_p(q) = (1 + S_{y₀}(q))^{p / 2}` -/

/-- Unit smooth radial count bump on `Phys`: `1` on `closedBall 0 1`, supported in `ball 0 (5 / 4)`,
and taking values in `[0, 1]`. -/
def unitCountBump (u : Phys) : ℝ :=
  Real.smoothTransition (2 * (3 / 2 - ‖u‖ ^ 2))

theorem unitCountBump_smooth : ContDiff ℝ ∞ unitCountBump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

theorem unitCountBump_mem_Icc (u : Phys) :
    0 ≤ unitCountBump u ∧ unitCountBump u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem unitCountBump_one_of_le {u : Phys} (hu : ‖u‖ ≤ 1) :
    unitCountBump u = 1 := by
  unfold unitCountBump
  have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem unitCountBump_support_subset :
    Function.support unitCountBump ⊆ ball (0 : Phys) (5 / 4) := by
  intro u hu
  rw [Function.mem_support] at hu
  by_contra hout
  rw [mem_ball, dist_zero_right, not_lt] at hout
  have hsq : (5 / 4 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hout 2
  apply hu
  unfold unitCountBump
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Scaled smooth radial count bump `u ↦ unitCountBump (r⁻¹ • u)`: `1` on `closedBall 0 r`,
supported in `ball 0 (5 * r / 4)`, and taking values in `[0, 1]`. -/
def scaledCountBump (r : ℝ) (u : Phys) : ℝ :=
  unitCountBump (r⁻¹ • u)

theorem scaledCountBump_smooth (r : ℝ) : ContDiff ℝ ∞ (scaledCountBump r) :=
  unitCountBump_smooth.comp (contDiff_id.const_smul r⁻¹)

theorem scaledCountBump_mem_Icc (r : ℝ) (u : Phys) :
    0 ≤ scaledCountBump r u ∧ scaledCountBump r u ≤ 1 :=
  unitCountBump_mem_Icc (r⁻¹ • u)

theorem scaledCountBump_one_of_le {r : ℝ} (hr : 0 < r) {u : Phys} (hu : ‖u‖ ≤ r) :
    scaledCountBump r u = 1 := by
  unfold scaledCountBump
  apply unitCountBump_one_of_le
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact (inv_mul_le_iff₀ hr).mpr (by linarith)

theorem scaledCountBump_support_subset {r : ℝ} (hr : 0 < r) :
    Function.support (scaledCountBump r) ⊆ ball (0 : Phys) (5 * r / 4) := by
  intro u hu
  have hmem : r⁻¹ • u ∈ ball (0 : Phys) (5 / 4) :=
    unitCountBump_support_subset (by simpa [scaledCountBump] using hu)
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hmem
  rw [mem_ball, dist_zero_right]
  have hmul := mul_lt_mul_of_pos_left hmem hr
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, show r * (5 / 4) = 5 * r / 4 by ring] at hmul

theorem scaledCountBump_zero_of_ge {r : ℝ} (hr : 0 < r) {u : Phys} (hu : 5 * r / 4 ≤ ‖u‖) :
    scaledCountBump r u = 0 :=
  Function.notMem_support.mp fun hm => by
    have hlt : ‖u‖ < 5 * r / 4 := by
      simpa [mem_ball, dist_zero_right] using scaledCountBump_support_subset hr hm
    linarith

private theorem physPartial_const_mul (a : ℝ) (F : Phys → ℝ) (j : Fin 3) (x : Phys) :
    physPartial j (fun y : Phys => a * F y) x = a * physPartial j F x := by
  by_cases ha : a = 0
  · subst ha
    unfold physPartial
    simp [fderiv_const_apply]
  · unfold physPartial
    by_cases hd : DifferentiableAt ℝ F x
    · rw [(hd.hasFDerivAt.const_mul a).fderiv, smul_apply, smul_eq_mul]
    · have hnd : ¬ DifferentiableAt ℝ (fun y : Phys => a * F y) x := by
        intro hd'
        have h1 := hd'.const_mul a⁻¹
        have heq : (fun y : Phys => a⁻¹ * (a * F y)) = F := by
          funext y
          rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        rw [heq] at h1
        exact hd h1
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
      simp

private theorem physPartial_comp_smul (c : ℝ) (F : Phys → ℝ) (j : Fin 3) (x : Phys) :
    physPartial j (fun y : Phys => F (c • y)) x = c * physPartial j F (c • x) := by
  by_cases hc : c = 0
  · subst hc
    unfold physPartial
    simp [fderiv_const_apply]
  · unfold physPartial
    let L : Phys →L[ℝ] Phys := c • ContinuousLinearMap.id ℝ Phys
    by_cases hd : DifferentiableAt ℝ F (c • x)
    · have hfd : HasFDerivAt (fun y : Phys => F (L y)) ((fderiv ℝ F (c • x)).comp L) x :=
        hd.hasFDerivAt.comp x L.hasFDerivAt
      change fderiv ℝ (fun y : Phys => F (L y)) x (physBasisVec j) = _
      rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
      change (fderiv ℝ F (c • x)) (c • physBasisVec j) = _
      rw [map_smul, smul_eq_mul]
    · have hnd : ¬ DifferentiableAt ℝ (fun y : Phys => F (c • y)) x := by
        intro hd'
        let L_inv : Phys →L[ℝ] Phys := c⁻¹ • ContinuousLinearMap.id ℝ Phys
        have hx : L_inv (c • x) = x := by
          change c⁻¹ • (c • x) = x
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        have hd'' : DifferentiableAt ℝ (fun y : Phys => F (c • y)) (L_inv (c • x)) := by
          rwa [hx]
        have hcomp : DifferentiableAt ℝ ((fun y : Phys => F (c • y)) ∘ L_inv) (c • x) :=
          DifferentiableAt.comp (c • x) hd'' L_inv.differentiableAt
        have heq : ((fun y : Phys => F (c • y)) ∘ L_inv) = F := by
          funext y
          change F (c • (c⁻¹ • y)) = F y
          rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        rw [heq] at hcomp
        exact hd hcomp
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
      simp

/-! ## 2. Homothetic supercell Green derivative decay and `ℤ³` lattice-cover summation -/

private theorem physPartial_comp_add_right (v : Phys) (F : Phys → ℝ) (j : Fin 3) (x : Phys) :
    physPartial j (fun y : Phys => F (y + v)) x = physPartial j F (x + v) := by
  unfold physPartial
  by_cases hd : DifferentiableAt ℝ F (x + v)
  · have hadd : HasFDerivAt (fun y : Phys => y + v) (ContinuousLinearMap.id ℝ Phys) x :=
      (hasFDerivAt_id x).add_const v
    change fderiv ℝ (F ∘ fun y => y + v) x (physBasisVec j) = _
    rw [(hd.hasFDerivAt.comp x hadd).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
  · have hnd : ¬ DifferentiableAt ℝ (fun y : Phys => F (y + v)) x := by
      intro hd'
      have hd'' : DifferentiableAt ℝ (fun y : Phys => F (y + v)) ((x + v) - v) := by
        rwa [add_sub_cancel_right]
      have hsub : DifferentiableAt ℝ (fun y : Phys => y - v) (x + v) :=
        differentiableAt_id.sub (differentiableAt_const v)
      have hcomp : DifferentiableAt ℝ ((fun y : Phys => F (y + v)) ∘ fun y => y - v) (x + v) :=
        DifferentiableAt.comp (x + v) hd'' hsub
      have heq : ((fun y : Phys => F (y + v)) ∘ fun y => y - v) = F := by
        funext y; simp [sub_add_cancel]
      rw [heq] at hcomp
      exact hd hcomp
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]

private theorem physPartial_comp_sub_right (v : Phys) (F : Phys → ℝ) (j : Fin 3) (x : Phys) :
    physPartial j (fun y : Phys => F (y - v)) x = physPartial j F (x - v) := by
  simpa only [sub_eq_add_neg] using physPartial_comp_add_right (-v) F j x

private theorem physPartial_comp_sub_left (z : Phys) (F : Phys → ℝ) (j : Fin 3) (x : Phys) :
    physPartial j (fun y : Phys => F (z - y)) x = -physPartial j F (z - x) := by
  have h1 : (fun y : Phys => F (z - y)) = fun y : Phys => F (((-1 : ℝ) • y) + z) := by
    funext y
    congr 1
    simp [sub_eq_neg_add]
  rw [h1]
  have h2 := physPartial_comp_smul (-1 : ℝ) (fun w => F (w + z)) j x
  rw [h2, physPartial_comp_add_right z F j ((-1 : ℝ) • x)]
  have h3 : (-1 : ℝ) • x + z = z - x := by simp [sub_eq_neg_add]
  rw [h3]
  ring

private theorem iter_physPartial_const_mul (j : Fin 3) :
    ∀ (m : ℕ) (a : ℝ) (F : Phys → ℝ),
      (physPartial j)^[m] (fun y => a * F y) = fun x => a * ((physPartial j)^[m] F) x
  | 0, _, _ => rfl
  | m + 1, a, F => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iter_physPartial_const_mul j m a F]
      funext x
      exact physPartial_const_mul a ((physPartial j)^[m] F) j x

private theorem iter_physPartial_comp_smul (j : Fin 3) :
    ∀ (m : ℕ) (c : ℝ) (F : Phys → ℝ),
      (physPartial j)^[m] (fun y => F (c • y)) =
        fun x => c ^ m * ((physPartial j)^[m] F) (c • x)
  | 0, c, F => by funext x; simp
  | m + 1, c, F => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iter_physPartial_comp_smul j m c F]
      funext x
      rw [physPartial_const_mul, physPartial_comp_smul]
      ring

private theorem physCartesianDeriv_const_mul_comp_smul (a c : ℝ) (F : Phys → ℝ)
    (γ : Fin 3 → ℕ) :
    physCartesianDeriv γ (fun y : Phys => a * F (c • y)) =
      fun x => a * c ^ (∑ i : Fin 3, γ i) * physCartesianDeriv γ F (c • x) := by
  funext x
  unfold physCartesianDeriv
  rw [iter_physPartial_const_mul 2 (γ 2) a (fun y => F (c • y)),
    iter_physPartial_comp_smul 2 (γ 2) c F]
  have h2 : (fun x' => a * (c ^ γ 2 * ((physPartial 2)^[γ 2] F) (c • x'))) =
      fun x' => (a * c ^ γ 2) * ((physPartial 2)^[γ 2] F) (c • x') := by
    funext x'; ring
  rw [h2, iter_physPartial_const_mul 1 (γ 1) (a * c ^ γ 2),
    iter_physPartial_comp_smul 1 (γ 1) c]
  have h1 : (fun x' => (a * c ^ γ 2) *
        (c ^ γ 1 * ((physPartial 1)^[γ 1] ((physPartial 2)^[γ 2] F)) (c • x'))) =
      fun x' => (a * c ^ γ 2 * c ^ γ 1) *
        ((physPartial 1)^[γ 1] ((physPartial 2)^[γ 2] F)) (c • x') := by
    funext x'; ring
  rw [h1, iter_physPartial_const_mul 0 (γ 0) (a * c ^ γ 2 * c ^ γ 1),
    iter_physPartial_comp_smul 0 (γ 0) c]
  dsimp only
  rw [Fin.sum_univ_three, pow_add, pow_add]
  ring

private theorem contDiffOn_physPartial_open {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (j : Fin 3) :
    ContDiffOn ℝ ∞ (physPartial j F) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
    (hF.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)).congr
      fun x hx => (fderivWithin_of_isOpen hU hx).symm
  exact hfd.clm_apply contDiffOn_const

private theorem contDiffOn_iter_physPartial_open {U : Set Phys} (hU : IsOpen U) (j : Fin 3) :
    ∀ (m : ℕ) {F : Phys → ℝ}, ContDiffOn ℝ ∞ F U → ContDiffOn ℝ ∞ ((physPartial j)^[m] F) U
  | 0, _, hF => hF
  | m + 1, F, hF => by
      rw [Function.iterate_succ_apply']
      exact contDiffOn_physPartial_open hU (contDiffOn_iter_physPartial_open hU j m hF) j

private theorem contDiffOn_physCartesianDeriv_open {U : Set Phys} (hU : IsOpen U)
    {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (γ : Fin 3 → ℕ) :
    ContDiffOn ℝ ∞ (physCartesianDeriv γ F) U := by
  unfold physCartesianDeriv
  exact contDiffOn_iter_physPartial_open hU 0 (γ 0)
    (contDiffOn_iter_physPartial_open hU 1 (γ 1)
      (contDiffOn_iter_physPartial_open hU 2 (γ 2) hF))

private theorem eqOn_physPartial_of_eqOn_open {U : Set Phys} (hU : IsOpen U)
    {F G : Phys → ℝ} (hFG : EqOn F G U) (j : Fin 3) :
    EqOn (physPartial j F) (physPartial j G) U := by
  intro x hx
  unfold physPartial
  have hev : F =ᶠ[𝓝 x] G := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hFG⟩
  rw [hev.fderiv_eq]

private theorem eqOn_physCartesianDeriv_of_eqOn_open {U : Set Phys} (hU : IsOpen U)
    {F G : Phys → ℝ} (hFG : EqOn F G U) (γ : Fin 3 → ℕ) :
    EqOn (physCartesianDeriv γ F) (physCartesianDeriv γ G) U :=
  fun _ hx => physCartesianDeriv_eq_of_eqOn_open hU hx hFG γ

private theorem eqOn_physPartial_add_open {U : Set Phys} (hU : IsOpen U)
    {F G : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) (j : Fin 3) :
    EqOn (physPartial j (fun y => F y + G y))
      (fun y => physPartial j F y + physPartial j G y) U := by
  intro x hx
  have hdF : DifferentiableAt ℝ F x :=
    (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdG : DifferentiableAt ℝ G x :=
    (hG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  unfold physPartial
  change (fderiv ℝ (F + G) x) (physBasisVec j) = _
  rw [(hdF.hasFDerivAt.add hdG.hasFDerivAt).fderiv, add_apply]

private theorem eqOn_iter_physPartial_add_open {U : Set Phys} (hU : IsOpen U) (j : Fin 3) :
    ∀ (m : ℕ) {F G : Phys → ℝ}, ContDiffOn ℝ ∞ F U → ContDiffOn ℝ ∞ G U →
      EqOn ((physPartial j)^[m] (fun y => F y + G y))
        (fun y => ((physPartial j)^[m] F) y + ((physPartial j)^[m] G) y) U
  | 0, _, _, _, _ => fun _ _ => rfl
  | m + 1, F, G, hF, hG => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have ih := eqOn_iter_physPartial_add_open hU j m hF hG
      exact (eqOn_physPartial_of_eqOn_open hU ih j hx).trans
        (eqOn_physPartial_add_open hU
          (contDiffOn_iter_physPartial_open hU j m hF)
          (contDiffOn_iter_physPartial_open hU j m hG) j hx)

private theorem eqOn_physCartesianDeriv_add_open {U : Set Phys} (hU : IsOpen U)
    {F G : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    (γ : Fin 3 → ℕ) :
    EqOn (physCartesianDeriv γ (fun y => F y + G y))
      (fun y => physCartesianDeriv γ F y + physCartesianDeriv γ G y) U := by
  intro x hx
  unfold physCartesianDeriv
  have h2 := eqOn_iter_physPartial_add_open hU 2 (γ 2) hF hG
  have hF2 := contDiffOn_iter_physPartial_open hU 2 (γ 2) hF
  have hG2 := contDiffOn_iter_physPartial_open hU 2 (γ 2) hG
  have h1 : EqOn
      ((physPartial 1)^[γ 1] ((physPartial 2)^[γ 2] (fun y => F y + G y)))
      (fun y => ((physPartial 1)^[γ 1] ((physPartial 2)^[γ 2] F)) y +
        ((physPartial 1)^[γ 1] ((physPartial 2)^[γ 2] G)) y) U := by
    intro y hy
    have hEq := physCartesianDeriv_eq_of_eqOn_open hU hy h2
      (fun k => if k = 1 then γ 1 else 0)
    unfold physCartesianDeriv at hEq
    simpa using hEq.trans (eqOn_iter_physPartial_add_open hU 1 (γ 1) hF2 hG2 hy)
  have hF1 := contDiffOn_iter_physPartial_open hU 1 (γ 1) hF2
  have hG1 := contDiffOn_iter_physPartial_open hU 1 (γ 1) hG2
  have hEq0 := physCartesianDeriv_eq_of_eqOn_open hU hx h1
    (fun k => if k = 0 then γ 0 else 0)
  unfold physCartesianDeriv at hEq0
  simpa using hEq0.trans (eqOn_iter_physPartial_add_open hU 0 (γ 0) hF1 hG1 hx)

private theorem newton_inv_norm_partial_physCartesianDeriv_bound (d' : Fin 3) (γ : Fin 3 → ℕ) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ w : Phys, w ≠ 0 →
        |physPartial d' (physCartesianDeriv γ (fun y : Phys => ‖y‖⁻¹)) w| ≤
          C_N / ‖w‖ ^ ((∑ i : Fin 3, γ i) + 2) := by
  let K : Phys → ℝ := fun y => ‖y‖⁻¹
  have hU_open : IsOpen ({0}ᶜ : Set Phys) := isClosed_singleton.isOpen_compl
  have hK_smooth : ContDiffOn ℝ ∞ K ({0}ᶜ) := by
    intro y hy
    have hy0 : y ≠ 0 := by simpa using hy
    exact ((contDiffAt_norm ℝ hy0).inv (norm_ne_zero_iff.mpr hy0)).contDiffWithinAt
  have hK_cont : ContinuousOn (physPartial d' (physCartesianDeriv γ K)) ({0}ᶜ) :=
    (contDiffOn_physPartial_open hU_open
      (contDiffOn_physCartesianDeriv_open hU_open hK_smooth γ) d').continuousOn
  have hsph_sub : sphere (0 : Phys) 1 ⊆ ({0}ᶜ : Set Phys) := by
    intro e he
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h0
    subst h0
    simp at he
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Phys) 1).exists_bound_of_continuousOn
    (hK_cont.mono hsph_sub)
  refine ⟨max M 0, le_max_right M 0, fun w hw => ?_⟩
  let a : ℝ := ‖w‖
  have ha_pos : 0 < a := norm_pos_iff.mpr hw
  have hhom : K = fun y : Phys => a⁻¹ * K (a⁻¹ • y) := by
    funext y
    dsimp [K]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), mul_inv, inv_inv,
      ← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
  have hscale :
      physPartial d' (physCartesianDeriv γ K) w =
        (a⁻¹) ^ ((∑ i : Fin 3, γ i) + 2) *
          physPartial d' (physCartesianDeriv γ K) (a⁻¹ • w) := by
    have h1 : physCartesianDeriv γ K =
        fun x => (a⁻¹ * (a⁻¹) ^ (∑ i : Fin 3, γ i)) * physCartesianDeriv γ K (a⁻¹ • x) := by
      conv_lhs => rw [hhom]
      exact physCartesianDeriv_const_mul_comp_smul a⁻¹ a⁻¹ K γ
    conv_lhs => rw [h1]
    rw [physPartial_const_mul, physPartial_comp_smul, pow_add, sq]
    ring
  have he_sph : a⁻¹ • w ∈ sphere (0 : Phys) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      inv_mul_cancel₀ ha_pos.ne']
  have he_bd : |physPartial d' (physCartesianDeriv γ K) (a⁻¹ • w)| ≤ max M 0 := by
    have h1 := hM (a⁻¹ • w) he_sph
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left M 0)
  rw [hscale, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (a⁻¹) ^ ((∑ i : Fin 3, γ i) + 2) *
        |physPartial d' (physCartesianDeriv γ K) (a⁻¹ • w)|
      ≤ (a⁻¹) ^ ((∑ i : Fin 3, γ i) + 2) * max M 0 :=
        mul_le_mul_of_nonneg_left he_bd (by positivity)
    _ = max M 0 / a ^ ((∑ i : Fin 3, γ i) + 2) := by
        rw [div_eq_mul_inv, inv_pow, mul_comm]

private theorem mem_greenOffPole_of_toCoord_le (S : Lattice) {u : Phys} (hu0 : u ≠ 0)
    (hcoord : ∀ j : Fin 3, |toCoord S u j| ≤ 3 / 4) :
    u ∈ greenOffPole S := by
  intro hp
  obtain ⟨n, hn⟩ := (greenProjection_eq_zero_iff S u).mp hp
  apply hu0
  have hn0 : n = 0 := by
    funext j
    have h1 : (n j : ℝ) = toCoord S u j := by
      have hc := congrArg (fun v => toCoord S v j) hn
      simpa only [greenLatticeVector, toCoord_fromCoord] using hc
    have h2 : |(n j : ℝ)| ≤ 3 / 4 := by rw [h1]; exact hcoord j
    have h3 : |(n j : ℝ)| < 1 := by linarith
    have h4 : |n j| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.mp h4
  rw [← hn, hn0]
  change fromCoord S (fun _ => ((0 : ℤ) : ℝ)) = 0
  have hz : (fun _ : Fin 3 => ((0 : ℤ) : ℝ)) = 0 := funext fun _ => Int.cast_zero
  rw [hz]
  unfold fromCoord
  simp

/-- **Uniform `l`-independent supercell periodic Green derivative decay:**
for every primitive lattice `Λ : Lattice`, direction `d' : Fin 3`, and multi-index `γ : Fin 3 → ℕ`,
there exists `C_γ ≥ 0` depending **only on `(Λ, d', γ)`** such that on every supercell
`S = Λ.supercell l hl` (`1 ≤ l`), for every periodic Green kernel `hG : IsPeriodicGreen S G`,
representative `g : GreenLocalRepresentative S G`, and nonzero displacement `w : Phys` in the
extended fundamental chart `∀ j, |toCoord S w j| ≤ 3 / 4`:
`|physPartial d' (physCartesianDeriv γ (S.lift g.value)) w| ≤ C_γ / ‖w‖ ^ ((∑ i, γ i) + 2)`. -/
theorem supercell_green_partial_physCartesianDeriv_bound (Λ : Lattice) (d' : Fin 3)
    (γ : Fin 3 → ℕ) :
    ∃ C_γ : ℝ, 0 ≤ C_γ ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
        IsPeriodicGreen (Λ.supercell l hl) G →
        ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (w : Phys),
          w ≠ 0 →
          (∀ j : Fin 3, |toCoord (Λ.supercell l hl) w j| ≤ 3 / 4) →
          |physPartial d' (physCartesianDeriv γ ((Λ.supercell l hl).lift g.value)) w| ≤
            C_γ / ‖w‖ ^ ((∑ i, γ i) + 2) := by
  let m : ℕ := ∑ i : Fin 3, γ i
  obtain ⟨G₁, hG₁, -, -⟩ := periodicGreen_exists Λ
  obtain ⟨g₁⟩ := green_local_regular green_euclidean_regularity hG₁
  obtain ⟨C_N, hCN0, hNewt⟩ := newton_inv_norm_partial_physCartesianDeriv_bound d' γ
  let r_inj := greenInjectivityRadius Λ
  have hr_inj : 0 < r_inj := (greenInjectivityRadius_spec Λ).1
  let r₀ : ℝ := r_inj / 5
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀_lt4 : r₀ < r_inj / 4 := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < r_inj := by dsimp [r₀]; linarith
  obtain ⟨_, _, hscaled⟩ := GreenLocalRepresentative.lower_scaled hG₁ g₁ hr₀_pos hr₀_lt4
  let R_reg : Phys → ℝ := fun y => g₁.harmonicPart y + (2 * Real.pi / (3 * Λ.vol)) * ‖y‖ ^ 2
  have hR_smooth : ContDiffOn ℝ ∞ R_reg (ball 0 r_inj) :=
    g₁.harmonicSmooth.add ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn)
  have hR_cont : ContinuousOn (physPartial d' (physCartesianDeriv γ R_reg)) (ball 0 r_inj) :=
    (contDiffOn_physPartial_open isOpen_ball
      (contDiffOn_physCartesianDeriv_open isOpen_ball hR_smooth γ) d').continuousOn
  obtain ⟨M_reg₀, hM_reg₀⟩ := (isCompact_closedBall (0 : Phys) r₀).exists_bound_of_continuousOn
    (hR_cont.mono (closedBall_subset_ball hr₀_lt))
  let M_reg : ℝ := max M_reg₀ 0
  let Q_box : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 => Icc (-(3 / 4 : ℝ)) (3 / 4)
  let K_far : Set Phys := (fromCoord Λ '' Q_box) ∩ {u : Phys | r₀ ≤ ‖u‖}
  have hK_far_compact : IsCompact K_far :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).image (continuous_fromCoord Λ)).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hK_far_sub : K_far ⊆ greenOffPole Λ := by
    rintro u ⟨⟨θ, hθ, rfl⟩, hu_norm⟩
    have hu0 : fromCoord Λ θ ≠ 0 := by
      intro h0
      change r₀ ≤ ‖fromCoord Λ θ‖ at hu_norm
      rw [h0, norm_zero] at hu_norm
      linarith
    refine mem_greenOffPole_of_toCoord_le Λ hu0 fun j => ?_
    rw [toCoord_fromCoord]
    exact abs_le.mpr (hθ j (mem_univ j))
  have hΨ₁_cont : ContinuousOn (physPartial d' (physCartesianDeriv γ (Λ.lift g₁.value)))
      (greenOffPole Λ) :=
    (contDiffOn_physPartial_open (isOpen_greenOffPole Λ)
      (contDiffOn_physCartesianDeriv_open (isOpen_greenOffPole Λ) g₁.smooth γ) d').continuousOn
  obtain ⟨M_far₀, hM_far₀⟩ := hK_far_compact.exists_bound_of_continuousOn
    (hΨ₁_cont.mono hK_far_sub)
  obtain ⟨R_far₀, hR_far₀⟩ := hK_far_compact.exists_bound_of_continuousOn
    (continuous_norm.pow (m + 2)).continuousOn
  let M_far : ℝ := max M_far₀ 0
  let R_far : ℝ := max R_far₀ 0
  let C_γ : ℝ := C_N + M_reg * r₀ ^ (m + 2) + M_far * R_far
  have hCγ0 : 0 ≤ C_γ := by dsimp [C_γ, M_reg, M_far, R_far]; positivity
  have hprim : ∀ u : Phys, u ≠ 0 → (∀ j : Fin 3, |toCoord Λ u j| ≤ 3 / 4) →
      |physPartial d' (physCartesianDeriv γ (Λ.lift g₁.value)) u| ≤ C_γ / ‖u‖ ^ (m + 2) := by
    intro u hu0 hcoord
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hu_pow_pos : 0 < ‖u‖ ^ (m + 2) := pow_pos hu_pos (m + 2)
    rcases le_or_gt ‖u‖ r₀ with hnear | hfar
    · let U_punc : Set Phys := ball (0 : Phys) r_inj ∩ ({0}ᶜ : Set Phys)
      have hUp_open : IsOpen U_punc := isOpen_ball.inter isClosed_singleton.isOpen_compl
      have hu_mem : u ∈ U_punc :=
        ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt hnear hr₀_lt), by simpa using hu0⟩
      have hEq_exp : EqOn (Λ.lift g₁.value) (fun y => ‖y‖⁻¹ + R_reg y) U_punc := by
        rintro y ⟨hy_ball, hy_ne⟩
        have hexp := g₁.expansion y hy_ball (by simpa using hy_ne)
        dsimp [R_reg]
        linarith
      have hK_sm : ContDiffOn ℝ ∞ (fun y : Phys => ‖y‖⁻¹) U_punc := fun y hy =>
        (((contDiffAt_norm ℝ (by simpa using hy.2)).inv
          (norm_ne_zero_iff.mpr (by simpa using hy.2))).contDiffWithinAt)
      have hEq_γ : EqOn (physCartesianDeriv γ (Λ.lift g₁.value))
          (fun y => physCartesianDeriv γ (fun z => ‖z‖⁻¹) y + physCartesianDeriv γ R_reg y)
          U_punc :=
        (eqOn_physCartesianDeriv_of_eqOn_open hUp_open hEq_exp γ).trans
          (eqOn_physCartesianDeriv_add_open hUp_open hK_sm (hR_smooth.mono inter_subset_left) γ)
      have hsplit :
          physPartial d' (physCartesianDeriv γ (Λ.lift g₁.value)) u =
            physPartial d' (physCartesianDeriv γ (fun y => ‖y‖⁻¹)) u +
              physPartial d' (physCartesianDeriv γ R_reg) u :=
        (eqOn_physPartial_of_eqOn_open hUp_open hEq_γ d' hu_mem).trans
          (eqOn_physPartial_add_open hUp_open
            (contDiffOn_physCartesianDeriv_open hUp_open hK_sm γ)
            (contDiffOn_physCartesianDeriv_open hUp_open (hR_smooth.mono inter_subset_left) γ)
            d' hu_mem)
      have hreg_bd : |physPartial d' (physCartesianDeriv γ R_reg) u| ≤ M_reg := by
        have h1 := hM_reg₀ u (mem_closedBall_zero_iff.mpr hnear)
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left M_reg₀ 0)
      have hreg_div :
          |physPartial d' (physCartesianDeriv γ R_reg) u| ≤
            (M_reg * r₀ ^ (m + 2)) / ‖u‖ ^ (m + 2) := by
        rw [le_div_iff₀ hu_pow_pos]
        exact mul_le_mul hreg_bd (pow_le_pow_left₀ hu_pos.le hnear (m + 2))
          hu_pow_pos.le (le_max_right M_reg₀ 0)
      rw [hsplit]
      calc
        |physPartial d' (physCartesianDeriv γ (fun y => ‖y‖⁻¹)) u +
            physPartial d' (physCartesianDeriv γ R_reg) u|
          ≤ |physPartial d' (physCartesianDeriv γ (fun y => ‖y‖⁻¹)) u| +
              |physPartial d' (physCartesianDeriv γ R_reg) u| := abs_add_le _ _
        _ ≤ C_N / ‖u‖ ^ (m + 2) + (M_reg * r₀ ^ (m + 2)) / ‖u‖ ^ (m + 2) :=
            add_le_add (hNewt u hu0) hreg_div
        _ ≤ C_γ / ‖u‖ ^ (m + 2) := by
            rw [← add_div]
            refine div_le_div_of_nonneg_right ?_ hu_pow_pos.le
            dsimp [C_γ, M_far, R_far]
            have : 0 ≤ max M_far₀ 0 * max R_far₀ 0 := by positivity
            linarith
    · have hu_K : u ∈ K_far :=
        ⟨⟨toCoord Λ u, fun j _ => abs_le.mp (hcoord j), fromCoord_toCoord Λ u⟩, hfar.le⟩
      have hfar_bd : |physPartial d' (physCartesianDeriv γ (Λ.lift g₁.value)) u| ≤ M_far := by
        have h1 := hM_far₀ u hu_K
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left M_far₀ 0)
      have hpow_bd : ‖u‖ ^ (m + 2) ≤ R_far := by
        have h1 := hR_far₀ u hu_K
        rw [Pi.pow_apply, Real.norm_of_nonneg hu_pow_pos.le] at h1
        exact h1.trans (le_max_left R_far₀ 0)
      have hfar_div :
          |physPartial d' (physCartesianDeriv γ (Λ.lift g₁.value)) u| ≤
            (M_far * R_far) / ‖u‖ ^ (m + 2) := by
        rw [le_div_iff₀ hu_pow_pos]
        exact mul_le_mul hfar_bd hpow_bd hu_pow_pos.le (le_max_right M_far₀ 0)
      refine hfar_div.trans (div_le_div_of_nonneg_right ?_ hu_pow_pos.le)
      dsimp [C_γ, M_reg]
      have : 0 ≤ C_N + max M_reg₀ 0 * r₀ ^ (m + 2) := by positivity
      linarith
  refine ⟨C_γ, hCγ0, fun l hl {G} hG g w hw0 hcoord => ?_⟩
  let S := Λ.supercell l hl
  have hl_pos : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hlinv_pos : 0 < (l : ℝ)⁻¹ := inv_pos.mpr hl_pos
  have hw_off : w ∈ greenOffPole S := mem_greenOffPole_of_toCoord_le S hw0 hcoord
  have hEq_scale : EqOn (S.lift g.value)
      (fun y : Phys => (l : ℝ)⁻¹ * Λ.lift g₁.value ((l : ℝ)⁻¹ • y)) (greenOffPole S) :=
    fun y hy => ((hscaled l hl hG g).1 y hy).1
  have hEq_γ : EqOn (physCartesianDeriv γ (S.lift g.value))
      (fun y : Phys =>
        ((l : ℝ)⁻¹ * (l : ℝ)⁻¹ ^ m) * physCartesianDeriv γ (Λ.lift g₁.value) ((l : ℝ)⁻¹ • y))
      (greenOffPole S) := by
    intro y hy
    rw [eqOn_physCartesianDeriv_of_eqOn_open (isOpen_greenOffPole S) hEq_scale γ hy,
      congrFun (physCartesianDeriv_const_mul_comp_smul (l : ℝ)⁻¹ (l : ℝ)⁻¹ (Λ.lift g₁.value) γ) y]
  have hderiv_scale :
      physPartial d' (physCartesianDeriv γ (S.lift g.value)) w =
        (l : ℝ)⁻¹ ^ (m + 2) *
          physPartial d' (physCartesianDeriv γ (Λ.lift g₁.value)) ((l : ℝ)⁻¹ • w) := by
    rw [eqOn_physPartial_of_eqOn_open (isOpen_greenOffPole S) hEq_γ d' hw_off,
      physPartial_const_mul, physPartial_comp_smul, pow_add, sq]
    ring
  let u : Phys := (l : ℝ)⁻¹ • w
  have hu0 : u ≠ 0 := smul_ne_zero hlinv_pos.ne' hw0
  have hu_coord : ∀ j : Fin 3, |toCoord Λ u j| ≤ 3 / 4 := by
    intro j
    have heq : toCoord Λ u = toCoord S w := by
      dsimp [u]
      conv_lhs => rw [← fromCoord_toCoord S w]
      have hsm : toCoord Λ ((l : ℝ)⁻¹ • fromCoord S (toCoord S w)) =
          (l : ℝ)⁻¹ • toCoord Λ (fromCoord S (toCoord S w)) := by
        unfold toCoord
        exact Matrix.mulVec_smul _ _ _
      rw [hsm, toCoord_supercell_fromCoord Λ l hl (toCoord S w),
        smul_smul, inv_mul_cancel₀ hl_pos.ne', one_smul]
    rw [congrFun heq j]
    exact hcoord j
  rw [hderiv_scale, abs_mul, abs_of_nonneg (pow_nonneg hlinv_pos.le (m + 2))]
  calc
    (l : ℝ)⁻¹ ^ (m + 2) * |physPartial d' (physCartesianDeriv γ (Λ.lift g₁.value)) u|
      ≤ (l : ℝ)⁻¹ ^ (m + 2) * (C_γ / ‖u‖ ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left (hprim u hu0 hu_coord) (pow_nonneg hlinv_pos.le (m + 2))
    _ = C_γ / ‖w‖ ^ (m + 2) := by
        have hun : ‖u‖ = (l : ℝ)⁻¹ * ‖w‖ := by
          dsimp [u]
          rw [norm_smul, Real.norm_of_nonneg hlinv_pos.le]
        rw [hun, mul_pow]
        field_simp [pow_ne_zero (m + 2) hlinv_pos.ne']

/-! ### `ℤ³` summable lattice-cover engine (`physGrid` and `fromCoord Λ`) -/

/-- Euclidean cubic `ℤ³` grid `m ↦ r • m` in `Phys`, covering `Phys` by closed balls of radius `r`
for every `0 < r` (in particular `r = 4` and `r = a`) and every lattice `Λ`. -/
def physGrid (r : ℝ) (m : Fin 3 → ℤ) : Phys :=
  WithLp.toLp 2 fun i => r * (m i : ℝ)

private theorem exists_physGrid_mem_closedBall {r : ℝ} (hr : 0 < r) (u : Phys) :
    ∃ m : Fin 3 → ℤ, ‖u - physGrid r m‖ ≤ r := by
  let m : Fin 3 → ℤ := fun i => ⌊u i / r + 1 / 2⌋
  refine ⟨m, ?_⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨hr.le, ?_⟩
  have heach : ∀ i : Fin 3, ‖(u - physGrid r m) i‖ ^ 2 ≤ (r / 2) ^ 2 := by
    intro i
    have h1 : (m i : ℝ) ≤ u i / r + 1 / 2 := Int.floor_le _
    have h2 : u i / r + 1 / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one _
    have hd : -(1 / 2 : ℝ) ≤ u i / r - (m i : ℝ) ∧ u i / r - (m i : ℝ) ≤ 1 / 2 :=
      ⟨by linarith, by linarith⟩
    have hval : (u - physGrid r m) i = r * (u i / r - (m i : ℝ)) := by
      simp only [physGrid, PiLp.sub_apply]
      field_simp [hr.ne']
    rw [hval, Real.norm_eq_abs, sq_abs, mul_pow]
    have hsq : (u i / r - (m i : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg r]
  calc
    ∑ i : Fin 3, ‖(u - physGrid r m) i‖ ^ 2
      ≤ ∑ _i : Fin 3, (r / 2) ^ 2 := Finset.sum_le_sum fun i _ => heach i
    _ = (3 / 4 : ℝ) * r ^ 2 := by simp; ring
    _ ≤ r ^ 2 := by nlinarith [sq_nonneg r]

private theorem summable_inv_one_add_grid_pow_six {v_grid : (Fin 3 → ℤ) → Phys}
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ m : Fin 3 → ℤ, c₀ * (∑ i : Fin 3, (m i : ℝ) ^ 2) ≤ ‖v_grid m‖ ^ 2)
    {K : ℝ} (hK : 0 ≤ K) :
    Summable fun m : Fin 3 → ℤ => K / (1 + ‖v_grid m‖) ^ 6 := by
  let α : ℝ := min 1 c₀
  have hα_pos : 0 < α := lt_min zero_lt_one hc₀
  have h1_sum : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-1 : ℝ)) :=
    summable_one_add_int_sq_rpow (a := 1) (by norm_num)
  have hprod_sum : Summable (fun m : Fin 3 → ℤ =>
      ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2) ^ (-1 : ℝ)) :=
    summable_prod_fin3_int (f := fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-1 : ℝ))
      h1_sum (fun _ => Real.rpow_nonneg (by positivity) _)
  refine Summable.of_nonneg_of_le (fun _ => div_nonneg hK (pow_nonneg (by positivity) 6))
    (fun m => ?_) (hprod_sum.mul_left (K / α ^ 3))
  have hsum_nn : 0 ≤ ∑ i : Fin 3, (m i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_lb : α * (1 + ∑ i : Fin 3, (m i : ℝ) ^ 2) ≤ (1 + ‖v_grid m‖) ^ 2 := by
    calc
      α * (1 + ∑ i : Fin 3, (m i : ℝ) ^ 2)
        = α * 1 + α * ∑ i : Fin 3, (m i : ℝ) ^ 2 := mul_add _ _ _
      _ ≤ 1 * 1 + c₀ * ∑ i : Fin 3, (m i : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left 1 c₀) zero_le_one)
            (mul_le_mul_of_nonneg_right (min_le_right 1 c₀) hsum_nn)
      _ ≤ 1 + ‖v_grid m‖ ^ 2 := by linarith [hcoerc m]
      _ ≤ (1 + ‖v_grid m‖) ^ 2 := by
          have hn : 0 ≤ 2 * ‖v_grid m‖ := mul_nonneg zero_le_two (norm_nonneg _)
          have hexp : (1 + ‖v_grid m‖) ^ 2 = 1 + 2 * ‖v_grid m‖ + ‖v_grid m‖ ^ 2 := by ring
          linarith
  have hprod_le_cube :
      ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2) ≤ (1 + ∑ i : Fin 3, (m i : ℝ) ^ 2) ^ 3 := by
    calc
      ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2)
        ≤ ∏ _i : Fin 3, (1 + ∑ j : Fin 3, (m j : ℝ) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (sq_nonneg _))
            fun i _ => add_le_add le_rfl
              (Finset.single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i))
      _ = (1 + ∑ j : Fin 3, (m j : ℝ) ^ 2) ^ 3 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow6_lb : α ^ 3 * ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2) ≤ (1 + ‖v_grid m‖) ^ 6 := by
    calc
      α ^ 3 * ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2)
        ≤ α ^ 3 * (1 + ∑ i : Fin 3, (m i : ℝ) ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left hprod_le_cube (pow_nonneg hα_pos.le 3)
      _ = (α * (1 + ∑ i : Fin 3, (m i : ℝ) ^ 2)) ^ 3 := (mul_pow _ _ 3).symm
      _ ≤ ((1 + ‖v_grid m‖) ^ 2) ^ 3 :=
          pow_le_pow_left₀ (mul_nonneg hα_pos.le (add_nonneg zero_le_one hsum_nn)) hsq_lb 3
      _ = (1 + ‖v_grid m‖) ^ 6 := by rw [← pow_mul]
  have hprod_pos : 0 < ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2) :=
    Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hprod_rpow :
      ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2) ^ (-1 : ℝ) =
        (∏ i : Fin 3, (1 + (m i : ℝ) ^ 2))⁻¹ := by
    simp_rw [Real.rpow_neg_one]
    rw [Fin.prod_univ_three, Fin.prod_univ_three, mul_inv, mul_inv]
  have hrhs :
      (K / α ^ 3) * (∏ i : Fin 3, (1 + (m i : ℝ) ^ 2))⁻¹ =
        K / (α ^ 3 * ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [hprod_rpow, hrhs]
  exact div_le_div_of_nonneg_left hK (mul_pos (pow_pos hα_pos 3) hprod_pos) hpow6_lb

private theorem sum_inv_one_add_norm_pow_six_le_grid_cover
    {v_grid : (Fin 3 → ℤ) → Phys} {R_cov c₀ : ℝ} (hR : 0 ≤ R_cov) (hc₀ : 0 < c₀)
    (hcov : ∀ u : Phys, ∃ m : Fin 3 → ℤ, ‖u - v_grid m‖ ≤ R_cov)
    (hcoerc : ∀ m : Fin 3 → ℤ, c₀ * (∑ i : Fin 3, (m i : ℝ) ^ 2) ≤ ‖v_grid m‖ ^ 2)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ w : (Fin 3 → ℤ) → ℝ,
      (∀ m, 0 ≤ w m) ∧
      Summable w ∧
      ∀ (S : Lattice) {n : ℕ} (y₀ : Phys) (q : SectorConfig n),
        (∑ i : Fin n, C / (1 + ‖chartPoint S y₀ (q i).1 - y₀‖) ^ 6 ≤
          ∑' m : Fin 3 → ℤ,
            w m * taggedCount (radialCoreBall S (y₀ + v_grid m) R_cov) q) ∧
        (∑' m : Fin 3 → ℤ,
            w m * taggedCount (radialCoreBall S (y₀ + v_grid m) R_cov) q ≤
          ∑' m : Fin 3 → ℤ,
            w m * (1 + taggedCount (radialCoreBall S (y₀ + v_grid m) R_cov) q) ^ 2) := by
  let K : ℝ := C * (1 + R_cov) ^ 6
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let w : (Fin 3 → ℤ) → ℝ := fun m => K / (1 + ‖v_grid m‖) ^ 6
  have hw_nn : ∀ m, 0 ≤ w m := fun _ => by dsimp [w]; positivity
  have hw_sum : Summable w := summable_inv_one_add_grid_pow_six hc₀ hcoerc hK
  refine ⟨w, hw_nn, hw_sum, fun S {n} y₀ q => ?_⟩
  let ind_m : (Fin 3 → ℤ) → Fin n → ℝ := fun m i =>
    (radialCoreBall S (y₀ + v_grid m) R_cov).indicator (fun _ => (1 : ℝ)) (q i).1
  have hind_sum : ∀ i : Fin n, Summable fun m : Fin 3 → ℤ => w m * ind_m m i := fun i =>
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (hw_nn m) (indicator_nonneg (fun _ _ => zero_le_one) _))
      (fun m => mul_le_of_le_one_right (hw_nn m) (indicator_le_self' (fun _ _ => zero_le_one) _))
      hw_sum
  have hcnt_sum : Summable fun m : Fin 3 → ℤ =>
      w m * taggedCount (radialCoreBall S (y₀ + v_grid m) R_cov) q :=
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (hw_nn m) (LocalBudget.taggedCount_nonneg _ q))
      (fun m => mul_le_mul_of_nonneg_left (LocalBudget.taggedCount_le_card _ q) (hw_nn m))
      (hw_sum.mul_right (n : ℝ))
  have h1_nn : ∀ m : Fin 3 → ℤ,
      0 ≤ 1 + taggedCount (radialCoreBall S (y₀ + v_grid m) R_cov) q := fun m =>
    add_nonneg zero_le_one (LocalBudget.taggedCount_nonneg _ q)
  have hsq_sum : Summable fun m : Fin 3 → ℤ =>
      w m * (1 + taggedCount (radialCoreBall S (y₀ + v_grid m) R_cov) q) ^ 2 :=
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (hw_nn m) (sq_nonneg _))
      (fun m => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (h1_nn m)
          (add_le_add_right (LocalBudget.taggedCount_le_card _ q) 1) 2)
        (hw_nn m))
      (hw_sum.mul_right ((1 + (n : ℝ)) ^ 2))
  refine ⟨?_, Summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left ?_ (hw_nn m))
    hcnt_sum hsq_sum⟩
  · have hpt_i : ∀ i : Fin n,
        C / (1 + ‖chartPoint S y₀ (q i).1 - y₀‖) ^ 6 ≤
          ∑' m : Fin 3 → ℤ, w m * ind_m m i := by
      intro i
      let u_i := chartPoint S y₀ (q i).1 - y₀
      obtain ⟨m₀, hm₀⟩ := hcov u_i
      have hmem_m0 : (q i).1 ∈ radialCoreBall S (y₀ + v_grid m₀) R_cov := by
        refine ⟨chartPoint S y₀ (q i).1, ?_, cellPoint_chartPoint S y₀ (q i).1⟩
        rw [mem_closedBall, dist_eq_norm]
        have heq : chartPoint S y₀ (q i).1 - (y₀ + v_grid m₀) = u_i - v_grid m₀ := by
          dsimp [u_i]; abel
        rwa [heq]
      have htri : 1 + ‖v_grid m₀‖ ≤ (1 + R_cov) * (1 + ‖u_i‖) := by
        have h1 : ‖v_grid m₀‖ ≤ ‖u_i‖ + ‖u_i - v_grid m₀‖ := by
          calc
            ‖v_grid m₀‖ = ‖u_i - (u_i - v_grid m₀)‖ := by congr 1; abel
            _ ≤ ‖u_i‖ + ‖u_i - v_grid m₀‖ := norm_sub_le _ _
        have h2 : 0 ≤ R_cov * ‖u_i‖ := mul_nonneg hR (norm_nonneg _)
        linarith
      have hpow6 : (1 + ‖v_grid m₀‖) ^ 6 ≤ (1 + R_cov) ^ 6 * (1 + ‖u_i‖) ^ 6 := by
        calc
          (1 + ‖v_grid m₀‖) ^ 6 ≤ ((1 + R_cov) * (1 + ‖u_i‖)) ^ 6 :=
            pow_le_pow_left₀ (by positivity) htri 6
          _ = (1 + R_cov) ^ 6 * (1 + ‖u_i‖) ^ 6 := mul_pow _ _ 6
      have hw_ge : C / (1 + ‖u_i‖) ^ 6 ≤ w m₀ := by
        dsimp [w, K]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          C * (1 + ‖v_grid m₀‖) ^ 6
            ≤ C * ((1 + R_cov) ^ 6 * (1 + ‖u_i‖) ^ 6) :=
              mul_le_mul_of_nonneg_left hpow6 hC
          _ = C * (1 + R_cov) ^ 6 * (1 + ‖u_i‖) ^ 6 := by ring
      calc
        C / (1 + ‖u_i‖) ^ 6 ≤ w m₀ := hw_ge
        _ = w m₀ * ind_m m₀ i := by simp [ind_m, indicator_of_mem hmem_m0]
        _ ≤ ∑' m : Fin 3 → ℤ, w m * ind_m m i :=
            (hind_sum i).le_tsum m₀ fun m _ =>
              mul_nonneg (hw_nn m) (indicator_nonneg (fun _ _ => zero_le_one) _)
    calc
      ∑ i : Fin n, C / (1 + ‖chartPoint S y₀ (q i).1 - y₀‖) ^ 6
        ≤ ∑ i : Fin n, ∑' m : Fin 3 → ℤ, w m * ind_m m i :=
          Finset.sum_le_sum fun i _ => hpt_i i
      _ = ∑' m : Fin 3 → ℤ, ∑ i : Fin n, w m * ind_m m i :=
          (Summable.tsum_finsetSum fun i _ => hind_sum i).symm
      _ = ∑' m : Fin 3 → ℤ, w m * taggedCount (radialCoreBall S (y₀ + v_grid m) R_cov) q := by
          refine tsum_congr fun m => ?_
          rw [← Finset.mul_sum, ← LocalBudget.taggedCount_eq_sum]
  · have hc_nn := LocalBudget.taggedCount_nonneg (radialCoreBall S (y₀ + v_grid m) R_cov) q
    nlinarith

private theorem sum_inv_one_add_norm_pow_six_le_physGrid {r : ℝ} (hr : 0 < r)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ w : (Fin 3 → ℤ) → ℝ,
      (∀ m, 0 ≤ w m) ∧
      Summable w ∧
      ∀ (S : Lattice) {n : ℕ} (y₀ : Phys) (q : SectorConfig n),
        (∑ i : Fin n, C / (1 + ‖chartPoint S y₀ (q i).1 - y₀‖) ^ 6 ≤
          ∑' m : Fin 3 → ℤ,
            w m * taggedCount (radialCoreBall S (y₀ + physGrid r m) r) q) ∧
        (∑' m : Fin 3 → ℤ,
            w m * taggedCount (radialCoreBall S (y₀ + physGrid r m) r) q ≤
          ∑' m : Fin 3 → ℤ,
            w m * (1 + taggedCount (radialCoreBall S (y₀ + physGrid r m) r) q) ^ 2) := by
  refine sum_inv_one_add_norm_pow_six_le_grid_cover hr.le (sq_pos_of_pos hr)
    (exists_physGrid_mem_closedBall hr) (fun m => ?_) hC
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [physGrid, mul_pow, ← Finset.mul_sum]
  exact le_rfl

/-! ## 4. Frozen smeared neutral field `B_{z, d}` and patch-integrated spectator gradient bounds -/

private def singleElectronFieldLift (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (z : Phys) (d : Fin 3) (y : Phys) : ℝ :=
  physPartial d (smearChart S G η [(1, 0)] 0) (z - y)

private theorem singleElectronFieldLift_smooth (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z : Phys) (d : Fin 3) :
    ContDiff ℝ ∞ (singleElectronFieldLift S G η z d) :=
  (physPartial_smooth d (smearChart_contDiff S hG η [(1, 0)] 0)).comp
    (contDiff_const.sub contDiff_id)

private theorem gradient_apply_eq_physPartial {Φ : Phys → ℝ} (w : Phys) (d : Fin 3) :
    gradient Φ w d = physPartial d Φ w := by
  rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]
  rfl

private theorem singleElectronFieldLift_eq_neg_neutralField (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z y : Phys) (d : Fin 3) :
    singleElectronFieldLift S G η z d y =
      -neutralField S G η [(1, 0)] (cellPoint S z - cellPoint S y) d := by
  unfold singleElectronFieldLift
  rw [← gradient_apply_eq_physPartial (Φ := smearChart S G η [(1, 0)] 0) (z - y) d]
  have hsg := congrArg (fun v : Phys => v d)
    (smeared_chart_gradient S hG η [(1, 0)] 0 (z - y))
  unfold smearChart
  rw [hsg]
  simp only [PiLp.neg_apply, zero_add]
  change -neutralField S G η [(1, 0)] (cellPoint S (z - y)) d = _
  rw [cellPoint_sub_eq]

private theorem neutralField_nil_cellPoint (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (z : Phys) (d : Fin 3) :
    neutralField S G η [] (cellPoint S z) d = 0 := by
  have hpot : smearChart S G η [] 0 = fun _ : Phys => (0 : ℝ) := by
    funext r
    unfold smearChart
    rw [smearedPotential_nil S hG η]
    rfl
  have hgrad := congrArg (fun v : Phys => v d) (smeared_chart_gradient S hG η [] 0 z)
  have h1 : physPartial d (smearChart S G η [] 0) z =
      -neutralField S G η [] (cellPoint S z) d := by
    rw [← gradient_apply_eq_physPartial (Φ := smearChart S G η [] 0) z d]
    unfold smearChart
    rw [hgrad]
    simp only [zero_add, PiLp.neg_apply]
    rfl
  have h2 : physPartial d (smearChart S G η [] 0) z = 0 := by
    rw [hpot]
    unfold physPartial
    simp [fderiv_const_apply]
  linarith

private theorem neutralField_neg_one_singleton (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (a : Cell) (z : Phys) (d : Fin 3) :
    neutralField S G η [((-1 : ℝ), a)] (cellPoint S z) d =
      -neutralField S G η [(1, 0)] (cellPoint S z - a) d := by
  have hpot : smearChart S G η [((-1 : ℝ), a)] 0 =
      fun r : Phys => (-1 : ℝ) * smearChart S G η [(1, 0)] 0 (r - chartPoint S 0 a) := by
    funext r
    unfold smearChart
    simp only [zero_add]
    change smearedPotential S G η [((-1 : ℝ), a)] (cellPoint S r) = _
    rw [smearedPotential_cons S hG η ((-1 : ℝ), a) [] (cellPoint S r),
      smearedPotential_nil S hG η, Pi.zero_apply, add_zero]
    dsimp only
    congr 2
    change cellPoint S r - a = cellPoint S (r - chartPoint S 0 a)
    rw [cellPoint_sub_eq, cellPoint_chartPoint]
  have hgrad := congrArg (fun v : Phys => v d)
    (smeared_chart_gradient S hG η [((-1 : ℝ), a)] 0 z)
  have h1 : physPartial d (smearChart S G η [((-1 : ℝ), a)] 0) z =
      -neutralField S G η [((-1 : ℝ), a)] (cellPoint S z) d := by
    rw [← gradient_apply_eq_physPartial (Φ := smearChart S G η [((-1 : ℝ), a)] 0) z d]
    unfold smearChart
    rw [hgrad]
    simp only [zero_add, PiLp.neg_apply]
    rfl
  have h2 : physPartial d (smearChart S G η [((-1 : ℝ), a)] 0) z =
      neutralField S G η [(1, 0)] (cellPoint S z - a) d := by
    rw [hpot, physPartial_const_mul, physPartial_comp_sub_right]
    have hs := singleElectronFieldLift_eq_neg_neutralField S hG η z (chartPoint S 0 a) d
    unfold singleElectronFieldLift at hs
    rw [hs, cellPoint_chartPoint]
    ring
  linarith

private theorem neutralField_electronCharges_eq_sum (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) {n : ℕ}
    (q : Fin n → Cell × Fin 2) (z : Phys) (d : Fin 3) :
    neutralField S G η (electronCharges q) (cellPoint S z) d =
      ∑ i : Fin n, -neutralField S G η [(1, 0)] (cellPoint S z - (q i).1) d := by
  induction n with
  | zero =>
    have hnil : electronCharges q = [] := by simp [electronCharges]
    rw [hnil, neutralField_nil_cellPoint S hG η z d]
    simp
  | succ m ih =>
    have hcons : electronCharges q =
        [((-1 : ℝ), (q 0).1)] ++ electronCharges (fun i : Fin m => q i.succ) := by
      simp [electronCharges, List.ofFn_succ]
    rw [hcons, neutralField_superpose S hG η, Pi.add_apply, PiLp.add_apply,
      neutralField_neg_one_singleton S hG η (q 0).1 z d,
      ih (fun i => q i.succ), Fin.sum_univ_succ]

/-! ### Uniform short- and long-range Hessian decay of the single-source smeared potential -/

private theorem lift_greenRep_ae_eq (S : Lattice) {G : Cell → ℝ}
    (g : GreenLocalRepresentative S G) :
    S.lift g.value =ᵐ[volume] S.lift G := by
  let D_tile : (Fin 3 → ℤ) → Set Phys := fun m =>
    hardyChartRegion S (centredChart S (fromCoord S (fun i => (m i : ℝ))))
  have hcover : (⋃ m : Fin 3 → ℤ, D_tile m) = Set.univ := by
    refine eq_univ_of_forall fun x => ?_
    let m : Fin 3 → ℤ := fun j => ⌈toCoord S x j - 1 / 2⌉
    refine mem_iUnion.mpr ⟨m, ?_⟩
    rw [mem_chartRegion_iff]
    intro j
    have hsub : toCoord S (x - fromCoord S (fun i => (m i : ℝ))) j =
        toCoord S x j - (m j : ℝ) := by
      rw [toCoord_sub', toCoord_fromCoord]
      rfl
    rw [hsub, mem_Ioc]
    have h1 : toCoord S x j - 1 / 2 ≤ (m j : ℝ) := Int.le_ceil _
    have h2 : (m j : ℝ) < toCoord S x j - 1 / 2 + 1 := Int.ceil_lt_add_one _
    exact ⟨by linarith, by linarith⟩
  have htile : ∀ m : Fin 3 → ℤ, S.lift g.value =ᵐ[volume.restrict (D_tile m)] S.lift G := by
    intro m
    let c_m := fromCoord S (fun i => (m i : ℝ))
    have hD_meas : MeasurableSet (D_tile m) := measurableSet_chartRegion S c_m
    have hmp : MeasurePreserving (chartPoint S c_m) (cellMeasure S)
        (volume.restrict (D_tile m)) :=
      measurePreserving_hardyChartPosition S (centredChart S c_m)
    have hqmp : QuasiMeasurePreserving (cellPoint S)
        (volume.restrict (D_tile m)) (cellMeasure S) := by
      refine ⟨(measurable_cellPoint S).aemeasurable,
        Measure.AbsolutelyContinuous.mk fun A hA hnull => ?_⟩
      rw [Measure.map_apply (measurable_cellPoint S) hA]
      have hchart : Measure.map (chartPoint S c_m) (cellMeasure S) (cellPoint S ⁻¹' A) =
          (volume.restrict (D_tile m)) (cellPoint S ⁻¹' A) := by
        rw [hmp.map_eq]
      rw [← hchart, Measure.map_apply hmp.measurable (hA.preimage (measurable_cellPoint S))]
      have hpre : chartPoint S c_m ⁻¹' (cellPoint S ⁻¹' A) = A := by
        ext θ
        simp [cellPoint_chartPoint]
      rwa [hpre]
    exact hqmp.ae_eq_comp (Measure.ae_smul_measure g.ae_eq _)
  have hunion : S.lift g.value =ᵐ[volume.restrict (⋃ m : Fin 3 → ℤ, D_tile m)] S.lift G :=
    (ae_restrict_iUnion_iff _ _).mpr htile
  rwa [hcover, Measure.restrict_univ] at hunion

private theorem smearChart_singleton_eq_lift_integral (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (g : GreenLocalRepresentative S G)
    (η : NeutralSmear) (w : Phys) :
    smearChart S G η [(1, 0)] 0 w =
      ∫ u : Phys, η.profile u * S.lift g.value (u + w) := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let q := cellPoint S w
  have hshift_fn : ∀ F : Phys → ℝ,
      (∫ u : Phys, η.profile u * F (u + w)) =
        ∫ z : Phys, η.profile (z - w) * F z := by
    intro F
    rw [← integral_add_right_eq_self (fun z : Phys => η.profile (z - w) * F z) w]
    simp only [add_sub_cancel_right]
  have hcongr :
      (∫ u : Phys, η.profile u * S.lift g.value (u + w)) =
        ∫ u : Phys, η.profile u * S.lift G (u + w) := by
    rw [hshift_fn (S.lift g.value), hshift_fn (S.lift G)]
    refine integral_congr_ae ?_
    filter_upwards [lift_greenRep_ae_eq S g] with z hz
    rw [hz]
  rw [hcongr]
  have hneg :
      (∫ u : Phys, η.profile u * S.lift G (u + w)) =
        ∫ r : Phys, η.profile r * G (q - toCell (toCoord S r)) := by
    rw [← integral_neg_eq_self (fun u : Phys => η.profile u * S.lift G (u + w)) volume]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [η.even r]
    congr 1
    have h1 : (-r) + w = w - r := by abel
    rw [h1]
    change G (cellPoint S (w - r)) = G (q - toCell (toCoord S r))
    rw [cellPoint_sub_eq]
    rfl
  rw [hneg, periodized_probe_pair S η (hG.1.comp_sub_left q)]
  unfold smearChart
  simp only [zero_add, smearedPotential, smearedCharge, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, one_mul, sub_zero, add_zero, cellMeasure, integral_smul_measure]
  congr 1
  change (∫ y : Cell, G y * periodizedSmear S η.profile (q - y) ∂μcell) = _
  rw [← integral_sub_left_eq_self
    (fun t : Cell => G t * periodizedSmear S η.profile (q - t)) μcell q]
  simp only [sub_sub_cancel, mul_comm]

private theorem smearChart_singleton_second_partial_bound (Λ : Lattice) (η : NeutralSmear)
    {δ r_η : ℝ} (hη : GreenSmear r_η η.profile)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2 * r_η ≤ δ) (d d' : Fin 3) :
    ∃ C_dd : ℝ, 0 ≤ C_dd ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
        IsPeriodicGreen (Λ.supercell l hl) G →
        ChartFits (Λ.supercell l hl) (4 * r_η) →
        ∀ w : Phys,
          (∀ j : Fin 3, |toCoord (Λ.supercell l hl) w j| ≤ 5 / 8) →
          |physPartial d' (physPartial d (smearChart (Λ.supercell l hl) G η [(1, 0)] 0)) w| ≤
            C_dd / (1 + ‖w‖) ^ 3 := by
  have hr_pos : 0 < r_η := hη.radius_pos
  -- From the smearing smallness and `greenInjectivityRadius_spec`, `8 * r_η < greenInjectivityRadius Λ`
  let r_inj := greenInjectivityRadius Λ
  have hr_inj : 0 < r_inj := (greenInjectivityRadius_spec Λ).1
  have h8r_lt : 8 * r_η < r_inj := by
    obtain ⟨n₀, hn₀, hlen⟩ := (greenInjectivityRadius_spec Λ).2.1
    have h1 := hsep n₀ hn₀
    change 8 * δ < ‖greenLatticeVector Λ n₀‖ at h1
    linarith
  obtain ⟨G₁, hG₁, -, -⟩ := periodicGreen_exists Λ
  obtain ⟨g₁⟩ := green_local_regular green_euclidean_regularity hG₁
  obtain ⟨_, _, hscaled⟩ := GreenLocalRepresentative.lower_scaled hG₁ g₁
    (by positivity : 0 < r_inj / 5) (by linarith : r_inj / 5 < r_inj / 4)
  -- Smooth global extension `H_ext` of `g₁.harmonicPart` agreeing on `closedBall 0 (r_inj / 2)`
  let β_H : ContDiffBump (0 : Phys) := ⟨r_inj / 2, 3 * r_inj / 4, by positivity, by linarith⟩
  let H_ext : Phys → ℝ := fun v => β_H v * g₁.harmonicPart v
  have hH_ext_smooth : ContDiff ℝ ∞ H_ext := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ ball (0 : Phys) r_inj
    · exact β_H.contDiff.contDiffAt.mul (g₁.harmonicSmooth.contDiffAt (isOpen_ball.mem_nhds hv))
    · have hout : v ∈ (closedBall (0 : Phys) (3 * r_inj / 4))ᶜ := fun hmem =>
        hv (closedBall_subset_ball (by linarith) hmem)
      have hev0 : H_ext =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with z hz
        have hβ0 : β_H z = 0 := Function.notMem_support.mp fun hm => by
          rw [β_H.support_eq] at hm
          exact hz (ball_subset_closedBall hm)
        dsimp [H_ext]
        rw [hβ0, zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev0
  -- Short-range bound components:
  -- (1) Euclidean Newton convolution `N_conv = (‖·‖⁻¹) ⋆ η.profile` is `C^∞` on `Phys`
  let K_newt : Phys → ℝ := fun u => ‖u‖⁻¹
  have hK_loc : LocallyIntegrable K_newt volume := K_loc
  let N_conv : Phys → ℝ := K_newt ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile
  have hN_smooth : ContDiff ℝ ∞ N_conv :=
    η.compact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK_loc η.smooth
  obtain ⟨M_N₀, hM_N₀⟩ := (isCompact_closedBall (0 : Phys) (2 * r_η)).exists_bound_of_continuousOn
    (physPartial_smooth d' (physPartial_smooth d hN_smooth)).continuous.continuousOn
  let M_N : ℝ := max M_N₀ 0
  -- (2) Global bound on `physPartial d' (physPartial d H_ext)` (compactly supported in `closedBall 0 (3 * r_inj / 4)`)
  obtain ⟨M_H₀, hM_H₀⟩ :=
    (isCompact_closedBall (0 : Phys) (3 * r_inj / 4)).exists_bound_of_continuousOn
      (physPartial_smooth d' (physPartial_smooth d hH_ext_smooth)).continuous.continuousOn
  let M_H : ℝ := max M_H₀ 0
  have hH_dd_le : ∀ v : Phys, |physPartial d' (physPartial d H_ext) v| ≤ M_H := by
    intro v
    by_cases hv : v ∈ closedBall (0 : Phys) (3 * r_inj / 4)
    · have h1 := hM_H₀ v hv
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left M_H₀ 0)
    · have hconst : ∀ z : Phys, 3 * r_inj / 4 ≤ ‖z‖ → H_ext z = 0 := by
        intro z hz
        have hβ0 : β_H z = 0 := Function.notMem_support.mp fun hm => by
          rw [β_H.support_eq, mem_ball, dist_zero_right] at hm
          change ‖z‖ < 3 * r_inj / 4 at hm
          linarith
        dsimp [H_ext]; rw [hβ0, zero_mul]
      have hnorm : 3 * r_inj / 4 ≤ ‖v‖ := le_of_lt (not_le.mp (by
        simpa [mem_closedBall, dist_zero_right] using hv))
      rw [physPartial_const_outside d' (physPartial_smooth d hH_ext_smooth)
        (physPartial_const_outside d hH_ext_smooth hconst) v hnorm, abs_zero]
      exact le_max_right M_H₀ 0
  -- (3) Quadratic background `Q_1(z) = (2π / (3 Λ.vol)) ‖z‖²` has constant second partial
  let Q₁ : Phys → ℝ := fun z => (2 * Real.pi / (3 * Λ.vol)) * ‖z‖ ^ 2
  have hQ₁_smooth : ContDiff ℝ ∞ Q₁ := contDiff_const.mul (contDiff_norm_sq ℝ)
  obtain ⟨M_Q₀, hM_Q₀⟩ := (isCompact_closedBall (0 : Phys) (4 * r_η)).exists_bound_of_continuousOn
    (physPartial_smooth d' (physPartial_smooth d hQ₁_smooth)).continuous.continuousOn
  let M_Q : ℝ := max M_Q₀ 0
  -- Long-range Green second-partial constant via `γ_d = (k ↦ if k = d then 1 else 0)`
  let γ_d : Fin 3 → ℕ := fun k => if k = d then 1 else 0
  have hγ_sum : ∑ i : Fin 3, γ_d i = 1 := by fin_cases d <;> decide
  have hγ_eq : ∀ F : Phys → ℝ, physCartesianDeriv γ_d F = physPartial d F := by
    intro F; fin_cases d <;> rfl
  obtain ⟨C_far, hCfar0, hCfar⟩ := supercell_green_partial_physCartesianDeriv_bound Λ d' γ_d
  let C_short : ℝ := M_N + M_H + M_Q
  let R_cut : ℝ := max (2 * r_η) 1
  let C_dd : ℝ :=
    max (C_short * (1 + 2 * r_η) ^ 3)
      (max ((8 * C_far / (2 * r_η) ^ 3) * (1 + R_cut) ^ 3) (64 * C_far))
  have hCdd0 : 0 ≤ C_dd := by
    dsimp [C_dd, C_short, M_N, M_H, M_Q]
    positivity
  refine ⟨C_dd, hCdd0, fun l hl {G} hG hFit_η w hw_coord => ?_⟩
  let S := Λ.supercell l hl
  obtain ⟨g⟩ := green_local_regular green_euclidean_regularity hG
  let Ψ_η := smearChart S G η [(1, 0)] 0
  have hΨ_int : ∀ y : Phys, Ψ_η y = ∫ u : Phys, η.profile u * S.lift g.value (u + y) :=
    smearChart_singleton_eq_lift_integral S hG g η
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hl_pos : 0 < (l : ℝ) := by linarith
  have hlinv_pos : 0 < (l : ℝ)⁻¹ := inv_pos.mpr hl_pos
  have hlinv_le1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl_ge1
  rcases le_or_gt ‖w‖ (2 * r_η) with hw_short | hw_long
  · -- Case A: Short range `‖w‖ ≤ 2 * r_η`
    let Φ_H : Phys → ℝ := fun z => (l : ℝ)⁻¹ * H_ext ((l : ℝ)⁻¹ • z)
    let Φ_Q : Phys → ℝ := fun z => (l : ℝ)⁻¹ ^ 3 * Q₁ z
    have hΦH_sm : ContDiff ℝ ∞ Φ_H :=
      contDiff_const.mul (hH_ext_smooth.comp (contDiff_id.const_smul (l : ℝ)⁻¹))
    have hΦQ_sm : ContDiff ℝ ∞ Φ_Q := contDiff_const.mul hQ₁_smooth
    let I_H : Phys → ℝ := fun y => ∫ u : Phys, η.profile u * Φ_H (u + y)
    let I_Q : Phys → ℝ := fun y => ∫ u : Phys, η.profile u * Φ_Q (u + y)
    have hEq_short : EqOn Ψ_η (fun y => (N_conv y + I_H y) + I_Q y)
        (ball (0 : Phys) (5 * r_η / 2)) := by
      intro y hy
      dsimp only
      rw [hΨ_int y]
      have hy_norm : ‖y‖ < 5 * r_η / 2 := by simpa [mem_ball, dist_zero_right] using hy
      -- Identify `N_conv y = ∫ u, η.profile u * ‖u + y‖⁻¹`
      have hN_eq : N_conv y = ∫ u : Phys, η.profile u * ‖u + y‖⁻¹ := by
        dsimp [N_conv]
        rw [convolution_eq_swap]
        simp only [ContinuousLinearMap.mul_apply']
        rw [← integral_neg_eq_self (fun t : Phys => K_newt (y - t) * η.profile t) volume]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp [K_newt]
        rw [η.even u, mul_comm]
        have heq : y - (-u) = u + y := by abel
        rw [heq]
      have hN_int : Integrable (fun u : Phys => η.profile u * ‖u + y‖⁻¹) volume := by
        have h1 : Integrable (fun r : Phys => η.profile r * K_newt (y - r)) volume :=
          η.compact.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
            η.smooth.continuous hK_loc y
        have h2 := (Measure.measurePreserving_neg (volume : Measure Phys)).integrable_comp_of_integrable h1
        refine h2.congr (Eventually.of_forall fun u => ?_)
        dsimp [Function.comp_apply, K_newt]
        rw [η.even u]
        have heq : y - (-u) = u + y := by abel
        rw [heq]
      have hH_int : Integrable (fun u : Phys => η.profile u * Φ_H (u + y)) volume :=
        (η.smooth.continuous.mul (hΦH_sm.continuous.comp
          (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
          η.compact.mul_right
      have hQ_int : Integrable (fun u : Phys => η.profile u * Φ_Q (u + y)) volume :=
        (η.smooth.continuous.mul (hΦQ_sm.continuous.comp
          (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
          η.compact.mul_right
      dsimp only [I_H, I_Q]
      have hNH_int :
          Integrable
            (fun a : Phys => η.profile a * ‖a + y‖⁻¹ + η.profile a * Φ_H (a + y)) volume :=
        hN_int.add hH_int
      rw [hN_eq, ← integral_add hN_int hH_int, ← integral_add hNH_int hQ_int]
      -- Agree almost everywhere in `u` (off the single point `u = -y`)
      have hnull : ({-y}ᶜ : Set Phys) ∈ ae (volume : Measure Phys) :=
        compl_mem_ae_iff.mpr (measure_singleton (-y))
      refine integral_congr_ae ?_
      filter_upwards [hnull] with u hu_ne
      by_cases hu_supp : u ∈ ball (0 : Phys) r_η
      · have huy0 : u + y ≠ 0 := by
          intro h0
          apply hu_ne
          rw [mem_singleton_iff]
          exact eq_neg_of_add_eq_zero_left h0
        have hu_norm : ‖u‖ < r_η := by simpa [mem_ball, dist_zero_right] using hu_supp
        have huy_norm : ‖u + y‖ < 7 * r_η / 2 :=
          (norm_add_le u y).trans_lt (by linarith)
        let v : Phys := (l : ℝ)⁻¹ • (u + y)
        have hv0 : v ≠ 0 := smul_ne_zero hlinv_pos.ne' huy0
        have hv_norm : ‖v‖ < r_inj / 2 := by
          dsimp [v]
          rw [norm_smul, Real.norm_of_nonneg hlinv_pos.le]
          calc
            (l : ℝ)⁻¹ * ‖u + y‖ ≤ 1 * ‖u + y‖ :=
              mul_le_mul_of_nonneg_right hlinv_le1 (norm_nonneg _)
            _ < r_inj / 2 := by linarith
        have hv_ball : v ∈ ball (0 : Phys) r_inj :=
          mem_ball_zero_iff.mpr (by linarith)
        have huy_off : u + y ∈ greenOffPole S := by
          intro hp
          obtain ⟨n, hn⟩ := (greenProjection_eq_zero_iff S (u + y)).mp hp
          have hv_off : v ∈ greenOffPole Λ := green_ball_offPole Λ hv_ball hv0
          apply hv_off
          rw [greenProjection_eq_zero_iff]
          refine ⟨n, ?_⟩
          dsimp [v]
          rw [← hn]
          dsimp [S]
          unfold greenLatticeVector fromCoord
          ext k
          dsimp [Lattice.supercell]
          simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hl_pos.ne', one_mul]
        have hsc := ((hscaled l hl hG g).1 (u + y) huy_off).1
        have hexp := g₁.expansion v hv_ball hv0
        have hβ1 : β_H v = 1 :=
          β_H.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hv_norm.le)
        have hH_eq : H_ext v = g₁.harmonicPart v := by
          dsimp [H_ext]; rw [hβ1, one_mul]
        have hvn_inv : (l : ℝ)⁻¹ * ‖v‖⁻¹ = ‖u + y‖⁻¹ := by
          dsimp [v]
          rw [norm_smul, Real.norm_of_nonneg hlinv_pos.le, mul_inv, inv_inv,
            ← mul_assoc, inv_mul_cancel₀ hl_pos.ne', one_mul]
        have hvn_sq : (l : ℝ)⁻¹ * ((2 * Real.pi / (3 * Λ.vol)) * ‖v‖ ^ 2) = Φ_Q (u + y) := by
          dsimp [v, Φ_Q, Q₁]
          rw [norm_smul, Real.norm_of_nonneg hlinv_pos.le]
          ring
        rw [hsc, hexp, ← hH_eq]
        dsimp [Φ_H, v] at hvn_inv hvn_sq ⊢
        linear_combination η.profile u * hvn_inv + η.profile u * hvn_sq
      · have hη0 : η.profile u = 0 :=
          Function.notMem_support.mp fun hm => hu_supp (hη.support_ball hm)
        simp [hη0]
    -- Smoothness of `I_H` and `I_Q` via `physPartial_smear_shift`
    have hIH_d : physPartial d I_H =
        fun y => ∫ u : Phys, η.profile u * physPartial d Φ_H (u + y) :=
      funext (physPartial_smear_shift hη.smooth hη.support_ball hΦH_sm d)
    have hIH_dd : physPartial d' (physPartial d I_H) =
        fun y => ∫ u : Phys, η.profile u * physPartial d' (physPartial d Φ_H) (u + y) := by
      rw [hIH_d]
      exact funext (physPartial_smear_shift hη.smooth hη.support_ball
        (physPartial_smooth d hΦH_sm) d')
    have hIQ_d : physPartial d I_Q =
        fun y => ∫ u : Phys, η.profile u * physPartial d Φ_Q (u + y) :=
      funext (physPartial_smear_shift hη.smooth hη.support_ball hΦQ_sm d)
    have hIQ_dd : physPartial d' (physPartial d I_Q) =
        fun y => ∫ u : Phys, η.profile u * physPartial d' (physPartial d Φ_Q) (u + y) := by
      rw [hIQ_d]
      exact funext (physPartial_smear_shift hη.smooth hη.support_ball
        (physPartial_smooth d hΦQ_sm) d')
    -- Note `I_H` and `I_Q` are `ContDiff ℝ ∞` via convolution with `η.profile`
    have hIH_sm : ContDiff ℝ ∞ I_H := by
      have hconv2 : I_H = η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Φ_H := by
        funext y
        dsimp [I_H]
        simp only [convolution_def, ContinuousLinearMap.mul_apply']
        rw [← integral_neg_eq_self (fun u : Phys => η.profile u * Φ_H (y - u)) volume]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [η.even u]
        have heq : y - (-u) = u + y := by abel
        rw [heq]
      rw [hconv2]
      exact η.compact.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) η.smooth
        hΦH_sm.continuous.locallyIntegrable
    have hIQ_sm : ContDiff ℝ ∞ I_Q := by
      have hconv2 : I_Q = η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Φ_Q := by
        funext y
        dsimp [I_Q]
        simp only [convolution_def, ContinuousLinearMap.mul_apply']
        rw [← integral_neg_eq_self (fun u : Phys => η.profile u * Φ_Q (y - u)) volume]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [η.even u]
        have heq : y - (-u) = u + y := by abel
        rw [heq]
      rw [hconv2]
      exact η.compact.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) η.smooth
        hΦQ_sm.continuous.locallyIntegrable
    have hw_in : w ∈ ball (0 : Phys) (5 * r_η / 2) :=
      mem_ball_zero_iff.mpr (by linarith)
    have hEq_d : EqOn (physPartial d Ψ_η)
        (fun y => (physPartial d N_conv y + physPartial d I_H y) + physPartial d I_Q y)
        (ball (0 : Phys) (5 * r_η / 2)) := by
      intro y hy
      rw [eqOn_physPartial_of_eqOn_open isOpen_ball hEq_short d hy,
        eqOn_physPartial_add_open isOpen_ball (hN_smooth.add hIH_sm).contDiffOn
          hIQ_sm.contDiffOn d hy]
      dsimp only
      rw [eqOn_physPartial_add_open isOpen_ball hN_smooth.contDiffOn hIH_sm.contDiffOn d hy]
    have hdd_w :
        physPartial d' (physPartial d Ψ_η) w =
          (physPartial d' (physPartial d N_conv) w +
            physPartial d' (physPartial d I_H) w) +
            physPartial d' (physPartial d I_Q) w := by
      rw [eqOn_physPartial_of_eqOn_open isOpen_ball hEq_d d' hw_in,
        eqOn_physPartial_add_open isOpen_ball
          ((physPartial_smooth d hN_smooth).add (physPartial_smooth d hIH_sm)).contDiffOn
          (physPartial_smooth d hIQ_sm).contDiffOn d' hw_in]
      dsimp only
      rw [eqOn_physPartial_add_open isOpen_ball
          (physPartial_smooth d hN_smooth).contDiffOn
          (physPartial_smooth d hIH_sm).contDiffOn d' hw_in]
    -- Bound each of the three pieces at `w` (`‖w‖ ≤ 2 * r_η`)
    have h1_N : |physPartial d' (physPartial d N_conv) w| ≤ M_N := by
      have h1 := hM_N₀ w (mem_closedBall_zero_iff.mpr hw_short)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left M_N₀ 0)
    have h1_H : |physPartial d' (physPartial d I_H) w| ≤ M_H := by
      rw [hIH_dd]
      have hΦH_dd : ∀ z : Phys,
          |physPartial d' (physPartial d Φ_H) z| ≤ M_H := by
        intro z
        have hd1 : physPartial d Φ_H =
            fun y => (l : ℝ)⁻¹ ^ 2 * physPartial d H_ext ((l : ℝ)⁻¹ • y) := by
          funext y
          dsimp [Φ_H]
          rw [physPartial_const_mul, physPartial_comp_smul, sq]
          ring
        have hd2 : physPartial d' (physPartial d Φ_H) z =
            (l : ℝ)⁻¹ ^ 3 * physPartial d' (physPartial d H_ext) ((l : ℝ)⁻¹ • z) := by
          rw [hd1, physPartial_const_mul, physPartial_comp_smul]
          ring
        rw [hd2, abs_mul, abs_of_nonneg (pow_nonneg hlinv_pos.le 3)]
        calc
          (l : ℝ)⁻¹ ^ 3 * |physPartial d' (physPartial d H_ext) ((l : ℝ)⁻¹ • z)|
            ≤ 1 * M_H := mul_le_mul (pow_le_one₀ hlinv_pos.le hlinv_le1)
              (hH_dd_le _) (abs_nonneg _) zero_le_one
          _ = M_H := one_mul _
      have hint_H : Integrable
          (fun u : Phys => η.profile u * physPartial d' (physPartial d Φ_H) (u + w)) volume :=
        (η.smooth.continuous.mul ((physPartial_smooth d' (physPartial_smooth d hΦH_sm)).continuous.comp
          (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
          η.compact.mul_right
      have hint_η : Integrable η.profile volume :=
        η.smooth.continuous.integrable_of_hasCompactSupport η.compact
      calc
        |∫ u : Phys, η.profile u * physPartial d' (physPartial d Φ_H) (u + w)|
          ≤ ∫ u : Phys, ‖η.profile u * physPartial d' (physPartial d Φ_H) (u + w)‖ :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ u : Phys, η.profile u * M_H := by
            refine integral_mono hint_H.norm (hint_η.mul_const M_H) fun u => ?_
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (η.nonneg u)]
            exact mul_le_mul_of_nonneg_left (hΦH_dd (u + w)) (η.nonneg u)
        _ = M_H := by rw [integral_mul_const, η.mass, one_mul]
    have h1_Q : |physPartial d' (physPartial d I_Q) w| ≤ M_Q := by
      rw [hIQ_dd]
      have hΦQ_dd : ∀ u : Phys, u ∈ ball (0 : Phys) r_η →
          |physPartial d' (physPartial d Φ_Q) (u + w)| ≤ M_Q := by
        intro u hu
        have hu_norm : ‖u‖ < r_η := by simpa [mem_ball, dist_zero_right] using hu
        have huw_ball : u + w ∈ closedBall (0 : Phys) (4 * r_η) :=
          mem_closedBall_zero_iff.mpr ((norm_add_le u w).trans (by linarith))
        have hd1 : physPartial d Φ_Q = fun y => (l : ℝ)⁻¹ ^ 3 * physPartial d Q₁ y :=
          funext (physPartial_const_mul ((l : ℝ)⁻¹ ^ 3) Q₁ d)
        have hd2 : physPartial d' (physPartial d Φ_Q) (u + w) =
            (l : ℝ)⁻¹ ^ 3 * physPartial d' (physPartial d Q₁) (u + w) := by
          rw [hd1]; exact physPartial_const_mul ((l : ℝ)⁻¹ ^ 3) (physPartial d Q₁) d' (u + w)
        rw [hd2, abs_mul, abs_of_nonneg (pow_nonneg hlinv_pos.le 3)]
        have hq := hM_Q₀ (u + w) huw_ball
        rw [Real.norm_eq_abs] at hq
        calc
          (l : ℝ)⁻¹ ^ 3 * |physPartial d' (physPartial d Q₁) (u + w)|
            ≤ 1 * M_Q := mul_le_mul (pow_le_one₀ hlinv_pos.le hlinv_le1)
              (hq.trans (le_max_left M_Q₀ 0)) (abs_nonneg _) zero_le_one
          _ = M_Q := one_mul _
      have hint_Q : Integrable
          (fun u : Phys => η.profile u * physPartial d' (physPartial d Φ_Q) (u + w)) volume :=
        (η.smooth.continuous.mul ((physPartial_smooth d' (physPartial_smooth d hΦQ_sm)).continuous.comp
          (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
          η.compact.mul_right
      have hint_η : Integrable η.profile volume :=
        η.smooth.continuous.integrable_of_hasCompactSupport η.compact
      calc
        |∫ u : Phys, η.profile u * physPartial d' (physPartial d Φ_Q) (u + w)|
          ≤ ∫ u : Phys, ‖η.profile u * physPartial d' (physPartial d Φ_Q) (u + w)‖ :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ u : Phys, η.profile u * M_Q := by
            refine integral_mono hint_Q.norm (hint_η.mul_const M_Q) fun u => ?_
            dsimp only
            by_cases hu : u ∈ ball (0 : Phys) r_η
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (η.nonneg u)]
              exact mul_le_mul_of_nonneg_left (hΦQ_dd u hu) (η.nonneg u)
            · have h0 : η.profile u = 0 :=
                Function.notMem_support.mp fun hm => hu (hη.support_ball hm)
              simp [h0]
        _ = M_Q := by rw [integral_mul_const, η.mass, one_mul]
    have htot_short : |physPartial d' (physPartial d Ψ_η) w| ≤ C_short := by
      rw [hdd_w]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add h1_N h1_H) h1_Q)
    have hpow_le : (1 + ‖w‖) ^ 3 ≤ (1 + 2 * r_η) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [le_div_iff₀ (by positivity)]
    calc
      |physPartial d' (physPartial d Ψ_η) w| * (1 + ‖w‖) ^ 3
        ≤ C_short * (1 + 2 * r_η) ^ 3 :=
          mul_le_mul htot_short hpow_le (by positivity) (by dsimp [C_short, M_N, M_H, M_Q]; positivity)
      _ ≤ C_dd := le_max_left _ _
  · -- Case B: Long range `2 * r_η < ‖w‖` under `ChartFits S (4 * r_η)`
    let β_w : ContDiffBump w := ⟨3 * r_η / 2, 7 * r_η / 4, by positivity, by linarith⟩
    let Φ_w : Phys → ℝ := fun z => β_w z * S.lift g.value z
    have hball_off : closedBall w (7 * r_η / 4) ⊆ greenOffPole S := by
      intro z hz
      have hzw : ‖z - w‖ ≤ 7 * r_η / 4 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hz_pos : 0 < ‖z‖ := by
        have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
          calc
            ‖w‖ = ‖z - (z - w)‖ := by congr 1; abel
            _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le _ _
        linarith
      refine mem_greenOffPole_of_toCoord_le S (norm_pos_iff.mp hz_pos) fun j => ?_
      have h2zw : ‖(2 : ℝ) • (z - w)‖ ≤ 4 * r_η := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      have hzw_coord := hFit_η ((2 : ℝ) • (z - w)) h2zw j
      rw [toCoord_smul', Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hzw_coord
      have hz_eq : z = w + (z - w) := by abel
      rw [hz_eq, toCoord_add', Pi.add_apply]
      exact (abs_add_le _ _).trans (by linarith [hw_coord j])
    have hΦw_sm : ContDiff ℝ ∞ Φ_w := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ greenOffPole S
      · exact β_w.contDiff.contDiffAt.mul
          (g.smooth.contDiffAt ((isOpen_greenOffPole S).mem_nhds hz))
      · have hout : z ∈ (closedBall w (7 * r_η / 4))ᶜ := fun hm => hz (hball_off hm)
        have hev0 : Φ_w =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with y hy
          have hβ0 : β_w y = 0 := Function.notMem_support.mp fun hm => by
            rw [β_w.support_eq] at hm
            exact hy (ball_subset_closedBall hm)
          dsimp [Φ_w]; rw [hβ0, zero_mul]
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev0
    let I_w : Phys → ℝ := fun y => ∫ u : Phys, η.profile u * Φ_w (u + y)
    have hEq_long : EqOn Ψ_η I_w (ball w (r_η / 2)) := by
      intro y hy
      rw [hΨ_int y]
      dsimp [I_w]
      have hyw : ‖y - w‖ < r_η / 2 := by simpa [mem_ball, dist_eq_norm] using hy
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu : u ∈ ball (0 : Phys) r_η
      · have hu_norm : ‖u‖ < r_η := by simpa [mem_ball, dist_zero_right] using hu
        have huw : u + y ∈ closedBall w (3 * r_η / 2) := by
          rw [mem_closedBall, dist_eq_norm]
          calc
            ‖(u + y) - w‖ = ‖u + (y - w)‖ := by congr 1; abel
            _ ≤ ‖u‖ + ‖y - w‖ := norm_add_le _ _
            _ ≤ 3 * r_η / 2 := by linarith
        dsimp [Φ_w]
        rw [β_w.one_of_mem_closedBall huw, one_mul]
      · have h0 : η.profile u = 0 :=
          Function.notMem_support.mp fun hm => hu (hη.support_ball hm)
        simp [h0]
    have hw_in : w ∈ ball w (r_η / 2) := mem_ball_self (half_pos hr_pos)
    have hIw_d : physPartial d I_w =
        fun y => ∫ u : Phys, η.profile u * physPartial d Φ_w (u + y) :=
      funext (physPartial_smear_shift hη.smooth hη.support_ball hΦw_sm d)
    have hIw_dd : physPartial d' (physPartial d I_w) w =
        ∫ u : Phys, η.profile u * physPartial d' (physPartial d Φ_w) (u + w) := by
      rw [hIw_d]
      exact physPartial_smear_shift hη.smooth hη.support_ball (physPartial_smooth d hΦw_sm) d' w
    have hΨ_dd_eq : physPartial d' (physPartial d Ψ_η) w =
        physPartial d' (physPartial d I_w) w :=
      eqOn_physPartial_of_eqOn_open isOpen_ball
        (eqOn_physPartial_of_eqOn_open isOpen_ball hEq_long d) d' hw_in
    -- Pointwise bound `|physPartial d' (physPartial d Φ_w) (u + w)| ≤ 8 * C_far / ‖w‖ ^ 3` for `u ∈ ball 0 r_η`
    have hpt_far : ∀ u : Phys, u ∈ ball (0 : Phys) r_η →
        |physPartial d' (physPartial d Φ_w) (u + w)| ≤ (8 * C_far) / ‖w‖ ^ 3 := by
      intro u hu
      have hu_norm : ‖u‖ < r_η := by simpa [mem_ball, dist_zero_right] using hu
      have huw_in : u + w ∈ ball w (3 * r_η / 2) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
        linarith
      have hEq_Φg : EqOn Φ_w (S.lift g.value) (ball w (3 * r_η / 2)) := fun z hz => by
        dsimp [Φ_w]
        rw [β_w.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
      have hdd_eq_g :
          physPartial d' (physPartial d Φ_w) (u + w) =
            physPartial d' (physCartesianDeriv γ_d (S.lift g.value)) (u + w) := by
        rw [hγ_eq]
        exact eqOn_physPartial_of_eqOn_open isOpen_ball
          (eqOn_physPartial_of_eqOn_open isOpen_ball hEq_Φg d) d' huw_in
      rw [hdd_eq_g]
      have huw_lb : (1 / 2 : ℝ) * ‖w‖ ≤ ‖u + w‖ := by
        have htri : ‖w‖ ≤ ‖u + w‖ + ‖u‖ := by
          calc
            ‖w‖ = ‖(u + w) - u‖ := by congr 1; abel
            _ ≤ ‖u + w‖ + ‖u‖ := norm_sub_le _ _
        linarith
      have hw_pos : 0 < ‖w‖ := lt_trans (by positivity : 0 < 2 * r_η) hw_long
      have huw_pos : 0 < ‖u + w‖ := lt_of_lt_of_le (by positivity) huw_lb
      have huw_coord : ∀ j : Fin 3, |toCoord S (u + w) j| ≤ 3 / 4 := by
        intro j
        have h2u : ‖(2 : ℝ) • u‖ ≤ 4 * r_η := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith
        have hu_c := hFit_η ((2 : ℝ) • u) h2u j
        rw [toCoord_smul', Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hu_c
        rw [toCoord_add', Pi.add_apply]
        exact (abs_add_le _ _).trans (by linarith [hw_coord j])
      have hbd := hCfar l hl hG g (u + w) (norm_pos_iff.mp huw_pos) huw_coord
      rw [hγ_sum] at hbd
      calc
        |physPartial d' (physCartesianDeriv γ_d (S.lift g.value)) (u + w)|
          ≤ C_far / ‖u + w‖ ^ 3 := hbd
        _ ≤ C_far / ((1 / 2 : ℝ) * ‖w‖) ^ 3 :=
            div_le_div_of_nonneg_left hCfar0
              (pow_pos (by positivity : 0 < (1 / 2 : ℝ) * ‖w‖) 3)
              (pow_le_pow_left₀ (by positivity) huw_lb 3)
        _ = (8 * C_far) / ‖w‖ ^ 3 := by ring
    have hint_w : Integrable
        (fun u : Phys => η.profile u * physPartial d' (physPartial d Φ_w) (u + w)) volume :=
      (η.smooth.continuous.mul ((physPartial_smooth d' (physPartial_smooth d hΦw_sm)).continuous.comp
        (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
        η.compact.mul_right
    have hint_η : Integrable η.profile volume :=
      η.smooth.continuous.integrable_of_hasCompactSupport η.compact
    have hfar_raw : |physPartial d' (physPartial d Ψ_η) w| ≤ (8 * C_far) / ‖w‖ ^ 3 := by
      rw [hΨ_dd_eq, hIw_dd]
      calc
        |∫ u : Phys, η.profile u * physPartial d' (physPartial d Φ_w) (u + w)|
          ≤ ∫ u : Phys, ‖η.profile u * physPartial d' (physPartial d Φ_w) (u + w)‖ :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ u : Phys, η.profile u * ((8 * C_far) / ‖w‖ ^ 3) := by
            refine integral_mono hint_w.norm (hint_η.mul_const _) fun u => ?_
            dsimp only
            by_cases hu : u ∈ ball (0 : Phys) r_η
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (η.nonneg u)]
              exact mul_le_mul_of_nonneg_left (hpt_far u hu) (η.nonneg u)
            · have h0 : η.profile u = 0 :=
                Function.notMem_support.mp fun hm => hu (hη.support_ball hm)
              simp [h0]
        _ = (8 * C_far) / ‖w‖ ^ 3 := by rw [integral_mul_const, η.mass, one_mul]
    -- Convert `(8 * C_far) / ‖w‖ ^ 3` into `C_dd / (1 + ‖w‖) ^ 3` for `2 * r_η < ‖w‖`
    rcases le_or_gt ‖w‖ R_cut with hw_mid | hw_vfar
    · have h1 : (8 * C_far) / ‖w‖ ^ 3 ≤ (8 * C_far) / (2 * r_η) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) 3)
          (pow_le_pow_left₀ (by positivity) hw_long.le 3)
      have hpow_le : (1 + ‖w‖) ^ 3 ≤ (1 + R_cut) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      rw [le_div_iff₀ (by positivity)]
      calc
        |physPartial d' (physPartial d Ψ_η) w| * (1 + ‖w‖) ^ 3
          ≤ ((8 * C_far) / (2 * r_η) ^ 3) * (1 + R_cut) ^ 3 :=
            mul_le_mul (hfar_raw.trans h1) hpow_le (by positivity) (by positivity)
        _ ≤ C_dd := (le_max_left _ _).trans (le_max_right _ _)
    · have hw_gt1 : 1 < ‖w‖ := lt_of_le_of_lt (le_max_right (2 * r_η) 1) hw_vfar
      have h1add : 1 + ‖w‖ ≤ 2 * ‖w‖ := by linarith
      calc
        |physPartial d' (physPartial d Ψ_η) w|
          ≤ (8 * C_far) / ‖w‖ ^ 3 := hfar_raw
        _ = (64 * C_far) / (2 * ‖w‖) ^ 3 := by ring
        _ ≤ (64 * C_far) / (1 + ‖w‖) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) h1add 3)
        _ ≤ C_dd / (1 + ‖w‖) ^ 3 :=
            div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (by positivity)

end ThermalCrystals.Ground.FieldWeightedJets
