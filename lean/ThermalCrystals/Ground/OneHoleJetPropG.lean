import ThermalCrystals.Ground.OneHoleJetTailWeightReps
import ThermalCrystals.Ground.OneHoleJetRowMean
import ThermalCrystals.Ground.TheoremJTagMultCentre

/-! # Prop G: interior bounds on the one-tag increment

On the support of the one-hole mask, the one-tag increment `twoHoleOneTagIncrement` at the
receiver has every derivative of positive order bounded by a constant times the field
amplitude `𝔐 = oneHoleFieldFn`, uniformly on a fixed physical ball, in large cells, in the
ground mixture and in the Green representative.

* `oneHoleJet_regularTag_tensor`: at every interior point `x₀`, the `(d+1)`-st derivative of the
  smeared one-tag potential `normingRegularTag` is the average of the restored field on the
  ball `B(c + x₀, r)` against the `d`-th derivative of a radial smear. This is the centre
  formula `norming_pointTaylor_field_integral` moved to `x₀`, for any spectator count.
* `oneHoleJet_regularTag_deriv_le`: that derivative is at most `A · B (vol + 1) / 2`, if the
  field's `L²` mass on the ball is at most `A²`. The bound is linear in `A`.
* `oneHoleJet_increment_eq_regularTag`: on the clear chart the increment is the smeared
  potential minus its value at the centre.
* `mem_oneHoleSupport_of_smoothRep_ne_zero`: where the smooth mask is nonzero, every
  spectator lies outside the hole.
* `oneHoleJet_increment_jets`: **Prop G**.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary SpectatorSymbol Transport
open private greenProjection_add greenProjection_zero from ThermalCrystals.GreenLocalRepresentative

section
variable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
local notation "S" => Λ.supercell l hl

/-- **The kernel formula at an interior point.** -/
theorem oneHoleJet_regularTag_tensor {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (hρ : ρ < greenInjectivityRadius S) {n : ℕ} (c : Phys) (q : SectorConfig n)
    {r : ℝ} {κ : Phys → ℝ} (hκ : GreenSmear r κ) (hs : r ≤ ρ) {a : ℝ}
    (hi : a ≤ greenInjectivityRadius S)
    (clearE : ∀ x : Phys, ‖x‖ < a → ∀ i,
      TorusDistGe S ρ ((q i).1 - (greenProjection S c + greenProjection S x)))
    (clearN : ∀ x : Phys, ‖x‖ < a → ∀ j t, nucleusCell M l hl j t ≠ greenProjection S c →
      TorusDistGe S ρ ((greenProjection S c + greenProjection S x) - nucleusCell M l hl j t))
    (x₀ : Phys) (hx₀ : ‖x₀‖ + r < a) (d : ℕ) (dir : Fin (d+1) → Phys) :
    iteratedFDeriv ℝ (d+1) (normingRegularTag M l hl G η (greenProjection S c)
        (fun i => (q i).1)) x₀ dir =
      ∫ t in closedBall (0 : Phys) r, inner ℝ
        (twoHoleRestoredIonic M l hl G η c (twoHoleSiteCharge M l hl (greenProjection S c))
            ((c + x₀) + t) +
          neutralField S G η (List.ofFn fun i => (-1, (q i).1)) (greenProjection S ((c + x₀) + t)))
        (dir (Fin.last d)) * iteratedFDeriv ℝ d κ (-t) (Fin.init dir) := by
  let X := greenProjection S c
  let P := normingRegularTag M l hl G η X (fun i => (q i).1)
  have sm : ContDiff ℝ ∞ P := normingRegularTag_smooth M l hl hG η hη X q
  let P' := fun y => P (x₀ + y)
  have sm' : ContDiff ℝ ∞ P' := sm.comp (contDiff_const.add contDiff_id)
  let C := -(((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ))*(pointShortMass κ/(S).vol))
  have hgap : 0 < a - (‖x₀‖ + r) := by linarith
  have mean : ∀ᶠ y : Phys in 𝓝 0, (∫ t, P' (y+t) ∂twoHoleRadialLaw κ) = P' y - C := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hgap)] with y hy
    have hy' : ‖x₀ + y‖ + r < a := by
      have := mem_ball_zero_iff.mp hy
      linarith [norm_add_le x₀ y]
    have e := normingRegularTag_radial M l hl hG g η hη hρ X q hκ hs hi clearE clearN
      (x₀ + y) hy'
    dsimp only at e
    simp only [P', ← add_assoc]
    rw [e]
    ring
  have tensor := norming_radial_tensor sm' hκ C mean d dir
  have shift : iteratedFDeriv ℝ (d+1) P' 0 = iteratedFDeriv ℝ (d+1) P x₀ := by
    simp only [P']
    rw [iteratedFDeriv_comp_add_left, add_zero]
  rw [shift] at tensor
  rw [tensor]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro t _
  dsimp only
  have dP : fderiv ℝ P' t = fderiv ℝ P (x₀ + t) := by
    simp only [P']
    rw [fderiv_comp_add_left]
  rw [dP, ← inner_gradient_left]
  have gr := normingRegularTag_gradient M l hl hG η hη c (fun i => (q i).1) (x₀ + t)
  dsimp only at gr
  change inner ℝ (gradient (normingRegularTag M l hl G η (greenProjection S c) _) (x₀ + t)) _ * _ = _
  rw [gr, add_assoc]

/-- **The interior derivative bound, linear in the field.** If the restored field has `L²`
mass at most `A²` on the ball `B(c + x₀, r)`, the `(d+1)`-st derivative of the smeared one-tag
potential at `x₀` is at most `A · B (vol B_r + 1) / 2`. -/
theorem oneHoleJet_regularTag_deriv_le {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (hρ : ρ < greenInjectivityRadius S) {n : ℕ} (c : Phys) (q : SectorConfig n)
    {r : ℝ} {κ : Phys → ℝ} (hκ : GreenSmear r κ) (hs : r ≤ ρ) {a : ℝ}
    (hi : a ≤ greenInjectivityRadius S)
    (clearE : ∀ x : Phys, ‖x‖ < a → ∀ i,
      TorusDistGe S ρ ((q i).1 - (greenProjection S c + greenProjection S x)))
    (clearN : ∀ x : Phys, ‖x‖ < a → ∀ j t, nucleusCell M l hl j t ≠ greenProjection S c →
      TorusDistGe S ρ ((greenProjection S c + greenProjection S x) - nucleusCell M l hl j t))
    (x₀ : Phys) (hx₀ : ‖x₀‖ + r < a) (d : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, ‖iteratedFDeriv ℝ d κ z‖ ≤ B) {A : ℝ} (hA : 0 < A)
    (hmass : ∫ s in closedBall (c + x₀) r,
        ‖twoHoleRestoredIonic M l hl G η c (twoHoleSiteCharge M l hl (greenProjection S c)) s +
          neutralField S G η (List.ofFn fun i => (-1, (q i).1)) (greenProjection S s)‖ ^ 2 ≤ A ^ 2) :
    ‖iteratedFDeriv ℝ (d+1) (normingRegularTag M l hl G η (greenProjection S c)
        (fun i => (q i).1)) x₀‖ ≤
      A * (B * ((volume (closedBall (0 : Phys) r)).toReal + 1) / 2) := by
  let F : Phys → Phys := fun s =>
    twoHoleRestoredIonic M l hl G η c (twoHoleSiteCharge M l hl (greenProjection S c)) s +
      neutralField S G η (List.ofFn fun i => (-1, (q i).1)) (greenProjection S s)
  have hF : Continuous F :=
    (twoHoleRestoredIonic_smooth M hl hG η hη c _).continuous.add
      (twoHole_smearField_smooth S hG η _).continuous
  have hE : Continuous fun s => A⁻¹ • F s := hF.const_smul A⁻¹
  have hvol : 0 ≤ (volume (closedBall (0 : Phys) r)).toReal := ENNReal.toReal_nonneg
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [oneHoleJet_regularTag_tensor M l hl hG g η hη hρ c q hκ hs hi clearE clearN x₀ hx₀ d v,
    Real.norm_eq_abs]
  have avg := abs_kernelAverage_le hE (r := r) (c + x₀) d hB0 hB v
  have scale : (∫ z in closedBall (0 : Phys) r,
      inner ℝ (A⁻¹ • F ((c + x₀) + z)) (v (Fin.last d)) * iteratedFDeriv ℝ d κ (-z) (Fin.init v)) =
      A⁻¹ * ∫ z in closedBall (0 : Phys) r,
        inner ℝ (F ((c + x₀) + z)) (v (Fin.last d)) * iteratedFDeriv ℝ d κ (-z) (Fin.init v) := by
    rw [← integral_const_mul]
    congr 1
    funext z
    rw [real_inner_smul_left]
    ring
  have mass : ∫ t in closedBall (c + x₀) r, ‖A⁻¹ • F t‖ ^ 2 ≤ 1 := by
    have e : (fun t => ‖A⁻¹ • F t‖ ^ 2) = fun t => (A⁻¹) ^ 2 * ‖F t‖ ^ 2 := by
      funext t
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
    rw [e, integral_const_mul]
    calc (A⁻¹) ^ 2 * ∫ t in closedBall (c + x₀) r, ‖F t‖ ^ 2 ≤ (A⁻¹) ^ 2 * A ^ 2 :=
          mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hA.ne', one_pow]
  rw [scale, abs_mul, abs_of_pos (inv_pos.mpr hA)] at avg
  have hP : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  have step : B * ((volume (closedBall (0 : Phys) r)).toReal +
      ∫ t in closedBall (c + x₀) r, ‖A⁻¹ • F t‖ ^ 2) / 2 * ∏ i, ‖v i‖ ≤
      B * ((volume (closedBall (0 : Phys) r)).toReal + 1) / 2 * ∏ i, ‖v i‖ := by
    apply mul_le_mul_of_nonneg_right _ hP
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith) hB0
  have key := avg.trans step
  rw [inv_mul_le_iff₀ hA] at key
  calc _ ≤ A * (B * ((volume (closedBall (0 : Phys) r)).toReal + 1) / 2 * ∏ i, ‖v i‖) := key
    _ = _ := by ring

/-- On the clear chart the one-tag increment is the smeared one-tag potential minus its value
at the centre. -/
theorem oneHoleJet_increment_eq_regularTag {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (hρ : ρ < greenInjectivityRadius S) {n : ℕ} (X : Cell) (q : SectorConfig n) {a : ℝ}
    (hi : a ≤ greenInjectivityRadius S) (ha : 0 < a)
    (clearE : ∀ x : Phys, ‖x‖ < a → ∀ i, TorusDistGe S ρ ((q i).1 - (X + greenProjection S x)))
    (clearN : ∀ x : Phys, ‖x‖ < a → ∀ j t, nucleusCell M l hl j t ≠ X →
      TorusDistGe S ρ ((X + greenProjection S x) - nucleusCell M l hl j t))
    (x : Phys) (hx : ‖x‖ < a) :
    twoHoleOneTagIncrement M l hl g X x q =
      normingRegularTag M l hl G η X (fun i => (q i).1) x -
        normingRegularTag M l hl G η X (fun i => (q i).1) 0 := by
  have e₁ := normingRegularTag_eq_regular M l hl hG g η hη hρ X q x
    (hx.trans_le hi) (clearE x hx) (clearN x hx)
  have h0 : ‖(0 : Phys)‖ < a := by simpa using ha
  have e₀ := normingRegularTag_eq_regular M l hl hG g η hη hρ X q 0
    (h0.trans_le hi) (clearE 0 h0) (clearN 0 h0)
  rw [e₁, e₀, twoHoleOneTagIncrement]
  simp only [greenProjection_zero, add_zero]
  ring

end

/-- Where the smooth one-hole mask is nonzero, every spectator lies outside the hole. -/
theorem mem_oneHoleSupport_of_smoothRep_ne_zero {c : Cell} {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    {q : SectorConfig n} (h : oneHoleSmoothRep c δ n q ≠ 0) :
    ((0 : ℕ), (0 : Fin 2), q) ∈ oneHoleSupport c δ n := by
  intro i
  by_contra hlt
  apply h
  change ∏ i : Fin n, holeFactor c δ (q i).1 = 0
  exact Finset.prod_eq_zero (Finset.mem_univ i) (holeFactor_eq_zero hδ (not_le.mp hlt))

/-- The `L²` mass of the restored field on the observation ball is at most the square of the
one-hole field amplitude. -/
theorem GroundCell.oneHoleField_mass_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (η : NeutralSmear) (c : Phys) (r_obs : ℝ)
    (y : Fin (spectators M l) → Cell) :
    (∫ s in closedBall c r_obs,
        ‖twoHoleRestoredIonic M l hl E.cell.green η c
            (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)) s +
          neutralField (Λ.supercell l hl) E.cell.green η (List.ofFn fun i => (-1, y i))
            (greenProjection (Λ.supercell l hl) s)‖ ^ 2) ≤
      (E.oneHoleFieldFn η c r_obs y) ^ 2 := by
  set A := ∫ s in closedBall c r_obs,
    ‖twoHoleRestoredIonic M l hl E.cell.green η c
        (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)) s +
      neutralField (Λ.supercell l hl) E.cell.green η (List.ofFn fun i => (-1, y i))
        (greenProjection (Λ.supercell l hl) s)‖ ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_closedBall fun s _ => sq_nonneg _
  have h : E.oneHoleFieldFn η c r_obs y = Real.sqrt (1 + (A + ∫ s in (∅ : Set Phys),
      ‖twoHoleRestoredIonic M l hl E.cell.green η c
          (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)) s +
        neutralField (Λ.supercell l hl) E.cell.green η (List.ofFn fun i => (-1, y i))
          (greenProjection (Λ.supercell l hl) s)‖ ^ 2)) := rfl
  rw [h, Measure.restrict_empty, integral_zero_measure, add_zero,
    Real.sq_sqrt (by positivity)]
  linarith

/-- **The clear chart of the receiver.** Where the smooth one-hole mask at width `δ/l` is
nonzero, every spectator and every other nucleus is at torus distance at least `ρ` from each
point of the physical ball of radius `r_obs + ρ` about the receiver, in all large cells. -/
theorem oneHoleJet_clear_chart {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {δ : ℝ}
    (hδ : 0 < δ) {d_c : ℝ} (sep : ∀ p, crystalNucleus M p = c ∨ d_c ≤ ‖c - crystalNucleus M p‖)
    {ρ r_obs : ℝ} (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ d_c) :
    ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (q : SectorConfig (spectators M l)),
      oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (spectators M l) q ≠ 0 →
      r_obs + ρ < greenInjectivityRadius (Λ.supercell l hl) ∧
      (∀ y : Phys, ‖y‖ < r_obs + ρ → ∀ i, TorusDistGe (Λ.supercell l hl) ρ
        ((q i).1 - (greenProjection (Λ.supercell l hl) c + greenProjection (Λ.supercell l hl) y))) ∧
      (∀ y : Phys, ‖y‖ < r_obs + ρ → ∀ j t,
        nucleusCell M l hl j t ≠ greenProjection (Λ.supercell l hl) c →
        TorusDistGe (Λ.supercell l hl) ρ ((greenProjection (Λ.supercell l hl) c +
          greenProjection (Λ.supercell l hl) y) - nucleusCell M l hl j t)) := by
  obtain ⟨Li, inj⟩ := exists_supercell_injectivity_gt Λ (r_obs + ρ)
  refine ⟨Li, fun l hl hL q hq => ⟨inj l hl hL, ?_, ?_⟩⟩
  · intro y hy i
    have lpos : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
    have hsupp := mem_oneHoleSupport_of_smoothRep_ne_zero (div_pos hδ lpos) hq
    have ex : dist (c + y) c ≤ r_obs + ρ := by simpa [dist_eq_norm] using hy.le
    have fit : ‖toCoordCLM Λ‖ * ((r_obs + ρ) + ρ) < 2 * δ := by
      have : (r_obs + ρ) + ρ = r_obs + 2 * ρ := by ring
      rw [this]
      linarith
    have h := oneHoleSupport_excludes_packet hl ex fit hsupp i
    rwa [greenProjection_add] at h
  · intro y hy j t hne
    have h := twoHole_nuclear_clearance M l hl (c := c) (x := y) (r := ρ) sep
      (by linarith) j t hne
    rwa [greenProjection_add] at h

/-- **Prop G: interior bounds on the one-tag increment.** Let the observation ball and the
smear fit the hole, `‖t‖ (r_obs + 2ρ) < δ`, and clear the other nuclei,
`r_obs + 2ρ ≤ d_c`. Then on the physical ball of radius `r_obs / 2`, every derivative of
positive order of the one-tag increment at the receiver is at most a constant times the field
amplitude, wherever the smooth one-hole mask at width `δ/l` is nonzero. The cell threshold does
not depend on the order, and the constants do not depend on the cell, the ground mixture, the
Green representative or the spectators. -/
theorem oneHoleJet_increment_jets {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {δ : ℝ}
    (hδ : 0 < δ) {d_c : ℝ} (sep : ∀ p, crystalNucleus M p = c ∨ d_c ≤ ‖c - crystalNucleus M p‖)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ d_c) :
    ∃ L₀ : ℕ, ∀ d : ℕ, ∃ K ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (q : SectorConfig (spectators M l)),
      oneHoleSmoothRep (cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (spectators M l) q ≠ 0 →
      ∀ x : Phys, ‖x‖ < r_obs / 2 →
        ‖iteratedFDeriv ℝ (d+1) (fun x => twoHoleOneTagIncrement M l hl g
            (cellPoint (Λ.supercell l hl) c) x q) x‖ ≤
          K * E.oneHoleFieldFn η c r_obs (fun i => (q i).1) := by
  have hρ0 : 0 < ρ := hη.radius_pos
  obtain ⟨r, hr0, hrρ, hrobs⟩ : ∃ r, 0 < r ∧ r ≤ ρ ∧ r ≤ r_obs / 2 :=
    ⟨min ρ (r_obs / 2), lt_min hρ0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨κ, hκ⟩ := exists_greenSmear hr0
  have CC := oneHoleJet_clear_chart M c hδ sep hfit hclear
  obtain ⟨Li, chart⟩ := CC
  refine ⟨Li, fun d => ?_⟩
  obtain ⟨B, hB0, hB⟩ := GreenSmear.exists_iteratedFDeriv_bound hκ d
  refine ⟨B * ((volume (closedBall (0 : Phys) r)).toReal + 1) / 2, by positivity, ?_⟩
  intro l hl hL E g q hq x hx
  let S := Λ.supercell l hl
  obtain ⟨hinj, clearE, clearN⟩ := chart l hl hL q hq
  have hi : r_obs + ρ ≤ greenInjectivityRadius S := hinj.le
  have hρi : ρ < greenInjectivityRadius S := by linarith
  have hxa : ‖x‖ < r_obs + ρ := by linarith [hρ0]
  have heq : (fun y => twoHoleOneTagIncrement M l hl g (cellPoint S c) y q) =ᶠ[𝓝 x]
      fun y => normingRegularTag M l hl E.cell.green η (greenProjection S c) (fun i => (q i).1) y -
        normingRegularTag M l hl E.cell.green η (greenProjection S c) (fun i => (q i).1) 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxa)] with y hy
    exact oneHoleJet_increment_eq_regularTag M l hl E.cell.green_eq g η hη hρi
      (greenProjection S c) q hi (by linarith) clearE clearN y (mem_ball_zero_iff.mp hy)
  have sm := normingRegularTag_smooth M l hl E.cell.green_eq η hη (greenProjection S c) q
  rw [heq.iteratedFDeriv ℝ (d+1) |>.eq_of_nhds,
    fun_iteratedFDeriv_sub_apply (sm.contDiffAt.of_le (by simp)) contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d), Pi.zero_apply, sub_zero]
  have hM := E.one_le_oneHoleFieldFn η c r_obs (fun i => (q i).1)
  have hmass : ∫ s in closedBall (c + x) r,
      ‖twoHoleRestoredIonic M l hl E.cell.green η c (twoHoleSiteCharge M l hl (greenProjection S c)) s +
        neutralField S E.cell.green η (List.ofFn fun i => (-1, (q i).1)) (greenProjection S s)‖ ^ 2 ≤
      (E.oneHoleFieldFn η c r_obs (fun i => (q i).1)) ^ 2 := by
    refine le_trans (setIntegral_mono_set ?_ ?_ ?_) (E.oneHoleField_mass_le η c r_obs _)
    · have hF : Continuous fun s => twoHoleRestoredIonic M l hl E.cell.green η c
          (twoHoleSiteCharge M l hl (greenProjection S c)) s +
          neutralField S E.cell.green η (List.ofFn fun i => (-1, (q i).1)) (greenProjection S s) :=
        (twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c _).continuous.add
          (twoHole_smearField_smooth S E.cell.green_eq η _).continuous
      exact (hF.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    · exact ae_of_all _ fun s => sq_nonneg _
    · refine Eventually.of_forall fun s hs => ?_
      have hs' := mem_closedBall.mp hs
      apply mem_closedBall.mpr
      calc dist s c ≤ dist s (c + x) + dist (c + x) c := dist_triangle _ _ _
        _ ≤ r + ‖x‖ := by
          gcongr
          simp [dist_eq_norm]
        _ ≤ r_obs := by linarith
  have bound := oneHoleJet_regularTag_deriv_le M l hl E.cell.green_eq g η hη hρi c q hκ hrρ hi
    clearE clearN x (by linarith) d hB0 hB (zero_lt_one.trans_le hM) hmass
  calc _ ≤ _ := bound
    _ = _ := by ring

end ThermalCrystals.Ground
