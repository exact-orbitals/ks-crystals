import ThermalCrystals.Ground.TwoHoleTailYShiftedRow
import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftCorrection
import ThermalCrystals.Ground.GenericAngularTransverseMask

/-!
# The exact drift Leibniz term of a twice-masked test)

On the physical transverse chart the frozen drift pairing is `ζ · driftCommutator`, with
`C_i = [τ̃_{-h}, e_i]` the commutator of the reverse cut-off shift with the radial direction.
For a mask `J = η(y) T` (`mask`), `C_i` commutes with the spectator action `T` and moves the cutoff
to `η(y - h)`: `C_i (J v) = J₂ (C_i v)` with `J₂` the mask of the same action and the translated
cutoff (`driftComm_mask_value`). Moving the second mask of the test onto the column therefore gives
the exact identity (`driftCommutator_twiceMasked`)

  `driftCommutator (J (J f)) w = driftCommutator (J f) (J₂ w) - driftCorr J J₂ f w`,

with the Leibniz term `driftCorr J J₂ f w = Σ_i ⟪C_i (kinetic (J f)), (∂_i η)(y - h) T (kinetic w)⟫`.
`driftCorr_bound` pays it by the y-derivative mass of the singly masked test times a wider
kinetic mass, with the `O(|h|)` gain of `norm_drift_commutator_graph`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volY" => (volume : Measure Phys)

universe v

variable {Q : Type*} {K : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section move

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
  (TQ : Q →L[ℂ] Q) (TK : K →L[ℂ] K) (same : ∀ q, E (TQ q) = TK (E q)) (self : TK.adjoint = TK)
  (f : Phys → ℝ) (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)

/-- The commutator of a cut-off shift with the `i`-th radial direction, as an operator. -/
def driftComm (c : Phys → ℂ) (mc : MemLp c ∞ volY) (s : Phys) (i : Fin 3) :
    Lp K 2 volY →L[ℂ] Lp K 2 volY :=
  (cutShift c mc s).comp (radialObs i) - (radialObs i).comp (cutShift c mc s)

omit [CompleteSpace Q] in
/-- A cut-off shift by `s` moves the mask cutoff `f` to `f (· + s)`. -/
theorem mask_value_cutShift (c : Phys → ℂ) (mc : MemLp c ∞ volY) (s : Phys)
    (sf' : ContDiff ℝ ∞ (fun y => f (y + s))) (cf' : HasCompactSupport (fun y => f (y + s)))
    (u : Lp K 2 volY) :
    cutShift c mc s ((mask E inj mY TQ TK same self f sf cf).value u) =
      (mask E inj mY TQ TK same self (fun y => f (y + s)) sf' cf').value (cutShift c mc s u) := by
  have tr := (measurePreserving_add_right volY s).quasiMeasurePreserving.ae_eq_comp
    (mask_value_ae E inj mY TQ TK same self f sf cf u)
  apply Lp.ext
  filter_upwards [cutShift_ae c mc s ((mask E inj mY TQ TK same self f sf cf).value u),
    mask_value_ae E inj mY TQ TK same self (fun y => f (y + s)) sf' cf' (cutShift c mc s u),
    cutShift_ae c mc s u, tr] with y h1 h2 h3 h4
  simp only [Function.comp_apply] at h4
  rw [h1, h2, h3]
  change c y • ((mask E inj mY TQ TK same self f sf cf).value u) (y + s) = _
  rw [h4, TK.map_smul, smul_comm]

omit [CompleteSpace Q] in
/-- The radial direction commutes with every mask value. -/
theorem mask_value_radialObs (i : Fin 3) (u : Lp K 2 volY) :
    radialObs i ((mask E inj mY TQ TK same self f sf cf).value u) =
      (mask E inj mY TQ TK same self f sf cf).value (radialObs i u) := by
  apply Lp.ext
  filter_upwards [radialObs_ae i ((mask E inj mY TQ TK same self f sf cf).value u),
    mask_value_ae E inj mY TQ TK same self f sf cf u,
    mask_value_ae E inj mY TQ TK same self f sf cf (radialObs i u), radialObs_ae i u]
    with y h1 h2 h3 h4
  rw [h1, h2, h3, h4, TK.map_smul_of_tower, smul_comm]

omit [CompleteSpace Q] in
/-- **The drift commutator moves the mask.** `C_i (J v) = J₂ (C_i v)`, where `J₂` has the same
spectator action and the cutoff translated by the shift. -/
theorem driftComm_mask_value (c : Phys → ℂ) (mc : MemLp c ∞ volY) (s : Phys) (i : Fin 3)
    (sf' : ContDiff ℝ ∞ (fun y => f (y + s))) (cf' : HasCompactSupport (fun y => f (y + s)))
    (u : Lp K 2 volY) :
    driftComm c mc s i ((mask E inj mY TQ TK same self f sf cf).value u) =
      (mask E inj mY TQ TK same self (fun y => f (y + s)) sf' cf').value (driftComm c mc s i u) := by
  simp only [driftComm, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  exact congrArg₂ HSub.hSub
    ((congrArg (cutShift c mc s) (mask_value_radialObs E inj mY TQ TK same self f sf cf i u)).trans
      (mask_value_cutShift E inj mY TQ TK same self f sf cf c mc s sf' cf' (radialObs i u)))
    ((congrArg (radialObs i) (mask_value_cutShift E inj mY TQ TK same self f sf cf c mc s sf' cf' u)).trans
      (mask_value_radialObs E inj mY TQ TK same self (fun y => f (y + s)) sf' cf' i (cutShift c mc s u)))

end move

section split

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
  (η : Phys → ℝ) (h : Phys)
  (sη' : ContDiff ℝ ∞ (fun y => η (y-h))) (cη' : HasCompactSupport (fun y => η (y-h)))

/-- **The drift Leibniz term.** The pairing of the drift commutator of the singly masked test with
the transverse derivative of the shifted mask applied to the column. -/
def driftCorr (J J₂ : (supportedChart E inj mY).Mask) (a w : graph (embed E mY)) : ℂ :=
  ∑ i, inner ℂ (driftComm _ (cutMul _ sη' cη') (-h) i ((supportedChart E inj mY).kinetic (J.full a)))
    (J₂.derivative i ((supportedChart E inj mY).kinetic w))

omit [CompleteSpace Q] in
/-- The summand of `driftCommutator` is the operator `driftComm`. -/
theorem driftCommutator_eq (a w : graph (embed E mY)) :
    driftCommutator E inj mY η h sη' cη' a w =
      ∑ i, inner ℂ (driftComm _ (cutMul _ sη' cη') (-h) i ((supportedChart E inj mY).kinetic a))
        ((supportedChart E inj mY).dy i w) := rfl

/-- **The exact frozen drift identity for a twice-masked test.** If the drift commutators move the
mask `J` to `J₂` (`driftComm_mask_value` for physical masks), then
`driftCommutator (J (J a)) w = driftCommutator (J a) (J₂ w) - driftCorr J J₂ a w`. -/
theorem driftCommutator_twiceMasked (J J₂ : (supportedChart E inj mY).Mask)
    (move : ∀ i u, driftComm _ (cutMul _ sη' cη') (-h) i (J.value u) =
      J₂.value (driftComm _ (cutMul _ sη' cη') (-h) i u))
    (a w : graph (embed E mY)) :
    driftCommutator E inj mY η h sη' cη' (J.full (J.full a)) w =
      driftCommutator E inj mY η h sη' cη' (J.full a) (J₂.full w) -
        driftCorr E inj mY η h sη' cη' J J₂ a w := by
  calc driftCommutator E inj mY η h sη' cη' (J.full (J.full a)) w
      = ∑ i, inner ℂ (driftComm _ (cutMul _ sη' cη') (-h) i
            ((supportedChart E inj mY).kinetic (J.full (J.full a))))
          ((supportedChart E inj mY).dy i w) :=
        driftCommutator_eq E inj mY η h sη' cη' (J.full (J.full a)) w
    _ = ∑ i, (inner ℂ (driftComm _ (cutMul _ sη' cη') (-h) i
            ((supportedChart E inj mY).kinetic (J.full a)))
            ((supportedChart E inj mY).dy i (J₂.full w)) -
          inner ℂ (driftComm _ (cutMul _ sη' cη') (-h) i
            ((supportedChart E inj mY).kinetic (J.full a)))
            (J₂.derivative i ((supportedChart E inj mY).kinetic w))) :=
        Finset.sum_congr rfl fun i _ =>
          physical_drift_pairing_mask_correction (supportedChart E inj mY) J J₂
            (driftComm _ (cutMul _ sη' cη') (-h) i) i (move i) a w
    _ = (∑ i, inner ℂ (driftComm _ (cutMul _ sη' cη') (-h) i
            ((supportedChart E inj mY).kinetic (J.full a)))
            ((supportedChart E inj mY).dy i (J₂.full w))) -
          ∑ i, inner ℂ (driftComm _ (cutMul _ sη' cη') (-h) i
            ((supportedChart E inj mY).kinetic (J.full a)))
            (J₂.derivative i ((supportedChart E inj mY).kinetic w)) :=
        Finset.sum_sub_distrib ..
    _ = _ := congrArg₂ HSub.hSub
        (driftCommutator_eq E inj mY η h sη' cη' (J.full a) (J₂.full w)).symm rfl

variable [TopologicalSpace.SeparableSpace K]

omit [CompleteSpace Q] in
/-- **The drift Leibniz term is paid separately.** With `|η| ≤ Cη` and the transverse derivatives
of the shifted mask dominated by a wider kinetic operator `W` (`‖J₂.derivative i v‖ ≤ B ‖W v‖`),
`|driftCorr J J₂ a w| ≤ 4 √3 Cη B |h| (Σ_j ‖∂_j (J a)‖²)^{1/2} ‖W (kinetic w)‖`. -/
theorem driftCorr_bound {Cη B : ℝ} (hη : ∀ y, |η y| ≤ Cη) (hB : 0 ≤ B)
    (J J₂ : (supportedChart E inj mY).Mask) (W : Lp K 2 volY →L[ℂ] Lp K 2 volY)
    (pad : ∀ i v, ‖J₂.derivative i v‖ ≤ B * ‖W v‖) (a w : graph (embed E mY)) :
    ‖driftCorr E inj mY η h sη' cη' J J₂ a w‖ ≤
      4 * Cη * ‖h‖ * Real.sqrt (∑ j, ‖(supportedChart E inj mY).dy j (J.full a)‖^2) * Real.sqrt 3 *
        (Real.sqrt 3 * (B * ‖W ((supportedChart E inj mY).kinetic w)‖)) := by
  have comm (i : Fin 3) :
      ‖driftComm _ (cutMul _ sη' cη') (-h) i ((supportedChart E inj mY).kinetic (J.full a))‖ ≤
        4 * Cη * ‖h‖ * Real.sqrt (∑ j, ‖(supportedChart E inj mY).dy j (J.full a)‖^2) :=
    norm_le_of_sq_le ((abs_nonneg _).trans (hη 0)) (norm_nonneg h)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (norm_drift_commutator_graph E inj mY i η h hη (cutMul _ sη' cη') (J.full a))
  refine (norm_sum_inner_le _ _ comm).trans ?_
  have C0 : 0 ≤ 4 * Cη * ‖h‖ * Real.sqrt (∑ j, ‖(supportedChart E inj mY).dy j (J.full a)‖^2) := by
    have := (norm_nonneg _).trans (comm 0)
    exact this
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg C0 (Real.sqrt_nonneg 3))
  have sq : (∑ i, ‖J₂.derivative i ((supportedChart E inj mY).kinetic w)‖^2) ≤
      3 * (B * ‖W ((supportedChart E inj mY).kinetic w)‖)^2 := by
    have each (i : Fin 3) : ‖J₂.derivative i ((supportedChart E inj mY).kinetic w)‖^2 ≤
        (B * ‖W ((supportedChart E inj mY).kinetic w)‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (pad i _) 2
    calc _ ≤ ∑ _i : Fin 3, (B * ‖W ((supportedChart E inj mY).kinetic w)‖)^2 :=
          Finset.sum_le_sum fun i _ => each i
      _ = _ := by simp
  calc Real.sqrt (∑ i, ‖J₂.derivative i ((supportedChart E inj mY).kinetic w)‖^2)
      ≤ Real.sqrt (3 * (B * ‖W ((supportedChart E inj mY).kinetic w)‖)^2) := Real.sqrt_le_sqrt sq
    _ = Real.sqrt 3 * (B * ‖W ((supportedChart E inj mY).kinetic w)‖) :=
      (Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)
          ((B * ‖W ((supportedChart E inj mY).kinetic w)‖) ^ 2)).trans
        (congrArg (fun t => Real.sqrt 3 * t) (Real.sqrt_sq (mul_nonneg hB (norm_nonneg _))))

end split

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
