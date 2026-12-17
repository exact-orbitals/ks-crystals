import ThermalCrystals.SharedCountCalibratedForm

/-!
# Hardy bound for the prepared kets and integrability of the Coulomb change

`CalibratedKetCoulomb` asks, at every calibrated window `w`, for three finiteness facts
before its inequality: the gated classical Coulomb change `w.trial.coulomb` is integrable
for the Gibbs law, and the ket traces of the positive and of the negative part of the
Ewald energy `∫ V |f|²` are finite. This file states them and reduces them to two inputs.

* `GibbsCell.CoulombFormBound B`: the Hardy bound of the cell. The absolute Coulomb form
  `∫ |V| |u|²` of every vector is at most a multiple of its kinetic form plus a multiple of
  its mass, in `[0, ∞]`. The constants may depend on the cell.
* `CalibratedWindow.ketTrace_coulomb_abs_le`: the same bound for the ket trace, from the
  trace identity of the trial. `CalibratedWindow.ketTrace_coulomb_parts_ne_top`: both
  parts of the Coulomb ket trace are finite once the kinetic ket trace is.
* `CalibratedKetCoulombFinite d M β`: the three finiteness facts, the last two under
  finiteness of the kinetic ket trace (the first conjunct of `CalibratedKetKinetic`).
* `calibratedKetCoulombFinite_of`: they follow from the Hardy bound of every cell and from
  integrability of the Coulomb change.

The two inputs are stated here and proved in a later revision of this slice.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate BlobBudget TraceForm

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- **Hardy bound of a Gibbs cell (statement).** The absolute Coulomb form of every vector
is bounded by its kinetic form and its mass, in `[0, ∞]`. The right side is infinite off
the form domain `H¹`. The constants may depend on the cell. -/
def GibbsCell.CoulombFormBound (B : GibbsCell M β l hl) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3),
    ∫⁻ x, ENNReal.ofReal (|coulomb M l hl B.green x| * ‖u x‖^2)
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤
      ENNReal.ofReal a * sectorKinENN (Λ.supercell l hl) u + ENNReal.ofReal (b * ‖u‖^2)

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} (w : CalibratedWindow d M β)

/-- The ket trace is monotone in the form. -/
theorem ketTrace_mono {Q Q' : SpaceSpinL2 w.D.S w.D.N → ℝ≥0∞} (h : ∀ f, Q f ≤ Q' f) :
    w.ketTrace Q ≤ w.ketTrace Q' := by
  unfold ketTrace GibbsIntegratedWindowTrial.ketTrace
  exact tsum_le_tsum fun _ => mul_le_mul' le_rfl (tsum_le_tsum fun _ =>
    mul_le_mul' le_rfl (tsum_le_tsum fun _ => lintegral_mono fun _ => h _))

/-- The eigenvalue weights of the trial add up to the gate mass. -/
theorem tsum_trial_weight : ∑' i, ENNReal.ofReal (w.D.p * w.trial.q i) = ENNReal.ofReal w.D.p := by
  simp_rw [ENNReal.ofReal_mul w.p_pos.le]
  rw [ENNReal.tsum_mul_left, w.trial.mass, mul_one]

/-- **Hardy bound for the prepared kets.** The ket trace of the absolute Coulomb form is at
most a multiple of the kinetic ket trace plus a multiple of the gate mass. -/
theorem ketTrace_coulomb_abs_le (h : w.D.B.CoulombFormBound) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (|coulomb M w.D.l w.D.hl w.D.B.green x| * ‖f x‖^2)
          ∂fermionConfigMeasure w.D.S w.D.N) ≤
        ENNReal.ofReal a * w.ketTrace (sectorKinENN w.D.S) + ENNReal.ofReal (b * w.D.p) := by
  obtain ⟨a, b, ha, hb, hu⟩ := h
  refine ⟨a, b, ha, hb, ?_⟩
  have hV : AEStronglyMeasurable (fun x => |coulomb M w.D.l w.D.hl w.D.B.green x|)
      (fermionConfigMeasure w.D.S w.D.N) := continuous_abs.comp_aestronglyMeasurable w.coulomb_aesm
  have e1 := w.trace_identity_mult (fun x => |coulomb M w.D.l w.D.hl w.D.B.green x|) hV
    (fun x => abs_nonneg _)
  have e2 := w.trace_identity_of (sectorKinENN w.D.S) _ (sectorKinENN_overlap w.D.S)
  have one (i : w.trial.ι) : ‖w.trial.e i‖ = 1 := w.trial.e.orthonormal.norm_eq_one i
  have step (i : w.trial.ι) :
      ∫⁻ x, ENNReal.ofReal (|coulomb M w.D.l w.D.hl w.D.B.green x| * ‖w.trial.e i x‖^2)
          ∂fermionConfigMeasure w.D.S w.D.N ≤
        ENNReal.ofReal a * sectorKinENN w.D.S (w.trial.e i) + ENNReal.ofReal b := by
    have h := hu (w.trial.e i)
    rw [one i, one_pow, mul_one] at h
    exact h
  rw [← e1, ← e2]
  calc ∑' i, ENNReal.ofReal (w.D.p * w.trial.q i) *
        ∫⁻ x, ENNReal.ofReal (|coulomb M w.D.l w.D.hl w.D.B.green x| * ‖w.trial.e i x‖^2)
          ∂fermionConfigMeasure w.D.S w.D.N
      ≤ ∑' i, ENNReal.ofReal (w.D.p * w.trial.q i) *
          (ENNReal.ofReal a * sectorKinENN w.D.S (w.trial.e i) + ENNReal.ofReal b) :=
        tsum_le_tsum fun i => mul_le_mul' le_rfl (step i)
    _ = (∑' i, ENNReal.ofReal a * (ENNReal.ofReal (w.D.p * w.trial.q i) *
          sectorKinENN w.D.S (w.trial.e i))) +
          ∑' i, ENNReal.ofReal (w.D.p * w.trial.q i) * ENNReal.ofReal b := by
        rw [← tsum_add]
        exact tsum_congr fun i => by ring
    _ = ENNReal.ofReal a * ∑' i, ENNReal.ofReal (w.D.p * w.trial.q i) *
          sectorKinENN w.D.S (w.trial.e i) + ENNReal.ofReal (b * w.D.p) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, w.tsum_trial_weight,
          ENNReal.ofReal_mul hb, mul_comm (ENNReal.ofReal b)]

/-- **Both parts of the Coulomb ket trace are finite** once the kinetic ket trace is. -/
theorem ketTrace_coulomb_parts_ne_top (h : w.D.B.CoulombFormBound)
    (hk : w.ketTrace (sectorKinENN w.D.S) ≠ ⊤) :
    w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (max (coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
        ∂fermionConfigMeasure w.D.S w.D.N) ≠ ⊤ ∧
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (max (-coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
        ∂fermionConfigMeasure w.D.S w.D.N) ≠ ⊤ := by
  obtain ⟨a, b, _, _, hab⟩ := w.ketTrace_coulomb_abs_le h
  have hfin : w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
      (|coulomb M w.D.l w.D.hl w.D.B.green x| * ‖f x‖^2) ∂fermionConfigMeasure w.D.S w.D.N) ≠ ⊤ :=
    (hab.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.lt_top, ENNReal.ofReal_lt_top⟩)).ne
  constructor
  · refine ne_top_of_le_ne_top hfin (w.ketTrace_mono fun f => lintegral_mono fun x => ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg _))
  · refine ne_top_of_le_ne_top hfin (w.ketTrace_mono fun f => lintegral_mono fun x => ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (max_le (neg_le_abs _) (abs_nonneg _)) (sq_nonneg _))

end CalibratedWindow

section Statement
variable {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ)

/-- **Finiteness of the Coulomb ket data (statement).** At every calibrated window the
gated classical Coulomb change is integrable for the Gibbs law, and, if the kinetic ket
trace is finite, so are the ket traces of the positive and of the negative part of the
Ewald energy. These are the first three conjuncts of `CalibratedKetCoulomb`; finiteness of
the kinetic ket trace is the first conjunct of `CalibratedKetKinetic`. -/
def CalibratedKetCoulombFinite : Prop :=
  ∀ w : CalibratedWindow d M β,
    Integrable w.trial.coulomb w.D.ν ∧
    (w.ketTrace (sectorKinENN w.D.S) ≠ ⊤ →
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
          (max (coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
          ∂fermionConfigMeasure w.D.S w.D.N) ≠ ⊤ ∧
        w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
          (max (-coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
          ∂fermionConfigMeasure w.D.S w.D.N) ≠ ⊤)

variable {d M β}

/-- The finiteness statement from the Hardy bound of every cell and integrability of the
Coulomb change. -/
theorem calibratedKetCoulombFinite_of
    (hB : ∀ (l : ℕ) (hl : 1 ≤ l) (B : GibbsCell M β l hl), B.CoulombFormBound)
    (hI : ∀ w : CalibratedWindow d M β, Integrable w.trial.coulomb w.D.ν) :
    CalibratedKetCoulombFinite d M β :=
  fun w => ⟨hI w, w.ketTrace_coulomb_parts_ne_top (hB _ _ _)⟩

end Statement

end ThermalCrystals.PhysicalBoundary
