import ThermalCrystals.Ground.PhysicalConormalIntegratedForm
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftJets

/-!
# Uniform jet bounds for the integrated physical spectator y-quotient

Differentiation under the y integral uses the same rough-column Taylor
theorem as the original physical chart. The y-difference costs one joint jet
and is multiplied by the step length before division by the step. This
estimate concerns the spectator part, not the transverse drift.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine PhysicalBoundary LiftRegularity
open private measurable_jet_components from ThermalCrystals.Ground.PhysicalConormalJointJets
open private referenceChartPair_I from ThermalCrystals.Ground.PhysicalConormalJointJets

attribute [local instance] InnerProductSpace.complexToReal

local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

/-- True joint jets along a continuous path inside the physical chart are
measurable for rough transverse L² columns. -/
theorem PhysicalSecondTagFields.reference_jointJets_path_measurable
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (ba : b ≤ a)
    (d : ℕ) (z : Phys → P) (hz : Continuous z)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : ∀ y ∈ Y₀, ‖z y‖ ≤ b)
    (u v : Lp Q.Carrier 2 volY) :
    AEStronglyMeasurable (fun y => iteratedFDeriv ℝ d (referenceChartPair Q (u y) (v y)) (z y))
      ((volY).restrict Y₀) := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  apply measurable_jet_components (e.prod e)
  intro t
  let op := fun y : Phys => G.op d t (z y)
  have hop : Continuous op := (G.continuous d t).comp hz
  have eval (w : Lp Q.Carrier 2 volY) :
      AEStronglyMeasurable (fun y => inner ℝ (op y (w y)) (v y)) ((volY).restrict Y₀) := by
    have h : Continuous (fun p : (Q.Carrier →L[ℝ] Q.Carrier) × Q.Carrier => p.1 p.2) := by fun_prop
    exact (h.comp_aestronglyMeasurable (hop.aestronglyMeasurable.prodMk
      (Lp.stronglyMeasurable w).aestronglyMeasurable)).inner (Lp.stronglyMeasurable v).aestronglyMeasurable
  let w := Complex.I • u
  have ew := eval w
  have ec := (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (eval u)).add
    ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable ew).mul_const Complex.I)
  apply ec.congr
  filter_upwards [ae_restrict_mem mY, (Lp.coeFn_smul Complex.I u).filter_mono ae_restrict_le] with y hy wy
  have hy' := cap y hy
  have h := (F.chart.regular (u y) (v y) (z y) (hy'.trans ba)).of_le
    (show (d : WithTop ℕ∞) ≤ ∞ by simp)
  have q := G.patch d t (z y) hy' (u y) (v y)
  have qi := G.patch d t (z y) hy' (w y) (v y)
  change inner ℝ (op y (u y)) (v y) = _ at q
  change inner ℝ (op y (w y)) (v y) = _ at qi
  change (((inner ℝ (op y (u y)) (v y) : ℝ) : ℂ) +
    ((inner ℝ (op y (w y)) (v y) : ℝ) : ℂ) * Complex.I) = _
  rw [q, qi]
  change w y = Complex.I • u y at wy
  simp only [jointPhysicalJet, wy, referenceChartPair_I, iteratedFDeriv_const_smul_apply h,
    smul_apply, smul_eq_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.re_add_im]

/-- The spectator-kernel difference with quotient coefficient `c` has x-jets
bounded independently of the step when `|c| ‖h‖ ≤ 1`. -/
theorem PhysicalSecondTagFields.integrated_reference_yDifference_jets
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (ba : b ≤ a)
    (nn : ∀ i, 0 ≤ K i) {r : ℝ} (h : Phys) (margin : r + ‖h‖ ≤ b)
    (c : ℝ) (scale : |c| * ‖h‖ ≤ 1) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀ ⊆ ball 0 r)
    (u v : Lp Q.Carrier 2 volY) :
    let H := fun x : Phys => ∫ y in Y₀, (c : ℂ) •
      (referenceChartPair Q (u y) (v y) (x, y) -
        referenceChartPair Q (u y) (v y) ((x, y) + ((0 : Phys), h)))
    ContDiffOn ℝ ∞ H (ball 0 r) ∧ ∀ i x, ‖x‖ < r →
      ‖iteratedFDeriv ℝ i H x‖ ≤ K (i + 1) * (‖u‖ * ‖v‖) := by
  let t : P := (0, h)
  have tn : ‖t‖ = ‖h‖ := by simp [t, Prod.norm_def]
  have rb : r ≤ b := (le_add_of_nonneg_right (norm_nonneg h)).trans margin
  have pos {w : P} (hw : w ∈ ball (0 : P) r) : ‖w‖ ≤ b :=
    (mem_ball_zero_iff.mp hw).le.trans rb
  have shifted {w : P} (hw : w ∈ ball (0 : P) r) : ‖w + t‖ ≤ b := by
    calc
      _ ≤ ‖w‖ + ‖t‖ := norm_add_le _ _
      _ ≤ r + ‖h‖ := by rw [tn]; exact add_le_add_left (mem_ball_zero_iff.mp hw).le _
      _ ≤ b := margin
  let p (y : Phys) := referenceChartPair Q (u y) (v y)
  let f (y : Phys) (w : P) := (c : ℂ) • (p y w - p y (w + t))
  have reg (y : Phys) {w : P} (hw : w ∈ ball (0 : P) r) :
      ContDiffAt ℝ ∞ (p y) w ∧ ContDiffAt ℝ ∞ (fun z => p y (z + t)) w := by
    refine ⟨F.chart.regular _ _ _ ((pos hw).trans ba), ?_⟩
    have s : ContDiffAt ℝ ∞ (p y) (w + t) := F.chart.regular _ _ _ ((shifted hw).trans ba)
    exact s.comp w (contDiff_id.add contDiff_const).contDiffAt
  have jets (y : Phys) {w : P} (hw : w ∈ ball (0 : P) r) (i : ℕ) :
      iteratedFDeriv ℝ i (f y) w =
        (c : ℂ) • (iteratedFDeriv ℝ i (p y) w - iteratedFDeriv ℝ i (p y) (w + t)) := by
    have h₀ := (reg y hw).1.of_le (show (i : WithTop ℕ∞) ≤ ∞ by simp)
    have h₁ := (reg y hw).2.of_le (show (i : WithTop ℕ∞) ≤ ∞ by simp)
    change iteratedFDeriv ℝ i (fun z => (c : ℂ) • (p y z - p y (z + t))) w = _
    rw [iteratedFDeriv_const_smul_apply' (h₀.sub h₁),
      show (fun z => p y z - p y (z + t)) = p y - (fun z => p y (z + t)) from rfl,
      iteratedFDeriv_sub_apply h₀ h₁, iteratedFDeriv_comp_add_right]
  change ContDiffOn ℝ ∞ (fun x : Phys => ∫ y in Y₀, f y (x, y)) (ball 0 r) ∧ _
  apply integrate_transverse_jets (K := fun i => K (i + 1)) (fun i => nn (i + 1)) mY cap u v f
  · intro y _ w hw
    exact (((reg y hw).1.sub (reg y hw).2).const_smul (c : ℂ)).contDiffWithinAt
  · intro y _ i w hw
    rw [jets y hw i, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hx : ‖w.1‖ ≤ a :=
      (le_max_left ‖w.1‖ ‖w.2‖).trans ((pos hw).trans ba)
    have hy : ‖w.2‖ ≤ a :=
      (le_max_right ‖w.1‖ ‖w.2‖).trans ((pos hw).trans ba)
    have hyh : ‖w.2 + h‖ ≤ a := by
      change ‖(w + t).2‖ ≤ a
      exact (le_max_right ‖(w + t).1‖ ‖(w + t).2‖).trans ((shifted hw).trans ba)
    have diff := F.chart.y_difference_jointJet i (u y) (v y) hx hy hyh
    have e : w + t = (w.1, w.2 + h) := by ext <;> simp [t]
    have diff' : ‖iteratedFDeriv ℝ i (p y) w - iteratedFDeriv ℝ i (p y) (w + t)‖ ≤
        K (i + 1) * (‖u y‖ * ‖v y‖) * ‖h‖ := by
      rw [e]
      exact diff
    calc
      _ ≤ |c| * (K (i + 1) * (‖u y‖ * ‖v y‖) * ‖h‖) :=
        mul_le_mul_of_nonneg_left diff' (abs_nonneg _)
      _ = (|c| * ‖h‖) * (K (i + 1) * (‖u y‖ * ‖v y‖)) := by ring
      _ ≤ _ := by
        have hnn : 0 ≤ K (i + 1) * (‖u y‖ * ‖v y‖) :=
          mul_nonneg (nn (i + 1)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        simpa only [one_mul] using mul_le_mul_of_nonneg_right scale hnn
  · intro i x hx
    have inP (y : Phys) (hy : y ∈ Y₀) : (x, y) ∈ ball (0 : P) r := by
      apply mem_ball_zero_iff.mpr
      simp only [Prod.norm_def, max_lt_iff]
      exact ⟨hx, mem_ball_zero_iff.mp (cap hy)⟩
    have m₀ := F.reference_jointJets_path_measurable G ba i (fun y => (x, y))
      (continuous_const.prodMk continuous_id) mY (fun y hy => pos (inP y hy)) u v
    have m₁ := F.reference_jointJets_path_measurable G ba i (fun y => (x, y) + t)
      ((continuous_const.prodMk continuous_id).add continuous_const) mY (fun y hy => shifted (inP y hy)) u v
    apply ((m₀.sub m₁).const_smul (c : ℂ)).congr
    filter_upwards [ae_restrict_mem mY] with y hy
    exact (jets y (inP y hy) i).symm

end ThermalCrystals.Ground.GroundCell
