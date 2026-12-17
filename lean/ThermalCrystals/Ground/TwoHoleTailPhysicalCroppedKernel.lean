import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleMask
import ThermalCrystals.Ground.TwoHoleTailPhysicalTestCrop
import ThermalCrystals.Ground.TwoHoleTailYShiftKernel

/-! Uniform jets of the cropped iterated spectator coefficient.
Use the actual one-step kernel read, then transpose the second shift
only on surviving tests. -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine TransverseDomain PhysicalBoundary GateKinetic

local notation "μ" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {U V : Set Phys} {r : ℝ}

-- Factor the common real scalar before using the carrier identity.
private theorem cropped_kernel_scalar (A d : ℝ) {p q u v z : ℂ}
    (hp : p = A • u) (hq : q = A • v) (step : (d : ℂ) • (u - v) = z) :
    (d : ℂ) • (p - q) = A • z := by
  rw [hp, hq, ← smul_sub, smul_comm (d : ℂ) A, step]

theorem physical_cropped_kernel_read
    (fields : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K) (ba : b ≤ a)
    (mV : MeasurableSet V) (cap : V ⊆ ball (0:Phys) r)
    (η : Phys → ℝ) (h k : Phys) (room : r + ‖h‖ ≤ b)
    (m : MemLp (fun y => (η y : ℂ)) ⊤ μ) (o : MemLp (fun y => (η (y-k) : ℂ)) ⊤ μ)
    (π : F → Lp Q.Carrier 2 μ) (P T R : F →L[ℂ] F)
    (forward : ∀ f, π (T f) = cutShift _ m k (π f))
    (reverse : ∀ f, π (R f) = cutShift _ o (-k) (π f))
    (survive : ∀ f, ∀ᵐ y ∂μ, π (P f) y ≠ 0 → y ∈ V ∧ y+k ∈ V ∧
      η y = 1 ∧ η (y+h) = 1 ∧ η (y+k) = 1)
    (ho : IsOpen U) (Gi : ConormalChartForm F U) (A c d : ℝ) (x : Phys) (hx : ‖x‖ ≤ b)
    (read : ∀ f w, Gi.val x f w =
      A • physicalShiftKernel Q V h c (π f) (cutShift _ m h (π w)) x)
    (f w : F) :
    (physicalTestCrop P (yQuotientChartForm ho Gi d T R)).val x f w =
      A • physicalDoubleKernel Q V h k c d (π (P f)) (cutShift _ m h (cutShift _ m k (π w))) x := by
  change yQuotientForm Gi.val d T R x (P f) w = _
  let L (u v : Lp Q.Carrier 2 μ) := A • physicalShiftKernel Q V h c u (cutShift _ m h v) x
  have ht : Gi.val x (P f) (T w) = L (π (P f)) (cutShift _ m k (π w)) :=
    (read (P f) (T w)).trans (congrArg (L (π (P f))) (forward w))
  have hr : Gi.val x (R (P f)) w = L (cutShift _ o (-k) (π (P f))) (π w) :=
    (read (R (P f)) w).trans (congrArg (fun u => L u (π w)) (reverse (P f)))
  exact (yQuotientForm_apply Gi.val d T R x (P f) w).trans
    (cropped_kernel_scalar A d ht hr
      (physical_double_carrier fields field ba mV cap η h k room m o (π (P f)) (π w)
        x hx c d (survive f)))

theorem physical_cropped_kernel_jet
    (fields : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K) (ba : b ≤ a)
    (nn : ∀ i, 0 ≤ K i) (mV : MeasurableSet V) (cap : V ⊆ ball (0:Phys) r)
    (η : Phys → ℝ) (h k : Phys) (room : r + ‖k‖ + ‖h‖ ≤ b)
    (m : MemLp (fun y => (η y : ℂ)) ⊤ μ) (unit : ∀ y, |η y| ≤ 1)
    (π : F → Lp Q.Carrier 2 μ) (P : F →L[ℂ] F) (spec : ∀ f, ‖π f‖ ≤ ‖f‖) (crop : ∀ f, ‖π (P f)‖ ≤ ‖f‖)
    (Ghat : ConormalChartForm F U) (A c d : ℝ) (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    {O : Set Phys} (op : IsOpen O) (sub : O ⊆ ball 0 r)
    (read : ∀ x ∈ O, ∀ f w, Ghat.val x f w =
      A • physicalDoubleKernel Q V h k c d (π (P f)) (cutShift _ m h (cutShift _ m k (π w))) x)
    (i : ℕ) (x : Phys) (hx : x ∈ O) (f w : F) :
    ‖iteratedFDeriv ℝ i (fun z => Ghat.val z f w) x‖ ≤ (|A| * K (i+2)) * ‖f‖ * ‖w‖ := by
  let v := cutShift _ m h (cutShift _ m k (π w))
  let q := physicalDoubleKernel Q V h k c d (π (P f)) v
  have jets : ContDiffOn ℝ ∞ q (ball 0 r) ∧ ∀ j z, ‖z‖ < r →
      ‖iteratedFDeriv ℝ j q z‖ ≤ K (j+2) * (‖π (P f)‖ * ‖v‖) :=
    fields.integrated_double_y_jets field ba nn h k room c d hs ks mV cap (π (P f)) v
  have eq : (fun z => Ghat.val z f w) =ᶠ[𝓝 x] fun z => A • q z := by
    filter_upwards [op.mem_nhds hx] with z hz
    exact read z hz f w
  have reg : ContDiffAt ℝ i q x :=
    (jets.1.contDiffAt (isOpen_ball.mem_nhds (sub hx))).of_le (by simp)
  have norm (p : Phys) (u : Lp Q.Carrier 2 μ) : ‖cutShift _ m p u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using norm_cutShift_le η unit p m u
  have nv : ‖v‖ ≤ ‖w‖ := (norm h _).trans ((norm k _).trans (spec w))
  rw [(eq.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds, iteratedFDeriv_const_smul_apply' reg,
    norm_smul, Real.norm_eq_abs, mul_assoc (|A| * K (i+2)), mul_assoc |A|]
  exact mul_le_mul_of_nonneg_left ((jets.2 i x (mem_ball_zero_iff.mp (sub hx))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (crop f) nv (norm_nonneg _) (norm_nonneg _)) (nn _)))
    (abs_nonneg _)

/-- The crop is applied only to the test. In particular the moved
source gate is still the single translate by h+k. -/
theorem physical_cropped_kernel_mask
    (mat : JointPotentialMatrix Q b) (h k : Phys) (room : r + ‖k‖ + ‖h‖ ≤ b)
    (mV : MeasurableSet V) (cap : V ⊆ ball (0:Phys) r)
    (η : Phys → ℝ) (m : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (π : F → Lp Q.Carrier 2 μ) (P J Jtot : F →L[ℂ] F) (fixed : ∀ f, P (J f) = J f)
    {g : Rep n} (T : Q.Carrier →L[ℂ] Q.Carrier)
    (act : ∀ u, Q.evaluation (T u) = twoHoleColumnMult (Λ.supercell l hl) g (Q.evaluation u))
    (ρ : Phys → ℝ)
    (one : ∀ f, ⇑(π (J f)) =ᵐ[μ] fun y => (ρ y : ℂ) • T (π f y))
    (both : ∀ w, ⇑(π (Jtot w)) =ᵐ[μ] fun y => (ρ (y-(h+k)) : ℂ) • T (π w y))
    (Ghat : ConormalChartForm F U) (A c d : ℝ) (x : Phys) (hx : ‖x‖ ≤ b)
    (read : ∀ f w, Ghat.val x f w =
      A • physicalDoubleKernel Q V h k c d (π (P f)) (cutShift _ m h (cutShift _ m k (π w))) x)
    (f w : F) : Ghat.val x (J (J f)) w = Ghat.val x (J f) (Jtot w) := by
  rw [read, read]
  simp only [fixed]
  exact congrArg (fun z : ℂ => A • z)
    (physical_double_kernel_mask mat h k room mV cap η m T act ρ c d x hx
      (π f) (π (J f)) (π (J (J f))) (π w) (π (Jtot w)) (one f) (one (J f)) (both w))

end ThermalCrystals.Ground.GroundCell
