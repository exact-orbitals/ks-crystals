import ThermalCrystals.Ground.TwoHoleTailPhysicalKernelCarrier
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartNorming
import ThermalCrystals.Ground.TwoHoleTailPhysicalKernelRead
import ThermalCrystals.QuotientBallCutoff

set_option linter.unusedSectionVars false

/-!
# The physical spectator kernel on one common inner transverse chart

Keep the original transverse graph on the physical chart ball. A single shift
cutoff is flat on the finitely many transverse test pads and on the native
root core. Both shifts stay in the chart. The cutoff restricts the kernel
integral to a proper inner ball. The
spectator quotient has an exact integral readout. Its jet bound uses the extra
room for the translated kernel and does not estimate the individual shifted
forms by the inverse step. This file does not handle the transverse drift.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain


end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine TransverseDomain PhysicalBoundary GateKinetic

local notation "volY" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

private theorem kernel_chart_spectator_norm_le {F K : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : F →L[ℂ] Lp K 2 volY) (injL : Function.Injective L) (z : graph L) :
    ‖(chart L injL).spectator z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [chart_norming L injL z]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)

section witness


variable {Y₀ U : Set Phys} (mY : MeasurableSet Y₀) (ho : IsOpen U)
    (E : Q.Carrier →L[ℂ] ColumnSpace' (Λ.supercell l hl) n) (inj : Function.Injective E)
    (η : Phys → ℝ) (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (off : ∀ y ∉ Y₀, η y = 0)
    (h : Phys) (sη' : ContDiff ℝ ∞ (fun y => η (y - h)))
    (cη' : HasCompactSupport (fun y => η (y - h))) (off' : ∀ y ∉ Y₀, η (y - h) = 0)

local notation "G" => (supportedChart E inj mY)
local notation "W" => (graph (embed E mY))
local notation "S" => graphShift E mY η sη cη off h
local notation "Srev" => graphShift E mY (fun y => η (y - h)) sη' cη' off' (-h)
local notation "Lcut" => cutShift (fun y => (η y : ℂ)) (cutMul η sη cη) h
local notation "Lrev" => cutShift (fun y => (η (y - h) : ℂ)) (cutMul _ sη' cη') (-h)

/-- The exact integral readout of the spectator quotient. The shifts are the
same continuous maps that define the quotient column. -/
theorem physical_yQuotient_kernel_read
    (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K) (ba : b ≤ a)
    (hK : 0 ≤ K 1) (cap : Y₀ ⊆ ball (0 : Phys) b) (hη : ∀ y, |η y| ≤ 1)
    (A c : ℝ) (F₀ : ConormalChartForm W U)
    (read : ∀ x ∈ U, ∀ (f w : W), F₀.val x f w = A • ∫ y in Y₀,
      referenceChartPair Q (((G).spectator f).val y) (((G).spectator w).val y) (x, y))
    (x : Phys) (hx : x ∈ U) (hxb : ‖x‖ ≤ b) (f w : W) :
    (yQuotientChartForm ho F₀ c S Srev).val x f w =
      A • physicalShiftKernel Q Y₀ h c ((G).spectator f).val (Lcut ((G).spectator w).val) x := by
  let pair (u v : Lp Q.Carrier 2 volY) : ℂ :=
    A • ∫ y in Y₀, referenceChartPair Q (u y) (v y) (x,y)
  let kernel (u v : Lp Q.Carrier 2 volY) : ℂ := A • physicalShiftKernel Q Y₀ h c u v x
  exact physical_kernel_read_of_shift (Q := Q.Carrier) (V := ↥(graph (embed E mY)))
    (ipV := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q.Carrier mY)) (K := ColumnSpace' (Λ.supercell l hl) n) (embed E mY))
    mY ho F₀ c S Srev (G).spectator Lcut Lrev
    (physical_shift_spectator_value mY E inj η sη cη off h)
    (physical_shift_spectator_value mY E inj _ sη' cη' off' (-h))
    pair kernel x (read x hx)
    (physical_carrier_shift_read η h (cutMul η sη cη) (cutMul _ sη' cη')
      F field ba hK cap hη A c x hxb) f w

/-- Restrict just the integral, without changing the native root graph. The
cutoff on the shifted column makes both kernel evaluations zero off V. -/
theorem physical_yQuotient_kernel_read_inner
    (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K) (ba : b ≤ a)
    (hK : 0 ≤ K 1) (capY : Y₀ ⊆ ball (0 : Phys) b) (hη : ∀ y, |η y| ≤ 1)
    (A c : ℝ) (F₀ : ConormalChartForm W U)
    (read : ∀ x ∈ U, ∀ (f w : W), F₀.val x f w = A • ∫ y in Y₀,
      referenceChartPair Q (((G).spectator f).val y) (((G).spectator w).val y) (x, y))
    {V : Set Phys} (hVY : V ⊆ Y₀) (offV : ∀ y ∉ V, η y = 0)
    (x : Phys) (hx : x ∈ U) (hxb : ‖x‖ ≤ b) (f w : W) :
    (yQuotientChartForm ho F₀ c S Srev).val x f w =
      A • physicalShiftKernel Q V h c ((G).spectator f).val (Lcut ((G).spectator w).val) x := by
  refine (physical_yQuotient_kernel_read mY ho E inj η sη cη off h sη' cη' off'
    F field ba hK capY hη A c F₀ read x hx hxb f w).trans ?_
  exact congrArg (fun z : ℂ => A • z) (physical_carrier_shift_inner (Q := Q)
    η h (cutMul η sη cη) hVY offV c x ((G).spectator f).val ((G).spectator w).val)

/-- Step-uniform jets of the same form, on any open first-tag test set contained
in the common inner radius. The derivative uses a local equality of functions,
not a derivative of the pointwise norm bound. -/
theorem physical_yQuotient_kernel_jet
    (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K) (ba : b ≤ a)
    (nn : ∀ i, 0 ≤ K i) {r : ℝ} (margin : r + ‖h‖ ≤ b)
    (capY : Y₀ ⊆ ball (0 : Phys) b) {V : Set Phys} (mV : MeasurableSet V)
    (hVY : V ⊆ Y₀) (cap : V ⊆ ball (0 : Phys) r) (offV : ∀ y ∉ V, η y = 0)
    (hη : ∀ y, |η y| ≤ 1)
    (A c : ℝ) (scale : |c| * ‖h‖ ≤ 1) (F₀ : ConormalChartForm W U)
    (read : ∀ x ∈ U, ∀ (f w : W), F₀.val x f w = A • ∫ y in Y₀,
      referenceChartPair Q (((G).spectator f).val y) (((G).spectator w).val y) (x, y))
    {O : Set Phys} (hO : IsOpen O) (hOU : O ⊆ U) (hOr : O ⊆ ball 0 r)
    (i : ℕ) (x : Phys) (hx : x ∈ O) (f w : W) :
    ‖iteratedFDeriv ℝ i (fun z => (yQuotientChartForm ho F₀ c S Srev).val z f w) x‖ ≤
      (|A| * K (i + 1)) * ‖f‖ * ‖w‖ := by
  let u := ((G).spectator f).val
  let v := ((G).spectator w).val
  let H := physicalShiftKernel Q V h c u (Lcut v)
  have hrb : r ≤ b := (le_add_of_nonneg_right (norm_nonneg h)).trans margin
  have ev : (fun z => (yQuotientChartForm ho F₀ c S Srev).val z f w) =ᶠ[𝓝 x]
      (fun z => A • H z) := by
    filter_upwards [hO.mem_nhds hx] with z hz
    exact physical_yQuotient_kernel_read_inner mY ho E inj η sη cη off h sη' cη' off'
      F field ba (nn 1) capY hη A c F₀ read hVY offV z (hOU hz)
      ((mem_ball_zero_iff.mp (hOr hz)).le.trans hrb) f w
  have jet := physical_carrier_shift_jet h F field ba nn margin mV cap A c scale u (Lcut v)
    i x (hOr hx) _ ev
  have proj (z : W) : ‖((G).spectator z).val‖ ≤ ‖z‖ :=
    kernel_chart_spectator_norm_le (embed E mY) (embed_injective E inj mY) z
  have vBound : ‖Lcut v‖ ≤ ‖w‖ := by
    have n := norm_cutShift_le η hη h (cutMul η sη cη) v
    rw [one_mul] at n
    exact n.trans (proj w)
  refine jet.trans ?_
  rw [mul_assoc (|A| * K (i+1))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (proj f) vBound (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (abs_nonneg _) (nn _))

/-- One copy of the physical spectator mask moves to the translated column.
The second mask uses the same spectator multiplier and the cutoff at `y - h`.
The physical drift is not part of this identity. -/
theorem physical_yQuotient_kernel_mask_move
    (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a) (hK : 0 ≤ K 1)
    {r : ℝ} (margin : r + ‖h‖ ≤ b)
    (capY : Y₀ ⊆ ball (0 : Phys) b) {V : Set Phys} (mV : MeasurableSet V)
    (hVY : V ⊆ Y₀) (cap : V ⊆ ball (0 : Phys) r) (offV : ∀ y ∉ V, η y = 0)
    (hη : ∀ y, |η y| ≤ 1)
    (A c : ℝ) (F₀ : ConormalChartForm W U)
    (read : ∀ x ∈ U, ∀ (f w : W), F₀.val x f w = A • ∫ y in Y₀,
      referenceChartPair Q (((G).spectator f).val y) (((G).spectator w).val y) (x, y))
    {g : Rep n} (T : Q.Carrier →L[ℂ] Q.Carrier)
    (act : ∀ u, Q.evaluation (T u) = twoHoleColumnMult (Λ.supercell l hl) g (Q.evaluation u))
    (ρ : Phys → ℝ) (J J₂ : (G).Mask)
    (hJ : ∀ (f : W), ⇑((G).spectator (J.full f)).val =ᵐ[volY] fun y =>
      (ρ y : ℂ) • T (((G).spectator f).val y))
    (hJ₂ : ∀ (f : W), ⇑((G).spectator (J₂.full f)).val =ᵐ[volY] fun y =>
      (ρ (y - h) : ℂ) • T (((G).spectator f).val y))
    (x : Phys) (hx : x ∈ U) (hxb : ‖x‖ ≤ b) (f w : W) :
    (yQuotientChartForm ho F₀ c S Srev).val x (J.full (J.full f)) w =
      (yQuotientChartForm ho F₀ c S Srev).val x (J.full f) (J₂.full w) := by
  have readKernel := physical_yQuotient_kernel_read_inner mY ho E inj η sη cη off h sη' cη' off'
    F field ba hK capY hη A c F₀ read hVY offV x hx hxb
  refine (readKernel (J.full (J.full f)) w).trans
    (Eq.trans ?_ (readKernel (J.full f) (J₂.full w)).symm)
  apply congrArg (fun v : ℂ => A • v)
  exact physical_carrier_shift_mask η h (cutMul η sη cη) mat margin mV cap T act ρ c x hxb
    ((G).spectator f).val ((G).spectator (J.full f)).val ((G).spectator (J.full (J.full f))).val
    ((G).spectator w).val ((G).spectator (J₂.full w)).val (hJ f) (hJ (J.full f)) (hJ₂ w)

end witness

end ThermalCrystals.Ground.GroundCell
