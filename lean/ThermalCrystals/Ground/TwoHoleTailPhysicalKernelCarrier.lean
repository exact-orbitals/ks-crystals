import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftIntegrate
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftMeasurable
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftMask

/-! The physical spectator difference on the carrier, before introducing
the supported graph or its kinetic projection. -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology ENNReal
namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine TransverseDomain PhysicalBoundary GateKinetic

local notation "volY" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

private theorem physical_reference_zero_left (z : Phys × Phys) (v : Q.Carrier) :
    referenceChartPair Q 0 v z = 0 := by
  simpa using referenceChartPair_smul_real Q z 0 1 (0 : Q.Carrier) v

private theorem physical_reference_zero_right (z : Phys × Phys) (u : Q.Carrier) :
    referenceChartPair Q u 0 z = 0 := by
  simpa using referenceChartPair_smul_real Q z 1 0 u (0 : Q.Carrier)

variable {Y₀ V : Set Phys}

private theorem physical_reference_integral_eq (x : Phys) (u v : Lp Q.Carrier 2 volY)
    (hu : ∀ᵐ y ∂volY, y ∉ Y₀ → u y = 0) :
    (∫ y in Y₀, referenceChartPair Q (u y) (v y) (x, y)) =
      ∫ y, referenceChartPair Q (u y) (v y) (x, y) := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  exact hu.mono (fun y hy hyY => by rw [hy hyY, physical_reference_zero_left])

/-- Keep the support set explicit. The graph remains on Y₀ even when
the two kernel evaluations are integrated over a smaller V. -/
def physicalShiftKernel (Q : Γ.NormingExteriorForm hN gr X Y δ C) (V : Set Phys)
    (h : Phys) (c : ℝ) (u v : Lp Q.Carrier 2 volY) (x : Phys) : ℂ :=
  ∫ y in V, (c : ℂ) •
    (referenceChartPair Q (u y) (v y) (x, y) - referenceChartPair Q (u y) (v y) (x, y + h))

variable (η : Phys → ℝ) (h : Phys) (mη : MemLp (fun y => (η y : ℂ)) ⊤ volY)
    (mη' : MemLp (fun y => (η (y-h) : ℂ)) ⊤ volY)

local notation "Lc" => (cutShift _ mη h)
local notation "Lr" => (cutShift _ mη' (-h))

theorem physical_carrier_shift_read
    (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K) (ba : b ≤ a)
    (hK : 0 ≤ K 1) (cap : Y₀ ⊆ ball (0 : Phys) b) (hη : ∀ y, |η y| ≤ 1)
    (A c : ℝ) (x : Phys) (hxb : ‖x‖ ≤ b) (u v : Lp Q.Carrier 2 volY)
    (hu : ∀ᵐ y ∂volY, y ∉ Y₀ → u y = 0)
    (hv : ∀ᵐ y ∂volY, y ∉ Y₀ → v y = 0)
    (supf : ∀ᵐ y ∂volY, y ∉ Y₀ → Lr u y = 0) :
    (c : ℂ) • ((A • ∫ y in Y₀, referenceChartPair Q (u y) (Lc v y) (x, y)) -
      (A • ∫ y in Y₀, referenceChartPair Q (Lr u y) (v y) (x, y))) =
      A • physicalShiftKernel Q Y₀ h c u (Lc v) x := by
  let P₀ (y : Phys) := referenceChartPair Q (u y) (Lc v y) (x, y)
  let P₁ (y : Phys) := referenceChartPair Q (Lr u y) (v y) (x, y)
  let P₂ (y : Phys) := referenceChartPair Q (u y) (Lc v y) (x, y + h)
  have key : (∫ y, P₀ y) = (∫ y, P₁ y) + (∫ y, P₀ y - P₂ y) :=
    (F.reference_pair_cutShift field ba hK (Y₀ := Y₀)
      (fun y hy => (mem_ball_zero_iff.mp (cap hy)).le) hxb h η hη
      mη mη' u v hu hv).1
  have key' : (∫ y, P₀ y) - (∫ y, P₁ y) = ∫ y, P₀ y - P₂ y :=
    sub_eq_iff_eq_add.mpr (key.trans (add_comm _ _))
  have part : (∫ y in Y₀, P₀ y - P₂ y) = ∫ y, P₀ y - P₂ y := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact hu.mono (fun y hy hyY => by
      simp only [P₀, P₂, hy hyY, physical_reference_zero_left, sub_zero])
  have p₀ : (∫ y in Y₀, P₀ y) = ∫ y, P₀ y :=
    physical_reference_integral_eq (Q := Q) (Y₀ := Y₀) x u (Lc v) hu
  have p₁ : (∫ y in Y₀, P₁ y) = ∫ y, P₁ y :=
    physical_reference_integral_eq (Q := Q) (Y₀ := Y₀) x (Lr u) v supf
  change (c : ℂ) • ((A • ∫ y in Y₀, P₀ y) - (A • ∫ y in Y₀, P₁ y)) =
    A • ∫ y in Y₀, (c : ℂ) • (P₀ y - P₂ y)
  rw [p₀, p₁, ← smul_sub, key', ← part, integral_smul]
  exact smul_comm (c : ℂ) A _

theorem physical_carrier_shift_inner (hVY : V ⊆ Y₀) (offV : ∀ y ∉ V, η y = 0)
    (c : ℝ) (x : Phys) (u v : Lp Q.Carrier 2 volY) :
    physicalShiftKernel Q Y₀ h c u (Lc v) x = physicalShiftKernel Q V h c u (Lc v) x := by
  let q (y : Phys) := (c : ℂ) •
    (referenceChartPair Q (u y) (Lc v y) (x, y) -
      referenceChartPair Q (u y) (Lc v y) (x, y + h))
  change (∫ y in Y₀, q y) = ∫ y in V, q y
  have zero : ∀ᵐ y ∂volY, y ∉ V → q y = 0 := by
    filter_upwards [cutShift_ae _ mη h v] with y he hy
    have hv : Lc v y = 0 := by
      rw [he, offV y hy, Complex.ofReal_zero, zero_smul]
    simp only [q, hv, physical_reference_zero_right, sub_zero, smul_zero]
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero
    (zero.mono fun y hz hy => hz (fun hv => hy (hVY hv)))).trans
      (setIntegral_eq_integral_of_ae_compl_eq_zero zero).symm

private theorem carrier_kernel_eq (c : ℝ) (u v : Lp Q.Carrier 2 volY) :
    physicalShiftKernel Q V h c u v = fun x : Phys =>
      ∫ y in V, (c : ℂ) • (referenceChartPair Q (u y) (v y) (x, y) -
        referenceChartPair Q (u y) (v y) ((x, y) + ((0 : Phys), h))) := by
  funext x
  unfold physicalShiftKernel
  apply integral_congr_ae
  filter_upwards with y
  rw [Prod.mk_add_mk, add_zero]

theorem physical_carrier_shift_jet
    (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K) (ba : b ≤ a)
    (nn : ∀ i, 0 ≤ K i) {r : ℝ} (margin : r + ‖h‖ ≤ b)
    (mV : MeasurableSet V) (cap : V ⊆ ball (0 : Phys) r)
    (A c : ℝ) (scale : |c| * ‖h‖ ≤ 1) (u v : Lp Q.Carrier 2 volY)
    (i : ℕ) (x : Phys) (hx : x ∈ ball 0 r)
    (q : Phys → ℂ) (ev : q =ᶠ[𝓝 x] fun z => A • physicalShiftKernel Q V h c u v z) :
    ‖iteratedFDeriv ℝ i q x‖ ≤ |A| * K (i+1) * (‖u‖ * ‖v‖) := by
  let H := physicalShiftKernel Q V h c u v
  have form : ContDiffOn ℝ ∞ H (ball 0 r) ∧ ∀ j z, ‖z‖ < r →
      ‖iteratedFDeriv ℝ j H z‖ ≤ K (j + 1) * (‖u‖ * ‖v‖) := by
    unfold H
    rw [carrier_kernel_eq (Q := Q) (V := V) h c u v]
    exact F.integrated_reference_yDifference_jets field ba nn h margin c scale mV cap u v
  have reg : ContDiffAt ℝ i H x :=
    (form.1.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)
  change q =ᶠ[𝓝 x] fun z => A • H z at ev
  rw [(ev.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds, iteratedFDeriv_const_smul_apply' reg,
    norm_smul, Real.norm_eq_abs, mul_assoc |A|]
  exact mul_le_mul_of_nonneg_left (form.2 i x (mem_ball_zero_iff.mp hx)) (abs_nonneg _)

/-- Read the two masks and the two translated arguments in the
abstract fibre, before applying the physical pairing. -/
private theorem carrier_mask_reads {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (T : U →L[ℂ] U) (ρ : Phys → ℝ) (u u₁ u₂ v v₁ : Lp U 2 volY)
    (hu₁ : ⇑u₁ =ᵐ[volY] fun y => (ρ y : ℂ) • T (u y))
    (hu₂ : ⇑u₂ =ᵐ[volY] fun y => (ρ y : ℂ) • T (u₁ y))
    (hv : ⇑v₁ =ᵐ[volY] fun y => (ρ (y-h) : ℂ) • T (v y)) :
    ∀ᵐ y ∂volY, u₂ y = (ρ y : ℂ) • ((ρ y : ℂ) • T (T (u y))) ∧
      u₁ y = (ρ y : ℂ) • T (u y) ∧
      Lc v y = (η y : ℂ) • v (y+h) ∧
      Lc v₁ y = (η y : ℂ) • ((ρ y : ℂ) • T (v (y+h))) := by
  have tr := (measurePreserving_add_right volY h).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hu₁, hu₂, tr.eventually hv, cutShift_ae _ mη h v, cutShift_ae _ mη h v₁]
    with y one two shifted left right
  change v₁ (y+h) = (ρ (y+h-h) : ℂ) • T (v (y+h)) at shifted
  rw [add_sub_cancel_right] at shifted
  refine ⟨?_, one, left, ?_⟩
  · rw [two, one, T.map_smul]
  · rw [right, shifted]

private theorem carrier_mask_room {r : ℝ} (margin : r + ‖h‖ ≤ b)
    {x y : Phys} (hx : ‖x‖ ≤ b) (hy : y ∈ ball 0 r) :
    ‖((x,y) : Phys × Phys)‖ ≤ b ∧ ‖((x,y+h) : Phys × Phys)‖ ≤ b := by
  have small := (mem_ball_zero_iff.mp hy).le
  have rb : r ≤ b := (le_add_of_nonneg_right (norm_nonneg h)).trans margin
  exact ⟨max_le hx (small.trans rb),
    max_le hx ((norm_add_le y h).trans ((add_le_add small le_rfl).trans margin))⟩

/-- Evaluate the pairing on six fibre values before substituting
representatives of the translated columns. -/
private theorem carrier_mask_point {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (R : U → U → Phys × Phys → ℂ) (T : U →L[ℂ] U) (z z' : Phys × Phys)
    (a e c : ℝ) (p q p₂ p₁ q₀ q₁ : U)
    (two : p₂ = (a : ℂ) • ((a : ℂ) • T (T p))) (one : p₁ = (a : ℂ) • T p)
    (left : q₀ = (e : ℂ) • q) (right : q₁ = (e : ℂ) • ((a : ℂ) • T q))
    (move : R ((a : ℂ) • ((a : ℂ) • T (T p))) ((e : ℂ) • q) z -
        R ((a : ℂ) • ((a : ℂ) • T (T p))) ((e : ℂ) • q) z' =
      R ((a : ℂ) • T p) ((e : ℂ) • ((a : ℂ) • T q)) z -
        R ((a : ℂ) • T p) ((e : ℂ) • ((a : ℂ) • T q)) z') :
    (c : ℂ) • (R p₂ q₀ z - R p₂ q₀ z') = (c : ℂ) • (R p₁ q₁ z - R p₁ q₁ z') := by
  rw [two, one, left, right, move]

private theorem carrier_mask_integral {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (R : U → U → Phys × Phys → ℂ) {r : ℝ} (margin : r + ‖h‖ ≤ b)
    (mV : MeasurableSet V) (cap : V ⊆ ball (0 : Phys) r)
    (T : U →L[ℂ] U)
    (move : ∀ (z z' : Phys × Phys), ‖z‖ ≤ b → ‖z'‖ ≤ b → ∀ (a e : ℝ) (p q : U),
      R ((a : ℂ) • ((a : ℂ) • T (T p))) ((e : ℂ) • q) z -
        R ((a : ℂ) • ((a : ℂ) • T (T p))) ((e : ℂ) • q) z' =
      R ((a : ℂ) • T p) ((e : ℂ) • ((a : ℂ) • T q)) z -
        R ((a : ℂ) • T p) ((e : ℂ) • ((a : ℂ) • T q)) z')
    (ρ : Phys → ℝ) (c : ℝ) (x : Phys) (hxb : ‖x‖ ≤ b)
    (u u₁ u₂ v v₁ : Lp U 2 volY)
    (hu₁ : ⇑u₁ =ᵐ[volY] fun y => (ρ y : ℂ) • T (u y))
    (hu₂ : ⇑u₂ =ᵐ[volY] fun y => (ρ y : ℂ) • T (u₁ y))
    (hv : ⇑v₁ =ᵐ[volY] fun y => (ρ (y-h) : ℂ) • T (v y)) :
    (∫ y in V, (c : ℂ) • (R (u₂ y) (Lc v y) (x,y) - R (u₂ y) (Lc v y) (x,y+h))) =
      ∫ y in V, (c : ℂ) • (R (u₁ y) (Lc v₁ y) (x,y) - R (u₁ y) (Lc v₁ y) (x,y+h)) := by
  have reads := carrier_mask_reads η h mη T ρ u u₁ u₂ v v₁ hu₁ hu₂ hv
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem mV, reads.filter_mono ae_restrict_le] with y hy read
  obtain ⟨two, one, left, right⟩ := read
  obtain ⟨z₀, z₁⟩ := carrier_mask_room h margin hxb (cap hy)
  exact carrier_mask_point R T (x,y) (x,y+h) (ρ y) (η y) c
    (u y) (v (y+h)) (u₂ y) (u₁ y) (Lc v y) (Lc v₁ y) two one left right
    (move (x,y) (x,y+h) z₀ z₁ (ρ y) (η y) (u y) (v (y+h)))

theorem physical_carrier_shift_mask
    (mat : JointPotentialMatrix Q b) {r : ℝ} (margin : r + ‖h‖ ≤ b)
    (mV : MeasurableSet V) (cap : V ⊆ ball (0 : Phys) r)
    {g : Rep n} (T : Q.Carrier →L[ℂ] Q.Carrier)
    (act : ∀ u, Q.evaluation (T u) = twoHoleColumnMult (Λ.supercell l hl) g (Q.evaluation u))
    (ρ : Phys → ℝ) (c : ℝ) (x : Phys) (hxb : ‖x‖ ≤ b)
    (u u₁ u₂ v v₁ : Lp Q.Carrier 2 volY)
    (hu₁ : ⇑u₁ =ᵐ[volY] fun y => (ρ y : ℂ) • T (u y))
    (hu₂ : ⇑u₂ =ᵐ[volY] fun y => (ρ y : ℂ) • T (u₁ y))
    (hv : ⇑v₁ =ᵐ[volY] fun y => (ρ (y-h) : ℂ) • T (v y)) :
    physicalShiftKernel Q V h c u₂ (Lc v) x = physicalShiftKernel Q V h c u₁ (Lc v₁) x := by
  exact carrier_mask_integral η h mη (referenceChartPair Q) margin mV cap T
    (fun _ _ hz hz' a e p q =>
      JointPotentialMatrix.reference_pair_difference_shiftedMask mat hz hz' T act a a e rfl p q)
    ρ c x hxb u u₁ u₂ v v₁ hu₁ hu₂ hv

end ThermalCrystals.Ground.GroundCell
