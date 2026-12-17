import ThermalCrystals.Ground.TwoHoleTailPhysicalKernelWitness
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftPaid
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders
import ThermalCrystals.Ground.TwoHoleTailPhysicalStep

/-! The kernel of the actual paid row uses the same shift and the
same spectator action on the two copies of the transverse gate. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b a D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D)

local notation "μ" => (volume : Measure Phys)
local notation "L" => Λ.supercell l hl
local notation "G₀" => (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b))
local notation "E₀" => (conormalEvaluation Q (2*D))

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- Transport the a.e. formula along the spectator equality before
specializing the evaluation to the supported graph. -/
private theorem gate_read_of_spec {V B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (ev : V → Phys → B) {u v : V} (same : u = v) (ρ : Phys → ℝ) (z : Phys → B)
    (read : ev v =ᵐ[μ] fun y => ρ y • z y) :
    ev u =ᵐ[μ] fun y => (ρ y : ℂ) • z y := by
  subst u
  simpa only [Complex.coe_smul] using read

private theorem physical_gate_spectator_read {g : Rep n} (d : FirstDerivatives L g)
    (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (ρ : Phys → ℝ) (sm : ContDiff ℝ ∞ ρ) (cp : HasCompactSupport ρ)
    (f : graph (embed E₀ (mYb b))) :
    let J := conormalGate Q (conormalAlpha_pos hD) (mYb b) d sg ρ sm cp
    ⇑((G₀).spectator (J.full f)).val =ᵐ[μ] fun y =>
      (ρ y : ℂ) • conormalSpectatorMap Q d sg (((G₀).spectator f).val y) := by
  intro J
  have same := J.spec f
  let ev : ↥(supported Q.Carrier (mYb b)) → Phys → Q.Carrier := fun u => ⇑u.val
  let z : Phys → Q.Carrier := fun y => conormalSpectatorMap Q d sg (((G₀).spectator f).val y)
  have transport := gate_read_of_spec ev same ρ z
  have read := conormalGate_form_ae Q (conormalAlpha_pos hD) (mYb b) d sg ρ sm cp
    ((G₀).spectator f)
  exact transport read

private theorem physical_shift_jet_cap {K : ℕ → ℝ} (nn : ∀ i, 0 ≤ K i)
    {i k : ℕ} (hi : i ≤ k) (α x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |α| * K (i+1) * x * y ≤ |α| * conormalJetCap K (k+1) * x * y := by
  have h : K (i+1) ≤ conormalJetCap K (k+1) :=
    Finset.single_le_sum (fun m _ => nn m) (Finset.mem_range.mpr (by omega))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg α)) hx) hy

/-- Both estimates use the same integral identity. Infer its type from
the two kernel witnesses before supplying the physical row. -/
private theorem kernel_rung_read {P A B : Prop} (jet : P → A) (move : P → B)
    (read : P) : A ∧ B := ⟨jet read, move read⟩

/-- The constants hold for every step with support in the common inner
ball. There is no dependence on the norm of the inverse step. -/
theorem physical_kernel_rung {K : ℕ → ℝ}
    (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a) (nn : ∀ i, 0 ≤ K i)
    (K₂ : ℕ) {r t : ℝ} (tr : t ≤ r) (rb : r ≤ b/2) (hb : 0 < b)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (hη : ∀ y, |η y| ≤ 1)
    (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    (h : Phys) (margin : 31*b/32 + ‖h‖ ≤ b)
    (off' : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) {cₛ : ℝ} (scale : |cₛ| * ‖h‖ ≤ 1)
    {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (s : ConormalInteriorStep G₀)
    {Z ζ : ℝ} :
    let J := conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) d sg hh₀ j
    let J₂ := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) d sg hh₀ j h
    let S := graphShift E₀ (mYb b) η sm cp off h
    let T := graphShift E₀ (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) off' (-h)
    let Gy := yQuotientChartForm s.openU s.F₀ cₛ S T
    s.PhysicalReadout J (ball 0 r) s.χ Z ζ C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)) →
    (∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f w,
      ‖iteratedFDeriv ℝ i (fun y => Gy.val y f w) x‖ ≤
        (|2*D| * conormalJetCap K (K₂+1)) * ‖f‖ * ‖w‖) ∧
    ∀ x ∈ ball (0:Phys) t, ∀ f w, Gy.val x (J.full (J.full f)) w =
      Gy.val x (J.full f) (J₂.full w) := by
  intro J J₂ S T Gy data
  have sub : ball (0:Phys) t ⊆ s.U := by rw [data.region]; exact ball_subset_ball tr
  have cap : ball (0:Phys) (31*b/32) ⊆ ball (0:Phys) b :=
    ball_subset_ball (by linarith only [hb])
  have small : ball (0:Phys) t ⊆ ball (0:Phys) (31*b/32) :=
    ball_subset_ball (by linarith only [tr, rb, hb])
  let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
  have jet := physical_yQuotient_kernel_jet (Q := Q) (V := ball (0:Phys) (31*b/32))
    (r := 31*b/32) (mYb b) s.openU E₀ inj η sm cp off
    h (contDiff_shift sm h) (hasCompactSupport_shift cp h) off' F field ba nn margin
    subset_rfl measurableSet_ball cap subset_rfl inner hη (2*D) cₛ scale s.F₀
  have move := physical_yQuotient_kernel_mask_move (Q := Q) (V := ball (0:Phys) (31*b/32))
    (r := 31*b/32) (mYb b) s.openU E₀ inj η sm cp off
    h (contDiff_shift sm h) (hasCompactSupport_shift cp h) off' F field mat ba (nn 1) margin
    subset_rfl measurableSet_ball cap subset_rfl inner hη (2*D) cₛ s.F₀
  have onAction := kernel_rung_read jet move
  have both := onAction data.action
  constructor
  · intro i hi x hx f w
    have bound := both.1 (O := ball (0:Phys) t) isOpen_ball sub small i x hx f w
    exact bound.trans (physical_shift_jet_cap nn hi _ _ _ (norm_nonneg _) (norm_nonneg _))
  · intro x hx f w
    have hxb := (mem_ball_zero_iff.mp (cap (small hx))).le
    have gates := both.2 (g := g) (conormalSpectatorMap Q d sg) (conormalSpectatorMap_act Q d sg)
      (driftRadialPadCut h₀ j) J J₂
    have forward := gates
      (physical_gate_spectator_read Q hD d sg _ (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2)
    have reverse := forward
      (physical_gate_spectator_read Q hD d sg _ (contDiff_shift (radial_pad_smooth hh₀ j).1 h)
        (hasCompactSupport_shift (radial_pad_smooth hh₀ j).2 h))
    exact reverse x (sub hx) hxb f w

end ThermalCrystals.Ground.GroundCell
