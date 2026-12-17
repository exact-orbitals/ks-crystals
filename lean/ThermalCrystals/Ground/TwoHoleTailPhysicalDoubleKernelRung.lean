import ThermalCrystals.Ground.TwoHoleTailPhysicalCroppedKernel
import ThermalCrystals.Ground.TwoHoleTailPhysicalSurvivingCrop
import ThermalCrystals.Ground.TwoHoleTailPhysicalKernelRung

/-! The iterated spectator source on the physical radial gate.
Use the next plateau only in the test. The source gate moves by h+k. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep
open private kernel_chart_spectator_norm_le from ThermalCrystals.Ground.TwoHoleTailPhysicalKernelWitness
open private physical_gate_spectator_read from ThermalCrystals.Ground.TwoHoleTailPhysicalKernelRung

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b a D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D)

local notation "μ" => (volume : Measure Phys)
local notation "L" => Λ.supercell l hl

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private theorem double_jet_cap {K : ℕ → ℝ} (nn : ∀ i, 0 ≤ K i)
    {i m : ℕ} (hi : i ≤ m) (A x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |A| * K (i+2) * x * y ≤ |A| * conormalJetCap K (m+2) * x * y := by
  have h : K (i+2) ≤ conormalJetCap K (m+2) :=
    Finset.single_le_sum (fun j _ => nn j) (Finset.mem_range.mpr (by omega))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg A)) hx) hy

/-- Pass the value formula in the form given by the radial gate. Perform
the cutoff conversion and choose the zero shift on the supported chart,
before the two quotient families are introduced. -/
private theorem double_crop_of_gate {A H : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : A →L[ℂ] H) (inj : Function.Injective E)
    {b h₀ : ℝ} (hb : 0 < b) (hh₀ : 0 < h₀)
    {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) (j : ℕ) (hj : j+1 ≤ top)
    (η : Phys → ℝ) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h k : Phys) (small : ‖h‖ + ‖k‖ < b/32)
    (mY : MeasurableSet (ball (0:Phys) b)) (J : (supportedChart E inj mY).Mask)
    (T : H →L[ℂ] H) (read : ∀ v : Lp H 2 μ, ⇑(J.value v) =ᵐ[μ]
      fun y => driftRadialPadCut h₀ j y • T (v y)) :
    letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported A mY)) (K := H) (embed E mY)
    ∃ P : ↥(graph (embed E mY)) →L[ℂ] ↥(graph (embed E mY)),
      (∀ f, P (J.full f) = J.full f) ∧
      (∀ f, ‖((supportedChart E inj mY).spectator (P f)).val‖ ≤ ‖f‖) ∧
      ∀ f, ∀ᵐ y ∂μ, ((supportedChart E inj mY).spectator (P f)).val y ≠ 0 →
        y ∈ ball (0:Phys) (31*b/32) ∧ y+k ∈ ball (0:Phys) (31*b/32) ∧
        η y = 1 ∧ η (y+h) = 1 ∧ η (y+k) = 1 := by
  have value : ∀ v, ∀ᵐ y ∂μ, J.value v y = rootRadialCut h₀ j y • T (v y) :=
    fun v => read v
  have chosen := physical_surviving_crop (Q := A) (K := H) E inj hb hh₀ room j hj
    η flat h k small mY J T value
  obtain ⟨off, fixed, crop, survive⟩ := chosen
  let P := graphShift E mY (rootRadialCut h₀ (j+1))
    (radial_pad_smooth hh₀ (j+1)).1 (radial_pad_smooth hh₀ (j+1)).2 off 0
  exact ⟨P, fixed, crop, survive⟩

/-- Compose the fixed-shift identity with the translated second integral
only on the common surviving support of the cropped test. -/
private theorem double_read_after_crop {K : ℕ → ℝ}
    (fields : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a) (nn : ∀ i, 0 ≤ K i)
    (K₂ : ℕ) {r t : ℝ} (tr : t ≤ r) (rb : r ≤ b/2) (hb : 0 < b)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (unit : ∀ y, |η y| ≤ 1)
    (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    {h₀ : ℝ} (hh₀ : 0 < h₀) (width₀ : h₀ ≤ b/32) {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (j : ℕ) (hj : j+1 ≤ top) (h k : Phys) (hh : ‖h‖ < h₀/2) (hk : ‖k‖ < h₀/2)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    {c d : ℝ} (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    {g : Rep n} (dg : FirstDerivatives L g) (sg : ∀ (σ : Equiv.Perm (Fin n)) q, g (q ∘ σ) = g q)
    {Z ζ : ℝ} :
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let J := conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j
    let Jtot := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j (h+k)
    let S := graphShift E (mYb b) η sm cp off h
    let S' := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E (mYb b) η sm cp off k
    let R := graphShift E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' L n) (embed E (mYb b))
    ∀ s : ConormalInteriorStep G, s.PhysicalReadout J (ball 0 r) s.χ Z ζ C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)) →
    let Gi := yQuotientChartForm s.openU s.F₀ c S S'
    let Gij := yQuotientChartForm s.openU Gi d T R
    ∀ P : ↥(graph (embed E (mYb b))) →L[ℂ] ↥(graph (embed E (mYb b))),
      let Ghat := physicalTestCrop P Gij
      let V := ball (0:Phys) (31*b/32)
      let π := fun f : ↥(graph (embed E (mYb b))) => (G.spectator f).val
      let m := cutMul η sm cp
      (∀ f, ∀ᵐ y ∂μ, π (P f) y ≠ 0 → y ∈ V ∧ y+k ∈ V ∧
        η y = 1 ∧ η (y+h) = 1 ∧ η (y+k) = 1) →
      ∀ x ∈ ball (0:Phys) t, ∀ f w, Ghat.val x f w =
        (2*D) • physicalDoubleKernel Q V h k c d (π (P f))
          (cutShift _ m h (cutShift _ m k (π w))) x := by
  intro E G J Jtot S S' T R s data Gi Gij P Ghat V π m survive
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
  let O := ball (0:Phys) t
  have sub : O ⊆ s.U := by rw [data.region]; exact ball_subset_ball tr
  have cap : V ⊆ ball (0:Phys) b := ball_subset_ball (by linarith)
  have small : O ⊆ V := ball_subset_ball (by linarith)
  have bound (x : Phys) (hx : x ∈ O) : ‖x‖ ≤ b := (mem_ball_zero_iff.mp (cap (small hx))).le
  have margin : 31*b/32 + ‖k‖ + ‖h‖ ≤ b := by linarith
  let o := cutMul _ (contDiff_shift sm k) (hasCompactSupport_shift cp k)
  have forward (f : ↥(graph (embed E (mYb b)))) : π (T f) = cutShift _ m k (π f) :=
    congrArg (fun z : supported Q.Carrier (mYb b) => z.val)
      (graphShift_spectator E (mYb b) η sm cp off k inj f)
  have reverse (f : ↥(graph (embed E (mYb b)))) : π (R f) = cutShift _ o (-k) (π f) :=
    congrArg (fun z : supported Q.Carrier (mYb b) => z.val)
      (graphShift_spectator E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k) inj f)
  have roomH : 31*b/32 + ‖h‖ ≤ b := by linarith only [margin, norm_nonneg k]
  have first := physical_yQuotient_kernel_read_inner (Q := Q) (mYb b) s.openU E inj η sm cp
    off h (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh fields field ba (nn 1)
    subset_rfl unit (2*D) c s.F₀
  have start := first data.action (V := V)
  have inside := start cap inner
  have outer := physical_cropped_kernel_read (Q := Q) (U := s.U)
    (F := ↥(graph (embed E (mYb b)))) (r := 31*b/32) (V := V)
    fields field ba measurableSet_ball subset_rfl η h k roomH m o π P T R
  have shifted := outer forward reverse
  have both := shifted survive s.openU Gi (2*D) c d
  intro x hx f w
  have atX := inside x (sub hx) (bound x hx)
  have result := both x (bound x hx) atX
  exact result f w

/-- Use the same readout for the norm estimate and the mask transfer.
The two tests and the shifted input are maps on one Hilbert space. -/
private theorem double_bounds_of_read {F : Type} [NormedAddCommGroup F]
    [ipF : InnerProductSpace ℂ F] {U : Set Phys} {K : ℕ → ℝ}
    (fields : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a) (nn : ∀ i, 0 ≤ K i)
    (K₂ : ℕ) {t : ℝ} (tb : t ≤ b/2) (hb : 0 < b)
    (η : Phys → ℝ) (m : MemLp (fun y => (η y : ℂ)) ⊤ μ) (unit : ∀ y, |η y| ≤ 1)
    (h k : Phys) (margin : 31*b/32 + ‖k‖ + ‖h‖ ≤ b)
    {c d : ℝ} (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    (π : F → Lp Q.Carrier 2 μ) (P J Jtot : F →L[ℂ] F) (fixed : ∀ f, P (J f) = J f)
    (proj : ∀ f, ‖π f‖ ≤ ‖f‖) (crop : ∀ f, ‖π (P f)‖ ≤ ‖f‖)
    {g : Rep n} (T : Q.Carrier →L[ℂ] Q.Carrier)
    (act : ∀ u, Q.evaluation (T u) = twoHoleColumnMult L g (Q.evaluation u))
    (ρ : Phys → ℝ)
    (one : ∀ f, ⇑(π (J f)) =ᵐ[μ] fun y => (ρ y : ℂ) • T (π f y))
    (both : ∀ w, ⇑(π (Jtot w)) =ᵐ[μ] fun y => (ρ (y-(h+k)) : ℂ) • T (π w y))
    (Ghat : ConormalChartForm F U)
    (read : ∀ x ∈ ball (0:Phys) t, ∀ f w, Ghat.val x f w =
      (2*D) • physicalDoubleKernel Q (ball (0:Phys) (31*b/32)) h k c d (π (P f))
        (cutShift _ m h (cutShift _ m k (π w))) x) :
    (∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f w,
      ‖iteratedFDeriv ℝ i (fun y => Ghat.val y f w) x‖ ≤
        (|2*D| * conormalJetCap K (K₂+2)) * ‖f‖ * ‖w‖) ∧
    ∀ x ∈ ball (0:Phys) t, ∀ f w, Ghat.val x (J (J f)) w =
      Ghat.val x (J f) (Jtot w) := by
  let V := ball (0:Phys) (31*b/32)
  have small : ball (0:Phys) t ⊆ V := ball_subset_ball (by linarith only [tb, hb])
  constructor
  · intro i hi x hx f w
    have jet := physical_cropped_kernel_jet (V := V) (r := 31*b/32) fields field ba nn
      measurableSet_ball subset_rfl η h k margin m unit π P proj crop Ghat (2*D) c d
      hs ks isOpen_ball small read i x hx f w
    exact jet.trans (double_jet_cap nn hi _ _ _ (norm_nonneg _) (norm_nonneg _))
  · intro x hx f w
    have hxb : ‖x‖ ≤ b := (mem_ball_zero_iff.mp hx).le.trans (by linarith only [tb, hb])
    exact physical_cropped_kernel_mask (V := V) (r := 31*b/32) (g := g) mat h k margin
      measurableSet_ball subset_rfl η m π P J Jtot fixed T act ρ one both
      Ghat (2*D) c d x hxb (read x hx) f w

/-- Both reverse support assumptions refer to a single shift. The
conclusion uses the original twice-masked test through P ∘ J = J. -/
theorem physical_double_kernel_rung {K : ℕ → ℝ}
    (fields : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a) (nn : ∀ i, 0 ≤ K i)
    (K₂ : ℕ) {r t : ℝ} (tr : t ≤ r) (rb : r ≤ b/2) (hb : 0 < b)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (unit : ∀ y, |η y| ≤ 1)
    (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    {h₀ : ℝ} (hh₀ : 0 < h₀) (width₀ : h₀ ≤ b/32) {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (j : ℕ) (hj : j+1 ≤ top) (h k : Phys) (hh : ‖h‖ < h₀/2) (hk : ‖k‖ < h₀/2)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    {c d : ℝ} (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    {g : Rep n} (dg : FirstDerivatives L g) (sg : ∀ (σ : Equiv.Perm (Fin n)) q, g (q ∘ σ) = g q)
    {Z ζ : ℝ} :
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let J := conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j
    let Jtot := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j (h+k)
    let S := graphShift E (mYb b) η sm cp off h
    let S' := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E (mYb b) η sm cp off k
    let R := graphShift E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' L n) (embed E (mYb b))
    ∀ s : ConormalInteriorStep G, s.PhysicalReadout J (ball 0 r) s.χ Z ζ C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)) →
    let Gi := yQuotientChartForm s.openU s.F₀ c S S'
    let Gij := yQuotientChartForm s.openU Gi d T R
    ∃ P : ↥(graph (embed E (mYb b))) →L[ℂ] ↥(graph (embed E (mYb b))),
      (∀ f, P (J.full f) = J.full f) ∧
      let Ghat := physicalTestCrop P Gij
      (∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f w,
        ‖iteratedFDeriv ℝ i (fun y => Ghat.val y f w) x‖ ≤
          (|2*D| * conormalJetCap K (K₂+2)) * ‖f‖ * ‖w‖) ∧
      ∀ x ∈ ball (0:Phys) t, ∀ f w, Ghat.val x (J.full (J.full f)) w =
        Ghat.val x (J.full f) (Jtot.full w) := by
  intro E G J Jtot S S' T R s data Gi Gij
  let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
  have margin : 31*b/32 + ‖k‖ + ‖h‖ ≤ b := by linarith only [hh, hk, width₀]
  have steps : ‖h‖ + ‖k‖ < b/32 := by linarith only [hh, hk, width₀]
  have gate := plateau_conormalGate_value_ae Q (conormalAlpha_pos hD) (mYb b) dg sg
    (driftRadialPadCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
  have atChart := double_crop_of_gate (A := Q.Carrier) (H := ColumnSpace' L n)
    E inj hb hh₀ room j hj η flat h k steps (mYb b)
  have atGate := atChart J (twoHoleColumnMult L g)
  have chosen := atGate gate
  obtain ⟨P, fixed, crop, survive⟩ := chosen
  refine ⟨P, fixed, ?_⟩
  intro Ghat
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  let π := fun f : ↥(graph (embed E (mYb b))) => (G.spectator f).val
  have proj (z : ↥(graph (embed E (mYb b)))) : ‖π z‖ ≤ ‖z‖ :=
    kernel_chart_spectator_norm_le (embed E (mYb b)) (embed_injective E inj (mYb b)) z
  have afterCrop := double_read_after_crop Q hD fields field mat ba nn K₂ tr rb hb
    η sm cp off unit inner flat hh₀ width₀ room j hj h k hh hk oh ok hs ks dg sg s data P
  have read := afterCrop survive
  have estimate := double_bounds_of_read (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
    (U := s.U) (t := t) (g := g) Q fields field mat ba nn K₂ (tr.trans rb) hb
    η (cutMul η sm cp) unit h k margin hs ks π P J.full Jtot.full fixed proj crop
    (conormalSpectatorMap Q dg sg) (conormalSpectatorMap_act Q dg sg) (driftRadialPadCut h₀ j)
  have one := physical_gate_spectator_read (b := b) Q hD dg sg (driftRadialPadCut h₀ j)
    (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
  have both := physical_gate_spectator_read (b := b) Q hD dg sg (fun y => driftRadialPadCut h₀ j (y-(h+k)))
    (contDiff_shift (radial_pad_smooth hh₀ j).1 (h+k))
    (hasCompactSupport_shift (radial_pad_smooth hh₀ j).2 (h+k))
  have test := estimate one
  have moved := test both Ghat
  exact moved read

end ThermalCrystals.Ground.GroundCell
