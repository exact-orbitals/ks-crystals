import ThermalCrystals.Ground.TwoHoleTailPhysicalKernelData
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleKernelRung
import ThermalCrystals.Ground.TwoHoleTailPhysicalRungForms

/-! The radial gate fixes a single test crop. Select the resulting
mixed coefficient once for the equation, jet bound and mask move. -/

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

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- Open the mixed witness on the chart. The fixed-point identity
selects the very same crop in the form agreement and the mixed bound. -/
private theorem rung_kernel_of_crop {F A H : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain F A (Lp H 2 μ) 3) (J Jh Jk Jtot : G.Mask)
    (ζ κ c d : ℝ) (S S' T R : F →L[ℂ] F) (B B' : F →L⋆[ℂ] F →L[ℂ] ℂ)
    {U : Set Phys} (ho : IsOpen U) (F₀ : ConormalChartForm F U)
    (t : ℝ) (K₂ : ℕ) (Cy Cy₂ : ℝ)
    (crop :
      let Gi := yQuotientChartForm ho F₀ c S S'
      let Gij := yQuotientChartForm ho Gi d T R
      ∃ P : F →L[ℂ] F, (∀ f, P (J.full f) = J.full f) ∧
        let Ghat := physicalTestCrop P Gij
        (∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f w,
          ‖iteratedFDeriv ℝ i (fun y => Ghat.val y f w) x‖ ≤ Cy₂ * ‖f‖ * ‖w‖) ∧
        ∀ x ∈ ball (0:Phys) t, ∀ f w, Ghat.val x (J.full (J.full f)) w =
          Ghat.val x (J.full f) (Jtot.full w))
    (forms : PhysicalRungForms G J ζ κ c d S S' T R B B' ho)
    (first : PhysicalKernelBound (yQuotientChartForm ho F₀ c S S') J.full Jh.full t K₂ Cy)
    (second : PhysicalKernelBound (yQuotientChartForm ho F₀ d T R) J.full Jk.full t K₂ Cy) :
    PhysicalRungKernel G J Jh Jk Jtot ζ κ c d S S' T R B B' ho F₀ t K₂ Cy Cy₂ := by
  obtain ⟨P, fixed, mixed⟩ := crop
  have eqn := forms F₀ P fixed
  unfold PhysicalRungKernel
  intro D₀ Fm Hi Hj Gi Gj
  exact ⟨physicalTestCrop P (yQuotientChartForm ho Gi d T R), first, second, mixed, eqn⟩

/-- Form the two single-shift bounds with the chart's own Hilbert
structure, including all projections of the step and masks. -/
private abbrev RungStepBound {F A H : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain F A (Lp H 2 μ) 3) (s : ConormalInteriorStep G)
    (J J₂ : G.Mask) (c : ℝ) (S T : F →L[ℂ] F) (t : ℝ) (K₂ : ℕ) (Cy : ℝ) : Prop :=
  PhysicalKernelBound (F := F) (ipF := ipF)
    (yQuotientChartForm s.openU s.F₀ c S T) J.full J₂.full t K₂ Cy

section

variable {A H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Store the producer's existential with the operator space of the
supported graph. The shift order and the two masks are indices. -/
private structure RungGraphCrop (E : A →L[ℂ] H) {Y : Set Phys} (mY : MeasurableSet Y)
    (G : AngularChartDomain ↥(graph (embed E mY)) ↥(supported A mY) (Lp H 2 μ) 3)
    (J Jtot : G.Mask) (c d : ℝ)
    (S S' T R : ↥(graph (embed E mY)) →L[ℂ] ↥(graph (embed E mY)))
    (s : ConormalInteriorStep G) (t : ℝ) (K₂ : ℕ) (Cy₂ : ℝ) : Prop where
  read :
    letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported A mY)) (K := H) (embed E mY)
    let Gi := yQuotientChartForm s.openU s.F₀ c S S'
    let Gij := yQuotientChartForm s.openU Gi d T R
    ∃ P : ↥(graph (embed E mY)) →L[ℂ] ↥(graph (embed E mY)),
      (∀ f, P (J.full f) = J.full f) ∧
      let Ghat := physicalTestCrop P Gij
      (∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f w,
        ‖iteratedFDeriv ℝ i (fun y => Ghat.val y f w) x‖ ≤ Cy₂ * ‖f‖ * ‖w‖) ∧
      ∀ x ∈ ball (0:Phys) t, ∀ f w, Ghat.val x (J.full (J.full f)) w =
        Ghat.val x (J.full f) (Jtot.full w)

/-- Match the graph's maps with the Hilbert chart before any particular
physical evaluation or radial cutoff is substituted. -/
private theorem rung_kernel_on_graph (E : A →L[ℂ] H) {Y : Set Phys} (mY : MeasurableSet Y)
    (G : AngularChartDomain ↥(graph (embed E mY)) ↥(supported A mY) (Lp H 2 μ) 3)
    (J Jh Jk Jtot : G.Mask) (ζ κ c d : ℝ)
    (S S' T R : ↥(graph (embed E mY)) →L[ℂ] ↥(graph (embed E mY)))
    (B B' : ↥(graph (embed E mY)) →L⋆[ℂ] ↥(graph (embed E mY)) →L[ℂ] ℂ)
    (s : ConormalInteriorStep G) (t : ℝ) (K₂ : ℕ) (Cy Cy₂ : ℝ)
    (crop : RungGraphCrop E mY G J Jtot c d S S' T R s t K₂ Cy₂) :
    letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported A mY)) (K := H) (embed E mY)
    PhysicalRungForms (ipF := ip) G J ζ κ c d S S' T R B B' s.openU →
    RungStepBound (F := ↥(graph (embed E mY))) (ipF := ip)
      (A := ↥(supported A mY)) (H := H) G s J Jh c S S' t K₂ Cy →
    RungStepBound (F := ↥(graph (embed E mY))) (ipF := ip)
      (A := ↥(supported A mY)) (H := H) G s J Jk d T R t K₂ Cy →
    PhysicalRungKernel (ipF := ip) G J Jh Jk Jtot ζ κ c d S S' T R B B' s.openU s.F₀ t K₂ Cy Cy₂ := by
  letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported A mY)) (K := H) (embed E mY)
  have assemble := rung_kernel_of_crop
    (F := ↥(graph (embed E mY))) (ipF := ip) (A := ↥(supported A mY)) (H := H)
    G J Jh Jk Jtot ζ κ c d S S' T R B B' s.openU s.F₀ t K₂ Cy Cy₂
  have cropped := assemble crop.read
  exact cropped

end

/-- Compare the scalar test functions before taking their derivatives. -/
private theorem rung_jet_at {i : ℕ} {x : Phys} {u : Phys → ℂ} {a : ℝ}
    (estimate : ‖iteratedFDeriv ℝ i u x‖ ≤ a) {v : Phys → ℂ} {b : ℝ}
    (cost : a = b) (test : u = v) :
    ‖iteratedFDeriv ℝ i v x‖ ≤ b := by
  rw [← test, ← cost]
  exact estimate

/-- Transfer the producer's conclusion with both masks and all four
maps still variable on its original physical carrier. -/
private theorem rung_crop_transfer (b c d t : ℝ) (K₂ : ℕ) (Cy₂ : ℝ) :
    let E := conormalEvaluation Q (2*D)
    let G : AngularChartDomain ↥(graph (embed E (mYb b))) ↥(supported Q.Carrier (mYb b))
        (Lp (ColumnSpace' L n) 2 μ) 3 :=
      conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    ∀ (J Jtot : G.Mask)
      (S S' T R : ↥(graph (embed E (mYb b))) →L[ℂ] ↥(graph (embed E (mYb b)))),
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' L n) (embed E (mYb b))
    ∀ s : ConormalInteriorStep G,
    (let Gi := yQuotientChartForm s.openU s.F₀ c S S'
     let Gij := yQuotientChartForm s.openU Gi d T R
     ∃ P : ↥(graph (embed E (mYb b))) →L[ℂ] ↥(graph (embed E (mYb b))),
       (∀ f, P (J.full f) = J.full f) ∧
       let Ghat := physicalTestCrop P Gij
       (∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f w,
         ‖iteratedFDeriv ℝ i (fun y => Ghat.val y f w) x‖ ≤ Cy₂ * ‖f‖ * ‖w‖) ∧
       ∀ x ∈ ball (0:Phys) t, ∀ f w, Ghat.val x (J.full (J.full f)) w =
         Ghat.val x (J.full f) (Jtot.full w)) →
    RungGraphCrop (A := Q.Carrier) (H := ColumnSpace' L n) E (mYb b)
      G J Jtot c d S S' T R s t K₂ Cy₂ := by
  intro E G J Jtot S S' T R s raw
  refine ⟨?_⟩
  refine Exists.elim raw ?_
  intro P witness
  refine ⟨P, ?_⟩
  refine And.intro ?_ ?_
  · intro f
    exact witness.1 f
  · refine And.intro ?_ ?_
    · intro i hi x hx f w
      have right := And.right witness
      have jet := And.left right
      have estimate := jet i hi x hx f w
      refine rung_jet_at estimate ?_ ?_
      · rfl
      · refine funext ?_
        intro y
        rfl
    · intro x hx f w
      exact witness.2.2 x hx f w

/-- Apply the verified double kernel once at the prescribed rung. -/
private theorem rung_graph_crop_at {K : ℕ → ℝ}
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
    RungGraphCrop (A := Q.Carrier) (H := ColumnSpace' L n) E (mYb b)
      G J Jtot c d S S' T R s t K₂ (|2*D| * conormalJetCap K (K₂+2)) := by
  intro E G J Jtot S S' T R s data
  -- The producer has already substituted the two gates and four shifts.
  -- Pass those same terms to the transfer before comparing the existential.
  have transfer := rung_crop_transfer Q hD b c d t K₂ (|2*D| * conormalJetCap K (K₂+2))
    (conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j)
    (conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j (h+k))
    (graphShift (conormalEvaluation Q (2*D)) (mYb b) η sm cp off h)
    (graphShift (conormalEvaluation Q (2*D)) (mYb b) _ (contDiff_shift sm h)
      (hasCompactSupport_shift cp h) oh (-h))
    (graphShift (conormalEvaluation Q (2*D)) (mYb b) η sm cp off k)
    (graphShift (conormalEvaluation Q (2*D)) (mYb b) _ (contDiff_shift sm k)
      (hasCompactSupport_shift cp k) ok (-k)) s
  have source := physical_double_kernel_rung Q hD fields field mat ba nn K₂ tr rb hb
    η sm cp off unit inner flat hh₀ width₀ room j hj h k hh hk oh ok hs ks dg sg s data
  have indexed := transfer source
  exact indexed

private theorem rung_single_margin {b h₀ : ℝ} {h : Phys}
    (hb : 0 < b) (width : h₀ ≤ b/32) (hh : ‖h‖ < h₀/2) :
    31*b/32 + ‖h‖ ≤ b := by
  linarith only [hb, width, hh]

/-- Name the single-shift conclusion at the producer's chart, before
comparing it with either of the two arguments of the mixed row. -/
private theorem rung_single_bound {K : ℕ → ℝ}
    (fields : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a) (nn : ∀ i, 0 ≤ K i)
    (K₂ : ℕ) {r t : ℝ} (tr : t ≤ r) (rb : r ≤ b/2) (hb : 0 < b)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (unit : ∀ y, |η y| ≤ 1)
    (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    (h : Phys) (margin : 31*b/32 + ‖h‖ ≤ b)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0)
    {c : ℝ} (hs : |c| * ‖h‖ ≤ 1)
    {g : Rep n} (dg : FirstDerivatives L g) (sg : ∀ (σ : Equiv.Perm (Fin n)) q, g (q ∘ σ) = g q)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ)
    (s : ConormalInteriorStep (conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)))
    {Z ζ : ℝ} :
    let J := conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j
    let Jh := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j h
    let S := graphShift (conormalEvaluation Q (2*D)) (mYb b) η sm cp off h
    let S' := graphShift (conormalEvaluation Q (2*D)) (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let Gy := yQuotientChartForm s.openU s.F₀ c S S'
    s.PhysicalReadout J (ball 0 r) s.χ Z ζ C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)) →
    PhysicalKernelBound (F := ↥(graph (embed (conormalEvaluation Q (2*D)) (mYb b))))
      (ipF := physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b))
      Gy J.full Jh.full t K₂ (|2*D| * conormalJetCap K (K₂+1)) := by
  intro J Jh S S' Gy data
  have raw := physical_kernel_rung Q hD fields field mat ba nn K₂ tr rb hb
    η sm cp off unit inner h margin oh hs dg sg hh₀ j s data
  exact ⟨raw.1, raw.2⟩

/-- Identify the chart before binding the masks and coefficients. Both
applications then use the supported chart and the producer's literal
shift and drift maps. -/
private theorem rung_supported_apply {A H : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : A →L[ℂ] H) (inj : Function.Injective E) {b : ℝ} (mY : MeasurableSet (ball (0:Phys) b))
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0)
    (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    {h₀ : ℝ} (hh₀ : 0 < h₀) (width₀ : h₀ ≤ b/32) {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (j : ℕ) (hj : j ≤ top) (h k : Phys) (hk : ‖k‖ < h₀/2)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    (ζ κ c d t : ℝ) (K₂ : ℕ) (Cy Cy₂ : ℝ) :
    ∀ G : AngularChartDomain ↥(graph (embed E mY)) ↥(supported A mY) (Lp H 2 μ) 3,
    G = supportedChart E inj mY →
    ∀ (J Jh Jk Jtot : G.Mask) (W : H →L[ℂ] H),
    (∀ u, ∀ᵐ y ∂μ, J.value u y = rootRadialCut h₀ j y • W (u y)) →
    let S := graphShift E mY η sm cp off h
    let S' := graphShift E mY _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E mY η sm cp off k
    let R := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let B := driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let B' := driftForm E inj mY η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported A mY)) (K := H) (embed E mY)
    ∀ s : ConormalInteriorStep G,
    RungGraphCrop E mY G J Jtot c d S S' T R s t K₂ Cy₂ →
    RungStepBound (F := ↥(graph (embed E mY))) (ipF := ip)
      (A := ↥(supported A mY)) (H := H) G s J Jh c S S' t K₂ Cy →
    RungStepBound (F := ↥(graph (embed E mY))) (ipF := ip)
      (A := ↥(supported A mY)) (H := H) G s J Jk d T R t K₂ Cy →
    PhysicalRungKernel (ipF := ip) G J Jh Jk Jtot ζ κ c d S S' T R B B' s.openU s.F₀ t K₂ Cy Cy₂ := by
  intro G same
  subst G
  intro J Jh Jk Jtot W read S S' T R B B' s crop
  have assemble := rung_kernel_on_graph (A := A) (H := H) E mY
    (supportedChart E inj mY) J Jh Jk Jtot ζ κ c d
    (graphShift E mY η sm cp off h)
    (graphShift E mY _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h))
    (graphShift E mY η sm cp off k)
    (graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k))
    (driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h))
    (driftForm E inj mY η k (contDiff_shift sm k) (hasCompactSupport_shift cp k))
    s t K₂ Cy Cy₂
  have ready := assemble crop
  have forms := physical_rung_forms E inj mY hh₀ width₀ room j hj
    η sm cp off flat h k hk oh ok ζ κ c d J W read s.openU
  have agreed := ready forms
  exact agreed

/-- With the four shifts fixed, consume the crop and the radial form
agreement on the same chart. The two single estimates remain separate. -/
private theorem rung_at_gate
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0)
    (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    {h₀ : ℝ} (hh₀ : 0 < h₀) (width₀ : h₀ ≤ b/32) {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (j : ℕ) (hj : j ≤ top) (h k : Phys) (hk : ‖k‖ < h₀/2)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    {g : Rep n} (dg : FirstDerivatives L g) (sg : ∀ (σ : Equiv.Perm (Fin n)) q, g (q ∘ σ) = g q)
    (ζ κ c d t : ℝ) (K₂ : ℕ) (Cy Cy₂ : ℝ) :
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let J := conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j
    let Jh := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j h
    let Jk := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j k
    let Jtot := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j (h+k)
    let S := graphShift E (mYb b) η sm cp off h
    let S' := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E (mYb b) η sm cp off k
    let R := graphShift E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let B := driftForm E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) (mYb b)
      η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let B' := driftForm E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) (mYb b)
      η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' L n) (embed E (mYb b))
    ∀ s : ConormalInteriorStep G,
    RungGraphCrop (A := Q.Carrier) (H := ColumnSpace' L n) E (mYb b)
      G J Jtot c d S S' T R s t K₂ Cy₂ →
    RungStepBound (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
      (A := ↥(supported Q.Carrier (mYb b))) (H := ColumnSpace' L n) G s J Jh c S S' t K₂ Cy →
    RungStepBound (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
      (A := ↥(supported Q.Carrier (mYb b))) (H := ColumnSpace' L n) G s J Jk d T R t K₂ Cy →
    PhysicalRungKernel (ipF := ip) G J Jh Jk Jtot ζ κ c d S S' T R B B' s.openU s.F₀ t K₂ Cy Cy₂ := by
  intro E G J Jh Jk Jtot S S' T R B B' s crop
  have atChart := rung_supported_apply (A := Q.Carrier) (H := ColumnSpace' L n)
    E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) (mYb b)
    η sm cp off flat hh₀ width₀ room j hj h k hk oh ok ζ κ c d t K₂ Cy Cy₂ G rfl
  have atGate := atChart J Jh Jk Jtot (twoHoleColumnMult L g)
    (plateau_conormalGate_value_ae Q (conormalAlpha_pos hD) (mYb b) dg sg
      (rootRadialCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2)
  have atStep := atGate s
  exact atStep crop

/-- The actual physical read provides both single jets. The mixed
jet provider chooses P. Use its fixed-point identity for all three
agreements at precisely the same gate and the same translated tests. -/
theorem physical_rung_kernel_forms {K : ℕ → ℝ}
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
    let Jh := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j h
    let Jk := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j k
    let Jtot := conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) dg sg hh₀ j (h+k)
    let S := graphShift E (mYb b) η sm cp off h
    let S' := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E (mYb b) η sm cp off k
    let R := graphShift E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let B := driftForm E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) (mYb b)
      η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let B' := driftForm E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) (mYb b)
      η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' L n) (embed E (mYb b))
    ∀ s : ConormalInteriorStep G, s.PhysicalReadout J (ball 0 r) s.χ Z ζ C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)) →
    PhysicalRungKernel (ipF := ip) G J Jh Jk Jtot ζ (C+ζ^2/2) c d S S' T R B B' s.openU s.F₀
      t K₂ (|2*D| * conormalJetCap K (K₂+1)) (|2*D| * conormalJetCap K (K₂+2)) := by
  intro E G J Jh Jk Jtot S S' T R B B' s data
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  have crop := rung_graph_crop_at Q hD fields field mat ba nn K₂ tr rb hb
    η sm cp off unit inner flat hh₀ width₀ room j hj h k hh hk oh ok hs ks dg sg s data
  have accept := rung_at_gate Q hD η sm cp off flat hh₀ width₀ room
    j ((Nat.le_succ j).trans hj) h k hk oh ok dg sg ζ (C+ζ^2/2) c d t K₂
    (|2*D| * conormalJetCap K (K₂+1)) (|2*D| * conormalJetCap K (K₂+2)) s
  have mixed := accept crop
  have first := rung_single_bound Q hD fields field mat ba nn K₂ tr rb hb
    η sm cp off unit inner h (rung_single_margin hb width₀ hh) oh hs dg sg hh₀ j s data
  have second := rung_single_bound Q hD fields field mat ba nn K₂ tr rb hb
    η sm cp off unit inner k (rung_single_margin hb width₀ hk) ok ks dg sg hh₀ j s data
  have onH := mixed first
  have onK := onH second
  have result : PhysicalRungKernel (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
      (A := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' L n)
      G J Jh Jk Jtot ζ (C+ζ^2/2) c d S S' T R B B' s.openU s.F₀
      t K₂ (|2*D| * conormalJetCap K (K₂+1)) (|2*D| * conormalJetCap K (K₂+2)) := onK
  exact result

end ThermalCrystals.Ground.GroundCell
