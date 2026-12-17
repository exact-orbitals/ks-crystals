import ThermalCrystals.Ground.AuxSupply
import ThermalCrystals.Ground.AuxDispGain
import ThermalCrystals.Ground.AuxGain
import ThermalCrystals.Ground.AuxApply
import ThermalCrystals.Ground.ShortBand
import ThermalCrystals.Ground.OneBandLimit
import ThermalCrystals.Ground.ShortOneRead
import ThermalCrystals.Ground.ShortCoulomb
import ThermalCrystals.Ground.ShortFromLift
import ThermalCrystals.Ground.ShortFirstForm
import ThermalCrystals.Ground.ShortContracted
import ThermalCrystals.Ground.ShortMoving
import ThermalCrystals.Ground.ShortSphereSupply
import ThermalCrystals.Ground.MixedPointValueHolder
import ThermalCrystals.Ground.ShortWaveSource
import ThermalCrystals.Ground.ShortPhysicalRows
import ThermalCrystals.Ground.ShortQuadratic
import ThermalCrystals.Ground.ShortReceiver
import ThermalCrystals.Ground.ShortLiftSupply
import ThermalCrystals.Ground.ShortReceiverOsc
import ThermalCrystals.Ground.ShortCubicCap
import ThermalCrystals.Ground.ShortFormJet
import ThermalCrystals.Ground.ShortModeOsc
import ThermalCrystals.Ground.ShortNineOsc
import ThermalCrystals.Ground.ShortPhysicalB
import ThermalCrystals.Ground.ShortLowerOsc
import ThermalCrystals.Ground.ShortTraceGeneral
import ThermalCrystals.Ground.ShortPairSmall
import ThermalCrystals.Ground.ShortPairDiff
import ThermalCrystals.Ground.OriginPairField
import ThermalCrystals.Ground.Pi1WeakPoisson
import ThermalCrystals.Ground.ShortParts
import ThermalCrystals.Ground.PhysicalBound
import ThermalCrystals.Ground.ShortImage
import ThermalCrystals.Ground.ShortNorm
import ThermalCrystals.Ground.ShortDipole
import ThermalCrystals.Ground.ShortWeak
import ThermalCrystals.Ground.ShortRows
import ThermalCrystals.Ground.RetainedOriginLocal3
import ThermalCrystals.Ground.OriginCompactLocal
import ThermalCrystals.Ground.PhysicalClasses

/-! Pass the full regular forcing to a weak limit on each fixed row.
The original physical test and its graph image stay on one subsequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Asymptotics Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)

def spectatorSource (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  T.receiverIntegral green j ξ b z +
    (T.seq.ensemble j).twoHoleTestedBSource (T.two j) (green j) c R s T.q b ξ z

/-- Only the pure receiver increment, the powers at least two, and the
projected Taylor defect survive on the common tail. -/
def residualSource (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  T.receiverIntegral green j ξ b z + T.highB green s j ξ b z

private theorem split_pair (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) :
    T.displacement green s j ξ b z = T.spectatorSource green s j ξ b z +
      (twoHoleSelectedPairIncrement (green j) (cellPoint S(j) c) (cellPoint S(j) R) 0 z.2 : ℂ) *
        (T.seq.ensemble j).twoHoleTestedScalar (T.two j) c R T.q b ξ z := by
  unfold displacement spectatorSource GroundCell.frozenIncrement GroundCell.twoHoleTestedScalar
  exact add_right_comm _ _ _

/-- Assemble the rows in the order used by the contact contradiction. -/
private def contactRows {k : ℕ} {L : ℝ} (w : Row k L) (g : Fin 3 → Row k L)
    (X : ∀ p : Bool × Slot k, Row (lowerDegree k p.2) L) :
    ∀ t, Row (degree k (lowerDegree k) (lowerDegree k) t) L
  | .inl _ => w
  | .inr (.inl j) => g j
  | .inr (.inr (.inl i)) => X (false,i)
  | .inr (.inr (.inr i)) => X (true,i)

/-- Select the supported column and harmonic of each contact row. -/
def auxData (green : T.TestGreen) (s : ℝ) (b : Fin (2*T.q+1)) {φ : ℕ → ℕ}
    (Ξ : ∀ n, T.TestColumn (φ n)) :
    ∀ t : Fin 3 ⊕ Slot T.q ⊕ Slot T.q, (∀ n, T.TestColumn (φ n)) ×
      Fin (2 * JOrigin.degree T.q (lowerDegree T.q) (lowerDegree T.q) (.inr t) + 1)
  | .inl i => (fun n => T.auxReceiver green (φ n) (Ξ n) i,b)
  | .inr (.inl i) => (fun n => T.lowerTest green s (φ n) (Ξ n) _ (mode T.q i).2.1,
      (mode T.q i).2.2)
  | .inr (.inr i) => (Ξ,(mode T.q i).2.2)

/-- The detector is indexed by none. The other three tests are the
first derivatives of the first-tag multiplier on the detector. -/
def firstTests (green : T.TestGreen) (s : ℝ) {φ : ℕ → ℕ}
    (Ξ : ∀ n, T.TestColumn (φ n)) : Option (Fin 3) → ∀ n, T.TestColumn (φ n)
  | none => Ξ
  | some j => fun n => T.lowerTest green s (φ n) (Ξ n) 1 (fun _ => j)

/-- These profiles precede the choice of cusp coefficients. -/
structure SixthProfile (k : ℕ) where
  u : Option (Fin 3) → ℕ → Fin (2*(k+1)+1) → Chart (k+1) → ℂ
  axis : Option (Fin 3) → Fin 3 → Phys → ℂ
  rem : Option (Fin 3) → Fin 3 → Chart k → ℂ
  cont : ∀ i j, Continuous (axis i j)
  regular : ∀ i j, Continuous (rem i j)
  gain : ∀ i j, CentredGain (rem i j)
  zero : ∀ i j y, rem i j (0,y) = 0

def SixthProfile.complete {k : ℕ} {L ζ : ℝ} (P : SixthProfile k) (H : HigherModes k L)
    {β γ : Fin 3 → Fin 3 → ℂ}
    (left : ∀ j, CuspData ζ (P.axis none j) (β j))
    (right : ∀ j, CuspData ζ (P.axis (some j) j) (γ j)) : TailCoefficients k ζ L :=
  ⟨H,P.axis none,fun j => P.axis (some j) j,β,γ,P.rem none,fun j => P.rem (some j) j,
    left,right,fun j => (P.regular none j).continuousOn,P.gain none,
    fun j => (P.regular (some j) j).continuousOn,fun j => P.gain (some j) j⟩

def sixthRead {φ : ℕ → ℕ} (green : T.TestGreen) (s L : ℝ) (Ξ : ∀ n, T.TestColumn (φ n))
    (b : Fin (2*T.q+1)) (P : SixthProfile T.q) : Prop :=
  (∀ i n a, ContinuousOn (P.u i n a) (ball 0 L) ∧
    P.u i n a =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R
        (T.q+1) a (T.firstTests (φ := φ) green s Ξ i n)) ∧
  ∀ i j, ∀ z ∈ ball (0 : Chart T.q) L,
    Tendsto (fun n => ∑ a, (theoremJ_gradCoeff T.q a b j : ℂ) *
      radialTransfer (T.q+1) T.q (P.u i n a) z)
      atTop (𝓝 ((Real.exp (-((Z / ((T.q:ℝ)+2)) * ‖z.1‖)) : ℂ) *
        (P.axis i j z.2 + P.rem i j z)))

/-- These are actual second traces throughout a ball. The same radius
works for all four tests and all three contracted directions. -/
def sixthAxis {φ : ℕ → ℕ} (green : T.TestGreen) (s L : ℝ) (Ξ : ∀ n, T.TestColumn (φ n))
    (b : Fin (2*T.q+1)) (P : SixthProfile T.q) : Prop :=
  ∃ B > (0 : ℝ), B ≤ L ∧ ∀ o j, ∀ y : Phys, ‖y‖ < B →
    Tendsto (fun n => inner ℂ (T.firstTests (φ := φ) green s Ξ o n)
      (∑ a : Fin (2*(T.q+1)+1), (theoremJ_gradCoeff T.q a b j : ℂ) •
        (T.seq.ensemble (φ n)).twoHoleSecondTrace (T.two (φ n)) c R Z
          (M.charge T.p.1) s (T.q+1) a y)) atTop (𝓝 (P.axis o j y))

theorem sixth_axis (jet : oneHole_trace_jet_statement) (h4 : oneHole_nuclear_chart_regularity_statement)
    {green : T.TestGreen} {s L : ℝ} (hs : 0 < s) (hL : 0 < L) {φ : ℕ → ℕ}
    (mono : StrictMono φ) {Ξ : ∀ n, T.TestColumn (φ n)} {b : Fin (2*T.q+1)}
    {P : SixthProfile T.q} (read : T.sixthRead (φ := φ) green s L Ξ b P)
    (fixed : ∀ o, ∀ᶠ n in atTop, (T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
      (T.firstTests (φ := φ) green s Ξ o n) = T.firstTests (φ := φ) green s Ξ o n) :
    T.sixthAxis (φ := φ) green s L Ξ b P := by
  obtain ⟨B,hB,leB,prof⟩ := T.axis_profile jet h4 hs hL
  refine ⟨B,hB,leB,fun o j => prof mono _ (fixed o) b (P.u o)
    (Eventually.of_forall (read.1 o)) j (P.axis o j) ?_⟩
  intro y hy
  have mem : ((0,y) : Chart T.q) ∈ ball 0 L := by
    simp [Prod.norm_def,hy]
  simpa only [radialTransfer,norm_zero,zero_smul,mul_zero,neg_zero,Real.exp_zero,
    Complex.ofReal_one,one_mul,P.zero,add_zero] using read.2 o j (0,y) mem

/-- Recover order one on any later refinement. All volume identities are
intersected on a common conull set before taking the contracted limit. -/
theorem high_limit {green : T.TestGreen} {s L : ℝ} {φ : ℕ → ℕ} {Ξ : ∀ n, T.TestColumn (φ n)}
    {b : Fin (2*T.q+1)} {P : SixthProfile T.q}
    (read : T.sixthRead (φ := φ) green s L Ξ b P)
    (H : HigherModes T.q L) {β γ : Fin 3 → Fin 3 → ℂ}
    (left : ∀ j, CuspData (M.charge T.p.1) (P.axis none j) (β j))
    (right : ∀ j, CuspData (M.charge T.p.1) (P.axis (some j) j) (γ j))
    {δ : ℕ → ℕ} (mono : StrictMono δ) (E : Fin 3 → Phys → ℝ)
    (pair : ∀ j y, ‖y‖ ≤ L → Tendsto (fun n =>
      pairCoeff (S(φ (δ n)).lift (green (φ (δ n))).value) (R-c) y 1 (fun _ => j))
      atTop (𝓝 (E j y)))
    (act : ∀ᶠ n in atTop, ∀ i : Fin 3,
      ⇑(T.lowerTest green s (φ (δ n)) (Ξ (δ n)) 1 (fun _ => i))
        =ᵐ[columnMeasure' S(φ (δ n)) (M.q * T.seq.size (φ (δ n)) ^ 3 - 2)]
        fun p => (T.lowerCoeff green (φ (δ n)) 1 (fun _ => i) p.2.2.2 : ℂ) * Ξ (δ n) p)
    (rest : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.remainingB green s (φ (δ n)) (Ξ (δ n)) b z -
        T.measuredDefect green s (φ (δ n)) (Ξ (δ n)) b z)
        atTop (𝓝 (H.remainder z))) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.highB green s (φ (δ n)) (Ξ (δ n)) b z -
        T.measuredDefect green s (φ (δ n)) (Ξ (δ n)) b z)
        atTop (𝓝 ((P.complete H left right).angular Z E z)) := by
  obtain ⟨N,hN⟩ := act.exists_forall_of_atTop
  have reps := ae_all_iff.mpr fun n : {m : ℕ // N ≤ m} =>
    T.one_read (green := green) (s := s) (L := L) (j := φ (δ n.val))
      (Ξ (δ n.val)) (fun o => P.u o (δ n.val)) (hN n.val n.property)
      (read.1 none (δ n.val)) (fun i => read.1 (some i) (δ n.val))
  filter_upwards [reps,rest,ae_restrict_mem measurableSet_ball] with z hz hrest mem
  have hy := ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem)).le
  let A := P.complete H left right
  have first := one_limit b Z A E z
    (fun n => T.measuredModes green (φ (δ n)) (Ξ (δ n)) z)
    (fun o n a => radialTransfer (T.q+1) T.q (P.u o (δ n) a) z)
    (fun n i => pairCoeff (S(φ (δ n)).lift (green (φ (δ n))).value) (R-c) z.2 1 (fun _ => i))
    ((eventually_ge_atTop N).mono fun n hn => hz ⟨n,hn⟩)
    (fun i => pair i z.2 hy)
    (fun i => (read.2 none i z mem).comp mono.tendsto_atTop)
    (fun i => (read.2 (some i) i z mem).comp mono.tendsto_atTop)
  have combine : A.angular Z E z = -A.sixth Z E z + H.remainder z := by
    unfold TailCoefficients.angular HigherModes.remainder
    rw [neg_add_rev]
    rfl
  rw [combine]
  refine (first.add hrest).congr fun n => ?_
  rw [T.highB_split,add_sub_assoc]

/-- A statement for all positive widths below a threshold holds for all small widths. -/
private theorem eventually_of_threshold {P : ℝ → Prop} (h : ∃ s₀ > (0:ℝ), ∀ s > (0:ℝ), s ≤ s₀ → P s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), P s := by
  obtain ⟨s₀,h₀,hP⟩ := h
  filter_upwards [Ioc_mem_nhdsGT h₀] with s hs using hP s hs.1 hs.2

include T in
set_option maxHeartbeats 1600000 in
/-- Choose the image before the rows. Discard one common finite prefix
before allowing any further refinement for the displacement. -/
theorem short_limit (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (base : GroundCell.SmearBaseCap Λ) (moving : GroundCell.SmearMovingMass Λ)
    (late : LateTestInput M) (mult : theoremJ_tagMultiplier_statement)
    (hTL : twoHole_receiver_statement) (first : twoHole_firstLiftLevel_statement) :
    False := by
  have chooseWidth (a : ℝ) (ha : 0 < a) : ∃ b > (0:ℝ), b ≤ a := ⟨a,ha,le_rfl⟩
  have hW := pi1_weakPoisson
  have hI := theoremJ_pi1_locallyIntegrable
  -- One width `s` below the threshold of every supply.
  obtain ⟨s,⟨formSupply,dispGain,auxLaw,law,budget,retain,graph,taylor,expand,recv,energy,
      gradient,sphere,motion,forms,cusps⟩,hs⟩ :=
    (((eventually_of_threshold (T.aux_supply hTL first mult)).and <| (eventually_of_threshold (T.aux_disp_gain mult)).and <|
      (eventually_of_threshold T.aux_law).and <| (eventually_of_threshold T.retained_law).and <| (eventually_of_threshold (T.aux_mass mult)).and <|
      (eventually_of_threshold (T.retained_origin jet h4 hW hI base moving late)).and <|
      (eventually_of_threshold T.image_weak).and <| (eventually_of_threshold (T.lowerTest_ae mult)).and <|
      (eventually_of_threshold (T.physical_B mult)).and <| (eventually_of_threshold (T.receiver_expansion mult)).and <|
      (eventually_of_threshold (T.common_lift (T.degree_from_first_lift first))).and <|
      (eventually_of_threshold (T.gradient_test mult)).and <|
      (eventually_of_threshold (T.sphere_supply hTL mixed_pointValue_holder)).and <|
      (eventually_of_threshold (T.moving_test mult)).and <| (eventually_of_threshold (T.aux_form mult)).and
        (eventually_of_threshold (T.cusp_supply hTL mult))).and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs
  obtain ⟨t₁₃,ht₁₃,r₁₃,hr₁₃,cuspAt⟩ := cusps
  obtain ⟨t₁₂,ht₁₂,r₁₂,hr₁₂,formAt⟩ := forms
  obtain ⟨a₁₁,ha₁₁,t₁₁,ht₁₁,r₁₁,hr₁₁,moveAt⟩ := motion
  obtain ⟨a₁₀,ha₁₀,sphereAt⟩ := sphere
  obtain ⟨_,_,t₉,ht₉,r₉,hr₉,gradAt⟩ := gradient
  obtain ⟨a₈,ha₈,liftAt⟩ := energy
  obtain ⟨a₇,ha₇,t₇,ht₇,r₇,hr₇,recvAt⟩ := recv
  obtain ⟨a₆,ha₆,t₆,ht₆,r₆,hr₆,Btail⟩ := expand
  obtain ⟨t₅,ht₅,r₅,hr₅,taylorAt⟩ := taylor
  obtain ⟨L₄,hL₄,imgLaw⟩ := graph
  obtain ⟨aF,haF,tF,htF,rF,hrF,frozenAt⟩ := formSupply
  obtain ⟨aG,haG,tG,htG,rG,hrG,gainAt⟩ := dispGain
  obtain ⟨LA,hLA,weakA⟩ := auxLaw
  obtain ⟨L₁,hL₁,tail⟩ := law
  obtain ⟨L₂,hL₂,t₀,ht₀,r₀,hr₀,mass⟩ := budget
  obtain ⟨L₃,hL₃,pick⟩ := retain
  have sep : 0 < ‖R-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr T.pair.ne_centre)
  -- Choose the chart, smear and observation radii together, before the tests.
  let chart := min (min (min (min L₁ (min LA (min aG aF))) L₄) L₂) (min (‖R-c‖ / 4) (min a₆ (min a₇ (min a₈ (min a₁₀ (a₁₁/2))))))
  let smear := min (min L₃ (min t₀ (min tG tF))) (min (min t₅ t₆) (min t₇ (min a₈ (min t₉ (min a₁₀ (min t₁₁ (min t₁₂ t₁₃)))))))
  let observation := min (min L₃ (min r₀ (min rG rF))) (min r₅ (min r₆ (min r₇ (min r₉ (min r₁₁ (min r₁₂ r₁₃))))))
  let green : T.TestGreen := fun j =>
    (T.seq.ensemble j).exists_greenLocalRepresentative.choose
  obtain ⟨ρ,hρ,b,i,ε,hε,φ,mono,_,low,tests⟩ := pick green
  obtain ⟨t,ht,tsmall⟩ := chooseWidth smear (by unfold smear; positivity)
  obtain ⟨η,hη⟩ := exists_neutralSmear_greenSmear ht
  obtain ⟨r,hr,rsmall⟩ := exists_between (show 0 < observation by unfold observation; positivity)
  simp only [smear,le_min_iff] at tsmall
  simp only [observation,lt_min_iff] at rsmall
  obtain ⟨⟨t₃,t₂,tg,tf⟩,⟨tt₅,tt₆⟩,tt₇,tt₈,tt₉,tt₁₀,tt₁₁,tt₁₂,tt₁₃⟩ := tsmall
  obtain ⟨⟨r₃,r₂,rg,rf⟩,rr₅,rr₆,rr₇,rr₉,rr₁₁,rr₁₂,rr₁₃⟩ := rsmall
  obtain ⟨β,hβ,smallβ,C,hC,K,hK,τ,hτ,U,hU,Ξ,selected,read,_⟩ := tests η hη t₃ r r₃
  obtain ⟨Υ,pair,wave⟩ := T.wave_source hs smallβ hK hτ mono selected
  obtain ⟨B,hBform,supply⟩ := formAt hη tt₁₂ hr rr₁₂.le K
  have forms : ∀ᶠ n in atTop, T.auxFormAt green η r s β C K U B (φ n) (Ξ n) := by
    filter_upwards [mono.tendsto_atTop.eventually supply,pair,selected] with n hn hp htest
    exact hn hp htest
  obtain ⟨B₅,hB₅,taylorTest⟩ := taylorAt hη tt₅ hr rr₅.le K
  obtain ⟨B₇,hB₇,recvTail⟩ := recvAt hη tt₇ hr rr₇.le K
  obtain ⟨L,hL,le⟩ := chooseWidth (min chart ρ) (by unfold chart; positivity)
  obtain ⟨fit,hLρ⟩ := le_min_iff.mp le
  simp only [chart,le_min_iff] at fit
  obtain ⟨⟨⟨⟨l₁,lA,lGain,lF⟩,l₄⟩,l₂⟩,rangeL,l₆,l₇,l₈,l₁₀,l₁₁⟩ := fit
  have inBall (z : Chart T.q) (hz : z ∈ ball (0 : Chart T.q) L) : ‖z.2‖ < a₇ :=
    ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)).trans_le l₇
  obtain ⟨H,hH,expansionAt⟩ := Btail hη tt₆ hr rr₆.le K b
  have expandL := expansionAt hL l₆
  have lift₀ := liftAt η hη tt₈ l₈ mono
  obtain ⟨N₀,frozen⟩ := wave hL hLρ low lift₀
  obtain ⟨B₉,hB₉,gradTail⟩ := gradAt hη tt₉ hr rr₉.le K
  obtain ⟨sel,hsel,v,w,linear,quad,X,Y,hv,hw,linearRead,quadRead,rx,ry⟩ :=
    T.physical_rows (green := green) (Ξ := Ξ) (Υ := Υ) (U := U) (D := B₅*U) (G := B₉*U)
      b hLρ low hs hL lift₀ (pair.mono fun _ hp => ⟨hp.1.1,hp.1.2.1⟩) (by
        filter_upwards [mono.tendsto_atTop.eventually taylorTest,pair] with n hn hp
        exact fun x hx i => (hn hp x hx _ (Nat.succ_pos _) (Nat.le_trans (Nat.succ_le_of_lt
          (mode T.q i).1.isLt) (Nat.le_add_right T.q 8)) (mode T.q i).2.1).2) (by
        filter_upwards [mono.tendsto_atTop.eventually gradTail,pair] with n hn hp
        exact hn hp b)
  let Ξ' := fun n => Ξ (sel n)
  let Υ' := fun n => Υ (sel n)
  let φ' := fun n => φ (sel n)
  have mono : StrictMono φ' := mono.comp hsel
  obtain ⟨Dcap,hDcap,capAll⟩ := sphereAt η hη tt₁₀ hL l₁₀ mono (liftAt η hη tt₈ l₈ mono)
  let rows := contactRows w linear X
  have read : T.testRead green s ε U b i φ' Ξ' := hsel.tendsto_atTop.eventually read
  have pair : ∀ᶠ n in atTop, T.sourcePair green η r s C K U (φ' n) (Ξ' n) (Υ' n) :=
    hsel.tendsto_atTop.eventually pair
  have low := fun δ hδ => hsel.tendsto_atTop.eventually (low δ hδ)
  have rep : ∀ᶠ n in atTop, v.u n =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ' n)).twoHoleTestedScalar (T.two (φ' n)) c R T.q b (Ξ' n) :=
    Eventually.of_forall hv
  have image := Eventually.of_forall (f := atTop) hw
  have weak := tail (b := b) mono pair (L := L)
  let φ := φ'
  let Ξ := Ξ'
  let Υ := Υ'
  have lawImg := imgLaw hη (zero_lt_one.trans_le hK) hL l₄ mono pair b w image
  let liftBudget := B
  have auxMass := mass hη t₂ hr r₂.le K (B*U) hL l₂
  obtain ⟨B,hB,control⟩ := mass hη t₂ hr r₂.le K U hL l₂ T.q
  have sq : ∀ᶠ n in atTop,
      ∀ x : T.TestColumn (φ n), x = Ξ n ∨ x = Υ n →
      let D := T.displacement green s (φ n) x b
      AEStronglyMeasurable D (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball 0 L, ‖D z‖ₑ ^ 2) ≤ B := by
    filter_upwards [mono.tendsto_atTop.eventually control,pair] with n cap hpair
    rintro x (rfl|rfl)
    · exact cap (green := green) hpair.1.1 (hpair.2.mono fun p h nz => h (Or.inl nz)) b
    · exact cap (green := green) hpair.1.2.1 (hpair.2.mono fun p h nz => h (Or.inr nz)) b
  obtain ⟨μ₀,hμ₀,aΞ,π,main₀,_,leading₀,_⟩ :=
    T.compact_origin jet h4 hW hI hs hε hU mono read v rep
  obtain ⟨B₁₁,hB₁₁,movingTail⟩ := moveAt hη tt₁₁ hr rr₁₁.le K
  obtain ⟨ζ,hζ,recvLim,recvCont,recvConv⟩ :=
    T.receiver_limit (green := green) (φ := φ ∘ μ₀) (Ξ := fun n => Ξ (μ₀ n)) (D := B₁₁*U)
      b hL (show L < a₁₁ by linarith)
      (liftAt η hη tt₈ l₈ (mono.comp hμ₀)) (by
        filter_upwards [(mono.comp hμ₀).tendsto_atTop.eventually movingTail,
          hμ₀.tendsto_atTop.eventually pair] with n hn hp
        obtain ⟨x,bound,lip,ev⟩ := hn hp
        exact ⟨x,bound,lip,ev b⟩)
  let μ := μ₀ ∘ ζ
  have hμ : StrictMono μ := hμ₀.comp hζ
  obtain ⟨κQ,hκQ,q,convQ⟩ :=
    JOrigin.common (e := fun _ : Fin 3 × Fin 3 => T.q) quad hμ
  obtain ⟨κY,hκY,aY,convY⟩ := JOrigin.common (e := fun p : Bool × Slot T.q =>
    lowerDegree T.q p.2) Y (hμ.comp hκQ)
  obtain ⟨κ,hκ,a,conv⟩ := JOrigin.common rows ((hμ.comp hκQ).comp hκY)
  let ν := fun n => μ (κQ (κY (κ n)))
  have hν : StrictMono ν := ((hμ.comp hκQ).comp hκY).comp hκ
  have main : v.Limit ν aΞ :=
    ⟨fun z hz => (main₀.point z hz).comp (hζ.comp (hκQ.comp (hκY.comp hκ))).tendsto_atTop,main₀.cont⟩
  have expansion : ∀ᶠ n in atTop, ∀ x : T.TestColumn (φ n), x = Ξ n ∨ x = Υ n →
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
        T.spectatorSource green s (φ n) x b z + T.lowerSource green (φ n) x b z =
          T.residualSource green s (φ n) x b z ∧
        ∀ D ≥ (0:ℝ), T.sphereMass s (φ n) z ≤ ENNReal.ofReal D →
          ‖T.measuredDefect green s (φ n) x b z‖ ≤ H * U * D * ‖z.1‖^9 := by
    filter_upwards [mono.tendsto_atTop.eventually expandL,pair] with n hn hp
    intro x hx
    filter_upwards [hn hp x hx] with z hz
    refine ⟨?_,hz.2⟩
    unfold spectatorSource residualSource
    rw [add_assoc,hz.1]
  obtain ⟨cut₀,late₀⟩ := eventually_atTop.1 (hν.tendsto_atTop.eventually
    ((lawImg.and (sq.and ((weak l₁ v rep).and (rep.and image)))).and expansion))
  let N := max cut₀ N₀
  have tailN := fun n (h : N ≤ n) => late₀ n ((le_max_left _ _).trans h)
  have hN := fun n h => (tailN n h).1
  have start : StrictMono (fun n : ℕ => n + N) := fun _ _ h => Nat.add_lt_add_right h N
  obtain ⟨σ,hσ,G,CG,nn,cG,lG,gcoef⟩ :=
    T.wide_pair_field (T.q+8) green (mono.comp (hν.comp start)) hL (by linarith)
  obtain ⟨ξPair,hξPair,E,E₀,Q,W,Dw,field,hDw,cw,bw,coef,incW,incBound⟩ :=
    T.origin_pair_field green (mono.comp (hν.comp (start.comp hσ))) hL (by linarith)
  let shift := fun n : ℕ => σ (ξPair n) + N
  have inc : StrictMono shift := start.comp (hσ.comp hξPair)
  let θ := fun n => ν (shift n)
  have main' : v.Limit θ aΞ :=
    ⟨fun z hz => (main.point z hz).comp inc.tendsto_atTop,main.cont⟩
  have conv' (t) : (rows t).Limit θ (a t) :=
    ⟨fun z hz => ((conv t).point z hz).comp inc.tendsto_atTop,(conv t).cont⟩
  have hθ : StrictMono θ := hν.comp inc
  have leading (j) := (leading₀ j).comp (hζ.comp (hκQ.comp (hκY.comp (hκ.comp inc)))).tendsto_atTop
  let X₆ := T.firstTests (φ := φ ∘ θ) green s (fun n => Ξ (θ n))
  have bounds (o : Option (Fin 3)) : ∀ᶠ n in atTop,
      T.axisTest s (max U (B₅*U)) (φ (θ n)) (X₆ o n) := by
    filter_upwards [(mono.comp hθ).tendsto_atTop.eventually taylorTest,
      hθ.tendsto_atTop.eventually pair] with n hn hp
    cases o with
    | none => exact ⟨hp.1.1.1.trans (le_max_left _ _),hp.1.1.2⟩
    | some j =>
      have h := (hn hp _ (Or.inl rfl) 1 le_rfl (by omega) (fun _ => j)).2
      exact ⟨h.1.trans (le_max_right _ _),h.2⟩
  obtain ⟨τ₆,hτ₆,u₆,axis₆,rem₆,read₆,lim₆⟩ :=
    T.contracted_rows (X := X₆) b (liftAt η hη tt₈ l₈ (mono.comp hθ)) bounds
  let P₆ : SixthProfile T.q := ⟨u₆,axis₆,rem₆,fun i j => (lim₆ i j).1,
    fun i j => (lim₆ i j).2.1,fun i j => (lim₆ i j).2.2.1,fun i j => (lim₆ i j).2.2.2.1⟩
  have readings : T.sixthRead (φ := fun n => φ (θ (τ₆ n))) green s L
      (fun n => Ξ (θ (τ₆ n))) b P₆ := by
    refine ⟨?_,fun i j => (lim₆ i j).2.2.2.2⟩
    intro o n a
    cases o with
    | none => exact read₆ none n a
    | some j => exact read₆ (some j) n a
  have physical := T.sixth_axis jet h4 hs hL (mono.comp (hθ.comp hτ₆)) readings (by
    intro o
    filter_upwards [hτ₆.tendsto_atTop.eventually (bounds o)] with n hn
    cases o <;> exact hn.2)
  obtain ⟨B₆,hB₆,_,phys⟩ := physical
  have trace (j : Fin 3) : P₆.axis none j 0 = π j :=
    tendsto_nhds_unique (phys none j 0 (by simpa using hB₆))
      ((leading j).comp hτ₆.tendsto_atTop)
  -- On the common refinement these are the very same physical readings.
  have regular (o : Option (Fin 3)) (j : Fin 3) :
      ∃ γ, CuspData (M.charge T.p.1) (P₆.axis o j) γ := by
    refine cuspAt (η := η) hη tt₁₃ hr rr₁₃.le (green := green) (β := β) (C := C) (K := K)
      (ν := fun n => φ (θ (τ₆ n))) (Ξ := fun n => Ξ (θ (τ₆ n)))
      (mono.comp (hθ.comp hτ₆)) hBform hU ((hsel.comp (hθ.comp hτ₆)).tendsto_atTop.eventually (forms.mono fun _ h => T.aux_first h))
      (T.firstTests (φ := fun n => φ (θ (τ₆ n))) green s (fun n => Ξ (θ (τ₆ n))) o)
      ?_ b j (P₆.cont o j) hB₆ (phys o j)
    intro n
    cases o with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i,rfl⟩
  choose β₆ cusp₁ using regular none
  choose γ₆ cusp₂ using fun j => regular (some j) j
  -- A single late tail works for every auxiliary label. The jets are
  -- fixed before the low trace tolerance is chosen.
  have deg (t : Fin 3 ⊕ Slot T.q ⊕ Slot T.q) :
      JOrigin.degree T.q (lowerDegree T.q) (lowerDegree T.q) (.inr t) ≤ T.q := by
    rcases t with i | i | i
    · exact le_rfl
    · exact Nat.sub_le _ _
    · exact Nat.sub_le _ _
  let labels := T.auxData green s b (φ := φ) Ξ
  have energy (t : Fin 3 ⊕ Slot T.q ⊕ Slot T.q) :
      ∃ N : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ → (∀ n, N ≤ σ n) →
        TestedForm L (fun n => T.auxFrozen green s (φ (σ n)) ((labels t).1 (σ n))
          (JOrigin.degree T.q (lowerDegree T.q) (lowerDegree T.q) (.inr t)) (labels t).2) := by
    refine frozenAt (η := η) hη tf hr rf.le hK hL lF (φ := φ) mono (green := green)
      (β := β) (C := C) (U := U) (B := liftBudget) (ρ := ρ) (x := (labels t).1) (b := (labels t).2) (deg t) hLρ low ?_
    filter_upwards [hsel.tendsto_atTop.eventually forms] with n hn
    obtain ⟨Q,base,lower,grad⟩ := hn
    refine ⟨Q,?_⟩
    rcases t with i | i | i
    · exact (grad i).1
    · exact lower _ (Nat.succ_pos _) (Nat.le_trans (Nat.succ_le_of_lt
        (mode T.q i).1.isLt) (Nat.le_add_right T.q 8)) (mode T.q i).2.1
    · exact base
  choose prefixLen onTail using energy
  obtain ⟨offset,large⟩ := (Set.finite_range prefixLen).bddAbove
  let κA := fun n : ℕ => n + offset
  have hκA : StrictMono κA := fun _ _ h => Nat.add_lt_add_right h offset
  have estimates := fun t => onTail t (θ ∘ κA) (hθ.comp hκA) fun n =>
    (large (Set.mem_range_self t)).trans ((Nat.le_add_left _ _).trans (hθ.id_le (κA n)))
  have aux (t : Fin 3 ⊕ Slot T.q ⊕ Slot T.q) :
      ∃ g, TheoremJLemmaAInput (JOrigin.degree T.q (lowerDegree T.q) (lowerDegree T.q)
        (.inr t)) Z (M.charge T.p.1) L (a (.inr t)) g := by
    have row := conv' (.inr t)
    have sub : (rows (.inr t)).Limit (θ ∘ κA) (a (.inr t)) :=
      ⟨fun z hz => (row.point z hz).comp hκA.tendsto_atTop,row.cont⟩
    let x := fun n => (labels t).1 (θ (κA n))
    have degree_le := deg t
    have hκ := hθ.comp hκA
    have alongA := mono.comp hκ
    refine T.aux_apply (green := green) (x := x) (b := (labels t).2) hL
      (mono.comp (hθ.comp hκA)) (hθ.comp hκA) sub (auxMass _) (estimates t) ?_ ?_
    · exact gainAt (η := η) hη tg hr rg.le (green := green) (φ := φ ∘ (θ ∘ κA))
        (x := x) (labels t).2 degree_le hL lGain hLρ alongA
        (fun ε hε => hκ.tendsto_atTop.eventually (low ε hε))
        (liftAt η hη tt₈ l₈ alongA) hDcap
        (hκ.tendsto_atTop.eventually (capAll.mono fun _ h => h.1))
    have cells := hκA.tendsto_atTop.eventually
      (((mono.comp hθ).tendsto_atTop.eventually weakA).and
        ((hθ.tendsto_atTop.eventually pair).and ((hsel.comp hθ).tendsto_atTop.eventually forms)))
    filter_upwards [cells] with k hk
    obtain ⟨lawN,hp,hf⟩ := hk
    let n := κA k
    have lin := T.aux_linear hf b
    obtain ⟨Q,base,lower,grad⟩ := hf
    rcases t with i | i | i
    · exact lawN hβ smallβ hp (grad i).1 lA b (linear i) (θ n)
        ((linearRead i (θ n)).mono fun z hz => hz.trans (lin z i))
    · have lift := lower _ (Nat.succ_pos _) (Nat.le_trans (Nat.succ_le_of_lt
        (mode T.q i).1.isLt) (Nat.le_add_right T.q 8)) (mode T.q i).2.1
      exact lawN hβ smallβ hp lift lA (mode T.q i).2.2 (X (false,i)) (θ n) (rx θ i n).1
    · exact lawN hβ smallβ hp base lA (mode T.q i).2.2 (X (true,i)) (θ n) (rx θ i n).2
  -- Extract the finite higher modes. The Taylor defect only needs a bound.
  let α := θ ∘ τ₆
  have hα : StrictMono α := hθ.comp hτ₆
  have tests := hα.tendsto_atTop.eventually pair
  have finite := T.finite_band (green := green) (B := B₅) (U := U)
    (φ := φ ∘ α) (x := fun n => Ξ (α n)) hLρ
    (fun ε hε => hα.tendsto_atTop.eventually (low ε hε)) hs hL
    (liftAt η hη tt₈ l₈ (mono.comp hα)) (tests.mono fun _ h => h.1.1) (by
      filter_upwards [(mono.comp hα).tendsto_atTop.eventually taylorTest,tests] with n hn hp
      exact hn hp _ (Or.inl rfl)) b G nn cG lG
    (fun j hj hu word y hy => (gcoef j hj hu word y hy).comp
      (hξPair.comp hτ₆).tendsto_atTop)
  obtain ⟨κBand,hκBand,g,cg,gg,lg⟩ := finite id strictMono_id
  let δ₆ := κBand
  have hδ₆ : StrictMono δ₆ := hκBand
  let ι := fun n => θ (τ₆ (δ₆ n))
  let err := fun n => T.measuredDefect green s (φ (ι n)) (Ξ (ι n)) b
  let higher : HigherModes T.q L :=
    ⟨1,fun _ => 2,fun _ z => -g z,fun _ => le_rfl,fun _ => cg.neg,
      fun _ => by simpa using gg.const_mul (-1),0,0,le_rfl,by norm_num,0,
      continuousOn_const,by intro z hz; simp⟩
  have rest : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.remainingB green s (φ (ι n)) (Ξ (ι n)) b z - err n z)
        atTop (𝓝 (higher.remainder z)) := by
    filter_upwards [lg] with z gz
    have sum : higher.remainder z = ((‖z.1‖^2 : ℝ) : ℂ) * g z := by
      simp [HigherModes.remainder,higher]
    rw [sum]
    refine gz.congr' (Eventually.of_forall fun n => ?_)
    exact (add_sub_cancel_right (T.restModes green (φ (ι n)) (Ξ (ι n)) b z) (err n z)).symm
  let A := P₆.complete higher cusp₁ cusp₂
  let χ := τ₆ ∘ δ₆
  have hχ : StrictMono χ := hτ₆.comp hδ₆
  have along : StrictMono ι := hθ.comp hχ
  have lift := liftAt η hη tt₈ l₈ (mono.comp along)
  have pair' := along.tendsto_atTop.eventually pair
  have high : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.highB green s (φ (ι n)) (Ξ (ι n)) b z - err n z)
        atTop (𝓝 (A.angular Z E z)) := by
    refine T.high_limit readings higher cusp₁ cusp₂ hδ₆ E
      (fun i y hy => (coef i y hy).comp hχ.tendsto_atTop) ?_ rest
    filter_upwards [(mono.comp along).tendsto_atTop.eventually taylorTest,pair'] with n hn hp i
    exact (hn hp _ (Or.inl rfl) 1 le_rfl (by omega) (fun _ => i)).1
  have form := frozen (sel ∘ ι) (hsel.comp along) (by
    intro n
    change N₀ ≤ sel (ν (shift (χ n)))
    have after : N ≤ shift (χ n) := Nat.le_add_left N (σ (ξPair (χ n)))
    exact (le_max_right cut₀ N₀).trans (after.trans
      ((hν.id_le (shift (χ n))).trans (hsel.id_le (ν (shift (χ n)))))))
  have reps := rx ι
  have imReps := ry ι
  have qlimit (p) : (quad p).Limit ι (q p) :=
    ⟨fun z hz => ((convQ p).point z hz).comp
      (hκY.comp (hκ.comp (inc.comp hχ))).tendsto_atTop,(convQ p).cont⟩
  obtain ⟨qCont,qGain,quadratic⟩ := T.quad_limit (φ := φ) (Ξ := Ξ) (b := b) hL along qlimit quadRead
  have alongRows (t) : (rows t).Limit ι (a t) :=
    ⟨fun z hz => ((conv' t).point z hz).comp hχ.tendsto_atTop,(conv' t).cont⟩
  have rx := ((mono.comp along).tendsto_atTop.eventually recvTail).and pair'
  obtain ⟨F,hF,capF⟩ := T.receiver_axis_bound (s := s) (b := b) (φ := fun n => φ (ι n))
    hLρ (fun η hη => along.tendsto_atTop.eventually (low η hη)) hs hL lift
  have receiverOsc : ReceiverDifference L (fun n => T.receiverIntegral green (φ (ι n)) (Υ (ι n)) b) := by
    refine receiver_small (B := B₇ * U * F) hL (by positivity) ?_
    intro δ hδ
    filter_upwards [rx,capF δ hδ] with n hn hc
    filter_upwards [hc,ae_restrict_mem measurableSet_ball] with z hz mem
    exact ((hn.1 hn.2 _ (Or.inr rfl) b z (inBall z mem)).2.1.trans
      (mul_le_mul_of_nonneg_left hz (by positivity))).trans_eq (by ring)
  have whole : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.receiverIntegral green (φ (ι n)) (Ξ (ι n)) b z)
        atTop (𝓝 (recvLim z)) := by
    filter_upwards [recvConv] with z hz
    exact hz.comp (hκQ.comp (hκY.comp (hκ.comp (inc.comp hχ)))).tendsto_atTop
  -- Subtract the polynomial only after passing to a common scalar limit.
  let r₃ := fun z : Chart T.q => recvLim z -
    ((∑ j : Fin 3, (z.2 j:ℂ) * a (.inr (.inl j)) z) +
     ∑ j : Fin 3, ∑ k : Fin 3, (z.2 j:ℂ) * (z.2 k:ℂ) * q (j,k) z)
  have cubicCont : ContinuousOn r₃ (ball 0 L) := by
    refine (recvCont.mono ball_subset_closedBall).sub (ContinuousOn.add ?_ ?_)
    · exact continuousOn_finsetSum _ fun j _ => ContinuousOn.mul (by fun_prop)
        ((alongRows (.inr (.inl j))).cont.mono ball_subset_closedBall)
    · exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
        ContinuousOn.mul (by fun_prop) (qCont j k)
  have cubic : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.cubicRead green (φ (ι n)) (Ξ (ι n)) b z)
        atTop (𝓝 (r₃ z)) := by
    have lin : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L), ∀ j n,
        (rows (.inr (.inl j))).u (ι n) z = T.linearRead green (φ (ι n)) (Ξ (ι n)) b z j :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun n => linearRead j (ι n)
    filter_upwards [lin,quadratic,whole,ae_restrict_mem measurableSet_ball] with z hl hq hc mem
    have l (j : Fin 3) : Tendsto (fun n => T.linearRead green (φ (ι n)) (Ξ (ι n)) b z j)
        atTop (𝓝 (a (.inr (.inl j)) z)) :=
      ((alongRows (.inr (.inl j))).point z (ball_subset_closedBall mem)).congr'
        (Eventually.of_forall (hl j))
    have first := tendsto_finsetSum Finset.univ fun j _ => (l j).const_mul (z.2 j:ℂ)
    have second := tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_finsetSum Finset.univ fun k _ => (hq j k).const_mul ((z.2 j:ℂ)*(z.2 k:ℂ))
    refine (hc.sub (first.add second)).congr' ?_
    filter_upwards [rx] with n hn
    exact sub_eq_iff_eq_add.mpr ((hn.1 hn.2 _ (Or.inl rfl) b z (inBall z mem)).1.trans (add_comm ..))
  have cubicBound : ∀ z ∈ ball (0 : Chart T.q) L,
      ‖r₃ z‖ ≤ B₇ * U * F * ‖z.2‖^3 * ‖z.1‖^(3/2:ℝ) := by
    refine cubic_cap cubicCont cubic ?_
    intro δ hδ
    filter_upwards [rx,capF δ hδ] with n hn hc
    filter_upwards [hc,ae_restrict_mem measurableSet_ball] with z hz mem
    exact ((hn.1 hn.2 _ (Or.inl rfl) b z (inBall z mem)).2.2.trans
      (mul_le_mul_of_nonneg_left hz (by positivity))).trans_eq (by ring)
  let A : TailRows T.q (M.charge T.p.1) L :=
    ⟨A,fun i j => q (i,j),qCont,qGain,r₃,cubicCont,B₇*U*F,cubicBound⟩
  have residual : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.residualSource green s (φ (ι n)) (Ξ (ι n)) b z - err n z)
        atTop (𝓝 (-A.assemble Z E a z 0 0 0 0)) := by
    filter_upwards [whole,high] with z hc hh
    rw [← A.restore_receiver]
    change Tendsto _ atTop (𝓝 (_ + (recvLim z - _) + _))
    rw [add_comm _ (recvLim z - _),sub_add_cancel]
    refine (hc.add hh).congr fun n => ?_
    exact (add_sub_assoc _ _ _).symm
  have expanded (n : ℕ) := (tailN (shift (χ n)) (Nat.le_add_left _ _)).2
  have remainder : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.spectatorSource green s (φ (ι n)) (Ξ (ι n)) b z +
        T.lowerSource green (φ (ι n)) (Ξ (ι n)) b z - err n z)
        atTop (𝓝 (-A.assemble Z E a z 0 0 0 0)) := by
    filter_upwards [residual,ae_all_iff.mpr (fun n => expanded n _ (Or.inl rfl))] with z h e
    exact h.congr' (Eventually.of_forall fun n => congrArg (fun x => x - err n z) (e n).1.symm)
  have cap := along.tendsto_atTop.eventually capAll
  have errorOsc : ReceiverDifference L (fun n => T.measuredDefect green s (φ (ι n)) (Υ (ι n)) b) := by
    refine nine_osc (B := H * U * Dcap) hL (by positivity) ?_
    filter_upwards [cap] with n hn
    filter_upwards [expanded n _ (Or.inr rfl),hn.1] with z hz hc
    exact hz.2 Dcap hDcap hc
  have highOsc := T.mode_osc (green := green) (φ := fun n => φ (ι n)) (x := fun n => Υ (ι n))
    hL (by linarith) (mono.comp along) hB₅ hU b (T.mode_variation lift) (pair'.mono fun _ h => h.1.2.1)
    ((((mono.comp along).tendsto_atTop.eventually taylorTest).and pair').mono
      fun _ h => h.1 h.2 _ (Or.inr rfl))
  have imResidual : ReceiverDifference L (fun n => T.residualSource green s (φ (ι n)) (Υ (ι n)) b) :=
    receiverOsc.add (highOsc.add errorOsc)
  have imRemainder : ReceiverDifference L (fun n z =>
      T.spectatorSource green s (φ (ι n)) (Υ (ι n)) b z +
        T.lowerSource green (φ (ι n)) (Υ (ι n)) b z) := by
    refine imResidual.add_small (g := fun _ _ => 0) hL ?_ ?_
    · intro n
      filter_upwards [expanded n _ (Or.inr rfl)] with z hz
      rw [add_zero]
      exact hz.1
    · intro ε hε
      exact Eventually.of_forall fun z δ hδ => Eventually.of_forall fun n _ => by
        rw [norm_zero]
        positivity
  let receiver := A.withLower b G nn cG lG
  have action (x : ∀ n, T.TestColumn (φ n)) (hx : ∀ n, x n = Ξ n ∨ x n = Υ n) :
      T.lowerAction (φ := φ) green s x ι := by
    filter_upwards [(mono.comp along).tendsto_atTop.eventually taylorTest,pair'] with n hn hp
    exact fun i => (hn hp _ (hx _) _ (Nat.succ_pos _) (Nat.le_trans (Nat.succ_le_of_lt
      (mode T.q i).1.isLt) (Nat.le_add_right T.q 8)) (mode T.q i).2.1).1
  have lower := T.lower_limit (φ := φ) (Ξ := Ξ) alongRows reps (action Ξ fun _ => Or.inl rfl)
    A b G nn cG lG (fun i y hy =>
      (gcoef _ (Nat.succ_pos _) (Nat.le_trans (mode T.q i).1.isLt (Nat.le_add_right _ 8)) (mode T.q i).2.1 y hy).comp
        (hξPair.comp hχ).tendsto_atTop)
  have rest : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.spectatorSource green s (φ (ι n)) (Ξ (ι n)) b z - err n z)
        atTop (𝓝 (-receiver.forcing Z E a z 0 0 0)) := by
    filter_upwards [remainder,lower] with z hr hl
    rw [← receiver.restore_lower]
    refine (hr.sub hl).congr' (Eventually.of_forall fun n => ?_)
    rw [sub_right_comm,add_sub_cancel_right]

  have imageRows (p) : (Y p).Limit ι (aY p) :=
    ⟨fun z hz => ((convY p).point z hz).comp (hκ.comp (inc.comp hχ)).tendsto_atTop,(convY p).cont⟩
  have osc := T.lower_osc (φ := φ) (Υ := Υ) hL (by linarith) mono along b imageRows imReps
    (action Υ fun _ => Or.inr rfl)
  have diff : ReceiverDifference L (fun n => T.spectatorSource green s (φ (ι n)) (Υ (ι n)) b) := by
    simpa only [add_sub_cancel_right] using imRemainder.sub osc
  let P : Pieces T.q (lowerDegree T.q) (lowerDegree T.q) (M.charge T.p.1) L :=
    { toReceiverRows := receiver, C := C, w := W, Cw := Dw, w_cont := cw, w_bound := bw
      E := E, E₀ := E₀, H := fun j => cfinalGDHessian (fun z => ‖z‖⁻¹) (c-R) j
      Q := Q, pair := field }
  let D := fun n => T.displacement green s (φ (ι n)) (Ξ (ι n)) b
  have reads : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L), ∀ n,
      v.u (ι n) z = (T.seq.ensemble (φ (ι n))).twoHoleTestedScalar
        (T.two (φ (ι n))) c R T.q b (Ξ (ι n)) z :=
    ae_all_iff.mpr fun n => (hN (shift (χ n)) (Nat.le_add_left _ _)).2.2.2.1
  have lim : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => D n z - err n z) atTop (𝓝 ((C : ℂ) * aΞ z - a (.inl ()) z - P.source Z aΞ a z)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,rest,reads] with z hz hr hv
    have hy : ‖z.2‖ ≤ L := (norm_snd_le z).trans (mem_ball_zero_iff.mp hz).le
    have hz' := ((incW z.2 hy).comp hχ.tendsto_atTop).mul
      ((main'.point z (ball_subset_closedBall hz)).comp hχ.tendsto_atTop)
    change Tendsto _ _ (𝓝 (P.C * aΞ z - a (.inl ()) z - P.source Z aΞ a z))
    rw [← P.restore_pair]
    refine (hr.add hz').congr' (Eventually.of_forall fun n => ?_)
    change T.spectatorSource green s (φ (ι n)) (Ξ (ι n)) b z - err n z +
      (twoHoleSelectedPairIncrement (green (φ (ι n))) (cellPoint S(φ (ι n)) c)
        (cellPoint S(φ (ι n)) R) 0 z.2 : ℂ) * v.u (ι n) z = D n z - err n z
    rw [hv n,sub_add_eq_add_sub]
    exact congrArg (fun x => x - err n z) (T.split_pair green s _ _ b z).symm

  have img : w.Limit θ (a (.inl ())) := conv' (.inl ())
  have img' : w.Limit ι (a (.inl ())) :=
    ⟨fun z hz => (img.point z hz).comp hχ.tendsto_atTop,img.cont⟩
  have finite (n : ℕ) := (hN (shift (χ n)) (Nat.le_add_left _ _)).1
  have rad (n) : TagRadialOn (T.imageForm green hη r s C K (φ (ι n)) (Υ (ι n)) b)
      (ball 0 L) := by
    intro x y z _ h
    simp only [imageForm,h]
  -- On the image the same pair field is already negligible at quadratic scale.
  let pairTerm := fun n (z : Chart T.q) =>
    (twoHoleSelectedPairIncrement (green (φ (ι n))) (cellPoint S(φ (ι n)) c)
      (cellPoint S(φ (ι n)) R) 0 z.2 : ℂ) * w.u (ι n) z
  have full : ReceiverDifference L (fun n => T.displacement green s (φ (ι n)) (Υ (ι n)) b) := by
    refine diff.add_small (g := pairTerm) hL ?_ ?_
    · intro n
      have hw : w.u (ι n) =ᵐ[volume.restrict (ball 0 L)]
          (T.seq.ensemble (φ (ι n))).twoHoleTestedScalar (T.two (φ (ι n))) c R T.q b (Υ (ι n)) :=
        (hN (shift (χ n)) (Nat.le_add_left _ _)).2.2.2.2
      filter_upwards [hw] with z hz
      dsimp only [pairTerm]
      rw [hz,T.split_pair]
    · intro ε hε
      filter_upwards [ball_mem_nhds (0 : Chart T.q) hL,
        img'.pair_small hL (hθ.comp hχ) hDw ε hε] with z hz cap
      intro δ hδ
      filter_upwards [cap δ hδ] with n hn
      intro dir
      have hy := (norm_snd_le z).trans (mem_ball_zero_iff.mp hz).le
      have hi := incBound (χ n) (‖z.2‖ • (dir : Phys))
        (by simpa [norm_smul,norm_eq_of_mem_sphere dir] using hy)
      rw [norm_smul,norm_norm,norm_eq_of_mem_sphere dir,mul_one] at hi
      dsimp only [pairTerm]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans (hn dir)
  obtain ⟨g,hg,small,peq⟩ := projected_parts (C := (C : ℂ)) («Z» := Z) (ζ := M.charge T.p.1)
    hW hI hL img' (hθ.comp hχ) finite hB
    (fun n => (hN (shift (χ n)) (Nat.le_add_left _ _)).2.1 _ (Or.inr rfl)) rad form.tested full
  have cont := img.cont.mono ball_subset_closedBall
  have dipole := image_dipole hL cont (img.scalar hL hθ) peq
    (physicalSource_aestronglyMeasurable (theoremJ_pi1_continuousOn _ _ _ hL cont) hg) small
  have det : ε^2/8 ≤ (theoremJ_u P.H P.ψ i).re := by
    have read' : T.testRead green s ε U b i (fun n => φ (θ n)) (fun n => Ξ (θ n)) :=
      hθ.tendsto_atTop.eventually read
    exact T.retained_norming (H := P.H) (π := fun j => P.ψ j 0) hε (mono.comp hθ)
      read' rfl (fun j => by change Tendsto _ _ (𝓝 (P₆.axis none j 0)); rw [trace j]; exact leading j)
  have classes := P.source_classes Z hL (hν.comp inc) main' rows conv'
  have control' (n : ℕ) : AEStronglyMeasurable (D n) (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball 0 L, ‖D n z‖ₑ ^ 2) ≤ B :=
    (hN (shift (χ n)) (Nat.le_add_left _ _)).2.1 _ (Or.inl rfl)
  -- Pass the raw forcing to a weak limit. Only the difference after
  -- removing the measured error needs a pointwise limit.
  let f := fun n z => (C : ℂ) * v.u (ι n) z - w.u (ι n) z - D n z
  have size := forcing_l2 (θ := ι) v w (C : ℂ) D hB control'
  have mainι : v.Limit ι aΞ :=
    ⟨fun z hz => (main'.point z hz).comp hχ.tendsto_atTop,main'.cont⟩
  have eqn : ∀ n, WeakPoissonOn (ball 0 L) (v.u (ι n))
      (physicalSource Z (M.charge T.p.1) (v.u (ι n)) (f n) 0) := by
    intro n
    obtain ⟨_,_,⟨_,lawN⟩,hv,hw⟩ := hN (shift (χ n)) (Nat.le_add_left _ _)
    refine (WeakPoissonOn.congr_ae (EventuallyEq.refl _ _) ?_).mp lawN
    have imgRep : w.u (ι n) =ᵐ[volume.restrict (ball 0 L)]
        (T.seq.ensemble (φ (ι n))).twoHoleTestedScalar
          (T.two (φ (ι n))) c R T.q b (Υ (ι n)) := hw
    filter_upwards [hv,imgRep] with z hz hz'
    dsimp only [ι,θ,χ,Function.comp_apply] at hz' hz
    simp only [physicalSource,frozenSource,f,D,displacement,ι,θ,χ,Function.comp_apply,hz,hz',sub_add_eq_sub_sub]
    rfl
  have bound : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      ‖err n z‖ ≤ H * U * Dcap * ‖z.1‖^9 := by
    filter_upwards [cap] with n hn
    filter_upwards [expanded n _ (Or.inl rfl),hn.1] with z hz hc
    exact hz.2 Dcap hDcap hc
  obtain ⟨Nerr,bnd⟩ := eventually_atTop.mp bound
  have all := ae_all_iff.mpr fun n : {m : ℕ // Nerr ≤ m} => bnd n.val n.property
  have approx : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ‖f n z - P.source Z aΞ a z‖ ≤ H * U * Dcap * ‖z.1‖^9 + δ := by
    filter_upwards [lim,all,ae_restrict_mem measurableSet_ball] with z hz he mem
    intro δ hd
    have m := ball_subset_closedBall mem
    have near := (((mainι.point z m).const_mul (C : ℂ)).sub (img'.point z m)).sub hz
    rw [sub_sub_cancel] at near
    filter_upwards [eventually_ge_atTop Nerr, Metric.tendsto_nhds.mp near δ hd] with n hn h
    rw [dist_eq_norm] at h
    have alg : f n z - P.source Z aΞ a z = -err n z +
        ((C : ℂ) * v.u (ι n) z - w.u (ι n) z - (D n z - err n z) - P.source Z aΞ a z) := by
      unfold f
      abel
    rw [alg]
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact he ⟨n,hn⟩) h.le)
  exact P.obstruction hW hI (centreCharge_nonneg M c) (M.charge_pos T.p.1)
    hε det hL (a := a) (aΞ := aΞ) (main'.cont.mono ball_subset_closedBall) cont rfl
    (force_error hL along mainι classes eqn size (by positivity) approx) dipole aux

end ThermalCrystals.Ground.CFinalGDRetained
