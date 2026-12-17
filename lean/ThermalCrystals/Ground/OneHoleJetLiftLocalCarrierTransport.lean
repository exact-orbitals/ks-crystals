import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierLedger
import ThermalCrystals.Ground.OneHoleJetLiftLocalWordFullInputs

/-! # Transport of the value and IMS rows at fixed field power

Keep both the projected highest order and the full low order for every
word, including the empty word. The new terminal word comes from
multiplying the previous terminal word by one smooth padded coordinate.
The field index does not change in either branch of the step.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
local notation "Word" => List (Fin 3)
open private LiftRegularity.cutoff_smaller_radius from
  ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
open private LiftRegularity.physical_order_three from ThermalCrystals.Ground.OneHoleJetLiftLocalEven

variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- The final argument is the actual additional mask count. -/
def oneHoleCarrierFamily {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (δ Z : ℝ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs : ℝ)
    (p q m : ℕ) : OneHoleChartFamily M := fun l hl E =>
  let S := Λ.supercell l hl
  let z := cellPoint S c
  let b := oneHoleSmoothMask S (spectators M l) z (δ/4/(l:ℝ))
  let K := oneHoleLiftGateMap S z (δ/2/(l:ℝ)) (E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q) m
  fun x => K (cuspGauge Z x • b (E.chartColumn c x))

def OneHoleCarrierLevel (f : OneHoleChartFamily M) (R : ℝ) (s : ℕ) : Prop :=
  ∀ χ : Cutoff 3, tsupport (⇑χ) ⊆ ball 0 R → (∃ h : ℝ → ℝ, ∀ x, χ x = h ‖x‖) →
    ∀ w : Word, w.length < s →
    OneHoleWordAt f (oneHoleLedgerFloor s w) (s+2) (oneHoleWordCut χ w) ∧
    OneHoleChartOrder f (w.length+3) (oneHoleWordCut χ w)

/-- Input to the next gain. The floor s-1 is needed at a first
deletion, including deletion of the only coordinate of a linear word. -/
def OneHoleCarrierOld (f : OneHoleChartFamily M) (R : ℝ) (s : ℕ) : Prop :=
  ∀ χ : Cutoff 3, tsupport (⇑χ) ⊆ ball 0 R → (∃ h : ℝ → ℝ, ∀ x, χ x = h ‖x‖) →
    (∀ w : Word, w.length < s →
      OneHoleChartOrder f (min (w.length+3) (s+1)) (oneHoleWordCut χ w)) ∧
    (∀ w : Word, w.length+1 < s →
      OneHoleWordAt f (s-1) (s+1) (oneHoleWordCut χ w))

theorem OneHoleCarrierLevel.advance {f : OneHoleChartFamily M} {R : ℝ} {s : ℕ}
    (h : OneHoleCarrierLevel f R s) (hR : 0 < R) (hs : 0 < s) :
    OneHoleCarrierOld f R (s+1) := by
  intro χ sub rad
  have old := h χ sub rad
  constructor
  · intro w hw
    by_cases prev : w.length < s
    · rw [show min (w.length+3) (s+1+1) = w.length+3 by omega]
      exact (old w prev).2
    cases w with
    | nil => exact (prev hs).elim
    | cons i v =>
      have eq : v.length+1 = s := by simp only [List.length_cons] at prev hw; omega
      obtain ⟨r,pos,lt,inside⟩ := LiftRegularity.cutoff_smaller_radius χ hR sub
      obtain ⟨τ,_,flat,_⟩ := oneHole_regular_pad 3 pos
        (show r < (r+R)/2 by linarith) (show (r+R)/2 < R by linarith)
      rw [show min ((i::v).length+3) (s+1+1) = v.length+3 by rw [List.length_cons]; omega]
      refine (old v (by omega)).2.multiplyCut (oneHoleCoordCut τ i) ?_
      intro x
      change oneHoleWordCut χ v x * x i = τ x * x i * oneHoleWordCut χ v x
      by_cases hx : x ∈ tsupport (⇑χ)
      · rw [(flat x (inside hx)).eq_of_nhds,one_mul,mul_comm]
      · rw [image_eq_zero_of_notMem_tsupport (fun a => hx (oneHole_word_support χ v a)),
          zero_mul,mul_zero]
  intro w hw
  exact (old w (by omega)).1.raise (by unfold oneHoleLedgerFloor; split <;> omega)

theorem OneHoleCarrierOld.top {f : OneHoleChartFamily M} {R : ℝ} {s : ℕ}
    (h : OneHoleCarrierOld f R s) (χ : Cutoff 3) (sub : tsupport (⇑χ) ⊆ ball 0 R)
    (rad : ∃ a : ℝ → ℝ, ∀ x, χ x = a ‖x‖) (w : Word) (hw : w.length < s) :
    OneHoleWordAt f (oneHoleLedgerFloor s w) (s+1) (oneHoleWordCut χ w) := by
  obtain ⟨full,tail⟩ := h χ sub rad
  unfold oneHoleLedgerFloor
  split
  · have b := full w hw
    rw [show min (w.length+3) (s+1) = s+1 by omega] at b
    exact b.at_zero
  · exact (tail w (by omega)).raise (by omega)

theorem OneHoleCarrierOld.finish {f : OneHoleChartFamily M} {R : ℝ} {s : ℕ}
    (h : OneHoleCarrierOld f R s)
    (next : ∀ χ : Cutoff 3, tsupport (⇑χ) ⊆ ball 0 R → (∃ a : ℝ → ℝ, ∀ x, χ x = a ‖x‖) →
      ∀ w : Word, w.length < s →
        OneHoleWordAt f (oneHoleLedgerFloor s w) (s+2) (oneHoleWordCut χ w)) :
    OneHoleCarrierLevel f R s := by
  intro χ sub rad w hw
  have a := next χ sub rad w hw
  refine ⟨a,?_⟩
  by_cases last : w.length+1 = s
  · rw [oneHoleLedgerFloor,if_pos last] at a
    obtain ⟨B,L,hB,pay⟩ := a
    refine ⟨B,L,hB,?_⟩
    intro l hl hL E
    obtain ⟨u,r,b⟩ := pay l hl hL E
    rw [show w.length+3 = s+2 by omega]
    exact ⟨u,by simpa [angularTail] using b,r⟩
  have b := (h χ sub rad).1 w hw
  rw [show min (w.length+3) (s+1) = w.length+3 by omega] at b
  exact b

def OneHoleCarrierAt {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (δ Z R r_obs : ℝ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (s : ℕ) : Prop :=
  ∀ p q m : ℕ, OneHoleCarrierLevel (oneHoleCarrierFamily M c δ Z η hη r_obs p q (m+s+3)) R s

theorem oneHole_carrier_base {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ρ_c ∧ a ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ a → OneHoleCarrierAt M c δ Z R r_obs η hη 1 := by
  obtain ⟨a,h,sc,so,three⟩ := oneHole_tag_local_three_cut M c hc hδ η hη hr hfit hclear
  refine ⟨a,h,sc,so,?_⟩
  intro R hR le p q m χ sub _ w hw
  have nil : w = [] := List.length_eq_zero_iff.mp (by omega)
  subst w
  let f := oneHoleCarrierFamily M c δ Z η hη r_obs p q (m+1+3)
  have full : OneHoleChartOrder f 3 χ := by
    obtain ⟨B,L,hB,pay⟩ := three R hR le χ sub (p+1) q m
    refine ⟨B,L,hB,?_⟩
    intro l hl hL E
    obtain ⟨v,hv,read⟩ := pay l hl hL E
    exact ⟨v,LiftRegularity.physical_order_three hv,read⟩
  exact ⟨full.at_zero,full⟩

/-- K receives one more mask from the preceding level. Only J increases
the count exponent. Both rows still carry field power p+1. -/
theorem oneHole_carrier_successor_inputs {c : Phys} {δ Z R r_obs : ℝ}
    {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile} {s : ℕ}
    (h : OneHoleCarrierAt M c δ Z R r_obs η hη s) (hR : 0 < R) (hs : 0 < s) (p q m : ℕ) :
    OneHoleCarrierOld (oneHoleCarrierFamily M c δ Z η hη r_obs p q (m+(s+1)+3)) R (s+1) ∧
    OneHoleCarrierOld (oneHoleCarrierFamily M c δ Z η hη r_obs p (q+1) (m+(s+1)+2)) R (s+1) := by
  rw [show m+(s+1)+3 = m+1+s+3 by omega,show m+(s+1)+2 = m+s+3 by omega]
  exact ⟨(h p q (m+1)).advance hR hs,(h p (q+1) m).advance hR hs⟩

end ThermalCrystals.Ground
