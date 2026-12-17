import ThermalCrystals.Ground.ShortPhysicalFamily
import ThermalCrystals.Ground.ShortGradientTest
import ThermalCrystals.Ground.ShortLower
import ThermalCrystals.Ground.OriginDataLocal
import ThermalCrystals.Ground.ShortModeBound

/-! Retain the two physical tests, their lower modes and the receiver derivatives
on the same subsequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

private abbrev PhysicalIndex (k : ℕ) :=
  Bool ⊕ Fin 3 ⊕ (Fin 3 × Fin 3) ⊕ Bool × Bool × Slot k

private def physicalDegree (k : ℕ) : PhysicalIndex k → ℕ
  | .inl _ => k
  | .inr (.inl _) => k
  | .inr (.inr (.inl _)) => k
  | .inr (.inr (.inr p)) => lowerDegree k p.2.2

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

set_option maxHeartbeats 600000 in
theorem physical_rows {green : T.TestGreen} {s L ρ U D G : ℝ} {φ : ℕ → ℕ}
    {Ξ Υ : ∀ n, T.TestColumn (φ n)} (b : Fin (2*T.q+1))
    (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ)
    (fixed : ∀ᶠ n in atTop, T.axisTest s U (φ n) (Ξ n) ∧ T.axisTest s U (φ n) (Υ n))
    (lower : ∀ᶠ n in atTop, ∀ x : T.TestColumn (φ n), x = Ξ n ∨ x = Υ n → ∀ i : Slot T.q,
      T.axisTest s D (φ n) (T.lowerTest green s (φ n) x _ (mode T.q i).2.1))
    (grad : ∀ᶠ n in atTop,
      (∀ i : Fin 3, ∃ x : T.TestColumn (φ n), ‖x‖ ≤ G ∧ ∀ z : Chart T.q,
        T.linearRead green (φ n) (Ξ n) b z i = inner ℂ x
          ((T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
            ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R T.q b ‖z.1‖ z.2))) ∧
      (∀ i k : Fin 3, ∃ x : T.TestColumn (φ n), ‖x‖ ≤ G ∧ ∀ z : Chart T.q,
        T.quadRead green (φ n) (Ξ n) b z i k = inner ℂ x
          ((T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
            ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R T.q b ‖z.1‖ z.2)))) :
    ∃ sel : ℕ → ℕ, StrictMono sel ∧
    ∃ (v w : Row T.q L) (linear : Fin 3 → Row T.q L) (quad : Fin 3 × Fin 3 → Row T.q L)
      (X Y : ∀ p : Bool × Slot T.q, Row (lowerDegree T.q p.2) L),
    (∀ n, v.u n =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ (sel n))).twoHoleTestedScalar (T.two (φ (sel n))) c R T.q b (Ξ (sel n))) ∧
    (∀ n, w.u n =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ (sel n))).twoHoleTestedScalar (T.two (φ (sel n))) c R T.q b (Υ (sel n))) ∧
    (∀ j n, (linear j).u n =ᵐ[volume.restrict (ball 0 L)]
      fun z => T.linearRead green (φ (sel n)) (Ξ (sel n)) b z j) ∧
    (∀ j k n, (quad (j,k)).u n =ᵐ[volume.restrict (ball 0 L)]
      fun z => T.quadRead green (φ (sel n)) (Ξ (sel n)) b z j k) ∧
    (∀ θ, T.lowerReps (φ := fun n => φ (sel n)) green s (fun n => Ξ (sel n))
      (fun i => X (false,i)) (fun i => X (true,i)) θ) ∧
    (∀ θ, T.lowerReps (φ := fun n => φ (sel n)) green s (fun n => Υ (sel n))
      (fun i => Y (false,i)) (fun i => Y (true,i)) θ) := by
  let test (t : Bool) (n : ℕ) : T.TestColumn (φ n) := cond t (Υ n) (Ξ n)
  have fixedTest (t : Bool) : ∀ᶠ n in atTop, T.axisTest s U (φ n) (test t n) := by
    cases t
    · exact fixed.mono fun _ h => h.1
    · exact fixed.mono fun _ h => h.2
  -- The first bit selects detector or image. The second selects the Taylor
  -- test (false) or the original test (true), in the order of lowerReps.
  let aux (p : Bool × Bool × Slot T.q) (n : ℕ) : T.TestColumn (φ n) :=
    cond p.2.1 (test p.1 n)
      (T.lowerTest green s (φ n) (test p.1 n) _ (mode T.q p.2.2).2.1)
  have fixedAux (p : Bool × Bool × Slot T.q) :
      ∃ A : ℝ, ∀ᶠ n in atTop, T.axisTest s A (φ n) (aux p n) := by
    rcases p with ⟨t,u,i⟩
    cases u
    · refine ⟨D,?_⟩
      filter_upwards [lower] with n hn
      have ht : test t n = Ξ n ∨ test t n = Υ n := by
        cases t
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hn _ ht i
    · exact ⟨U,fixedTest t⟩
  let column (n : ℕ) (r : ℝ) (y : Phys) :=
    (T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R T.q b r y
  let read (i : PhysicalIndex T.q) (n : ℕ) (r : ℝ) (y : Phys) : ℂ :=
    match i with
    | .inl t => inner ℂ (test t n) (column n r y)
    | .inr (.inl j) =>
      testedSymbol (Ξ n) (column n r y) (T.receiverGradient green (φ n) j)
    | .inr (.inr (.inl jk)) =>
      testedSymbol (Ξ n) (column n r y) (T.receiverHalf green (φ n) jk.1 jk.2)
    | .inr (.inr (.inr p)) =>
      inner ℂ (aux p n) ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R
        (lowerDegree T.q p.2.2) (mode T.q p.2.2).2.2 r y)
  let e := physicalDegree T.q
  let f := fun (t : PhysicalIndex T.q) (n : ℕ) (z : Chart (e t)) => read t n ‖z.1‖ z.2
  have he (t : PhysicalIndex T.q) : e t ≤ T.q := by
    rcases t with t | j | jk | p
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact Nat.sub_le T.q ((mode T.q p.2.2).1.val + 1)
  have rad (t : PhysicalIndex T.q) (n : ℕ) : TagRadialOn (f t n) (ball 0 L) := by
    intro x x' y _ h
    exact congrArg (fun r => read t n r y) h
  have reps (t : PhysicalIndex T.q) : ∃ a : Fin (2*e t+1), ∃ A : ℝ, ∀ᶠ n in atTop,
      ∃ x : T.TestColumn (φ n), ‖x‖ ≤ A ∧ ∀ z, f t n z =
        inner ℂ x ((T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
          ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R (e t) a ‖z.1‖ z.2)) := by
    rcases t with t | j | jk | p
    · refine ⟨b,U,?_⟩
      filter_upwards [fixedTest t] with n hn
      exact ⟨test t n,hn.1,fun z => (T.inner_mask hn (column n ‖z.1‖ z.2)).symm⟩
    · exact ⟨b,G,grad.mono fun _ h => h.1 j⟩
    · exact ⟨b,G,grad.mono fun _ h => h.2 jk.1 jk.2⟩
    · obtain ⟨A,ha⟩ := fixedAux p
      refine ⟨(mode T.q p.2.2).2.2,A,?_⟩
      filter_upwards [ha] with n hn
      exact ⟨aux p n,hn.1,fun z => (T.inner_mask hn
        ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R
          (lowerDegree T.q p.2.2) (mode T.q p.2.2).2.2 ‖z.1‖ z.2)).symm⟩
  obtain ⟨sel,hsel,row,rep⟩ := T.physical_family (e := e) fit low hs hL lift he f rad reps
  let block (t : Bool) (p : Bool × Slot T.q) : Row (lowerDegree T.q p.2) L :=
    row (.inr (.inr (.inr (t,p))))
  have lowerRead (t : Bool) (θ : ℕ → ℕ) :
      T.lowerReps (φ := fun n => φ (sel n)) green s (fun n => test t (sel n))
        (fun i => block t (false,i)) (fun i => block t (true,i)) θ :=
    fun i n => ⟨rep (.inr (.inr (.inr (t,false,i)))) (θ n),
      rep (.inr (.inr (.inr (t,true,i)))) (θ n)⟩
  exact ⟨sel,hsel,row (.inl false),row (.inl true),fun j => row (.inr (.inl j)),
    fun jk => row (.inr (.inr (.inl jk))),block false,block true,
    rep (.inl false),rep (.inl true),fun j => rep (.inr (.inl j)),
    fun j k => rep (.inr (.inr (.inl (j,k)))),lowerRead false,lowerRead true⟩

end ThermalCrystals.Ground.CFinalGDRetained
