import ThermalCrystals.Ground.OriginTestedLocal
import ThermalCrystals.Ground.LocalGateRetainedLocal
import ThermalCrystals.Ground.ShortWaveDual

/-! The selected detector and its graph image use the same retained sequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol AxisBootstrap
open private choose_on_tail from ThermalCrystals.Ground.SelectedOriginLocal3
namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p

def axisTest (s U : ℝ) (j : ℕ) (ξ : T.TestColumn j) : Prop :=
  ‖ξ‖ ≤ U ∧ (T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s) ξ = ξ

def axisPair (green : T.TestGreen) (s C U : ℝ) (j : ℕ) (ξ υ : T.TestColumn j) : Prop :=
  let l := T.seq.size j
  let hl := T.seq.size_pos j
  let S := Λ.supercell l hl
  let E := T.seq.ensemble j
  let N := M.q * l ^ 3 - 2
  let hn : M.q * l ^ 3 = N+2 := (Nat.sub_add_cancel (T.two j)).symm
  T.axisTest s U j ξ ∧ T.axisTest s U j υ ∧
  ∃ Q : E.NormingExteriorForm hn (green j) (cellPoint S c) (cellPoint S R) (2*s/(l:ℝ)) C,
    ∃ a b : Q.Carrier, Q.evaluation a = ξ ∧ Q.evaluation b = υ ∧ ‖a‖ ≤ U ∧ ‖b‖ ≤ U ∧
      ∀ z, inner ℂ a z = inner ℂ υ (Q.evaluation z)

/-- The source equation and the auxiliary image must use the very same
physical test. The graph identity alone forgets the region where the
Taylor expansion and its uniform bounds apply. -/
def sourcePair (green : T.TestGreen) (η : NeutralSmear) (r s C K U : ℝ)
    (j : ℕ) (ξ υ : T.TestColumn j) : Prop :=
  let l := T.seq.size j
  let S := Λ.supercell l (T.seq.size_pos j)
  let E := T.seq.ensemble j
  let N := M.q * l ^ 3 - 2
  T.axisPair green s C U j ξ υ ∧
    ∀ᵐ p ∂columnMeasure' S N, ξ p ≠ 0 ∨ υ p ≠ 0 →
      twoHoleSymbol (cellPoint S c) (cellPoint S R) (16*s/(l:ℝ)) N p = 1 ∧
      E.twoHoleCountSymbol c R p ≤ 3*K ∧
      E.twoHoleFieldSymbol η c R (centreCharge M c) (M.charge T.p.1) r p ≤ 3*K

/-- The image has an ambient representative for its form pairing on
the retained exterior domain. -/
def waveImage (green : T.TestGreen) (s C B : ℝ) (j : ℕ) (υ : T.TestColumn j) : Prop :=
  let l := T.seq.size j
  let hl := T.seq.size_pos j
  let S := Λ.supercell l hl
  let E := T.seq.ensemble j
  let N := M.q * l ^ 3 - 2
  let hn : M.q * l ^ 3 = N+2 := (Nat.sub_add_cancel (T.two j)).symm
  ∃ x : T.TestColumn j, ‖x‖ ≤ B ∧
    ∃ Q : E.NormingExteriorForm hn (green j) (cellPoint S c) (cellPoint S R) (2*s/(l:ℝ)) C,
      ∃ y : Q.Carrier, Q.evaluation y = υ ∧
        ∀ z, inner ℂ y z = inner ℂ x (Q.evaluation z)

theorem choose_axis_pair {green : T.TestGreen} {η : NeutralSmear} {ρ : ℝ}
    {hη : GreenSmear ρ η.profile} {r s ε β C K τ U : ℝ}
    {b : Fin (2*T.q+1)} {i : Fin 3} {φ : ℕ → ℕ} {Ξ : ∀ n, T.TestColumn (φ n)}
    (hs : 0 < s) (hβ : β ≤ s/2) (hK : 1 ≤ K) (hτ : 0 < τ)
    (selected : ∀ᶠ n in atTop, T.testAt green η hη r s ε β C K τ U b i (φ n) (Ξ n)) :
    ∃ Υ : ∀ n, T.TestColumn (φ n),
      ∀ᶠ n in atTop, T.sourcePair green η r s C K U (φ n) (Ξ n) (Υ n) ∧
        T.waveImage green s C (PhysicalNormingTest.dualBound τ (3*ε/4)) (φ n) (Υ n) := by
  refine choose_on_tail (V := fun n => T.TestColumn (φ n))
    (P := fun n υ => T.sourcePair green η r s C K U (φ n) (Ξ n) υ ∧
      T.waveImage green s C (PhysicalNormingTest.dualBound τ (3*ε/4)) (φ n) υ) ?_
  filter_upwards [selected] with n hn
  obtain ⟨Q,v,hv,t,eq,_,bounds⟩ := hn
  obtain ⟨x,hx,dual⟩ := t.wave_dual hτ hv
  obtain ⟨P,f,a,b',ev,ea,eb,va,vb,graph,fixa,fixb,_,_⟩ :=
    (T.seq.ensemble (φ n)).retained_at_two hs hβ (zero_lt_one.trans_le hK) Q t
  have ma : ‖a‖ = ‖t.test‖ := by rw [← f.norm_map a,ea]
  have h := (le_add_of_nonneg_right (norm_nonneg t.image)).trans t.norm_bound
  have h' := (le_add_of_nonneg_right (norm_nonneg (Q.evaluation t.image))).trans h
  have m₁ := (le_add_of_nonneg_right (norm_nonneg t.test)).trans h'
  have m₂ := (le_add_of_nonneg_left (add_nonneg (norm_nonneg (Q.evaluation t.test))
    (norm_nonneg t.test))).trans h
  have m₃ : ‖a‖ ≤ U :=
    ma.le.trans ((le_add_of_nonneg_left (norm_nonneg (Q.evaluation t.test))).trans h')
  rw [← eq] at va
  rw [va] at fixa
  rw [← eq] at m₁
  rw [← vb] at m₂
  have m₄ : ‖b'‖ ≤ U := by
    rw [← f.norm_map b',eb]
    exact (le_add_of_nonneg_left (by positivity)).trans t.norm_bound
  refine ⟨P.evaluation b',⟨⟨⟨m₁,fixa⟩,⟨m₂,fixb⟩,P,a,b',va,rfl,m₃,m₄,graph⟩,?_⟩,
    x,hx,P,b',rfl,?_⟩
  · rw [eq,vb]
    filter_upwards [t.support,bounds] with p supp bound nz
    exact ⟨(supp nz).1,bound nz⟩
  · intro z
    rw [← f.inner_map_map,eb,dual,ev]

end CFinalGDRetained
end ThermalCrystals.Ground
