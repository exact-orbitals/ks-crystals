import ThermalCrystals.SharedCountPlacement

/-! # Measurable list admission at the retained physical radius
-/
noncomputable section
open MeasureTheory Set Finset Metric
namespace ThermalCrystals.BlobBudget
open PhysicalBoundary RadialCountGate

def directInsideLists (S : Lattice) (L : Cell → Phys) (z : Phys) (R W r ℓ : ℝ) (n : ℕ) :
    Set (SectorConfig n) :=
  {b | let a := fun i => clippedRadius z R W r (L (b i).1)
       (∀ i, greenProjection S (L (b i).1)=(b i).1) ∧
       (∀ i, ℓ/2 ≤ a i) ∧ (∑ i, (2*a i/ℓ)^(-(6/5):ℝ)) ≤ 1+n*(r/ℓ)^(-(6/5):ℝ)}

theorem measurableSet_directInsideLists (S : Lattice) (L : Cell → Phys) (mL : Measurable L)
    (z : Phys) (R W r ℓ : ℝ) (n : ℕ) : MeasurableSet (directInsideLists S L z R W r ℓ n) := by
  have obs i : Measurable (fun b : SectorConfig n => (b i).1) := measurable_fst.comp (measurable_pi_apply i)
  let a := fun (b : SectorConfig n) i => clippedRadius z R W r (L (b i).1)
  have ma i : Measurable (fun b => a b i) := (continuous_clippedRadius z R W r).measurable.comp (mL.comp (obs i))
  unfold directInsideLists
  change MeasurableSet {b : SectorConfig n | (∀ i, _) ∧ (∀ i, ℓ/2 ≤ a b i) ∧ _}
  simp only [ofPred_and,ofPred_forall]
  apply (MeasurableSet.iInter fun i => measurableSet_eq_fun ((measurable_liftId S).comp (mL.comp (obs i))) (obs i)).inter
  apply (MeasurableSet.iInter fun i => measurableSet_le measurable_const (ma i)).inter
  exact measurableSet_le (Finset.measurable_sum _ fun i _ => (((ma i).const_mul 2).div_const ℓ).pow_const _) measurable_const

/-- Fixed list length suffices for qualitative use of the bank.
Only the direct inverse moment is used for volume-uniform energy bounds. -/
theorem finite_window_shape {n : ℕ} {a : Fin n → ℝ} {ℓ : ℝ} (hl : 0 < ℓ)
    (gap : ∀ i, ℓ/2 ≤ a i) : GatedRadii a ℓ 4 n n 1 := by
  refine ⟨hl,le_rfl,Nat.cast_nonneg _,Nat.cast_nonneg _,by norm_num,le_rfl,?_,?_,?_⟩
  · nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  · intro i
    exact (le_div_iff₀ hl).2 (by linarith [gap i])
  · intro j _
    have card : ((univ.filter fun i : Fin n => 1/4*2^j ≤ a i/ℓ ∧ a i/ℓ < 1/4*2^(j+1)).card : ℝ) ≤ n := by
      exact_mod_cast (by simpa using (Finset.card_filter_le (s:=univ) (p:=fun i : Fin n => 1/4*2^j ≤ a i/ℓ ∧ a i/ℓ < 1/4*2^(j+1))) : _ ≤ n)
    apply card.trans
    have big : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α:=ℝ) n)]

/-- A single physical radius retains the capped high-core Gibbs mass and admits
every original inside list on the nonzero part of its smooth gate. -/
theorem physical_accepted_radius_weighted {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (z : Phys)
    {r a lo : ℝ} (hr : 0 < r) (ha : 0 < a) (low : 2*r < lo) (pad : lo+3*r ≤ a)
    (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl))
    (K α b W : ℝ) (hK : 0 ≤ K) (hb : 0 < b) (hW : 1 ≤ W) :
    let S := Λ.supercell l hl
    let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
    let H := {x : SectorConfig (M.q*l^3) | K ≤ taggedCount (radialCoreBall S z r) x ∧
      taggedCount (radialCoreBall S z (2*a)) x ≤ b}
    ∃ t ∈ Icc lo (lo+r), ∃ ht : 2*r < t, ∃ L : Cell → Phys, Measurable L ∧
      (∀ q ∈ closedBall z (2*a), L (greenProjection S q)=q) ∧
      let g := RadialCountGate.gate K α b (physicalCountProfile S z hr)
        (physicalCountProfile S z ha) (physicalCollarProfile S z ℓ hr ht)
      let w := fun x : SectorConfig (M.q*l^3) =>
          lowerCountGate K α (profileCount (physicalCountProfile S z hr).val x) *
            upperCountGate b (profileCount (physicalCountProfile S z ha).val x)
      B.configurationLaw.real H ≤ ∫ x, (w x)^2 ∂B.configurationLaw ∧
      (3/4)*(∫ x, (w x)^2 ∂B.configurationLaw) ≤ ∫ x, (g x)^2 ∂B.configurationLaw ∧
      ∀ (x : SectorConfig (M.q*l^3)), g x ≠ 0 →
        (∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) ∧
        ∀ {n : ℕ} (e : Fin n ↪ Fin (M.q*l^3)),
          (∀ i, (x (e i)).1 ∈ radialCoreBall S z t) →
          (n:ℝ)<2*b ∧ (n:ℝ)≤r/ℓ ∧
            (fun i => x (e i)) ∈ directInsideLists S L z t W r ℓ n := by
  intro S ℓ H
  obtain ⟨mass, _, t, inI, ht, selected⟩ := RadialCountGate.physical_radius_retention
    B z hr ha low pad fit K α b hK hb
  obtain ⟨L,mL,left,lists⟩ := RadialCountGate.physical_gate_inside_lists S z hr ha ht
    (by linarith [inI.2]) fit K α b W hb hW
  refine ⟨t,inI,ht,L,mL,left,?_⟩
  intro g w
  refine ⟨mass,selected,?_⟩
  intro x hit
  have succ := lists x hit
  refine ⟨succ.1,?_⟩
  intro n e inside
  obtain ⟨cap,scale,widths,budget⟩ := succ.2 e inside
  exact ⟨cap,scale,fun i => (widths i).1,fun i => (widths i).2,budget⟩

end ThermalCrystals.BlobBudget
