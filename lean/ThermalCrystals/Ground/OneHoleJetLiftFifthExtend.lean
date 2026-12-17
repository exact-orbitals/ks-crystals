import ThermalCrystals.Ground.OneHoleJetLiftFifthRow

/-! # Extend the very same signed fourth graph by one letter -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem oneHole_fifth_extend (I : F →L[ℝ] H) (K : H →L[ℝ] H)
    (w : energyGraph n I) (φ : Cutoff n) {S R : Column n H} {B C Y A T X : ℝ}
    (ready : OneHoleFifthReady I (tagMaskedColumn φ K (energyValue I w)) S R B C Y A T)
    (test : ∀ (v : energyGraph n I) (p r : Fin n → Fin n → Column n H),
      OneHoleHessianRows S p → OneHoleHessianRows R r →
      ∀ a b c i k, OneHoleFifthSignedTest I v (p a b) (r a b) c i k X) :
    OneHoleEnergyRows 5 I K w φ (max B (oneHoleFourthCost C Y X)) := by
  obtain ⟨v,p,r,ev,read,cap,hp,hr,_,_,step⟩ := ready
  have last (a b i c k : Fin n) :=
    step a b i c k X (test (v [c,i,b,a]) p r hp hr a b c i k)
  choose z dz hz using last
  let u : List (Fin n) → energyGraph n I
    | k::c::i::b::a::_ => z a b i c k
    | l => v l
  have small (l : List (Fin n)) (hl : l.length ≤ 4) : u l = v l := by
    rcases l with _ | ⟨c,l⟩
    · rfl
    rcases l with _ | ⟨i,l⟩
    · rfl
    rcases l with _ | ⟨b,l⟩
    · rfl
    rcases l with _ | ⟨a,l⟩
    · rfl
    have nil : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst l
    rfl
  have word (l : List (Fin n)) (hl : l.length = 4) : ∃ a b i c, l = [c,i,b,a] := by
    rcases l with _ | ⟨c,l⟩
    · simp at hl
    rcases l with _ | ⟨i,l⟩
    · simp at hl
    rcases l with _ | ⟨b,l⟩
    · simp at hl
    rcases l with _ | ⟨a,l⟩
    · simp at hl
    have nil : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst l
    exact ⟨a,b,i,c,rfl⟩
  refine ⟨u,ev,?_,?_⟩
  · intro l hl k
    rw [small l (by omega)]
    by_cases short : l.length < 4
    · rw [small (k::l) (by simp only [List.length_cons]; omega)]
      exact read l short k
    obtain ⟨a,b,i,c,rfl⟩ := word l (by omega)
    exact dz a b i c k
  · intro l hl
    by_cases short : l.length ≤ 4
    · rw [small l short]
      exact (cap l short).trans (le_max_left _ _)
    rcases l with _ | ⟨k,l⟩
    · simp at short
    simp only [List.length_cons] at hl short
    obtain ⟨a,b,i,c,rfl⟩ := word l (by omega)
    exact (hz a b i c k).trans (le_max_right _ _)

end ThermalCrystals.Ground.LiftRegularity
