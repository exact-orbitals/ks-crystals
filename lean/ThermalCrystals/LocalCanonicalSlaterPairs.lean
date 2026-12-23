module

public import ThermalCrystals.LocalCanonicalPairRounding
public import ThermalCrystals.BoxSlaterPair
public import ThermalCrystals.BoxModeCounting
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! The density and the pair density of a random determinant with `q` occupied orbitals. The mean
density is that of the mean occupations, and the mean pair density is at most the product of the
densities. -/

@[expose] public noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace ThermalCrystals.CanonicalOccupations
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]

/-- An enumeration of the set `I`. -/
def occupiedIndex (I : Finset ι) {n : ℕ} (h : I.card = n) : Fin n ≃ ↥I :=
  (Fintype.equivFinOfCardEq (show Fintype.card (↥I) = n by simpa using h)).symm

private theorem sum_occupied {n : ℕ} (I : Finset ι) (h : I.card = n) (f : ι → ℝ) :
    (∑ i : Fin n, f (occupiedIndex I h i)) = ∑ i, occupied I i * f i := by
  rw [(occupiedIndex I h).sum_comp (fun i : I => f i)]
  simp [occupied,ite_mul,Finset.sum_attach]

/-- The density of the normalized determinant of the orbitals in `I`. -/
def occupiedDensity (μ : Measure A) (u : ι → A → ℝ) (n : ℕ) (I : Finset ι) (x : A) : ℝ :=
  if h : I.card = n+1 then (n+1:ℝ) * ∫ z : Fin n → A,
    boxSlater (fun i => u (occupiedIndex I h i)) (Fin.cons x z)^2 ∂Measure.pi (fun _ => μ)
  else 0

/-- The mean density is `Σᵢ Xᵢ uᵢ(x)²`. The orbitals need to be orthonormal only within the sets
that occur. -/
theorem PauliLaw.determinant_density_on_masks {X : ι → ℝ} {n : ℕ} (P : PauliLaw X (n+1))
    (μ : Measure A) [SigmaFinite μ] (u : ι → A → ℝ) (hu : ∀ i, MemLp (u i) 2 μ)
    (ho : ∀ I, 0 < P.prob I → ∀ i j : I,
      (∫ x, u i x*u j x ∂μ) = if i=j then 1 else 0) (x : A) :
    moment P.prob (fun I => occupiedDensity μ u n I x) = ∑ i, X i * (u i x)^2 := by
  rw [← P.linear (fun i => (u i x)^2)]
  apply sum_congr rfl
  intro I _
  change P.prob I * occupiedDensity μ u n I x = P.prob I * ∑ i, occupied I i*(u i x)^2
  by_cases hp : 0 < P.prob I
  case neg => simp [le_antisymm (le_of_not_gt hp) (P.nonneg I)]
  by_cases h : I.card = n+1
  · let E := occupiedIndex I h
    rw [occupiedDensity,dite_eq_left h,boxSlater_density_identity μ _ (fun i => hu (E i)) (fun i j => by simpa using ho I hp (E i) (E j))]
    exact congrArg (P.prob I * ·) (sum_occupied I h (fun i => (u i x)^2))
  · rw [P.sector I h,zero_mul,zero_mul]

/-- The pair density, over ordered pairs of electrons, of the normalized determinant of the
orbitals in `I`. -/
def occupiedPair (μ : Measure A) (u : ι → A → ℝ) (n : ℕ) (I : Finset ι) (x y : A) : ℝ :=
  if h : I.card = n+2 then
    ((n+2:ℝ)*(n+1)) * ∫ z : Fin n → A,
      boxSlater (fun i => u (occupiedIndex I h i)) (Fin.cons x (Fin.cons y z))^2 ∂Measure.pi (fun _ => μ)
  else 0

/-- The mean pair density at `(x, y)` is at most the product of the mean densities at `x` and `y`.
-/
theorem PauliLaw.determinant_pair_bound_on_masks {X : ι → ℝ} {n : ℕ} (P : PauliLaw X (n+2))
    (μ : Measure A) [SigmaFinite μ] (u : ι → A → ℝ) (hu : ∀ i, MemLp (u i) 2 μ)
    (ho : ∀ I, 0 < P.prob I → ∀ i j : I,
      (∫ x, u i x*u j x ∂μ) = if i=j then 1 else 0) (x y : A) :
    moment P.prob (fun I => occupiedPair μ u n I x y) ≤
      (∑ i, X i*(u i x)^2)*(∑ i, X i*(u i y)^2) := by
  apply le_trans (le_of_eq ?_) (P.hartree (fun i => u i x) (fun i => u i y))
  apply sum_congr rfl
  intro I _
  change P.prob I * occupiedPair μ u n I x y = P.prob I * slaterPairValue (occupied I) _ _
  by_cases hp : 0 < P.prob I
  case neg => simp [le_antisymm (le_of_not_gt hp) (P.nonneg I)]
  by_cases h : I.card = n+2
  · let E := occupiedIndex I h
    let f := fun i : Fin (n+2) => u (E i)
    have orth (i j : Fin (n+2)) : (∫ x, f i x*f j x ∂μ) = if i=j then 1 else 0 := by
      simpa [f] using ho I hp (E i) (E j)
    have eqn := boxSlater_pair_density_identity μ f (fun i => hu (E i)) orth x y
    unfold occupiedPair
    rw [dite_eq_left h]
    apply congrArg (P.prob I * ·)
    rw [eqn,slaterPairValue_eq_direct_exchange]
    change (∑ i, (u (E i) x)^2)*(∑ i, (u (E i) y)^2)-(∑ i, u (E i) x*u (E i) y)^2 = _
    rw [sum_occupied I h (fun i => (u i x)^2),sum_occupied I h (fun i => (u i y)^2),
      sum_occupied I h (fun i => u i x*u i y)]
  · rw [P.sector I h,zero_mul,zero_mul]

end ThermalCrystals.CanonicalOccupations
