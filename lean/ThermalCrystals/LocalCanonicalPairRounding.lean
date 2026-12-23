module

public import ThermalCrystals.CanonicalOccupations

/-! Fractional occupation numbers with integer sum `q` as the means of a random set of `q`
occupied orbitals. Two distinct orbitals are both occupied with probability at most the product of
their occupations. The pair density of the corresponding mixture of determinants is therefore at
most the product of the densities. -/

@[expose] public noncomputable section
open Finset
namespace ThermalCrystals.CanonicalOccupations
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The indicator that the orbital `i` is in the set `I`. -/
def occupied (I : Finset ι) (i : ι) : ℝ := if i ∈ I then 1 else 0
/-- The expectation of `f(I)` over sets `I` with probabilities `P`. -/
def moment (P f : Finset ι → ℝ) : ℝ := ∑ I, P I * f I

/-- A probability distribution on sets of `q` occupied orbitals with mean occupations `X`, for
which two distinct orbitals are both occupied with probability at most the product of their means.
-/
structure PauliLaw (X : ι → ℝ) (q : ℕ) where
  prob : Finset ι → ℝ
  nonneg : ∀ I, 0 ≤ prob I
  mass : moment prob (fun _ => 1) = 1
  sector : ∀ I, I.card ≠ q → prob I = 0
  mean : ∀ i, moment prob (fun I => occupied I i) = X i
  pair : ∀ i j, i ≠ j → moment prob (fun I => occupied I i * occupied I j) ≤ X i * X j

private theorem pure_pauli (X : ι → ℝ) (q : ℕ) (bounds : ∀ i, 0 ≤ X i ∧ X i ≤ 1)
    (total : (∑ i, X i) = (q : ℝ)) (hint : ∀ i, (⌊X i⌋ : ℝ) = X i) : Nonempty (PauliLaw X q) := by
  classical
  let J := univ.filter (fun i => X i = 1)
  have value i : occupied J i = X i := by
    have lo : 0 ≤ ⌊X i⌋ := Int.floor_nonneg.mpr (bounds i).1
    have hi : ⌊X i⌋ ≤ 1 := by exact_mod_cast ((hint i).trans_le (bounds i).2)
    rcases (show ⌊X i⌋ = 0 ∨ ⌊X i⌋ = 1 by omega) with h|h
    · have eq : X i = 0 := by rw [← hint i,h]; norm_num
      simp [occupied,J,eq]
    · have eq : X i = 1 := by rw [← hint i,h]; norm_num
      simp [occupied,J,eq]
  have card : J.card = q := by
    have h : (∑ i, occupied J i) = (q : ℝ) := by simpa only [value] using total
    simpa [occupied] using h
  let P := fun I : Finset ι => if J = I then (1:ℝ) else 0
  have eval (f : Finset ι → ℝ) : moment P f = f J := by simp [moment,P,ite_mul]
  refine ⟨⟨P,fun I => by dsimp only [P]; split_ifs <;> simp,eval _,?_,fun i => (eval _).trans (value i),?_⟩⟩
  · intro I h
    change (if J=I then (1:ℝ) else 0) = 0
    exact ite_eq_right (fun eq : J=I => h (eq ▸ card))
  · intro i j _
    simp only [eval,value,le_refl]

private theorem two_site_pauli {X Y Z : ι → ℝ} {q : ℕ} (L : PauliLaw Y q) (R : PauliLaw Z q)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (mean : ∀ i, a*Y i+b*Z i = X i)
    (pair : ∀ i j, i ≠ j → a*(Y i*Y j)+b*(Z i*Z j) ≤ X i*X j) : Nonempty (PauliLaw X q) := by
  let P := fun I => a*L.prob I+b*R.prob I
  have eval (f : Finset ι → ℝ) : moment P f = a*moment L.prob f+b*moment R.prob f := by
    simp only [P,moment,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  refine ⟨⟨P,fun I => add_nonneg (mul_nonneg ha (L.nonneg I)) (mul_nonneg hb (R.nonneg I)),
    by simpa only [eval,L.mass,R.mass,mul_one] using hab,?_,?_,?_⟩⟩
  · intro I h; simp [P,L.sector I h,R.sector I h]
  · intro i; simpa only [eval,L.mean,R.mean] using mean i
  · intro i j h; rw [eval]; exact (add_le_add (mul_le_mul_of_nonneg_left (L.pair i j h) ha)
      (mul_le_mul_of_nonneg_left (R.pair i j h) hb)).trans (pair i j h)

/-- The vector with entries `1` at `i` and `-1` at `j`. -/
private def direction (i j k : ι) : ℝ := (if k=i then 1 else 0)-(if k=j then 1 else 0)

omit [Fintype ι] in
private lemma move_eq (X : ι → ℝ) (i j k : ι) (p : ℝ) :
    pairShift X i j p k = X k + p * direction i j k := by
  classical
  unfold pairShift direction
  split_ifs <;> ring

omit [Fintype ι] in
private lemma move_pair {i j k l : ι} (h : k ≠ l) : direction i j k * direction i j l ≤ 0 := by
  by_cases hk : k=i <;> by_cases hl : l=i <;> by_cases hk' : k=j <;> by_cases hl' : l=j <;>
    simp_all [direction]

/-- Such a distribution exists for all occupations in `[0, 1]` with sum `q`. -/
theorem exists_pauli_law (X : ι → ℝ) (q : ℕ) (bounds : ∀ i, 0 ≤ X i ∧ X i ≤ 1)
    (total : (∑ i, X i) = (q : ℝ)) : Nonempty (PauliLaw X q) := by
  classical
  suffices goal : ∀ n : ℕ, ∀ X : ι → ℝ, (fractionalSites X).card = n →
      (∀ i, 0 ≤ X i ∧ X i ≤ 1) → (∑ i, X i) = (q : ℝ) → Nonempty (PauliLaw X q)
    from goal _ X rfl bounds total
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X card bounds total
    by_cases int : ∀ i, (⌊X i⌋ : ℝ) = X i
    · exact pure_pauli X q bounds total int
    push Not at int
    obtain ⟨i,hi⟩ := int
    have sumInt : (∑ i, X i) = ((q:ℤ):ℝ) := by simpa using total
    obtain ⟨j,hji,hj⟩ := second_fractional_site sumInt hi
    let p := min ((⌈X i⌉ : ℝ) - X i) (X j - (⌊X j⌋ : ℝ))
    let s := min ((⌈X j⌉ : ℝ) - X j) (X i - (⌊X i⌋ : ℝ))
    let Y := pairShift X i j p
    let Z := pairShift X j i s
    have hy := first_boundary_move hji.symm hi hj
    have hz := first_boundary_move hji hj hi
    have hp : 0 < p := hy.1
    have hs : 0 < s := hz.1
    have den := add_pos hp hs
    have bound (i : ι) (t : ℝ) (h : (⌊X i⌋:ℝ) ≤ t ∧ t ≤ (⌈X i⌉:ℝ)) : 0 ≤ t ∧ t ≤ 1 := by
      have hf := Int.floor_nonneg.mpr (bounds i).1
      have he : ⌈X i⌉ ≤ 1 := Int.ceil_le.mpr (by simpa using (bounds i).2)
      exact ⟨le_trans (by exact_mod_cast hf) h.1,le_trans h.2 (by exact_mod_cast he)⟩
    obtain ⟨L⟩ := ih _ (card ▸ hy.2.2) Y rfl (fun k => bound k _ (hy.2.1 k)) ((pairShift_sum ..).trans total)
    obtain ⟨R⟩ := ih _ (card ▸ hz.2.2) Z rfl (fun k => bound k _ (hz.2.1 k)) ((pairShift_sum ..).trans total)
    have yd k : Y k = X k + p * direction i j k := move_eq ..
    have zd k : Z k = X k - s * direction i j k := by
      rw [show Z k = X k+s*direction j i k from move_eq ..]
      unfold direction; ring
    apply two_site_pauli L R (s/(p+s)) (p/(p+s)) (div_nonneg hs.le den.le) (div_nonneg hp.le den.le)
    · field_simp [den.ne']; ring
    · intro k; rw [yd,zd]; field_simp [den.ne']; ring
    · intro k l h
      have eqn : s/(p+s)*(Y k*Y l)+p/(p+s)*(Z k*Z l) =
          X k*X l + (p*s)*(direction i j k*direction i j l) := by
        rw [yd,yd,zd,zd]; field_simp [den.ne']; ring
      rw [eqn]; exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le hs.le) (move_pair h))

/-- The pair density of a determinant at two points where the orbitals have the values `v` and
`w`, with occupations `t`. -/
def slaterPairValue (t v w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, t i * t j * ((v i*w j - v j*w i)^2/2)

omit [DecidableEq ι] in
/-- The pair density is the product of the densities minus the exchange term. -/
theorem slaterPairValue_eq_direct_exchange (t v w : ι → ℝ) :
    slaterPairValue t v w =
      (∑ i, t i*v i^2)*(∑ i, t i*w i^2) - (∑ i, t i*(v i*w i))^2 := by
  let X := fun i => t i*v i^2
  let Y := fun i => t i*w i^2
  let C := fun i => t i*(v i*w i)
  have term (i j) : t i*t j*((v i*w j-v j*w i)^2/2) =
      (X i*Y j+Y i*X j)/2-C i*C j := by dsimp [X,Y,C]; ring
  simp only [slaterPairValue,term,sum_sub_distrib,← sum_div,sum_add_distrib,← mul_sum,← sum_mul]
  dsimp only [X,Y,C]
  ring

/-- The expectation of a sum over the occupied orbitals is the sum weighted with the occupations.
-/
theorem PauliLaw.linear {X : ι → ℝ} {q : ℕ} (P : PauliLaw X q) (v : ι → ℝ) :
    moment P.prob (fun I => ∑ i, occupied I i * v i) = ∑ i, X i * v i := by
  unfold moment
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [← mul_assoc,← sum_mul]
  rw [← P.mean i]
  rfl

/-- The expected pair density is at most the product of the densities. -/
theorem PauliLaw.hartree {X : ι → ℝ} {q : ℕ} (P : PauliLaw X q) (v w : ι → ℝ) :
    moment P.prob (fun I => slaterPairValue (occupied I) v w) ≤
      (∑ i, X i*v i^2)*(∑ i, X i*w i^2) := by
  suffices main : moment P.prob (fun I => slaterPairValue (occupied I) v w) ≤ slaterPairValue X v w by
    rw [slaterPairValue_eq_direct_exchange] at main
    exact main.trans (sub_le_self _ (sq_nonneg _))
  let K := fun i j => (v i*w j - v j*w i)^2/2
  change (∑ I, P.prob I * ∑ i, ∑ j, occupied I i*occupied I j*K i j) ≤ _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum; intro i _
  rw [sum_comm]
  apply sum_le_sum; intro j _
  by_cases h : i=j
  · subst j; simp [K]
  · simp_rw [← mul_assoc,← sum_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [moment,mul_assoc] using P.pair i j h) (by dsimp [K]; positivity)

end ThermalCrystals.CanonicalOccupations
