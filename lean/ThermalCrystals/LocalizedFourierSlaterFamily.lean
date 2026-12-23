module

public import ThermalCrystals.LocalWindowTrialDensity
public import ThermalCrystals.LocalCanonicalSlaterPairs
public import ThermalCrystals.SignedSlaterMarginals

/-! Orthonormal orbitals and occupation probabilities for the electrons spread over balls of
radius `aᵢ`. They have the prescribed density, an exchange energy bounded below, and they arise
from the spread orbitals by one rotation. -/

@[expose] public noncomputable section
open MeasureTheory Finset Matrix
namespace ThermalCrystals.Crowding
open CanonicalOccupations

/-- The orbitals `rows` are the family `raw` rotated by an orthogonal matrix and divided by the
square roots of the eigenvalues `sⱼ`. The law `p` on sets of `q` orbitals occupies orbital `j`
with probability `sⱼ`. -/
def GramMaskRotation {d : ℕ} (q : ℕ) (raw rows : Fin d → Cell → ℝ)
    (p : Finset (Fin d) → ℝ) : Prop :=
  ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ) (P : PauliLaw s q),
    Q*Qᵀ=1 ∧ (∀ I, P.prob I=p I) ∧
    ∀ j θ, rows j θ=(Real.sqrt (s j))⁻¹ * ∑ i, Q i j * raw i θ

/-- The orbitals `rows` with occupation probabilities `p` have density `ρ` and the pair density of
a mixture of Slater determinants, satisfy the exchange estimate with error `cost`, and arise from
the orbitals `raw` by a rotation that diagonalizes their Gram matrix. -/
structure SignedWindowRotation {n d : ℕ} (S : Lattice) (G : Cell → ℝ) (cost : ℝ)
    (raw rows : Fin d → Cell → ℝ) (p : Finset (Fin d) → ℝ) (ρ : Cell → ℝ) : Prop where
  marginals : SlaterMarginals (N:=n) S rows p ρ
  signed : SignedSlaterMarginals (n:=n) S G cost rows p ρ
  rotation : GramMaskRotation (n+2) raw rows p

/-- For electrons at the points `yᵢ` spread over balls of radius `aᵢ`, such orbitals and
probabilities exist, depend measurably on the data, and have error at most `C / ℓ` with `C`
independent of the supercell. -/
theorem localized_fourier_slater_family (Λ : Lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] {u : Phys → ℝ}, UnitBump u →
      ∀ {U : ℝ}, (∀ z, |u z| ≤ U) → ∀ {N l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (a : X → Fin (N+2) → ℝ) (y : X → Fin (N+2) → Phys),
      (∀ i, Measurable (fun t => a t i)) → (∀ i, Measurable (fun t => y t i)) →
      (∀ t i, 0 < a t i) →
      (∀ t i, a t i ≤ greenInjectivityRadius (Λ.supercell l hl)) →
      let S := Λ.supercell l hl
      let alloc := fun t => bumpModeCount (max 1 (64*U^2)) (fun i => (a t i)^(-(6/5):ℝ))
      let ρ := fun t θ => ∑ i, periodizedSmear S (fun x => (bumpRoot u (a t i) (y t i) x)^2) θ
      ∃ (p : (m : Fin (N+2) → ℕ) → Finset (WindowRowIndex m) → X → ℝ)
        (f : (m : Fin (N+2) → ℕ) → WindowRowIndex m → X → Cell → ℝ),
        (∀ m I, Measurable (p m I)) ∧ (∀ m j, Measurable (Function.uncurry (f m j))) ∧
        (∀ t m, alloc t ≠ m → (∀ I, p m I t=0) ∧ ∀ j θ, f m j t θ=0) ∧
        ∀ t, SignedWindowRotation (n:=N) S G (C/(l:ℝ))
          (blockColumn (alloc t) S u (a t) (y t))
          (fun j => f (alloc t) j t) (fun I => p (alloc t) I t) (ρ t) := by
  obtain ⟨C,hC,floor⟩ := green_trial_pair_floor Λ
  refine ⟨C,hC,?_⟩
  intro X _ u hu U bound N l hl G green a y ma my h small S alloc ρ
  obtain ⟨p,f,mp,mf,out,spec⟩ := measurable_slater_family hu bound S a y ma my h small
  refine ⟨p,f,mp,mf,out,?_⟩
  intro t
  let m := alloc t
  let rows := fun j => f m j t
  obtain ⟨Q,s,P,law,_,orth,diag,fr,cont,sm⟩ := spec t
  let w := fun j t' => blockColumn m S u (a t') (y t') j
  have mask (I : Finset (WindowRowIndex m)) (pos : 0<P.prob I) : I.card=N+2 ∧ ∀ i j : I,
      (∫ θ, rows i θ*rows j θ ∂cellMeasure S) = if i=j then 1 else 0 := sm I (by rwa [← law])
  have lp j : MemLp (rows j) 2 (cellMeasure S) := (cont j).memLp_of_hasCompactSupport (.of_compactSpace _)
  have cap j : 0 ≤ s j := by
    rw [← P.mean j]
    exact sum_nonneg fun I _ => mul_nonneg (P.nonneg I) (by simp [occupied]; split <;> norm_num)
  have density x : (∑ j, s j*(rows j x)^2) = ρ t x := by
    change (∑ j, s j*(f m j t x)^2) = _
    calc
      _ = ∑ j, s j * (normalizedWindowRow w (fun _ => Q) (fun _ => s) j t x)^2 :=
        sum_congr rfl fun j _ => congrArg (fun g : Cell → ℝ => s j * (g x)^2) (fr j)
      _ = _ := by
        exact (normalized_window_density S w t (fun i => blockColumn_continuous hu S m (a t) (h t) (y t) i)
      Q s orth diag cap x).trans (blockColumn_sum_squares hu S m
      (bump_mode_allocation (max 1 (64*U^2)) (le_max_left _ _) (fun i => (a t i)^(-(6/5):ℝ))
        (fun i => Real.rpow_pos_of_pos (h t i) _)).1 (a t) (h t) (small t) (y t) x)
  have marg : SlaterMarginals (N:=N) S rows (fun I => p m I t) (ρ t) := by
    refine ⟨s,P,law,cont,mask,fun x => (P.determinant_density_on_masks (cellMeasure S) rows lp
      (fun I hi => (mask I hi).2) x).trans (density x),?_⟩
    intro x y
    simpa only [density] using P.determinant_pair_bound_on_masks (cellMeasure S) rows lp
      (fun I hi => (mask I hi).2) x y
  have hd := tagged_bump_density_data hu S (a t) (h t) (small t) (y t)
  refine ⟨marg,⟨marg,marg.green_pair_energy S hd.1 (by simpa using hd.2) green _ (floor l hl green)⟩,
    Q,s,P,orth,law,?_⟩
  intro j θ
  exact congrFun (fr j) θ

end ThermalCrystals.Crowding
