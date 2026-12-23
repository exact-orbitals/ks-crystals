module

public import ThermalCrystals.Ground.LocalDerivative
public import ThermalCrystals.Ground.LiftDriftSource

/-!
# Weak derivatives on an open set

Let `U ⊆ ℝⁿ` be open. A family `J`, indexed by finite multisets of coordinates, is a *local jet*
on a set `S` of multisets if every `J b` with `b ∈ S` is square integrable on the compact subsets
of `U` and is the weak derivative of `J 0` in `U` with respect to `b`. After multiplication by a
cutoff supported in `U` a local jet becomes a family of `L²` derivatives on the whole space, to
which difference quotients apply.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- `f` is square integrable after multiplication by any cutoff supported in `U`. -/
def LocallyL2 (U : Set (Euclid n)) (f : Euclid n → H) : Prop :=
  ∀ φ : Cutoff n, tsupport (⇑φ) ⊆ U → MemLp (fun z => φ z • f z) 2 volume

/-- The product of a cutoff and a locally square-integrable function, as a column. -/
def cutFunction (φ : Cutoff n) (f : Euclid n → H) : Column n H := jetColumn fun z => φ z • f z

theorem cutFunction_ae {U : Set (Euclid n)} {f : Euclid n → H} (hf : LocallyL2 U f) {φ : Cutoff n}
    (hφ : tsupport (⇑φ) ⊆ U) : ⇑(cutFunction φ f) =ᵐ[volume] fun z => φ z • f z :=
  jetColumn_ae (hf φ hφ)

/-- `g` is the weak derivative in `U` of `f` with respect to the multiset `c` of coordinates. -/
def HasWeakDerivative (U : Set (Euclid n)) (c : Multiset (Fin n)) (f g : Euclid n → H) : Prop :=
  ∀ φ : Cutoff n, tsupport (⇑φ) ⊆ U →
    ∫ z, cutDerivs c φ z • f z = (-1 : ℝ) ^ c.card • ∫ z, φ z • g z

/-- `J b`, for `b ∈ S`, is the weak derivative of `J 0` in `U` with respect to `b`. -/
structure LocalJet (U : Set (Euclid n)) (S : Set (Multiset (Fin n)))
    (J : Multiset (Fin n) → Euclid n → H) : Prop where
  lower : IsLowerSet S
  mem : ∀ b ∈ S, LocallyL2 U (J b)
  weak : ∀ b ∈ S, HasWeakDerivative U b (J 0) (J b)

theorem HasWeakDerivative.cons {U : Set (Euclid n)} {b : Multiset (Fin n)} {i : Fin n}
    {f g k : Euclid n → H} (hg : HasWeakDerivative U b f g) (hk : HasWeakDerivative U {i} g k) :
    HasWeakDerivative U (i ::ₘ b) f k := by
  intro φ hφ
  have one := hk φ hφ
  rw [show ({i} : Multiset (Fin n)) = i ::ₘ 0 from rfl, cutDerivs_cons, cutDerivs_zero] at one
  rw [cutDerivs_cons', hg _ ((tsupport_cutDeriv i φ).trans hφ), one, smul_smul, ← pow_add,
    Multiset.card_cons, Multiset.card_cons, Multiset.card_zero, zero_add]

theorem HasWeakDerivative.step {U : Set (Euclid n)} {b : Multiset (Fin n)} {i : Fin n}
    {f g k : Euclid n → H} (hg : HasWeakDerivative U b f g)
    (hk : HasWeakDerivative U (i ::ₘ b) f k) : HasWeakDerivative U {i} g k := by
  intro φ hφ
  have one := hk φ hφ
  rw [cutDerivs_cons', hg _ ((tsupport_cutDeriv i φ).trans hφ), Multiset.card_cons, pow_succ,
    mul_smul] at one
  rw [show ({i} : Multiset (Fin n)) = i ::ₘ 0 from rfl, cutDerivs_cons, cutDerivs_zero,
    Multiset.card_cons, Multiset.card_zero, zero_add]
  exact smul_right_injective H (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))
    (by simpa only [pow_one] using one)

private theorem integrable_test {f : Euclid n → H} (hf : MemLp f 2 volume) (θ : Cutoff n) :
    Integrable (fun z => θ z • f z) volume :=
  (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport θ.continuous
    θ.hasCompactSupport

theorem hasWeakDerivative_single {U : Set (Euclid n)} {i : Fin n} {f g : Euclid n → H} :
    HasWeakDerivative U {i} f g ↔ ∀ φ : Cutoff n, tsupport (⇑φ) ⊆ U →
      ∫ z, cutDeriv i φ z • f z = -∫ z, φ z • g z := by
  refine forall₂_congr fun φ _ => ?_
  rw [show ({i} : Multiset (Fin n)) = i ::ₘ 0 from rfl, cutDerivs_cons, cutDerivs_zero,
    Multiset.card_cons, Multiset.card_zero, zero_add, pow_one, neg_one_smul]

private theorem integral_cutFunction {U : Set (Euclid n)} {f : Euclid n → H} (hf : LocallyL2 U f)
    {φ : Cutoff n} (hφ : tsupport (⇑φ) ⊆ U) (θ : Cutoff n) :
    ∫ z, θ z • cutFunction φ f z = ∫ z, θ z • φ z • f z :=
  integral_congr_ae ((cutFunction_ae hf hφ).mono fun _ hz => congrArg (_ • ·) hz)

private theorem integral_cutDeriv_mul {i : Fin n} {φ ψ : Cutoff n} {f : Euclid n → H}
    (h₁ : MemLp (fun z => φ z • f z) 2 volume)
    (h₂ : MemLp (fun z => cutDeriv i φ z • f z) 2 volume) :
    ∫ z, cutDeriv i (Cutoff.mul ψ φ) z • f z =
      (∫ z, cutDeriv i ψ z • φ z • f z) + ∫ z, ψ z • cutDeriv i φ z • f z := by
  rw [← integral_add (integrable_test h₁ _) (integrable_test h₂ _)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change cutDeriv i (Cutoff.mul ψ φ) z • f z = _
  rw [cutDeriv_mul, add_smul, mul_smul, mul_smul]

/-- A weak derivative of a locally square-integrable function gives an `L²` derivative after
multiplication by a cutoff. -/
theorem HasWeakDerivative.cut {U : Set (Euclid n)} {i : Fin n} {f g : Euclid n → H}
    (hf : LocallyL2 U f) (hg : LocallyL2 U g) (weak : HasWeakDerivative U {i} f g)
    {φ : Cutoff n} (hφ : tsupport (⇑φ) ⊆ U) :
    HasCoordinateDerivative i (cutFunction φ f)
      (cutFunction (cutDeriv i φ) f + cutFunction φ g) := by
  refine .of_weak fun ψ => ?_
  have hd := (tsupport_cutDeriv i φ).trans hφ
  have one := hasWeakDerivative_single.mp weak (Cutoff.mul ψ φ)
    ((Cutoff.tsupport_mul_right ψ φ).trans hφ)
  have right : ∫ z, Cutoff.mul ψ φ z • g z = ∫ z, ψ z • φ z • g z :=
    integral_congr_ae (.of_forall fun z => mul_smul _ _ _)
  rw [integral_cutDeriv_mul (hf φ hφ) (hf _ hd), right] at one
  have split : ∫ z, ψ z • (cutFunction (cutDeriv i φ) f + cutFunction φ g : Column n H) z =
      (∫ z, ψ z • cutFunction (cutDeriv i φ) f z) + ∫ z, ψ z • cutFunction φ g z := by
    rw [← integral_add (integrable_test (Lp.memLp (cutFunction (cutDeriv i φ) f)) ψ)
      (integrable_test (Lp.memLp (cutFunction φ g)) ψ)]
    refine integral_congr_ae ((Lp.coeFn_add (cutFunction (cutDeriv i φ) f)
      (cutFunction φ g)).mono fun z hz => ?_)
    exact (congrArg (ψ z • ·) hz).trans (smul_add _ _ _)
  rw [split, integral_cutFunction hf hφ, integral_cutFunction hf hd, integral_cutFunction hg hφ,
    eq_neg_iff_add_eq_zero, ← add_assoc, one, neg_add_cancel]

namespace LocalJet

variable {U : Set (Euclid n)} {S : Set (Multiset (Fin n))} {J : Multiset (Fin n) → Euclid n → H}

theorem step (jet : LocalJet U S J) {i : Fin n} {b : Multiset (Fin n)} (h : i ::ₘ b ∈ S) :
    HasWeakDerivative U {i} (J b) (J (i ::ₘ b)) :=
  (jet.weak b (jet.lower (Multiset.le_cons_self b i) h)).step (jet.weak _ h)

/-- The Leibniz family of the product of a cutoff and a local jet. -/
def cutFamily (φ : Cutoff n) (J : Multiset (Fin n) → Euclid n → H) (b : Multiset (Fin n)) :
    Column n H :=
  (b.antidiagonal.map fun p => cutFunction (cutDerivs p.1 φ) (J p.2)).sum

theorem hasDerivativesBelow_cutFamily (jet : LocalJet U S J) {φ : Cutoff n}
    (hφ : tsupport (⇑φ) ⊆ U) {a : Multiset (Fin n)} (ha : a ∈ S) :
    HasDerivativesBelow a (cutFunction φ (J 0)) (cutFamily φ J) := by
  refine ⟨by simp [cutFamily], fun i b hb => ?_⟩
  have rule : ∀ p ∈ b.antidiagonal, HasCoordinateDerivative i (cutFunction (cutDerivs p.1 φ)
      (J p.2))
      (cutFunction (cutDerivs p.1 φ) (J (i ::ₘ p.2)) +
        cutFunction (cutDerivs (i ::ₘ p.1) φ) (J p.2)) := by
    intro p hp
    have le : p.2 ≤ b := Multiset.mem_antidiagonal.mp hp ▸ Multiset.le_add_left _ _
    have inS := jet.lower ((Multiset.cons_le_cons i le).trans hb) ha
    rw [add_comm, cutDerivs_cons]
    exact HasWeakDerivative.cut (jet.mem _ (jet.lower (Multiset.le_cons_self _ i) inS))
      (jet.mem _ inS) (jet.step inS) ((tsupport_cutDerivs _ φ).trans hφ)
  have total : cutFamily φ J (i ::ₘ b) = (b.antidiagonal.map fun p =>
      cutFunction (cutDerivs p.1 φ) (J (i ::ₘ p.2)) +
        cutFunction (cutDerivs (i ::ₘ p.1) φ) (J p.2)).sum := by
    simp only [cutFamily, Multiset.antidiagonal_cons, Multiset.map_add, Multiset.map_map,
      Multiset.sum_add, Multiset.sum_map_add]
    rfl
  rw [total, cutFamily]
  generalize b.antidiagonal = s at rule
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, HasCoordinateDerivative, map_zero]
    exact tendsto_const_nhds
  | cons p s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (rule p (Multiset.mem_cons_self p s)).add
      (ih fun q hq => rule q (Multiset.mem_cons_of_mem hq))

end LocalJet

end ThermalCrystals.Ground.LiftRegularity
