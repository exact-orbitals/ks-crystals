module

public import ThermalCrystals.Ground.TwoHoleLiftForms
public import ThermalCrystals.Ground.TagIncrementSystem

/-! The lifted modes have mixed Sobolev bounds, distributional equations on slices and through both
axes, and bounds on the high angular degrees. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace Topology
namespace ThermalCrystals.Ground
open Interacting Transport

/-- The Laplacian of a real function in Cartesian coordinates. -/
def coordinateLaplacian {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ∑ i, iteratedFDeriv ℝ 2 φ x fun _ => EuclideanSpace.single i 1

section Trace

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The derivatives of a mixed jet at every `X`: the value of `D^u D^v` is read from its trace,
which is continuous in `X` with values in `L²_y`. -/
def traceJet
    (J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K)
    (u : List (Fin n)) (v : List (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : K :=
  mixedTrace (fun w => J (w ++ u)) v z.1 z.2

/-- `½ Δ_X U - μ ∂_|X| U + ½ μ² U + g` at every `X`, for the lifted mode `U` and its source `g`. At
`X = 0` the term with `∂_|X|` is zero. -/
def traceForcing (μ : ℝ)
    (mode source : List (Fin n) → List (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : K :=
  (1 / 2 : ℝ) • ∑ j, traceJet mode [j, j] [] z - μ • ∑ j, (z.1 j / ‖z.1‖) • traceJet mode [j] [] z +
    (μ ^ 2 / 2) • traceJet mode [] [] z + traceJet source [] [] z

end Trace

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- The form space of the spectators outside two holes of width `w` about the tags `c` and `R`. Its
inner product is the form at both tags plus the shift `C'`. -/
abbrev TagForm (hn : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
    (c R : Phys) (w C' : ℝ) :=
  Γ.NormingExteriorForm (Nat.sub_add_cancel hn).symm g (reducePosition (Λ.supercell l hl) c)
    (reducePosition (Λ.supercell l hl) R) (w / (l : ℝ)) C'

variable (hn : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
  (c R : Phys) {w C' : ℝ} (Q : Γ.TagForm hn g c R w C')
  (T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))

/-- Jets of the masked lifted mode `T U_d` and of its masked source `T g_d` near both tags. The jets
live on the whole space and agree with the mode and the source on a product of balls. -/
structure LiftedModeJets (d : ℕ) (a : Fin (2 * d + 1)) (r C : ℝ)
    (mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → Q.Carrier) :
    Prop where
  mode_jet : IsMixedSobolevJet (d + 4) 2 mode
  mode_bound : mixedJetNormSq mode (d + 4) 2 ≤ C ^ 2
  mode_jet_three : IsMixedSobolevJet (d + 3) 3 mode
  mode_bound_three : mixedJetNormSq mode (d + 3) 3 ≤ C ^ 2
  form_jet : IsMixedSobolevJet (d + 3) 2 form
  form_bound : mixedJetNormSq form (d + 3) 2 ≤ C ^ 2
  evaluation : ∀ u v, u.length ≤ d + 3 → v.length ≤ 2 →
    (fun z => Q.evaluation (form u v z)) =ᵐ[volume] mode u v
  source_jet : IsMixedSobolevJet (d + 2) 2 source
  source_bound : mixedJetNormSq source (d + 2) 2 ≤ C ^ 2
  mode_radial : ∃ p : ℝ × Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2),
    mode [] [] =ᵐ[volume] fun z => p (‖z.1‖, z.2)
  source_radial : ∃ p : ℝ × Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2),
    source [] [] =ᵐ[volume] fun z => p (‖z.1‖, z.2)
  mode_eq : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 r →
    mode [] [] z = T (Γ.twoHoleLiftedMode hn c R (centreCharge M c) (centreCharge M R) d a z)
  source_eq : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
    z.1 ∈ ball 0 r → z.2 ∈ ball 0 r →
    source [] [] z =
      T (Γ.twoHoleLiftedSource hn g c R (centreCharge M c) (centreCharge M R) w d a z)

/-- The equation of `V(X, y) = e^(-ζ‖y‖) (T U_d)(X, y)` for every `X` near the first tag, tested
against the form vectors that the mask `T` fixes:
`(-½Δ_y - ζ/‖y‖) ⟨Θ, V⟩ + A(0, y)[Θ, V] = ⟨Θ, G⟩` in `y` near the second tag, where
`G = e^(-ζ‖y‖) (½Δ_X (T U_d) - κ_d ∂_|X| (T U_d) + ½κ_d² T U_d + T g_d)`. At `X = 0` the right side
`G` is bounded in `H²_y(K)`. -/
def AxisEquation (d : ℕ) (r C : ℝ)
    (mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) : Prop :=
  let V := fun z : MixedSobolev.PartialWaveSpace d × Phys =>
    Real.exp (-centreCharge M R * ‖z.2‖) • traceJet mode [] [] z
  let G := fun z : MixedSobolev.PartialWaveSpace d × Phys =>
    Real.exp (-centreCharge M R * ‖z.2‖) •
      traceForcing (twoHoleKappa (centreCharge M c) d) mode source z
  (∃ J : List (Fin 3) → Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2),
    IsHilbertSobolevJetOn (ball (0 : Phys) r) 2 J ∧ (∀ y ∈ ball (0 : Phys) r, J [] y = G (0, y)) ∧
      localJetNormSq (ball (0 : Phys) r) J 2 ≤ C ^ 2) ∧
  ∀ Θ : Q.Carrier, T (Q.evaluation Θ) = Q.evaluation Θ → ∀ X ∈ ball (0 : MixedSobolev.PartialWaveSpace d) r,
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
      ∫ y, (-(1 / 2 : ℝ) * coordinateLaplacian φ y - centreCharge M R / ‖y‖ * φ y) •
        inner ℂ (Q.evaluation Θ) (V (X, y)) =
      ∫ y, φ y • (inner ℂ (Q.evaluation Θ) (G (X, y)) -
        Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g (reducePosition (Λ.supercell l hl) c)
          (reducePosition (Λ.supercell l hl) R) (centreCharge M c) (centreCharge M R) 0 y
          (Q.evaluation Θ) (V (X, y)))

/-- The equation of the ungauged lifted mode `a_d` through both axes, tested against the form
vectors that the mask `T` fixes:
`(-½(Δ_X + Δ_y) - Z/‖X‖ - ζ/‖y‖) ⟨Θ, a_d⟩ = -A(0, y)[Θ, T a_d] + e^(-κ_d‖X‖ - ζ‖y‖) ⟨Θ, g_d⟩`
as distributions near the origin. -/
def ChartEquation (d : ℕ) (a : Fin (2 * d + 1)) (r : ℝ) : Prop :=
  let A := fun z : MixedSobolev.PartialWaveSpace d × Phys => Γ.twoHoleHarmonicCoeff hn c R d a ‖z.1‖ z.2
  ∀ Θ : Q.Carrier, T (Q.evaluation Θ) = Q.evaluation Θ →
  ∀ φ : MixedSobolev.PartialWaveSpace d × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball 0 r ×ˢ ball 0 r →
    ∫ z, (-(1 / 2 : ℝ) * (coordinateLaplacian (fun X => φ (X, z.2)) z.1 +
          coordinateLaplacian (fun y => φ (z.1, y)) z.2) -
        (centreCharge M c / ‖z.1‖ + centreCharge M R / ‖z.2‖) * φ z) •
      inner ℂ (Q.evaluation Θ) (A z) =
    ∫ z, φ z • (Real.exp (-twoHoleKappa (centreCharge M c) d * ‖z.1‖ - centreCharge M R * ‖z.2‖) •
          inner ℂ (Q.evaluation Θ)
            (Γ.twoHoleLiftedSource hn g c R (centreCharge M c) (centreCharge M R) w d a z) -
      Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g (reducePosition (Λ.supercell l hl) c)
        (reducePosition (Λ.supercell l hl) R) (centreCharge M c) (centreCharge M R) 0 z.2
        (Q.evaluation Θ) (T (A z)))

/-- The part of the masked column of degree at least `k` in the first tag is at most `C ‖x‖ ^ k` in
`H²_y(K)`, for almost every `x` near the first tag. -/
def HighDegreeBound (k : ℕ) (r C : ℝ) : Prop :=
  ∃ J : Phys → List (Fin 3) → Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2),
    ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 r →
      IsHilbertSobolevJetOn (ball (0 : Phys) r) 2 (J x) ∧
      (∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r →
        J x [] y = T (Γ.twoHoleAngularTail hn c R k (x, y))) ∧
      localJetNormSq (ball (0 : Phys) r) (J x) 2 ≤ (C * ‖x‖ ^ k) ^ 2

end GroundCell

end ThermalCrystals.Ground
