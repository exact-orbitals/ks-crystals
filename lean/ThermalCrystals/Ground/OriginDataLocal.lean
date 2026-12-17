import ThermalCrystals.Ground.OriginRowsLocal

/-! Complete the exact six-row limit record from one finite scalar extraction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Auxiliary instances for the graph image, the three linear terms,
and the two blocks of lower radial transfers. -/
abbrev Labels (n₀ n₁ : ℕ) := Unit ⊕ Fin 3 ⊕ Fin n₀ ⊕ Fin n₁

variable {n₀ n₁ k : ℕ} {e₀ : Fin n₀ → ℕ} {e₁ : Fin n₁ → ℕ} {Z ζ L : ℝ}

def degree (k : ℕ) (e₀ : Fin n₀ → ℕ) (e₁ : Fin n₁ → ℕ) : Labels n₀ n₁ → ℕ
  | .inl _ => k
  | .inr (.inl _) => k
  | .inr (.inr (.inl j)) => e₀ j
  | .inr (.inr (.inr j)) => e₁ j

/-- Coefficients and remainders from the physical expansion, without any
assumption that an auxiliary row already has a limiting equation. -/
structure HigherModes (k : ℕ) (L : ℝ) where
  n₂ : ℕ
  q₂ : Fin n₂ → ℝ
  h₂ : Fin n₂ → Chart k → ℂ
  q₂_ge : ∀ i, 2 ≤ q₂ i
  h₂_cont : ∀ i, ContinuousOn (h₂ i) (ball 0 L)
  h₂_gain : ∀ i, CentredGain (h₂ i)
  -- row 5
  f₅ : Chart k → ℂ
  ε : ℝ
  ε_nonneg : 0 ≤ ε
  ε_lt : ε < 1/2
  C₅ : ℝ
  f₅_cont : ContinuousOn f₅ (ball 0 L)
  f₅_bound : ∀ z ∈ ball (0 : Chart k) L, ‖f₅ z‖ ≤ C₅ * ‖z.1‖ ^ (4 - ε) ∧
    ‖f₅ z - f₅ (z.1, 0)‖ ≤ C₅ * ‖z.1‖ ^ (4 - ε) * ‖z.2‖ ^ (1/2 : ℝ)

/-- The contracted degree q+1 term has its own six receiver traces. -/
structure TailCoefficients (k : ℕ) (ζ L : ℝ) extends HigherModes k L where
  ψ : Fin 3 → Phys → ℂ
  φ : Fin 3 → Phys → ℂ
  βψ : Fin 3 → Fin 3 → ℂ
  βφ : Fin 3 → Fin 3 → ℂ
  ρψ : Fin 3 → Chart k → ℂ
  ρφ : Fin 3 → Chart k → ℂ
  cuspψ : ∀ i, CuspData ζ (ψ i) (βψ i)
  cuspφ : ∀ a, CuspData ζ (φ a) (βφ a)
  ρψ_cont : ∀ i, ContinuousOn (ρψ i) (ball 0 L)
  ρψ_gain : ∀ i, CentredGain (ρψ i)
  ρφ_cont : ∀ a, ContinuousOn (ρφ a) (ball 0 L)
  ρφ_gain : ∀ a, CentredGain (ρφ a)

structure TailRows (k : ℕ) (ζ L : ℝ) extends TailCoefficients k ζ L where
  /-- The Hessian coefficient includes the Taylor factor one half. -/
  σ : Fin 3 → Fin 3 → Chart k → ℂ
  σ_cont : ∀ b c, ContinuousOn (σ b c) (ball 0 L)
  σ_gain : ∀ b c, CentredGain (σ b c)
  r₃ : Chart k → ℂ
  r₃_cont : ContinuousOn r₃ (ball 0 L)
  C₃ : ℝ
  r₃_bound : ∀ z ∈ ball (0 : Chart k) L, ‖r₃ z‖ ≤ C₃ * ‖z.2‖ ^ 3 * ‖z.1‖ ^ (3/2 : ℝ)

/-- Add the two degree-lowering families with their physical coefficients. -/
structure ReceiverRows (k : ℕ) (e₀ : Fin n₀ → ℕ) (e₁ : Fin n₁ → ℕ) (ζ L : ℝ)
    extends TailRows k ζ L where
  c₀ : Fin n₀ → ℂ
  e₀_le : ∀ i, e₀ i ≤ k
  p₁ : Fin n₁ → Phys → ℂ
  e₁_le : ∀ i, e₁ i ≤ k
  Cp : ℝ
  p₁_cont : ∀ i, Continuous (p₁ i)
  p₁_lip : ∀ i (y : Phys), ‖p₁ i y - p₁ i 0‖ ≤ Cp * ‖y‖

/-- The selected Green function and the graph shift supply all remaining fields. -/
structure Pieces (k : ℕ) (e₀ : Fin n₀ → ℕ) (e₁ : Fin n₁ → ℕ) (ζ L : ℝ)
    extends ReceiverRows k e₀ e₁ ζ L where
  C : ℂ
  w : Phys → ℂ
  Cw : ℝ
  w_cont : Continuous w
  w_bound : ∀ y : Phys, ‖w y‖ ≤ Cw * ‖y‖
  E : Fin 3 → Phys → ℝ
  E₀ : Fin 3 → ℝ
  H : Fin 3 → Fin 3 → ℝ
  Q : Fin 3 → Phys → ℝ
  pair : PairFieldExpansion E E₀ H Q

abbrev Limits (k : ℕ) (e₀ : Fin n₀ → ℕ) (e₁ : Fin n₁ → ℕ) :=
  (t : Labels n₀ n₁) → Chart (degree k e₀ e₁ t) → ℂ

def ReceiverRows.lower (P : ReceiverRows k e₀ e₁ ζ L) (a : Limits k e₀ e₁) (z : Chart k) : ℂ :=
  let a₀ := fun j => a (.inr (.inr (.inl j)))
  let a₁ := fun j => a (.inr (.inr (.inr j)))
  (∑ i : Fin n₀, P.c₀ i * radialTransfer (e₀ i) k (a₀ i) z) +
    (∑ i : Fin n₁, P.p₁ i z.2 * radialTransfer (e₁ i) k (a₁ i) z)

def TailCoefficients.sixth (P : TailCoefficients k ζ L) (Z : ℝ)
    (E : Fin 3 → Phys → ℝ) (z : Chart k) : ℂ :=
  ((-(2*(k:ℝ)+3)⁻¹ * ‖z.1‖ ^ 2 * Real.exp (-(Z/((k:ℝ)+2)) * ‖z.1‖) : ℝ) : ℂ) *
    ((∑ i : Fin 3, (E i z.2 : ℂ) * (P.ψ i z.2 + P.ρψ i z)) + ∑ a : Fin 3, (P.φ a z.2 + P.ρφ a z))

/-- The linear, transfer and cusp terms have the same signs in the
finite displacement limit and the final equation. The first three scalar
arguments insert the graph term, its image and the selected pair increment. -/
def TailRows.assemble (P : TailRows k ζ L) (Z : ℝ)
    (E : Fin 3 → Phys → ℝ) (a : Limits k e₀ e₁) (z : Chart k)
    (graph image increment lower : ℂ) : ℂ :=
  let aE := fun j => a (.inr (.inl j))
  let n₂ := P.n₂
  graph + image +
  -((∑ b : Fin 3, (z.2 b : ℂ) * aE b z) +
      (∑ b : Fin 3, ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * P.σ b c z) +
      increment + P.r₃ z) +
  (lower +
    (∑ i : Fin n₂, (‖z.1‖ ^ P.q₂ i : ℝ) * P.h₂ i z)) +
  P.f₅ z +
  P.sixth Z E z

def TailCoefficients.angular (P : TailCoefficients k ζ L) (Z : ℝ)
    (E : Fin 3 → Phys → ℝ) (z : Chart k) : ℂ :=
  -((∑ i : Fin P.n₂, (‖z.1‖ ^ P.q₂ i : ℝ) * P.h₂ i z) + P.f₅ z +
  P.sixth Z E z)

theorem TailRows.restore_receiver (P : TailRows k ζ L) (Z : ℝ)
    (E : Fin 3 → Phys → ℝ) (a : Limits k e₀ e₁) (z : Chart k) :
    (∑ i, (z.2 i:ℂ)*a (.inr (.inl i)) z) +
      (∑ i, ∑ j, (z.2 i:ℂ)*(z.2 j:ℂ)*P.σ i j z) + P.r₃ z + P.angular Z E z =
      -P.assemble Z E a z 0 0 0 0 := by
  unfold TailCoefficients.angular TailRows.assemble
  dsimp only
  abel

def ReceiverRows.forcing (P : ReceiverRows k e₀ e₁ ζ L) (Z : ℝ)
    (E : Fin 3 → Phys → ℝ) (a : Limits k e₀ e₁) (z : Chart k)
    (graph image increment : ℂ) : ℂ :=
  P.toTailRows.assemble Z E a z graph image increment (P.lower a z)

theorem ReceiverRows.restore_lower (P : ReceiverRows k e₀ e₁ ζ L) (Z : ℝ)
    (E : Fin 3 → Phys → ℝ) (a : Limits k e₀ e₁) (z : Chart k) :
    -P.toTailRows.assemble Z E a z 0 0 0 0 - P.lower a z = -P.forcing Z E a z 0 0 0 := by
  have algebra (x u y v w : ℂ) : -(x + (0 + y) + v + w) - u = -(x + (u + y) + v + w) := by abel
  exact algebra _ _ _ _ _

def Pieces.source (P : Pieces k e₀ e₁ ζ L) (Z : ℝ)
    (aΞ : Chart k → ℂ) (a : Limits k e₀ e₁) (z : Chart k) : ℂ :=
  P.forcing Z P.E a z (P.C * aΞ z) (-a (.inl ()) z) (P.w z.2 * aΞ z)

theorem Pieces.restore_pair (P : Pieces k e₀ e₁ ζ L) (Z : ℝ)
    (aΞ : Chart k → ℂ) (a : Limits k e₀ e₁) (z : Chart k) :
    -P.forcing Z P.E a z 0 0 0 + P.w z.2 * aΞ z =
      P.C * aΞ z - a (.inl ()) z - P.source Z aΞ a z := by
  have algebra (g m w u v x y t : ℂ) :
      -(0 + 0 + -(u + 0 + v) + x + y + t) + w =
        g - m - (g + -m + -(u + w + v) + x + y + t) := by abel
  exact algebra _ _ _ _ _ _ _ _

end ThermalCrystals.Ground.JOrigin
