import ThermalCrystals.Ground.G1ReceiverRayRowStatements

/-! # Bounds and measurability for the normalized receiver symbols -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology Nat

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

/-- The fixed field and mask normalize the scalar bounds and preserve
bounded-symbol measurability. The regular summand only occurs at order zero. -/
def g1_normalizedReceiverRayRow_bound_statement : Prop :=
  ∀ (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ} (_hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o δ : ℝ) (i m : ℕ)
    (r : ℝ) (u : Phys) (w : List Phys) (y : Phys)
    {C D : ℝ} (_hC : 0 ≤ C) (_hD : 0 ≤ D),
    let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) n
    let F := E.twoHoleFieldSymbol η c R Z ζ o
    let q (p : ColumnIndex' n) :=
      let h (s : ℝ) := twoHoleOneTagIncrement M l hl g (cellPoint S c) (s • u) p.2.2.2
      h r - g1RayTaylor m h r
    (w = [] → Measurable (A.indicator q)) →
    (w = [] → ∀ p ∈ A, |q p| ≤ C * F p) →
    |g1PairReceiverRemainderWord ((Λ.supercell l hl).lift g.value) m r (-u) w (R-c+y)| ≤ D →
    let b := E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m r u w y
    BddSymbol b ∧ ∀ p, |b p| ≤ (if w = [] then C else 0) + D

/-- The sharp normalized rows retain the Taylor vanishing order through
the requested log-radius derivatives and both receiver derivatives. -/
def g1_normalizedReceiverRayRow_log_bound_statement : Prop :=
  ∀ (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    (c R : Phys) (Z ζ o δ : ℝ) (i m N : ℕ) (u y : Phys)
    (_hu : ‖u‖ ≤ 1) (k : ℕ) (v : Fin k → Phys) (_hv : ∀ i, ‖v i‖ ≤ 1)
    {V : Set Phys} (_hV : IsOpen V) (_hL : ContDiffOn ℝ ∞ ((Λ.supercell l hl).lift g.value) V)
    {R₀ T C A₀ : ℝ} (_hR : 0 < R₀) (_hR₁ : R₀ ≤ 1) (_hRT : R₀ < T)
    (_hC : 0 ≤ C) (_hA : 0 ≤ A₀)
    (_hchart : ∀ t ∈ ball (0 : ℝ) T, R - c + y - t • u ∈ V)
    (_hbound : ∀ d, 1 ≤ d → d ≤ k + max 1 (max m N) →
      ∀ t ∈ Icc (0 : ℝ) R₀,
        ‖iteratedFDeriv ℝ d ((Λ.supercell l hl).lift g.value) (R - c + y - t • u)‖ ≤ C)
    (p : ColumnIndex' n) (j : ℕ) (_hj : j ≤ N) (r : ℝ) (_hr : r ∈ Ioc (0 : ℝ) R₀),
    let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) n
    let F := E.twoHoleFieldSymbol η c R Z ζ o
    let f (s : ℝ) := twoHoleOneTagIncrement M l hl g (cellPoint S c) (s • u) p.2.2.2
    let Q (s : ℝ) := f (Real.exp s) - g1RayTaylor m f (Real.exp s)
    (k = 0 → p ∈ A → ContDiffAt ℝ ∞ Q (Real.log r)) →
    (k = 0 → p ∈ A → |iteratedDeriv j Q (Real.log r)| ≤ (A₀ * r^m) * F p) →
    |iteratedDeriv j (fun s => E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m
        (Real.exp s) u (List.ofFn v) y p) (Real.log r)| ≤
      ((if k = 0 then A₀ else 0) + ((N : ℝ) + 1)^j * (((m : ℝ) + 1) * C)) * r ^ m

end ThermalCrystals.Ground.GroundCell
