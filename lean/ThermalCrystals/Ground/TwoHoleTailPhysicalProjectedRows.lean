import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedAxis
import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticRows

/-! All projected conormal edges on a single selected chart. A word
[j,i] means first i, then j. Each edge uses the same localized
graphs as its two endpoint rows, with the entire y fibre retained. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

section rows

variable {F A : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]

/-- The last three binders and their length hypotheses give the
row premise of projected_rows_word_chain at a fixed k and radius. -/
abbrev PhysicalProjectedRows (G : AngularChartDomain F A H 3)
    {top : ℕ} {b t : ℝ} (p₀ : PhysicalPairScales top b t) : Prop :=
  ∀ {Ncol j₀ m₀ : ℕ} {ε E₁ C : ℝ} (Cr : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol →
  ∀ (J : ℕ → G.Mask) (B : H →L[ℂ] H) {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ),
  (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i : Fin 3,
    PhysicalPairedSections G J p₀.χ B (Cr.column σ) i mη p₀.step m₀ ε E₁ C) →
  ∀ Z : List ConormalGenerator → Fin 3 → Lp F 2 μ,
  (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i : Fin 3, ∀ᵐ x ∂μ,
    (G.kinetic.compLp (Z σ i)) x = p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (Cr.column σ)) x)) →
  ∀ (k : ℕ) (R : ℝ), R ≤ t/(2*((top:ℝ)+2)) →
    ∀ (σ : List ConormalGenerator) (X : ConormalGenerator) (w : List (Fin 3)),
      σ.length < j₀ → w.length ≤ 2 →
      X.WeakDerivativeOn (ball (0:Phys) R \ {0})
        (physicalKineticWord G (J 0).value B k (Cr.column σ) (Z σ) w)
        (physicalKineticWord G (J 0).value B k (Cr.column (X :: σ)) (Z (X :: σ)) w)

theorem physical_projected_rows_of_weak [TopologicalSpace.SeparableSpace K]
    (G : AngularChartDomain F A H 3) {top : ℕ} {b t : ℝ} (p₀ : PhysicalPairScales top b t)
    (weak : ∀ (i : Fin 3) (u : Lp F 2 μ), WeakTo
      (fun m => (yQuot i (p₀.step m)).compLp (G.kinetic.compLp u)) ((G.dy i).compLp u)) :
    PhysicalProjectedRows G p₀ := by
  intro Ncol j₀ m₀ ε E₁ C Cr room J B η mη paid Z read k R small σ X w hσ hw
  let Ω := ball (0:Phys) (t/(2*((top:ℝ)+2)))
  have legal : (X :: σ).length ≤ j₀ := Nat.succ_le_of_lt hσ
  have root := physical_tail_successor Cr σ (hσ.trans room) X k Ω
  have first (i : Fin 3) : X.WeakDerivativeOn Ω
      (angularTail k ((G.dy i).compLp (Cr.column σ)))
      (angularTail k ((G.dy i).compLp (Cr.column (X :: σ)))) :=
    physical_tail_first_successor (k := k) (fun m => yQuot i (p₀.step m)) root
      (weak i (Cr.column σ)) (weak i (Cr.column (X :: σ)))
  suffices row : X.WeakDerivativeOn Ω
      (physicalKineticWord G (J 0).value B k (Cr.column σ) (Z σ) w)
      (physicalKineticWord G (J 0).value B k (Cr.column (X :: σ)) (Z (X :: σ)) w) by
    intro φ sm cp inside
    exact row φ sm cp (fun x hx => ball_subset_ball small (inside hx).1)
  cases w with
  | nil => exact physical_successor_comp (J 0).value root
  | cons j u =>
    cases u with
    | nil => exact physical_successor_comp (J 0).value (first j)
    | cons i v =>
      cases v with
      | nil =>
        exact physical_tail_second_successor (k := k) G p₀ J B mη i j
          (Cr.column σ) (Cr.column (X :: σ)) (Z σ i) (Z (X :: σ) i)
          (paid σ hσ.le i) (paid (X :: σ) legal i)
          (read σ hσ.le i) (read (X :: σ) legal i) (first i)
      | cons _ _ => simp only [List.length_cons] at hw; omega

end rows

theorem physical_projected_rows [TopologicalSpace.SeparableSpace K]
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
    {top : ℕ} {b t : ℝ} (p₀ : PhysicalPairScales top b t) :
    PhysicalProjectedRows (ipF := physicalGraphIP E mY) (supportedChart E inj mY) p₀ := by
  letI : TopologicalSpace.SeparableSpace ↥(supported Q mY) :=
    separable_of_embedding (embed E mY) (embed_injective E inj mY)
  intro Ncol j₀ m₀ ε E₁ C
  exact physical_projected_rows_of_weak (ipF := physicalGraphIP E mY) (supportedChart E inj mY) p₀
    (fun i u => chart_yQuot_weakTo_full (embed_injective E inj mY) u i p₀.step p₀.nz p₀.unit p₀.lim)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
