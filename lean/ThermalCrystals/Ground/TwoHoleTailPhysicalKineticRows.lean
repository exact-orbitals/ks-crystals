import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedTailDilation
import ThermalCrystals.Ground.TwoHoleJointRepresentative

/-! All thirteen kinetic columns of one physical angular tail. The
word [j,i] differentiates first in direction i, then in direction j.
The same gate and common x core work at all three orders. -/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open private projected_first_limit tail_dilation_of_weak from ThermalCrystals.Ground.TwoHoleTailPhysicalPairedTailDilation

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

section columns

variable {F A : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]

def physicalKineticWord (G : AngularChartDomain F A H 3)
    (J B : H →L[ℂ] H) (k : ℕ) (U : Lp F 2 μ) (V : Fin 3 → Lp F 2 μ) :
    List (Fin 3) → Lp H 2 μ
  | [] => J.compLp (angularTail k (G.kinetic.compLp U))
  | [i] => J.compLp (angularTail k ((G.dy i).compLp U))
  | [j, i] => J.compLp (angularTail k (B.compLp ((G.dy j).compLp (V i))))
  | _ => 0

abbrev PhysicalKineticRows (G : AngularChartDomain F A H 3)
    {top : ℕ} {b t : ℝ} (p₀ : PhysicalPairScales top b t) : Prop :=
  ∀ {Ncol j₀ m₀ : ℕ} {ε E₁ C : ℝ} (Cr : ConormalChartColumns G.kinetic Ncol),
  1 ≤ j₀ → j₀ < Ncol →
  ∀ (J : ℕ → G.Mask) (B : H →L[ℂ] H) {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ),
  (∀ w : List ConormalGenerator, w.length ≤ j₀ → ∀ i : Fin 3,
    PhysicalPairedSections G J p₀.χ B (Cr.column w) i mη p₀.step m₀ ε E₁ C) →
  ∀ V V' : Fin 3 → Lp F 2 μ,
  (∀ i, ∀ᵐ x ∂μ, (G.kinetic.compLp (V i)) x =
    p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (Cr.column [])) x)) →
  (∀ i, ∀ᵐ x ∂μ, (G.kinetic.compLp (V' i)) x =
    p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (Cr.column [.dilation])) x)) →
  ∀ (k : ℕ) (R : ℝ), R ≤ t/(2*((top:ℝ)+2)) → ∀ w : List (Fin 3), w.length ≤ 2 →
    ConormalGenerator.dilation.WeakDerivativeOn (ball (0:Phys) R \ {0})
      (physicalKineticWord G (J 0).value B k (Cr.column []) V w)
      (physicalKineticWord G (J 0).value B k (Cr.column [.dilation]) V' w)

private theorem kinetic_rows_of_weak [TopologicalSpace.SeparableSpace K]
    (G : AngularChartDomain F A H 3) {top : ℕ} {b t : ℝ} (p₀ : PhysicalPairScales top b t)
    (weak : ∀ (i : Fin 3) (u : Lp F 2 μ), WeakTo
      (fun m => (yQuot i (p₀.step m)).compLp (G.kinetic.compLp u)) ((G.dy i).compLp u)) :
    PhysicalKineticRows G p₀ := by
  intro Ncol j₀ m₀ ε E₁ C Cr one room J B η mη paid V V' read read' k R small w hw
  let Ω := ball (0:Phys) (t/(2*((top:ℝ)+2)))
  have pos : 0 < Ncol := lt_of_le_of_lt (Nat.zero_le _) room
  have root := physical_root_tail_dilation Cr pos k Ω
  suffices row : ConormalGenerator.dilation.WeakDerivativeOn Ω
      (physicalKineticWord G (J 0).value B k (Cr.column []) V w)
      (physicalKineticWord G (J 0).value B k (Cr.column [.dilation]) V' w) by
    intro φ sm cp inside
    exact row φ sm cp (fun x hx => ball_subset_ball small (inside hx).1)
  cases w with
  | nil => exact physical_successor_comp (J 0).value root
  | cons j u =>
    cases u with
    | nil =>
      exact physical_successor_comp (J 0).value (projected_first_limit k Ω _ _ _ _
        (fun m => yQuot j (p₀.step m)) root (weak j (Cr.column [])) (weak j (Cr.column [.dilation])))
    | cons i v =>
      cases v with
      | nil =>
        exact tail_dilation_of_weak G p₀ i (weak i) (j₀ := j₀) (m₀ := m₀)
          (ε := ε) (E₁ := E₁) (C := C) Cr one room J B mη (fun a ha => paid a ha i)
          (V i) (V' i) (read i) (read' i) j k
      | cons _ _ => simp only [List.length_cons] at hw; omega

end columns

theorem physical_kinetic_rows [TopologicalSpace.SeparableSpace K]
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
    {top : ℕ} {b t : ℝ} (p₀ : PhysicalPairScales top b t) :
    PhysicalKineticRows (ipF := physicalGraphIP E mY) (supportedChart E inj mY) p₀ := by
  letI : TopologicalSpace.SeparableSpace ↥(supported Q mY) :=
    separable_of_embedding (embed E mY) (embed_injective E inj mY)
  intro Ncol j₀ m₀ ε E₁ C
  exact kinetic_rows_of_weak (ipF := physicalGraphIP E mY) (supportedChart E inj mY) p₀
    (fun i u => chart_yQuot_weakTo_full (embed_injective E inj mY) u i p₀.step p₀.nz p₀.unit p₀.lim)

/-- Apply to the empty x-word. The exceptional set works for all
thirteen slots at once. Both radii can be reduced after selection. -/
theorem physical_kinetic_joint [TopologicalSpace.SeparableSpace K]
    (u : List (Fin 3) → Lp H 2 μ) :
    ∃ f : List (Fin 3) → Phys × Phys → K,
      (∀ w, MemLp (f w) 2 (volume : Measure (Phys × Phys))) ∧
      ∀ R s : ℝ, ∀ᵐ x ∂(volume : Measure Phys).restrict (ball (0:Phys) R), ∀ w : List (Fin 3),
        (fun y => u w x y) =ᵐ[(volume : Measure Phys).restrict (ball (0:Phys) s)] (fun y => f w (x,y)) := by
  choose f sm mem read using fun w => jointRepresentative_uncurry_holds K (u w)
  refine ⟨f, mem, ?_⟩
  intro R s
  have allRows : ∀ᵐ x ∂(volume : Measure Phys).restrict (ball (0:Phys) R),
      ∀ w, ⇑(u w x) =ᵐ[μ] fun y => f w (x,y) := ae_restrict_of_ae (ae_all_iff.mpr read)
  filter_upwards [allRows] with x hx w
  exact ae_restrict_of_ae (hx w)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
