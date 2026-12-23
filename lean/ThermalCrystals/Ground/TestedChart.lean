module

public import ThermalCrystals.Ground.LowerAxis
public import ThermalCrystals.Ground.ModeLimits
public import ThermalCrystals.Ground.RetainedChart

/-! # A chart of modes with its tests, before the limit

`TestedChart U` has the modes, the tests and the uniform bounds of `RetainedChart U` for every cell
of a sequence, and says that the traces of low degree tend to zero. The pairings of the modes with
the tests converge on a subsequence (`TestedChart.exists_limits`). -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff InnerProductSpace

namespace ThermalCrystals.Ground
open Interacting Transport GroundCell

attribute [local instance] InnerProductSpace.complexToReal

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
  {hn : 2 ≤ M.q * l ^ 3} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {c R : Phys} {w C' : ℝ} {Q : Γ.TagForm hn g c R w C'}
  {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} {d : ℕ} {a : Fin (2 * d + 1)} {r C : ℝ}
  {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys →
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
  {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → Q.Carrier}

private theorem flip_preserving : MeasurePreserving
    (fun z : MixedSobolev.PartialWaveSpace d × Phys => (-z.1, z.2)) volume volume :=
  (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)

theorem LiftedModeJets.mode_even (J : Γ.LiftedModeJets hn g c R Q T d a r C mode source form) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      mode [] [] (-z.1, z.2) = mode [] [] z := by
  obtain ⟨p, hp⟩ := J.mode_radial
  filter_upwards [hp, flip_preserving.quasiMeasurePreserving.ae hp] with z h₁ h₂
  rw [h₁]
  simpa only [norm_neg] using h₂

theorem LiftedModeJets.form_even (J : Γ.LiftedModeJets hn g c R Q T d a r C mode source form) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      form [] [] (-z.1, z.2) = form [] [] z := by
  have value := J.evaluation [] [] (by simp) (by simp)
  filter_upwards [J.mode_even, value, flip_preserving.quasiMeasurePreserving.ae value] with z h₁ h₂ h₃
  exact Q.evaluation_injective (h₃.trans (h₁.trans h₂.symm))

end GroundCell

namespace RetainedSequence

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (U : RetainedSequence M c)

/-- The modes and the tests of a sequence of cells, with the bound of the potential and the limits
of the averages that give the limits of the pairings. -/
structure TestedChart extends U.ChartWithTests where
  /-- The change of the potential against a test, when the second tag moves. -/
  test_potential : ∃ W, 0 ≤ W ∧ ∀ n τ, ∃ w : Phys → U.Column (index n),
    HalfHolderOn r (W * ‖(space n).evaluation (test n τ)‖) w ∧
    ∀ y ∈ ball (0 : Phys) r, ∀ v : (space n).Carrier,
      (U.seq.ensemble (index n)).twoHoleRegularFormPair (Nat.sub_add_cancel (U.two (index n))).symm
          (green n) (reducePosition (U.cell (index n)) c) (reducePosition (U.cell (index n)) U.nucleus)
          (centreCharge M c) (centreCharge M U.nucleus) 0 y ((space n).evaluation (test n τ))
          ((space n).evaluation v) =
        inner ℂ (test n τ) v + inner ℂ (w y) ((space n).evaluation v) -
          shift * inner ℂ ((space n).evaluation (test n τ)) ((space n).evaluation v)
  /-- The averages of the traces of degree less than `m` tend to zero in the form space. -/
  average_tendsto : ∀ d ≤ U.q, ∀ a τ, ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ ball 0 r → Tendsto (fun n => inner ℂ (test n τ)
      (axisAverage (centreCharge M U.nucleus) ψ (form n d a))) atTop (𝓝 0)

variable {U}

/-- The degree and the component of a mode, a test, and the space of the pairing. -/
private abbrev LimitIndex (q : ℕ) := (Σ d : Fin (q + 3), Fin (2 * (d : ℕ) + 1)) × TestIndex × Bool

/-- **The limits of the pairings.** Along a subsequence the pairings of the modes with the tests, in
the column space and in the form space, converge locally uniformly to continuous functions. -/
theorem TestedChart.exists_limits (P : U.TestedChart) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ f : (d : ℕ) → Fin (2 * d + 1) → TestIndex → Bool → MixedSobolev.PartialWaveSpace d × Phys → ℂ,
      ∀ d ≤ U.q + 2, ∀ a τ, (∀ e, Continuous (f d a τ e)) ∧
        TendstoLocallyUniformly (fun n z => inner ℂ ((P.space (φ n)).evaluation (P.test (φ n) τ))
          (P.modeValue (φ n) d a z)) (f d a τ false) atTop ∧
        TendstoLocallyUniformly (fun n z => inner ℂ (P.test (φ n) τ)
          (P.formValue (φ n) d a z)) (f d a τ true) atTop ∧
        ∀ ε > (0 : ℝ), ∀ᶠ X in 𝓝 (0 : MixedSobolev.PartialWaveSpace d), ∀ y y',
          ‖f d a τ true (X, y) - f d a τ true (0, y)‖ ≤ ε * ‖X‖ ^ (3 / 2 : ℝ) ∧
          ‖(f d a τ true (X, y) - f d a τ true (0, y)) -
              (f d a τ true (X, y') - f d a τ true (0, y'))‖ ≤
            ε * ‖X‖ ^ (3 / 2 : ℝ) * ‖y - y'‖ ^ (1 / 2 : ℝ) := by
  choose B hB using P.test_bound
  have hB' (n : ℕ) (τ : TestIndex) : ‖(P.space n).evaluation (P.test n τ)‖ ≤ B τ :=
    ((P.space n).evaluation.le_of_opNorm_le (P.space n).contractive _).trans
      ((one_mul _).le.trans (hB τ n))
  let J : (i : LimitIndex U.q) → ℕ → List (Fin (2 * (i.1.1 : ℕ) + 3)) → List (Fin 3) →
      EuclideanSpace ℝ (Fin (2 * (i.1.1 : ℕ) + 3)) × EuclideanSpace ℝ (Fin 3) → ℂ := fun i n u v z =>
    if i.2.2 then inner ℂ (P.test n i.2.1) (P.form n i.1.1 i.1.2 u v z)
    else inner ℂ ((P.space n).evaluation (P.test n i.2.1)) (P.mode n i.1.1 i.1.2 u v z)
  have jets (i : LimitIndex U.q) (n : ℕ) := P.jets n i.1.1 (by have := i.1.1.isLt; omega) i.1.2
  have main (i : LimitIndex U.q) (n : ℕ) : IsMixedSobolevJet ((i.1.1 : ℕ) + 3) 2 (J i n) ∧
      mixedJetNormSq (J i n) ((i.1.1 : ℕ) + 3) 2 ≤ B i.2.1 ^ 2 * P.C ^ 2 ∧
      ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * (i.1.1 : ℕ) + 3)) ×
        EuclideanSpace ℝ (Fin 3))), J i n [] [] (-z.1, z.2) = J i n [] [] z := by
    have j := jets i n
    obtain ⟨⟨d, a⟩, τ, e⟩ := i
    cases e
    · have h := pairing_jet (j.mode_jet.of_le (Nat.le_succ _) le_rfl)
        ((P.space n).evaluation (P.test n τ)) (hB' n τ)
        ((mixedJetNormSq_mono _ (Nat.le_succ _) le_rfl).trans j.mode_bound)
      refine ⟨h.1, h.2, ?_⟩
      filter_upwards [j.mode_even] with z hz
      exact congrArg (inner ℂ ((P.space n).evaluation (P.test n τ))) hz
    · have h := pairing_jet j.form_jet (P.test n τ) (hB τ n) j.form_bound
      refine ⟨h.1, h.2, ?_⟩
      filter_upwards [j.form_even] with z hz
      exact congrArg (inner ℂ (P.test n τ)) hz
  obtain ⟨φ, mono, f, hf⟩ := exists_even_jet_limits (fun i : LimitIndex U.q => (i.1.1 : ℕ)) J
    (fun i => B i.2.1 ^ 2 * P.C ^ 2) (fun i n => (main i n).1) (fun i n => (main i n).2.1)
    fun i n => (main i n).2.2
  refine ⟨φ, mono, fun d a τ e z => if h : d < U.q + 3 then f (⟨⟨d, h⟩, a⟩, τ, e) z else 0, ?_⟩
  intro d hd a τ
  have h : d < U.q + 3 := by omega
  simp only [h, dite_true]
  have hv := hf (⟨⟨d, h⟩, a⟩, τ, false)
  have he := hf (⟨⟨d, h⟩, a⟩, τ, true)
  refine ⟨fun e => (hf (⟨⟨d, h⟩, a⟩, τ, e)).1, hv.2.1.congr fun n z => ?_,
    he.2.1.congr fun n z => ?_, he.2.2⟩
  · exact pairing_pointValue (by omega) (by norm_num) (P.jets (φ n) d hd a).mode_jet _ z.1 z.2
  · exact pairing_pointValue (by omega) (by norm_num) (P.jets (φ n) d hd a).form_jet _ z.1 z.2

end RetainedSequence

end ThermalCrystals.Ground
