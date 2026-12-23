module

public import ThermalCrystals.Ground.ColumnEquation

/-! # The column near two tags as a solution of the column equation -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace ThermalCrystals.Ground.GroundCell
open Interacting SmoothMultiplier Transport ColumnRegularity LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q * l ^ 3 - 2

section Point

variable {c R : Phys} {δ C b : ℝ} {last : ℕ} {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  (Q : Γ.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN gr (reducePosition (Λ.supercell l hl) c)
    (reducePosition (Λ.supercell l hl) R) (((8 * δ) / (2:ℝ) ^ last) / (l:ℝ)) C)
  {s : Set (SectorConfig (M.q * l ^ 3 - 2))} [CompactSpace s] {J : Rep (M.q * l ^ 3 - 2)}
  (hJ : ∀ q ∉ s, J q = 0) (F : Phys × Phys → C(s, ℝ))

/-- The parts of the tested equation at one pair of tags, read from the column of finite energy. -/
private theorem point_eq (hn : 2 ≤ M.q * l ^ 3) (T : ColumnSpace' S nₛ →L[ℂ] ColumnSpace' S nₛ)
    (cut : FieldTagCutoffs (Λ.supercell l hl)) (mat : JointPotentialMatrix Q b) {p : Phys × Phys}
    (hp : ‖p‖ ≤ b) (hy : cut.η =ᶠ[𝓝 (p.2 + R)] fun _ => 1)
    (value : ∀ q : s, F p q =
      Γ.twoHolePotentialIncrement hN gr (reducePosition S c) (reducePosition S R) p q.val)
    (u v : Q.Carrier) (fixed : symbolMult S J (Q.evaluation v) = Q.evaluation v)
    {Z ζ : ℝ} (hZ : Z = twoHoleSiteCharge M l hl (reducePosition S c))
    (hζ : ζ = twoHoleSiteCharge M l hl (reducePosition S R))
    (hu : Q.evaluation u = (cut.χ (p.1 + c) * cut.η (p.2 + R) * cuspGauge ζ p.2) •
      T (Γ.twoColumn hn (reducePosition S c + greenProjection S p.1, reducePosition S R +
          greenProjection S p.2)))
    {e : ColumnSpace' S nₛ} (he : e = Q.evaluation u) {dw : Fin 3 → ColumnSpace' S nₛ}
    (hdw : ∀ k, dw k = cuspGaugeD ζ (Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ (p.1 + c))
      (Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ (p.1 + c)) k p.2) :
    ((cut.χ (p.1 + c) * cut.η (p.2 + R) * cuspGauge ζ p.2) •
        conj (Γ.twoHoleRegularFormPair hN gr (reducePosition S c) (reducePosition S R) Z ζ p.1 p.2
          (T (Γ.twoColumn hn (reducePosition S c + greenProjection S p.1,
            reducePosition S R + greenProjection S p.2))) (Q.evaluation v))).re +
      (inner ℂ (Q.evaluation v) ((cut.χ (p.1 + c) * cut.η (p.2 + R)) •
        T (ζ • ∑ k, cuspDirection k p.2 • cuspGaugeD ζ
          (fun y => Γ.twoColumn hn (reducePosition S c + greenProjection S p.1, reducePosition S R +
              greenProjection S y))
          (fun k y => Γ.twoColumnGradSecond hn k
            (reducePosition S c + greenProjection S p.1, reducePosition S R + greenProjection S
                y)) k p.2))).re -
      (inner ℂ (Q.evaluation v) ((cut.χ (p.1 + c) * cut.η (p.2 + R)) •
        T (cuspGauge ζ p.2 • (Z / ‖p.1‖) • Γ.twoColumn hn
          (reducePosition S c + greenProjection S p.1, reducePosition S R + greenProjection S p.2)))).re -
      (inner ℂ (Q.evaluation v) ((cut.χ (p.1 + c) * cut.η (p.2 + R)) •
        T (cuspGauge ζ p.2 • (ζ ^ 2 / 2) • Γ.twoColumn hn
          (reducePosition S c + greenProjection S p.1, reducePosition S R + greenProjection S p.2)))).re =
    (inner ℂ u v).re - (inner ℂ ((Z / ‖p.1‖) • e +
      (-exteriorMult S hJ (F p)) e + (C + ζ ^ 2 / 2) • e -
        ζ • ∑ k, (p.2 k / ‖p.2‖) • dw k) (Q.evaluation v)).re := by
  subst he
  have scale (a : ℝ) (f : ColumnSpace' S nₛ) (hf : Q.evaluation u =
      (cut.χ (p.1 + c) * cut.η (p.2 + R) * cuspGauge ζ p.2) • T f) :
      (cut.χ (p.1 + c) * cut.η (p.2 + R)) • T (cuspGauge ζ p.2 • a • f) = a • Q.evaluation u := by
    rw [hf, T.map_smul_of_tower, T.map_smul_of_tower]
    module
  have drift : (cut.χ (p.1 + c) * cut.η (p.2 + R)) •
      T (ζ • ∑ k, cuspDirection k p.2 • cuspGaugeD ζ
        (fun y => Γ.twoColumn hn (reducePosition S c + greenProjection S p.1, reducePosition S R +
            greenProjection S y))
        (fun k y => Γ.twoColumnGradSecond hn k
          (reducePosition S c + greenProjection S p.1, reducePosition S R + greenProjection S y)) k p.2) =
      ζ • ∑ k, (p.2 k / ‖p.2‖) • dw k := by
    simp only [hdw]
    exact drift_eq T ζ _ p.2 (Γ.chartYSlice_eq hn T c R cut p)
      fun k => Γ.chartYSliceD_eq hn T c R cut p hy k
  rw [scale _ _ hu, scale _ _ hu, drift]
  subst hZ hζ
  exact Γ.source_eq mat hp hJ (F p) value u v fixed hu

private theorem point_zero {v : Q.Carrier} (hv : v = 0) (a : ℝ) (p : Phys × Phys)
    (Φ f₁ f₂ f₃ g : ColumnSpace' S nₛ) {u : Q.Carrier} :
    (a • conj (Γ.twoHoleRegularFormPair hN gr (reducePosition S c) (reducePosition S R)
        (twoHoleSiteCharge M l hl (reducePosition S c)) (twoHoleSiteCharge M l hl
            (reducePosition S R)) p.1 p.2
          Φ (Q.evaluation v))).re + (inner ℂ (Q.evaluation v) f₁).re -
        (inner ℂ (Q.evaluation v) f₂).re - (inner ℂ (Q.evaluation v) f₃).re =
      (inner ℂ u v).re - (inner ℂ g (Q.evaluation v)).re := by
  subst hv
  have e0 : Q.evaluation (0 : Q.Carrier) = 0 := map_zero Q.evaluation
  rw [e0, Γ.regularForm_zero_right p Φ]
  simp only [inner_zero_left, inner_zero_right, map_zero, smul_zero, Complex.zero_re, sub_zero,
    add_zero]

end Point

section Equation

attribute [local instance] InnerProductSpace.complexToReal

variable {c R : Phys} {δ C b : ℝ} {last : ℕ} {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  (Q : Γ.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN gr (reducePosition (Λ.supercell l hl) c)
    (reducePosition (Λ.supercell l hl) R) (((8 * δ) / (2:ℝ) ^ last) / (l:ℝ)) C)
  {s : Set (SectorConfig (M.q * l ^ 3 - 2))} [CompactSpace s] {J : Rep (M.q * l ^ 3 - 2)}
  (hJ : ∀ q ∉ s, J q = 0) (F : Phys × Phys → C(s, ℝ)) (w : energyGraph 6 (realEvaluation Q))

/-- The source of the column equation. -/
def columnSource (z : Euclid 6) : ColumnSpace' S nₛ :=
  (twoHoleSiteCharge M l hl (reducePosition S c) / ‖tagX z‖) • energyValue (realEvaluation Q) w z +
    (-exteriorMult S hJ (F (jointTagCoords z))) (energyValue (realEvaluation Q) w z) +
    (C + twoHoleSiteCharge M l hl (reducePosition S R) ^ 2 / 2) • energyValue (realEvaluation Q) w z -
    twoHoleSiteCharge M l hl (reducePosition S R) • ∑ k, (tagY z k / ‖tagY z‖) •
      energyGradient (realEvaluation Q) (letterY k) w z

private theorem evaluation_ae (u : energyGraph 6 (realEvaluation Q)) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      energyValue (realEvaluation Q) u z = Q.evaluation (energyTransverse (realEvaluation Q) u z) :=
  (realEvaluation Q).coeFn_compLpL (energyTransverse (realEvaluation Q) u)

/-- Real scalar restriction preserves injectivity of the form evaluation. -/
theorem realEvaluation_injective : Function.Injective (realEvaluation Q) :=
  Q.evaluation_injective

private theorem evaluation_eq_zero {v : Q.Carrier} (h : Q.evaluation v = 0) : v = 0 :=
  Q.evaluation_injective (h.trans (map_zero Q.evaluation).symm)

private theorem gauged_eq (hn : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ)
    (T : ColumnSpace' S nₛ →L[ℂ] ColumnSpace' S nₛ) {p : Phys × Phys} {α β : ℝ} (hα : α = 1)
    (hβ : β = 1) : (α * β * cuspGauge ζ p.2) • T (Γ.twoColumn hn (reducePosition S c +
      greenProjection S p.1, reducePosition S R + greenProjection S p.2)) =
        T (Γ.twoHoleGaugedColumn hn c R ζ p) := by
  rw [hα, hβ, one_mul, one_mul, twoHoleGaugedColumn, ContinuousLinearMap.map_smul_of_tower]
  rfl

/-- The depth-indexed smooth mask is multiplication by the corresponding two-hole symbol. -/
theorem depthMask_eq (c R : Phys) (δ : ℝ) (i : ℕ) (v : ColumnSpace' S nₛ) :
    Γ.twoHoleDepthSmoothMask c R δ i v =
      symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ i)) v :=
  congrArg (fun T => T v) (Γ.twoHoleSmoothMask_eq_columnMult c R _)

attribute [local instance] GraphTransport.graphInner in
/-- The cut and gauged column of the ground state solves the column equation near two tags. -/
theorem weak_equation (hn : 2 ≤ M.q * l ^ 3) (hδ : 0 < δ)
    (cut : FieldTagCutoffs (Λ.supercell l hl))
    (ix : ∀ x, x + c ∈ tsupport cut.χ → x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)))
    (iy : ∀ y, y + R ∈ tsupport cut.η → y ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)))
    {i : ℕ} (depth : i + 2 ≤ last) (mat : JointPotentialMatrix Q b) {ρ σ : ℝ}
    (inside : ∀ z ∈ tagBall ρ σ, ‖jointTagCoords z‖ ≤ b)
    (plateau : ∀ z ∈ tagBall ρ σ, (cut.χ =ᶠ[𝓝 ((jointTagCoords z).1 + c)] fun _ => 1) ∧
      (cut.η =ᶠ[𝓝 ((jointTagCoords z).2 + R)] fun _ => 1))
    (value : ∀ z ∈ tagBall ρ σ, ∀ q : s, F (jointTagCoords z) q =
      Γ.twoHolePotentialIncrement hN gr (reducePosition S c) (reducePosition S R) (jointTagCoords z) q.val)
    (hJi : J = twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + 1))) :
    ∃ w : energyGraph 6 (realEvaluation Q),
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ σ → energyValue (realEvaluation Q) w z =
        Γ.twoHoleDepthSmoothMask c R δ last (Γ.twoHoleGaugedColumn hn c R
          (twoHoleSiteCharge M l hl (reducePosition S R)) (jointTagCoords z))) ∧
      ∀ θ : energyGraph 6 (realEvaluation Q),
        InteriorEnergyTest (realEvaluation Q) (tagBall ρ σ) θ →
        (∀ᵐ z ∂(volume : Measure (Euclid 6)), symbolMult S J (energyValue (realEvaluation Q) θ z) =
          energyValue (realEvaluation Q) θ z) →
        inner ℝ w θ = ∫ z, (inner ℂ (Γ.columnSource Q hJ F w z)
          (energyValue (realEvaluation Q) θ z)).re := by
  subst hJi
  refine (Γ.twoTag_yGauge_stateGraph_rows Q hn hδ
    (twoHoleSiteCharge M l hl (reducePosition S R)) cut).elim fun w rows => ⟨w, ?_, ?_⟩
  · filter_upwards [rows.1] with z hz hU
    exact hz.trans (Γ.gauged_eq hn c R _ _ (plateau z hU).1.eq_of_nhds
        (plateau z hU).2.eq_of_nhds)
  · intro θ interior fixed
    have fixed' : ∀ᵐ z ∂(volume : Measure (Euclid 6)), Γ.twoHoleDepthSmoothMask c R δ (i + 1)
        (energyValue (realEvaluation Q) θ z) = energyValue (realEvaluation Q) θ z := by
      filter_upwards [fixed] with z hz
      exact (Γ.depthMask_eq c R δ (i + 1) _).trans hz
    have parts := Γ.twoTag_yGauge_fixedSuccessor_equation Q hn
      (twoHoleSiteCharge M l hl (reducePosition S c)) (twoHoleSiteCharge M l hl
          (reducePosition S R)) hδ i depth
      cut ix iy (isOpen_tagBall ρ σ) plateau θ interior fixed'
    refine weak_of_parts w θ rows.2 parts _ ?_
    have vanish : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ tagBall ρ σ →
        energyValue (realEvaluation Q) θ z = 0 := by
      obtain ⟨A, -, AU, zero⟩ := interior
      filter_upwards [zero] with z hz hU
      exact hz fun h => hU (AU h)
    filter_upwards [rows.1, ae_all_iff.mpr rows.2, evaluation_ae Γ Q w, evaluation_ae Γ Q θ, vanish,
      fixed] with z hwz hgz hew heθ hz hfix
    intro y back forth
    subst forth
    have core (φ : energyGraph 6 (realEvaluation Q)) :
        (twoTagCoreRows Q.evaluation φ).1 z = energyTransverse (realEvaluation Q) φ z := rfl
    simp only [back, core]
    refine Eq.trans ?_ (congrArg (fun v => (inner ℂ (energyTransverse (realEvaluation Q) w z)
      (energyTransverse (realEvaluation Q) θ z)).re -
        (inner ℂ (Γ.columnSource Q hJ F w z) v).re) heθ.symm)
    by_cases hU : z ∈ tagBall ρ σ
    · have pointwise := Γ.point_eq Q hJ F hn (Γ.twoHoleDepthSmoothMask c R δ last) cut mat
        (inside z hU) (plateau z hU).2 (value z hU) (energyTransverse (realEvaluation Q) w z)
        (energyTransverse (realEvaluation Q) θ z) (by rw [← heθ]; exact hfix) rfl rfl
        (hew.symm.trans hwz) hew fun k => (hgz (letterY k)).trans (by rw [Fin.addCases_right])
      exact pointwise
    · have v0 := Γ.evaluation_eq_zero Q (heθ.symm.trans (hz hU))
      exact Γ.point_zero Q v0 _ _ _ _ _ _ _

end Equation

end ThermalCrystals.Ground.GroundCell
