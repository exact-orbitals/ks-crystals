module

public import ThermalCrystals.Ground.CuspGauge
public import ThermalCrystals.Ground.LiftedTrace
public import ThermalCrystals.Ground.ColumnLift
public import ThermalCrystals.Ground.TwoHoleRegularMultiplier
public import ThermalCrystals.Ground.ExteriorFormDisplacement
public import ThermalCrystals.Ground.FormMaskPlateau
public import ThermalCrystals.Ground.TwoTagExteriorFormAction

/-! The lifted two-tag modes satisfy the equation on each first-tag slice and, after removal of the
cusp gauges, through both axes. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ENNReal ContDiff ComplexConjugate
namespace ThermalCrystals.Ground

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- The regular form with two held electrons is conjugate symmetric. -/
theorem twoHoleRegularFormPair_conj {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (Z ζ : ℝ)
    (x y : Phys) (v w : ColumnSpace' (Λ.supercell l hl) n) :
    conj (Γ.twoHoleRegularFormPair hN g c R Z ζ x y v w) =
      Γ.twoHoleRegularFormPair hN g c R Z ζ x y w v := by
  unfold twoHoleRegularFormPair
  rw [map_add, twoHoleKineticPair_conj, ← integral_conj]
  congr 1
  congr 1
  funext p
  simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

end GroundCell

section Gauge

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pairing with a fixed vector, as a real-linear map. -/
private def pairWith (θ : H) : H →L[ℝ] ℂ := (innerSL ℂ θ).restrictScalars ℝ

private theorem pairWith_apply (θ x : H) : pairWith θ x = inner ℂ θ x := rfl

/-- Terms moved from one side of an equation of pairings to the other. -/
private theorem moved {θ a b w g : H} {p : ℂ} (law : inner ℂ θ a = inner ℂ θ (b + g) - p)
    (eq : w = a - b) : pairWith θ w = pairWith θ g - p := by
  rw [pairWith_apply, pairWith_apply, eq, inner_sub_right, law, inner_add_right]
  ring

/-- One real factor on an equation of pairings. -/
private theorem scaled {T : H →L[ℝ] ℂ} {e : ℝ} {w g : H} {p q : ℂ} (hq : q = e * p)
    (law : T w = T g - p) : e • T w = T (e • g) - q := by
  rw [law, hq, map_smul, smul_sub, Complex.real_smul, Complex.real_smul]

/-- **The gauge of the second tag.** An equation for almost every `y` in the gauge `exp (ζ ‖y‖)`
gives the tested equation without the gauge. -/
theorem slice_equation {ζ r : ℝ} {θ : H} {U : List (Fin 3) → Phys → H}
    (hU : IsHilbertSobolevJet 2 U)
    {G : Phys → H} {P : Phys → H → ℂ} (scale : ∀ y (a : ℝ) x, P y (a • x) = a * P y x)
    (law : ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r →
      inner ℂ θ (-(1/2:ℝ) • ∑ k, U [k, k] y + ζ • ∑ k, (y k / ‖y‖) • U [k] y -
        (ζ ^ 2 / 2) • U [] y) = inner ℂ θ (G y) - P y (U [] y))
    {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (sub : tsupport φ ⊆ ball 0 r) :
    ∫ y, (-(1 / 2 : ℝ) * coordinateLaplacian φ y - ζ / ‖y‖ * φ y) •
        inner ℂ θ (Real.exp (-ζ * ‖y‖) • U [] y) =
      ∫ y, φ y • (inner ℂ θ (Real.exp (-ζ * ‖y‖) • G y) - P y (Real.exp (-ζ * ‖y‖) • U [] y)) := by
  have key := cusp_gauge le_rfl ζ (hU.map_clm (pairWith θ)) hφ hc
  refine Eq.trans ?_ (key.symm.trans (integral_congr_ae ?_))
  · refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [← pairWith_apply, map_smul]
    refine congrArg (· • _) ?_
    push_cast
    ring
  · filter_upwards [law] with y law
    by_cases hy : y ∈ ball (0 : Phys) r
    · refine congrArg (φ y • ·) ?_
      refine Eq.trans ?_ (scaled (T := pairWith θ) (scale y _ _) (law hy))
      simp only [map_add, map_sub, map_smul, map_sum]
    · have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (sub h)
      rw [this, zero_smul, zero_smul]

/-- **The gauges of both tags.** An equation almost everywhere on a product of balls in the two
gauges gives the tested equation without the gauges. -/
theorem chart_equation {n : ℕ} (hn : 3 ≤ n) {μ ζ Z r : ℝ} (hZ : μ * (n - 1) / 2 = Z) {θ : H}
    {U : List (Fin n) → List (Fin 3) → EuclideanSpace ℝ (Fin n) × Phys → H}
    (hU : IsMixedSobolevJet 2 2 U) {g : EuclideanSpace ℝ (Fin n) × Phys → H} {P : Phys → H → ℂ}
    (scale : ∀ y (a : ℝ) x, P y (a • x) = a * P y x)
    (law : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × Phys)), z.1 ∈ ball 0 r →
      z.2 ∈ ball 0 r →
      inner ℂ θ (-(1/2:ℝ) • ∑ k, U [] [k, k] z + ζ • ∑ k, (z.2 k / ‖z.2‖) • U [] [k] z -
          (ζ ^ 2 / 2) • U [] [] z) =
        inner ℂ θ ((1/2:ℝ) • ∑ j, U [j, j] [] z - μ • ∑ j, (z.1 j / ‖z.1‖) • U [j] [] z +
          (μ ^ 2 / 2) • U [] [] z + g z) - P z.2 (U [] [] z))
    {φ : EuclideanSpace ℝ (Fin n) × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (sub : tsupport φ ⊆ ball 0 r ×ˢ ball 0 r) :
    ∫ z, (-(1 / 2 : ℝ) * (coordinateLaplacian (fun X => φ (X, z.2)) z.1 +
          coordinateLaplacian (fun y => φ (z.1, y)) z.2) - (Z / ‖z.1‖ + ζ / ‖z.2‖) * φ z) •
        inner ℂ θ (Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖) • U [] [] z) =
      ∫ z, φ z • (Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖) • inner ℂ θ (g z) -
        P z.2 (Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖) • U [] [] z)) := by
  have key := cusp_gauge_two hn le_rfl μ ζ (hU.map_clm (pairWith θ)) hφ hc
  refine Eq.trans ?_ (key.symm.trans (integral_congr_ae ?_))
  · refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [← pairWith_apply, map_smul]
    refine congrArg (· • _) ?_
    rw [← hZ]
    push_cast
    ring
  · filter_upwards [law] with z law
    by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ ball (0 : Phys) r
    · refine congrArg (φ z • ·) ?_
      have eq : pairWith θ (-(1/2:ℝ) • (∑ j, U [j, j] [] z + ∑ k, U [] [k, k] z) +
          μ • ∑ j, (z.1 j / ‖z.1‖) • U [j] [] z + ζ • ∑ k, (z.2 k / ‖z.2‖) • U [] [k] z -
          ((μ ^ 2 + ζ ^ 2) / 2) • U [] [] z) = pairWith θ (g z) - P z.2 (U [] [] z) := by
        refine moved (law hz.1 hz.2) ?_
        module
      rw [← pairWith_apply, ← map_smul]
      refine Eq.trans ?_ ((scaled (T := pairWith θ) (scale z.2 _ _) eq).trans
        (congrArg (· - _) (map_smul _ _ _)))
      simp only [map_add, map_sub, map_smul, map_sum]
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (sub h)
      rw [this, zero_smul, zero_smul]

end Gauge

namespace GroundCell
open Interacting Transport LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}

attribute [local instance] InnerProductSpace.complexToReal

variable {hn : 2 ≤ M.q * l ^ 3} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {c R : Phys} {w C' r C : ℝ} {Q : Γ.TagForm hn g c R w C'}
  {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
  {A : Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}

/-- The regular form is linear in the second vector. -/
theorem regularForm_smul_right (x y : Phys)
    (u v : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (a : ℂ) :
    Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g (reducePosition (Λ.supercell l hl) c)
        (reducePosition (Λ.supercell l hl) R) (centreCharge M c) (centreCharge M R) x y u (a • v) =
      a * Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g (reducePosition (Λ.supercell l hl) c)
        (reducePosition (Λ.supercell l hl) R) (centreCharge M c) (centreCharge M R) x y u v := by
  have h := Γ.twoHoleShiftedFormPair_smul (Nat.sub_add_cancel hn).symm g
    (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R) 0 x y u v 1 a
  rw [twoHoleShiftedFormPair, twoHoleShiftedFormPair, Complex.ofReal_zero, zero_mul, zero_mul,
    add_zero, add_zero, one_smul, map_one, one_mul, twoHoleSiteCharge_reducePosition,
    twoHoleSiteCharge_reducePosition] at h
  exact h

/-- A mask commuting with multiplication by the imaginary unit fixes the imaginary multiple of any
vector it fixes. -/
theorem fixed_smul (lin : ∀ x, T (Complex.I • x) = Complex.I • T x) {Θ : Q.Carrier}
    (fixed : T (Q.evaluation Θ) = Q.evaluation Θ) :
    T (Q.evaluation (Complex.I • Θ)) = Q.evaluation (Complex.I • Θ) := by
  rw [map_smul, lin, fixed]

/-- The form at the tags `(0, y)` against a vector that the mask fixes. -/
theorem AxisPotential.pairing (pot : Γ.AxisPotential Q T r A)
    (lin : ∀ x, T (Complex.I • x) = Complex.I • T x) {Θ : Q.Carrier}
    (fixed : T (Q.evaluation Θ) = Q.evaluation Θ) {y : Phys} (hy : y ∈ ball (0 : Phys) r)
    (u : Q.Carrier) :
    Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g (reducePosition (Λ.supercell l hl) c)
        (reducePosition (Λ.supercell l hl) R) (centreCharge M c) (centreCharge M R) 0 y (Q.evaluation Θ)
        (Q.evaluation u) =
      inner ℂ Θ u - inner ℂ (Q.evaluation Θ) (A y (Q.evaluation u)) -
        C' * inner ℂ (Q.evaluation Θ) (Q.evaluation u) := by
  rw [← twoHoleRegularFormPair_conj]
  exact complex_form (I := realEvaluation Q) (B := fun Φ => Γ.twoHoleRegularFormPair
    (Nat.sub_add_cancel hn).symm g (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
      (centreCharge M c) (centreCharge M R) 0 y (Q.evaluation u) (Q.evaluation Φ))
    (map_smul Q.evaluation _ _)
    ((congrArg _ (map_smul Q.evaluation _ _)).trans (regularForm_smul_right (hn := hn) 0 y _ _ _))
    (pot.form y hy u Θ fixed) (pot.form y hy u _ (fixed_smul lin fixed))

variable {d : ℕ} {a : Fin (2 * d + 1)}
  {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys →
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
  {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → Q.Carrier}

/-- The lifted mode is even in the first variable. -/
theorem LiftedModeJets.even (jets : Γ.LiftedModeJets hn g c R Q T d a r C mode source form) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      mode [] [] (-z.1, z.2) = mode [] [] z := by
  obtain ⟨p, hp⟩ := jets.mode_radial
  have flip : MeasurePreserving (fun z : MixedSobolev.PartialWaveSpace d × Phys => (-z.1, z.2)) volume volume :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  filter_upwards [hp, flip.quasiMeasurePreserving.ae hp] with z h₁ h₂
  rw [h₁, h₂, norm_neg]

/-- What the equations of the lifted mode need: the jets, the potential on the axis, and the
equation of the lifts against every vector that is a test vector for the mask. -/
structure LiftedEquation (Γ : GroundCell M l hl) (hn : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Phys) {w C' : ℝ}
    (Q : Γ.TagForm hn g c R w C')
    (T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) (d : ℕ) (a : Fin (2 * d + 1)) (r C : ℝ)
    (mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → Q.Carrier)
    (A : Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) : Prop where
  jets : Γ.LiftedModeJets hn g c R Q T d a r C mode source form
  axis : Γ.AxisPotential Q T r A
  linear : ∀ x, T (Complex.I • x) = Complex.I • T x
  symm : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)
  test : ∀ Θ : Q.Carrier, T (Q.evaluation Θ) = Q.evaluation Θ → LocalTest (realEvaluation Q) T T Θ
  law : ∀ Θ : Q.Carrier, LocalTest (realEvaluation Q) T T Θ →
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 r →
      LiftedLaw (realEvaluation Q) A (C' + centreCharge M R ^ 2 / 2) (centreCharge M R)
        (centreCharge M c / (d + 1)) Θ mode source form z

/-- The lifted-mode equation holds on every first-tag slice, including the axis. -/
theorem LiftedEquation.axisEquation
    (eq : LiftedEquation Γ hn g c R Q T d a r C mode source form A) {C₁ : ℝ}
    (forcing : ∃ J : List (Fin 3) → Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2),
      IsHilbertSobolevJetOn (ball (0 : Phys) r) 2 J ∧
      (∀ y ∈ ball (0 : Phys) r, J [] y = Real.exp (-centreCharge M R * ‖y‖) •
        traceForcing (twoHoleKappa (centreCharge M c) d) mode source (0, y)) ∧
      localJetNormSq (ball (0 : Phys) r) J 2 ≤ C₁ ^ 2) :
    Γ.AxisEquation hn g c R Q T d r C₁ mode source := by
  refine ⟨forcing, fun Θ fixed X hX φ hφ hc sub => ?_⟩
  have slice (Φ : Q.Carrier) (h : T (Q.evaluation Φ) = Q.evaluation Φ) :=
    lifted_law_trace eq.jets.mode_jet eq.jets.source_jet eq.jets.form_jet eq.jets.even
      (eq.law Φ (eq.test Φ h)) hX
  refine slice_equation (U := fun v y => traceJet mode [] v (X, y))
    (G := fun y => traceForcing (twoHoleKappa (centreCharge M c) d) mode source (X, y))
    (P := fun y => Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g
      (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R) (centreCharge M c)
        (centreCharge M R) 0 y (Q.evaluation Θ))
    (mixedTrace_isHilbertSobolevJet (by omega) eq.jets.mode_jet X)
    (fun y b x => regularForm_smul_right (hn := hn) 0 y _ x (b : ℂ)) ?_ hφ hc sub
  filter_upwards [slice Θ fixed, slice _ (fixed_smul eq.linear fixed),
    trace_image (I := realEvaluation Q) eq.jets.mode_jet eq.jets.form_jet (by omega) (by omega)
      (eq.jets.evaluation [] [] (by simp) (by simp)) X] with y h₁ h₂ h₃ hy
  refine (h₁ hy).pairing (map_smul Q.evaluation _ _) (h₂ hy) h₃ ?_
  exact (congrArg (Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g
    (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R) (centreCharge M c)
      (centreCharge M R) 0 y (Q.evaluation Θ)) h₃.symm).trans
    (eq.axis.pairing eq.linear fixed hy _)

/-- The Laplacian vanishes where the function vanishes nearby. -/
theorem coordinateLaplacian_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : φ =ᶠ[𝓝 x] fun _ => 0) : coordinateLaplacian φ x = 0 := by
  rw [coordinateLaplacian, (h.iteratedFDeriv ℝ 2).eq_of_nhds]
  refine Finset.sum_eq_zero fun i _ => ?_
  have zero : iteratedFDeriv ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) => (0:ℝ)) x = 0 := by
    simp
  rw [zero]
  rfl

/-- A gauge and its inverse cancel. -/
private theorem ungauged {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (T : H →L[ℝ] H)
    {s t : ℝ} {x : H} (h : s = -t) : Real.exp s • T (Real.exp t • x) = T x := by
  rw [map_smul, smul_smul, ← Real.exp_add, h, neg_add_cancel, Real.exp_zero, one_smul]

/-- The ungauged lifted-mode equation holds through both axes. -/
theorem LiftedEquation.chartEquation
    (eq : LiftedEquation Γ hn g c R Q T d a r C mode source form A) :
    Γ.ChartEquation hn g c R Q T d a r := by
  intro Θ fixed φ hφ hc sub
  have pointwise (Φ : Q.Carrier) (h : T (Q.evaluation Φ) = Q.evaluation Φ) :=
    eq.law Φ (eq.test Φ h)
  have pair (x) : inner ℂ (Q.evaluation Θ) (T x) = inner ℂ (Q.evaluation Θ) x := by
    rw [← eq.symm, fixed]
  have key := chart_equation (n := 2 * d + 3) (by omega) (μ := twoHoleKappa (centreCharge M c) d)
    (ζ := centreCharge M R) (Z := centreCharge M c) (r := r) (θ := Q.evaluation Θ) (U := mode)
    (g := source [] []) (P := fun y => Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g
      (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R) (centreCharge M c)
        (centreCharge M R) 0 y (Q.evaluation Θ)) (by
      rw [twoHoleKappa]
      push_cast
      field_simp
      ring) (jet_lower eq.jets.mode_jet (by omega) le_rfl)
    (fun y b x => regularForm_smul_right (hn := hn) 0 y _ x (b : ℂ)) ?_ hφ hc sub
  · have ungauge : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r →
        z.2 ∈ ball 0 r →
        Real.exp (-twoHoleKappa (centreCharge M c) d * ‖z.1‖ - centreCharge M R * ‖z.2‖) •
          mode [] [] z = T (Γ.twoHoleHarmonicCoeff hn c R d a ‖z.1‖ z.2) := by
      filter_upwards [eq.jets.mode_eq] with z h hX hy
      rw [h hX hy, twoHoleLiftedMode]
      exact ungauged T (by ring)
    refine Eq.trans (integral_congr_ae ?_) (key.trans (integral_congr_ae ?_))
    · filter_upwards [ungauge] with z h
      by_cases hz : z ∈ tsupport φ
      · refine congrArg (_ • ·) ?_
        exact (pair _).symm.trans (congrArg _ (h (sub hz).1 (sub hz).2).symm)
      · have near : φ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz
        have hX : (fun X => φ (X, z.2)) =ᶠ[𝓝 z.1] fun _ => 0 :=
          (Continuous.prodMk_left z.2).continuousAt.eventually near
        have hy : (fun y => φ (z.1, y)) =ᶠ[𝓝 z.2] fun _ => 0 :=
          (Continuous.prodMk_right z.1).continuousAt.eventually near
        rw [coordinateLaplacian_zero hX, coordinateLaplacian_zero hy, near.eq_of_nhds]
        simp only [add_zero, mul_zero, sub_zero, zero_smul]
    · filter_upwards [ungauge, eq.jets.source_eq] with z h h'
      by_cases hz : z ∈ tsupport φ
      · refine congrArg (φ z • ·) (congrArg₂ (· - ·) (congrArg
          (Real.exp (-twoHoleKappa (centreCharge M c) d * ‖z.1‖ - centreCharge M R * ‖z.2‖) • ·) ?_)
            (congrArg _ ?_))
        · exact (congrArg _ (h' (sub hz).1 (sub hz).2)).trans (pair _)
        · exact h (sub hz).1 (sub hz).2
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        rw [this, zero_smul, zero_smul]
  · filter_upwards [pointwise Θ fixed, pointwise _ (fixed_smul eq.linear fixed),
      eq.jets.evaluation [] [] (by simp) (by simp)] with z h₁ h₂ h₃ hX hy
    refine (h₁ hX hy).pairing (map_smul Q.evaluation _ _) (h₂ hX hy) h₃ ?_
    exact (congrArg (Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g
      (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R) (centreCharge M c)
        (centreCharge M R) 0 z.2 (Q.evaluation Θ)) h₃.symm).trans
      (eq.axis.pairing eq.linear fixed hy _)

end GroundCell

end ThermalCrystals.Ground
