module

public import ThermalCrystals.Ground.AxisAverage
public import ThermalCrystals.Ground.FormMultiplier
public import ThermalCrystals.Ground.NormingTest
public import ThermalCrystals.Ground.TestPotential
public import ThermalCrystals.Ground.WeakEquationRestriction

/-!
# Vanishing traces in the form domain

If the trace of a cut-off component of low angular degree is small in the column space, its
averages over the axis are small when paired in the energy form with every function that vanishes
in the holes and is supported where the two weights are bounded.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier

attribute [local instance] InnerProductSpace.complexToReal

/-- **A cutoff to bounded weights outside the holes.** It is `1` where the spectators are outside
the holes of width `2 b` and `f₀² + f₁² ≤ t²`, and it vanishes in the holes of width `b` and where
`f₀² + f₁² ≥ 2 t²`. -/
theorem exists_weight_cutoff (Λ : Lattice) {b P : ℝ} (hb : 0 < b) (hP : 0 ≤ P) :
    ∃ L ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (n : ℕ) (X Y : Cell) (f : Fin 2 → Rep n)
      (F : ∀ k, FirstDerivatives (Λ.supercell l hl) (f k)) {t : ℝ}, 3 ≤ t →
    (∀ (π : Equiv.Perm (Fin n)) k q, f k (q ∘ π) = f k q) →
    (∀ q, (∑ p : Fin n × Fin 3, ∑ k, ((F k).d p.1 p.2 q) ^ 2) ≤ P * f 0 q) →
    ∃ (g : Rep n) (G : FirstDerivatives (Λ.supercell l hl) g),
      (∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) ∧ (∀ q, 0 ≤ g q ∧ g q ≤ 1) ∧
      (∀ q, ∑ i, ∑ j, (G.d i j q) ^ 2 ≤ L) ∧
      (∀ p : TwoColumnIndex n, twoHoleSymbol X Y (2 * (b / l)) n p = 1 →
        normingJointSquare f p.2.2.2 ≤ t ^ 2 → g p.2.2.2 = 1) ∧
      ∀ p : TwoColumnIndex n, g p.2.2.2 ≠ 0 → twoHoleSymbol X Y (b / l) n p = 1 ∧
        normingJointSquare f p.2.2.2 < 2 * t ^ 2 := by
  obtain ⟨L, hL, cost⟩ := normingTestCutoff_cost Λ (a := 4 * b) (by positivity) hP
  refine ⟨L, hL, ?_⟩
  intro l hl n X Y f F t ht sym source
  have lp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have width : 4 * b / (l : ℝ) / 4 = b / l := by ring
  have height : 3 * (t / 3) = t := by ring
  have hb' : 0 < b / (l : ℝ) := by positivity
  have ht' : 0 < t := by linarith
  have value (p : TwoColumnIndex n) : normingTestCutoff X Y (4 * b / (l : ℝ)) (t / 3) f p.2.2.2 =
      twoHoleSmooth X Y (b / l) n p * upperCountCutoff (t ^ 2) (normingJointSquare f p.2.2.2) := by
    change twoHoleSmooth X Y (4 * b / (l : ℝ) / 4) n p *
      upperCountCutoff ((3 * (t / 3)) ^ 2) (normingJointSquare f p.2.2.2) = _
    rw [width, height]
  refine ⟨_, normingTestCutoffFirst X Y (4 * b / (l : ℝ)) (t / 3) F,
    normingTestCutoff_symm X Y _ _ fun k π q => sym π k q, normingTestCutoff_range X Y _ _ f,
    cost l hl n X Y f F (by linarith) source, fun p hp hw => ?_, fun p hp => ?_⟩
  · rw [value, twoHoleSmooth_eq_one hb' hp, upperCountCutoff_one (by positivity) hw, one_mul]
  · rw [value] at hp
    refine ⟨(twoHoleSymbol_mem X Y (b / (l : ℝ)) n p).resolve_left fun h => hp ?_,
      lt_of_not_ge fun h => hp ?_⟩
    · rw [twoHoleSmooth_eq_zero hb' h, zero_mul]
    · rw [upperCountCutoff_zero (by positivity) h, mul_zero]

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- Without weights the weighted cutoff is the hole cutoff. -/
theorem tagWeightedMask_zero_eq (Γ : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (c R : Phys) (r_obs δ : ℝ) (i : ℕ) :
    Γ.tagWeightedMask η hη c R r_obs δ 0 0 i =
      twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2 : ℝ) ^ i) := by
  refine ContinuousMap.ext fun x => ?_
  rw [tagWeightedMask, weightedMask_apply]
  have : Γ.twoHoleWeightRep η hη c R (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) c))
      (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R)) r_obs 0 0 x = 1 :=
    (congrArg₂ (· * ·) (Real.rpow_zero _) (Real.rpow_zero _)).trans (mul_one 1)
  rw [this, mul_one]

variable {Γ : GroundCell M l hl} {hn : 2 ≤ M.q * l ^ 3}
  {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w C' : ℝ}
  {Q : Γ.TagForm hn g c R w C'} {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}

/-- The value of a component in the form domain is mapped to its value in the column space. -/
theorem LiftedModeJets.evaluation_pointValue {d : ℕ} {e : Fin (2 * d + 1)} {r C : ℝ}
    {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → Q.Carrier}
    (J : Γ.LiftedModeJets hn g c R Q T d e r C mode source form) (X : MixedSobolev.PartialWaveSpace d)
    (y : Phys) : Q.evaluation (mixedPointValue form X y) = mixedPointValue mode X y :=
  (mixedPointValue_eq_clm J.form_jet J.mode_jet Q.evaluation
    (J.evaluation [] [] (by simp) (by simp)) (X, y)).symm

end GroundCell

open GroundCell

/-- **The averages over the axis paired in the energy form** with a function that vanishes in the
holes and is supported where the weights are bounded. -/
theorem exists_axisAverage_test (M : NeutralMotif Λ) (c R : Phys) (d : ℕ) {δ a b C' Cp W r r' C : ℝ}
    (hδ : 0 < δ) (hCp : 0 ≤ Cp) (hW : 0 ≤ W) (hC : 0 ≤ C) (hr : 0 < r) (hra : r ≤ a) (hrb : r ≤ b)
    (hrr : r ≤ r') {N : ℕ} (hN : 1 ≤ N) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r_obs : ℝ) {i last : ℕ} (hi : i ≤ last) {ψ : Phys → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (cψ : HasCompactSupport ψ) (supp : tsupport ψ ⊆ ball 0 r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl) {hn : 2 ≤ M.q * l ^ 3}
      {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
      (Q : Γ.TagForm hn g c R ((8 * δ) / (2 : ℝ) ^ last) C'), JointPotentialMatrix Q b →
      ∀ F, IncrementJets Γ (Nat.sub_add_cancel hn).symm g η c R r_obs ((8 * δ) / (2 : ℝ) ^ last) a
        Cp N F →
      let T := symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i)
      ∀ {e : Fin (2 * d + 1)} {mode source form},
        Γ.LiftedModeJets hn g c R Q T d e r' C mode source form →
        Γ.AxisEquation hn g c R Q T d r' C mode source →
        ∀ Θ : Q.Carrier, T (Q.evaluation Θ) = Q.evaluation Θ →
          (∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) (M.q * l ^ 3 - 2), Q.evaluation Θ p ≠ 0 →
            Γ.tagWeight η c R r_obs p.2.2.2 ≤ W) →
          ‖inner ℂ Θ (axisAverage (centreCharge M R) ψ form)‖ ≤ B * ‖Q.evaluation Θ‖ := by
  obtain ⟨B, hB, bound⟩ := exists_axisAverage_bound d (ζ := centreCharge M R)
    (μ := twoHoleKappa (centreCharge M c) d) (shift := C') (B := C)
    (W := Cp * W * (1 + √(2 * r))) hC (by positivity) hψ cψ supp
  refine ⟨B, hB, ?_⟩
  intro l hl Γ hn g Q mat F jets T e mode source form J axis Θ fixed weight
  obtain ⟨w, holder, read⟩ := exists_testPotential Q mat jets hN hCp hra hrb hW
    (J := Γ.tagWeightedMask η hη c R r_obs δ 0 0 i)
    (by rw [tagWeightedMask_zero_eq]; exact exteriorMask_eq_zero c R δ hδ hi)
    (by
      intro q
      rw [tagWeightedMask_zero_eq, abs_of_nonneg (twoHoleMaskRep_nonneg c R _ q)]
      exact twoHoleMaskRep_le_one c R _ q) fixed weight
  exact bound J.mode_jet J.mode_bound J.source_jet J.source_bound J.form_jet
    (J.evaluation_pointValue 0) holder read (axis.2 Θ fixed 0
      (mem_ball_self (hr.trans_le hrr)) ψ hψ cψ (supp.trans (ball_subset_ball hrr)))

theorem map_axisAverage {d : ℕ} {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : F →L[ℂ] H) {mode : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H}
    {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F}
    (hf : IsMixedSobolevJet (d + 3) 2 form) {ζ : ℝ} {ψ : Phys → ℝ} (hψ : Continuous ψ)
    (cψ : HasCompactSupport ψ)
    (image : ∀ y, I (mixedPointValue form 0 y) = mixedPointValue mode 0 y) :
    I (axisAverage ζ ψ form) = axisAverage ζ ψ mode := by
  rw [axisAverage, ← I.integral_comp_comm (integrable_axisAverage hf hψ cψ), axisAverage]
  simp only [map_smul, image]

/-- A column supported where `g = 1` is not changed by multiplication with `g`. -/
theorem columnMult_eq_self {S : Lattice} {n : ℕ} {g : Rep n} {v : ColumnSpace' S n}
    (one : ∀ᵐ p ∂twoTagColumnMeasure S n, v p ≠ 0 → g p.2.2.2 = 1) : twoHoleColumnMult S g v = v := by
  refine Lp.ext ?_
  filter_upwards [twoHoleColumnMult_ae g v, one] with p h₁ h₂
  rw [h₁]
  by_cases h : v p = 0
  · rw [h, mul_zero]
  · rw [h₂ h, Complex.ofReal_one, one_mul]

/-- The conclusion of the cutoff argument for one average `v` and one function `θ` whose pairing
with `v` the multiplier `N` does not change. -/
theorem norm_inner_average_sq_le {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {I : F →L[ℂ] H} {N : F → F} {v θ : F}
    {K L E ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hE : 0 ≤ E) (hε : 0 ≤ ε) (energy : ‖N v‖ ^ 2 ≤
      (inner ℂ v (N (N v))).re + L / 2 * ‖I v‖ ^ 2)
    (contract : ∀ u, ‖I (N u)‖ ≤ ‖I u‖) (test : ‖inner ℂ (N (N v)) v‖ ≤ K * ‖I (N (N v))‖)
    (size : ‖I v‖ ≤ E * ε) (same : inner ℂ θ (N v) = inner ℂ θ v) :
    ‖inner ℂ θ v‖ ^ 2 ≤
      ‖θ‖ ^ 2 * ((K * E + L / 2 * E ^ 2) * ε + (K * E + L / 2 * E ^ 2) * ε ^ 2) := by
  have decay := norm_multiplier_average_sq_le hK hL energy ((contract _).trans (contract _))
    test size
  rw [← same]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (decay.trans ?_) (sq_nonneg _)
  have h₁ : 0 ≤ L / 2 * E ^ 2 * ε := by positivity
  have h₂ : 0 ≤ K * E * ε ^ 2 := by positivity
  nlinarith

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
  {hN : M.q * l ^ 3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {X Y : Cell} {δ shift : ℝ}

/-- The cutoff argument in the form domain. The hole cutoff is `1` where `h` is not `0`, and `θ`
is supported where `h` is `1`. -/
theorem norm_inner_average_sq_le_of_cutoff (Q : Γ.NormingExteriorForm hN gr X Y δ shift) {h : Rep n}
    (G : FirstDerivatives (Λ.supercell l hl) h) (sym : ∀ (π : Equiv.Perm (Fin n)) q, h (q ∘ π) = h q)
    (range : ∀ q, 0 ≤ h q ∧ h q ≤ 1) {K L E ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hε : 0 ≤ ε) (cost : ∀ q, ∑ i, ∑ j, (G.d i j q) ^ 2 ≤ L) {v θ : Q.Carrier}
    (test : ∀ Θ : Q.Carrier, (∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, Q.evaluation Θ p ≠ 0 →
      h p.2.2.2 ≠ 0) → ‖inner ℂ Θ v‖ ≤ K * ‖Q.evaluation Θ‖)
    (size : ‖Q.evaluation v‖ ≤ E * ε)
    (one : ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, Q.evaluation θ p ≠ 0 → h p.2.2.2 = 1) :
    ‖inner ℂ θ v‖ ^ 2 ≤
      ‖θ‖ ^ 2 * ((K * E + L / 2 * E ^ 2) * ε + (K * E + L / 2 * E ^ 2) * ε ^ 2) := by
  obtain ⟨mul, value, -, energy, fix⟩ := exists_formMultiplier Q G
    (fun q => by rw [abs_of_nonneg (range q).1]; exact (range q).2) sym hL cost
  refine norm_inner_average_sq_le (I := Q.evaluation) hK hL hE hε (energy v) (fun u => ?_)
    (test _ ?_) size (fix θ (columnMult_eq_self one) v)
  · rw [value]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [twoHoleColumnMult_ae h (Q.evaluation u)] with p hp
    rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (range _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (range _).2
  · rw [value]
    filter_upwards [twoHoleColumnMult_ae h (Q.evaluation (mul v))] with p hp nz zero
    exact nz (by rw [hp, zero, Complex.ofReal_zero, zero_mul])

end GroundCell

/-- **The averages in the form domain vanish with the trace in the column space.** The function
`θ` vanishes in the holes of four times the width of the cutoff and is supported where `f₀² + f₁²
≤ t²`. -/
theorem exists_axisAverage_test_le (M : NeutralMotif Λ) (c R : Phys) (d : ℕ)
    {δ a b C' Cp r r' C P t : ℝ} (hδ : 0 < δ) (hCp : 0 ≤ Cp) (hC : 0 ≤ C) (hr : 0 < r) (hra : r ≤ a)
    (hrb : r ≤ b) (hrr : r ≤ r') (hP : 0 ≤ P) (ht : 3 ≤ t) {N : ℕ} (hN : 1 ≤ N) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs : ℝ) {i last : ℕ} (hi : i ≤ last) {ψ : Phys → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ) (supp : tsupport ψ ⊆ ball 0 r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl) {hn : 2 ≤ M.q * l ^ 3}
      {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
      (Q : Γ.TagForm hn g c R ((8 * δ) / (2 : ℝ) ^ last) C'), JointPotentialMatrix Q b →
      ∀ F, IncrementJets Γ (Nat.sub_add_cancel hn).symm g η c R r_obs ((8 * δ) / (2 : ℝ) ^ last) a
        Cp N F →
      ∀ (f : Fin 2 → Rep (M.q * l ^ 3 - 2)) (G : ∀ k, FirstDerivatives (Λ.supercell l hl) (f k)),
        (∀ (π : Equiv.Perm (Fin (M.q * l ^ 3 - 2))) k q, f k (q ∘ π) = f k q) →
        (∀ q, (∑ p : Fin (M.q * l ^ 3 - 2) × Fin 3, ∑ k, ((G k).d p.1 p.2 q) ^ 2) ≤ P * f 0 q) →
        (∀ q, Γ.tagWeight η c R r_obs q ≤ normingJointSquare f q) →
      let T := symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i)
      ∀ {e : Fin (2 * d + 1)} {mode source form},
        Γ.LiftedModeJets hn g c R Q T d e r' C mode source form →
        Γ.AxisEquation hn g c R Q T d r' C mode source →
        ∀ {ε : ℝ}, (∀ y ∈ ball (0 : Phys) r, ‖mixedPointValue mode 0 y‖ ≤ ε) →
        ∀ θ : Q.Carrier,
          (∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) (M.q * l ^ 3 - 2), Q.evaluation θ p ≠ 0 →
            twoHoleSymbol (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
              (4 * ((8 * δ) / (2 : ℝ) ^ i) / l) _ p = 1 ∧ normingJointSquare f p.2.2.2 ≤ t ^ 2) →
          ‖inner ℂ θ (axisAverage (centreCharge M R) ψ form)‖ ^ 2 ≤
            ‖θ‖ ^ 2 * (B * ε + B * ε ^ 2) := by
  set w := (8 * δ) / (2 : ℝ) ^ i with hw
  have w0 : 0 < w := by positivity
  obtain ⟨L, hL, cutoff⟩ := exists_weight_cutoff Λ (b := 2 * w) (by positivity) hP
  obtain ⟨K, hK, test⟩ := exists_axisAverage_test M c R d (W := 2 * t ^ 2) (C' := C') hδ hCp
    (by positivity) hC hr hra hrb hrr hN η hη r_obs hi hψ cψ supp
  set E := ∫ y, |ψ y| * Real.exp (|centreCharge M R| * r)
  have hE : 0 ≤ E := integral_nonneg fun y => by positivity
  refine ⟨K * E + L / 2 * E ^ 2, by positivity, ?_⟩
  intro l hl Γ hn g Q mat F jets f G sym source weight T e mode source' form J axis ε small θ hθ
  have lp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  obtain ⟨h, H, symh, range, cost, one, live⟩ := cutoff l hl _ (reducePosition (Λ.supercell l hl) c)
    (reducePosition (Λ.supercell l hl) R) f G ht sym source
  refine norm_inner_average_sq_le_of_cutoff Q H symh range hK hL hE
    ((norm_nonneg _).trans (small 0 (mem_ball_self hr))) cost (fun Θ support => ?_) ?_ ?_
  · refine test Γ Q mat F jets J axis Θ (columnMult_eq_self ?_) ?_
    · filter_upwards [support] with p hp nz
      rw [tagWeightedMask_zero_eq]
      have := (live p (hp nz)).1
      exact twoHoleSmooth_eq_one (p := p) (by positivity) (by rwa [← mul_div_assoc])
    · filter_upwards [support] with p hp nz
      exact (weight _).trans (live p (hp nz)).2.le
  · rw [map_axisAverage Q.evaluation J.form_jet hψ.continuous cψ (J.evaluation_pointValue 0)]
    exact norm_axisAverage_le supp hψ.continuous cψ small
  · filter_upwards [hθ] with p hp nz
    refine one p ?_ (hp nz).2
    convert (hp nz).1 using 2
    ring

end ThermalCrystals.Ground
