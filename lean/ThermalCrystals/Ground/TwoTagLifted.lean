module

public import ThermalCrystals.Ground.ForcingBound
public import ThermalCrystals.Ground.LiftedUniform
public import ThermalCrystals.Ground.WeakEquations
public import ThermalCrystals.Ground.TwoTagHighDegree

/-! Uniform regularity of the lifted two-tag modes, their equations on slices and through both axes,
and the bound on the high angular degrees. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped InnerProductSpace
namespace ThermalCrystals.Ground

/-- The seminorms of a jet grow with the domain. -/
theorem IsHilbertSobolevJetOn.localJetNormSq_le {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {U V : Set (EuclideanSpace ℝ (Fin n))} (sub : U ⊆ V)
    {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H} (h : IsHilbertSobolevJetOn V p J) :
    localJetNormSq U J p ≤ localJetNormSq V J p := by
  have main : ∀ k w, k + w.length ≤ p → localJetIntegral U J k w ≤ localJetIntegral V J k w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      exact integral_mono_measure (Measure.restrict_mono sub le_rfl)
        (ae_of_all _ fun _ => sq_nonneg _)
        ((h.memLp w (by simpa using hw)).integrable_norm_pow (by norm_num))
    | succ k ih =>
      exact fun w hw => Finset.sum_le_sum fun i _ => ih (i :: w) (by
        simp only [List.length_cons]
        omega)
  exact Finset.sum_le_sum fun k hk => main k [] (by
    have := Finset.mem_range.mp hk
    simp only [List.length_nil]
    omega)

/-- A jet on a larger domain is a jet on a smaller one. -/
theorem IsHilbertSobolevJetOn.restrict {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {U V : Set (EuclideanSpace ℝ (Fin n))} (sub : U ⊆ V)
    {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H} (h : IsHilbertSobolevJetOn V p J) :
    IsHilbertSobolevJetOn U p J :=
  ⟨fun w hw => (h.memLp w hw).mono_measure (Measure.restrict_mono sub le_rfl),
    fun w hw φ hφ hc hs v => h.weak w hw φ hφ hc (hs.trans sub) v⟩

namespace GroundCell
open Interacting Transport LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}

theorem HighDegreeBound.mono {hn : 2 ≤ M.q * l ^ 3} {c R : Phys}
    {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} {k : ℕ} {r r' C C' : ℝ}
    (h : Γ.HighDegreeBound hn c R T k r C) (hr : r' ≤ r) (hC : 0 ≤ C) (le : C ≤ C') :
    Γ.HighDegreeBound hn c R T k r' C' := by
  obtain ⟨J, h⟩ := h
  have sub {n : ℕ} : ball (0 : EuclideanSpace ℝ (Fin n)) r' ⊆ ball 0 r := ball_subset_ball hr
  refine ⟨J, h.mono fun x h hx => ?_⟩
  obtain ⟨jet, value, bound⟩ := h (sub hx)
  refine ⟨jet.restrict sub, value.mono fun y h hy => h (sub hy), ?_⟩
  refine (jet.localJetNormSq_le sub).trans (bound.trans (pow_le_pow_left₀ (by positivity) ?_ 2))
  exact mul_le_mul_of_nonneg_right le (by positivity)

/-- For a mask without weights, the lifted modes satisfy the hypotheses of the tested slice and
joint equations. -/
theorem LiftedModeData.equation (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r_obs δ : ℝ) (i : ℕ) {hn : 2 ≤ M.q * l ^ 3}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w C' : ℝ}
    {Q : Γ.TagForm hn g c R w C'} {d : ℕ} {a : Fin (2 * d + 1)} {r C : ℝ}
    (h : Γ.LiftedModeData hn c R Q
      (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i)) d a r C) :
    ∃ mode source form A, LiftedEquation Γ hn g c R Q
      (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i)) d a r C mode source form
        A := by
  obtain ⟨mode, source, form, A, jets, axis, law⟩ := h
  exact ⟨mode, source, form, A, {
    jets := jets
    axis := axis
    linear := fun x => (twoHoleColumnMult (Λ.supercell l hl) _).map_smul Complex.I x
    symm := symbolMult_symm _
    test := fun Θ fixed => localTest Γ η hη c R r_obs δ Q i fixed
    law := law }⟩

end GroundCell

open GroundCell in
/-- The lifted regularity of the two-tag column with its slice equations, joint equation and
high-degree bound. -/
theorem two_tag_lifted_regularity :
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys}, c ≠ R → ∀ {δ : ℝ}, 0 < δ → ∀ d₀ I₀ : ℕ,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C' : ℝ, 0 ≤ C' → ∀ b : ℝ, 0 < b →
    ∃ a > (0:ℝ), ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r_obs : ℝ, 0 < r_obs → r_obs < a →
    ∃ r > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
      (Q : Γ.TagForm hn g c R ((8 * δ) / (2:ℝ) ^ n) C'), JointPotentialMatrix Q b →
      (∀ i ≤ I₀, ∀ p q : ℝ, |p| ≤ I₀ → |q| ≤ I₀ →
        let T := symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ p q i)
        Γ.HighDegreeBound hn c R T (d₀ + 1) r C ∧
        ∀ d ≤ d₀, ∀ a : Fin (2 * d + 1), ∃ mode source form,
          Γ.LiftedModeJets hn g c R Q T d a r C mode source form ∧
          (p = 0 → q = 0 → Γ.AxisEquation hn g c R Q T d r C mode source)) ∧
      ∀ i ≤ I₀, ∀ d ≤ d₀, ∀ a : Fin (2 * d + 1),
        Γ.ChartEquation hn g c R Q
          (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i)) d a r := by
  intro Λ M c R ne δ hδ d₀ I₀
  obtain ⟨n₀, modes⟩ := exists_lifted_modes M ne hδ d₀ I₀
  obtain ⟨a₁, ha₁, high⟩ := exists_high_degree_bound M ne hδ d₀ I₀
  refine ⟨n₀, fun n hn₀ C' _ b hb => ?_⟩
  obtain ⟨a₂, ha₂, modes⟩ := modes n hn₀ C' b hb
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun η ρ hη hρ r_obs hro hroa => ?_⟩
  obtain ⟨r₁, hr₁, C₁, hC₁, l₁, high⟩ := high η hη (hρ.trans (min_le_left _ _)) r_obs hro
    (hroa.trans_le (min_le_left _ _))
  obtain ⟨r₂, hr₂, C₂, hC₂, l₂, modes⟩ := modes η hη (hρ.trans (min_le_right _ _)) r_obs hro
    (hroa.trans_le (min_le_right _ _))
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  choose K hK forcing using fun d : ℕ =>
    exists_forcing_bound d (centreCharge M R) (twoHoleKappa (centreCharge M c) d) hr
  have sum : 0 ≤ ∑ d ∈ Finset.range (d₀ + 1), K d * C₂ :=
    Finset.sum_nonneg fun d _ => mul_nonneg (hK d) hC₂
  refine ⟨min r₁ r₂, hr, C₁ + C₂ + ∑ d ∈ Finset.range (d₀ + 1), K d * C₂, by positivity,
    max l₁ l₂, fun l hL hl Γ hn g Q mat => ?_⟩
  replace high := high l ((le_max_left _ _).trans hL) hl Γ hn g
  replace modes := fun i hi p q hp hq d hd a =>
    (modes l ((le_max_right _ _).trans hL) hl Γ hn g Q mat i hi p q hp hq d hd a).mono
      (min_le_right r₁ r₂) hC₂ le_rfl
  have zero : |(0:ℝ)| ≤ I₀ := by simp
  refine ⟨fun i hi p q hp hq => ⟨?_, fun d hd a => ?_⟩, fun i hi d hd a => ?_⟩
  · exact (high i hi p q hp hq).mono (min_le_left _ _) hC₁ (by linarith)
  · by_cases plain : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := plain
      obtain ⟨mode, source, form, A, eq⟩ :=
        LiftedModeData.equation η hη r_obs δ i (modes i hi 0 0 hp hq d hd a)
      refine ⟨mode, source, form, eq.jets.mono le_rfl hC₂ (by linarith), fun _ _ => ?_⟩
      obtain ⟨J, jet, value, bound⟩ := forcing d mode source C₂ hC₂ eq.jets.mode_jet
        eq.jets.mode_bound eq.jets.source_jet eq.jets.source_bound
      refine eq.axisEquation ⟨J, jet, value, bound.trans (pow_le_pow_left₀
        (mul_nonneg (hK d) hC₂) ?_ 2)⟩
      have := Finset.single_le_sum (f := fun d => K d * C₂)
        (fun d _ => mul_nonneg (hK d) hC₂) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
      linarith
    · obtain ⟨mode, source, form, A, jets, -⟩ := modes i hi p q hp hq d hd a
      exact ⟨mode, source, form, jets.mono le_rfl hC₂ (by linarith),
        fun hp hq => absurd ⟨hp, hq⟩ plain⟩
  · obtain ⟨mode, source, form, A, eq⟩ :=
      LiftedModeData.equation η hη r_obs δ i (modes i hi 0 0 zero zero d hd a)
    exact eq.chartEquation

end ThermalCrystals.Ground
