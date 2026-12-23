module

public import ThermalCrystals.CountShellFacts
public import ThermalCrystals.TaggedHessianKineticCosts
public import ThermalCrystals.TaggedHessianCutoffCost
public import ThermalCrystals.L2Norm

/-! # The commutator with the localization of the plane waves

In the commutator of a move with the kinetic energy, the cutoff of the localized plane wave is
differentiated. Summed over the plane waves, the squares of these terms are the number of
electrons times the squared norm of a first-order operator applied to the wave function. Where the
cutoff of the tagged electron is not constant, the function of the count is constant in its
position, so only the cutoff is differentiated. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier


/-- The sum over the spins and plane waves of the squared terms in which the cutoff is
differentiated. -/
theorem cutoff_commutator_modes {S : Lattice} {N : ℕ} (hN : 1 ≤ N) (θ : WeightedDerivatives.Profile S)
    (g : Fin 2 → SpinOrbital S) (unit : ∀ s, ‖g s‖ = 1) (u : FermionSpace S N) (hu : sectorMemH2 S u.val) :
    let T (p : Fin 2 × (Fin 3 → ℤ)) :=
      ((S.kin 0 p.2 : ℝ) : ℂ) • taggedReplacement S (cutoffPlaneWave S θ.val p.1 p.2) (g p.1) N u -
        taggedReplacement S (kineticOrbital S (cutoffPlaneWave S θ.val p.1 p.2) (clipped_mode_graph S θ p.1 p.2))
          (g p.1) N u
    Summable (fun p => ‖T p‖^2) ∧
      ∑' p, ‖T p‖^2 ≤ (N:ℝ) * ‖correction S (ForceBalance.tagCutJet ⟨0, hN⟩ θ) u.val‖^2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  intro T
  have h := cutoff_kinetic_sum S θ g unit u hu
  have eq (p : Fin 2 × (Fin 3 → ℤ)) : ‖T p‖^2 = ‖taggedReplacement S (kineticOrbital S
      (cutoffPlaneWave S θ.val p.1 p.2) (clipped_mode_graph S θ p.1 p.2)) (g p.1) (n+1) u -
      (S.kin 0 p.2 : ℂ) • (taggedReplacement S (cutoffPlaneWave S θ.val p.1 p.2) (g p.1) (n+1) u)‖^2 := by
    rw [← norm_neg]; congr 2; simp only [T, neg_sub]
  simp only [eq]
  push_cast
  exact h

theorem cut_sq_integrable {S : Lattice} {N : ℕ} (f : C(Cell,ℝ)) (i0 : Fin N) (w : SpaceSpinL2 S N) :
    Integrable (fun q : SectorConfig N => f (q i0).1 ^ 2 * ‖w q‖^2) (fermionConfigMeasure S N) := by
  have hx : Integrable (fun q => ‖w q‖^2) (fermionConfigMeasure S N) := (Lp.memLp _).norm.integrable_sq
  have meas : Measurable (fun q : SectorConfig N => f (q i0).1 ^ 2) :=
    (f.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i0))).pow_const 2
  exact hx.bdd_mul meas.aestronglyMeasurable (c := ‖f‖^2) (.of_forall fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (q i0).1) 2)

theorem cutoff_continuous {N : ℕ} (χ : C(Cell,ℝ)) (j : ℕ) :
    Continuous (fun q : SectorConfig N => shellCutoff j (∑ k, χ (q k).1) ^ 2) :=
  ((shellCutoff_smooth j).continuous.comp (continuous_finsetSum _ fun k _ =>
    χ.continuous.comp (continuous_fst.comp (continuous_apply k)))).pow 2

theorem cutoff_sq_le_one (j : ℕ) (m : ℝ) : shellCutoff j m ^ 2 ≤ 1 :=
  pow_le_one₀ (shellCutoff_nonneg j m) (shellProfile_range _).2

theorem truncated_integrable {S : Lattice} {N : ℕ} (χ : C(Cell,ℝ)) (j : ℕ) {X : SectorConfig N → ℝ}
    (hX : Integrable X (fermionConfigMeasure S N)) :
    Integrable (fun q => shellCutoff j (∑ k, χ (q k).1) ^ 2 * X q) (fermionConfigMeasure S N) :=
  hX.bdd_mul (cutoff_continuous χ j).aestronglyMeasurable (c := 1) (.of_forall fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact cutoff_sq_le_one j _)

theorem half_six_sq (z w : Fin 3 → ℂ) :
    ‖(-(1/2:ℂ)) * ∑ a, (z a + 2 * w a)‖^2 ≤ (3/2) * ∑ a, (‖z a‖^2 + 4 * ‖w a‖^2) := by
  have h1 : ‖∑ a, (z a + 2 * w a)‖ ≤ ∑ a, (‖z a‖ + 2 * ‖w a‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul]; norm_num
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_mul, mul_pow, show ‖(-(1/2:ℂ))‖ = 1/2 by norm_num]
  simp only [Fin.sum_univ_three] at h2 ⊢
  nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖), sq_nonneg (‖z 0‖ - ‖z 2‖), sq_nonneg (‖z 1‖ - ‖z 2‖),
    sq_nonneg (‖z 0‖ - 2*‖w 0‖), sq_nonneg (‖z 0‖ - 2*‖w 1‖), sq_nonneg (‖z 0‖ - 2*‖w 2‖),
    sq_nonneg (‖z 1‖ - 2*‖w 0‖), sq_nonneg (‖z 1‖ - 2*‖w 1‖), sq_nonneg (‖z 1‖ - 2*‖w 2‖),
    sq_nonneg (‖z 2‖ - 2*‖w 0‖), sq_nonneg (‖z 2‖ - 2*‖w 1‖), sq_nonneg (‖z 2‖ - 2*‖w 2‖),
    sq_nonneg (‖w 0‖ - ‖w 1‖), sq_nonneg (‖w 0‖ - ‖w 2‖), sq_nonneg (‖w 1‖ - ‖w 2‖)]

/-- The squared commutator for a wave function restricted to one shell of the count: only the
cutoff of the tagged electron is differentiated. -/
theorem shell_correction_le {S : Lattice} {N : ℕ} (hN : 1 ≤ N) (χ θ : WeightedDerivatives.Profile S)
    (plateau : ∀ a y, (χ.d a y = 0 ∧ χ.dd a y = 0) ∨ (θ.val y = 0 ∧ θ.d a y = 0)) (j : ℕ)
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    ‖correction S (ForceBalance.tagCutJet ⟨0, hN⟩ θ)
        (mult S (mapRep (shellCutoff j) (shellCutoff_smooth j).continuous (profileCount (N := N) χ.val)) u)‖^2 ≤
      (3/2) * ∑ a, ∫ q, shellCutoff j (∑ k, χ.val (q k).1) ^ 2 *
        (θ.dd a (q ⟨0, hN⟩).1 ^ 2 * ‖u q‖^2 + 4 * (θ.d a (q ⟨0, hN⟩).1 ^ 2 *
          ‖WeightedDerivatives.first S u ⟨0, hN⟩ a q‖^2)) ∂fermionConfigMeasure S N := by
  let i0 : Fin N := ⟨0, hN⟩
  let μ := fermionConfigMeasure S N
  let G := mapRep (shellCutoff j) (shellCutoff_smooth j).continuous (profileCount (N := N) χ.val)
  let Gj := scalarJet (profileCountJet (N := N) χ) (shellCutoff_smooth j)
  let v := mult S G u
  have hc := correction_ae S (ForceBalance.tagCutJet i0 θ) v
  have hv := mult_ae S G u
  have hf (a : Fin 3) := (directional_product S Gj u hu i0 a).1
  have hfa : ∀ᵐ q ∂μ, ∀ a, WeightedDerivatives.first S v i0 a q =
      (Gj.d i0 a q : ℂ) * u q + (G q : ℂ) * WeightedDerivatives.first S u i0 a q := by
    rw [ae_all_iff]; intro a
    filter_upwards [Lp.coeFn_add (mult S (Gj.d i0 a) u) (mult S G (WeightedDerivatives.first S u i0 a)),
      mult_ae S (Gj.d i0 a) u, mult_ae S G (WeightedDerivatives.first S u i0 a)] with q h1 h2 h3
    change WeightedDerivatives.first S (mult S G u) i0 a q = _
    rw [hf a, h1, Pi.add_apply, h2, h3]
  have point : ∀ᵐ q ∂μ, ‖correction S (ForceBalance.tagCutJet i0 θ) v q‖^2 ≤
      (3/2) * ∑ a, shellCutoff j (∑ k, χ.val (q k).1) ^ 2 *
        (θ.dd a (q i0).1 ^ 2 * ‖u q‖^2 + 4 * (θ.d a (q i0).1 ^ 2 * ‖WeightedDerivatives.first S u i0 a q‖^2)) := by
    filter_upwards [hc, hv, hfa] with q h1 h2 h3
    rw [h1]
    have red : (∑ i, ∑ a, (((ForceBalance.tagCutJet i0 θ).dd i a q : ℂ) * v q +
        2 * ((ForceBalance.tagCutJet i0 θ).d i a q : ℂ) * WeightedDerivatives.first S v i a q)) =
        ∑ a, ((θ.dd a (q i0).1 : ℂ) * v q + 2 * ((θ.d a (q i0).1 : ℂ) * WeightedDerivatives.first S v i0 a q)) := by
      rw [Finset.sum_eq_single i0]
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp [ForceBalance.tagCutJet, ForceBalance.tagCut]; ring
      · intro i _ hi
        have : i0 ≠ i := fun h => hi h.symm
        simp [ForceBalance.tagCutJet, this]
      · simp
    rw [red]
    refine (half_six_sq _ _).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have gv : (G q : ℝ) = shellCutoff j (∑ k, χ.val (q k).1) := by
      simp [G, mapRep, profileCount_value]
    have cross : θ.d a (q i0).1 * Gj.d i0 a q = 0 := by
      have : Gj.d i0 a q = deriv (shellCutoff j) (profileCount χ.val q) * χ.d a (q i0).1 := rfl
      rw [this]
      rcases plateau a (q i0).1 with h | h
      · rw [h.1]; ring
      · rw [h.2]; ring
    rw [h2, h3 a]
    have e : (θ.d a (q i0).1 : ℂ) * ((Gj.d i0 a q : ℂ) * u q + (G q : ℂ) * WeightedDerivatives.first S u i0 a q) =
        ((θ.d a (q i0).1 * G q : ℝ) : ℂ) * WeightedDerivatives.first S u i0 a q := by
      have : ((θ.d a (q i0).1 : ℂ) * (Gj.d i0 a q : ℂ)) = 0 := by exact_mod_cast cross
      push_cast; linear_combination u q * this
    rw [e, show (θ.dd a (q i0).1 : ℂ) * ((G q : ℂ) * u q) = ((θ.dd a (q i0).1 * G q : ℝ) : ℂ) * u q by
      push_cast; ring]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, gv]
    ring
  have iX (a : Fin 3) : Integrable (fun q => θ.dd a (q i0).1 ^ 2 * ‖u q‖^2 +
      4 * (θ.d a (q i0).1 ^ 2 * ‖WeightedDerivatives.first S u i0 a q‖^2)) μ :=
    (cut_sq_integrable (θ.dd a) i0 u).add ((cut_sq_integrable (θ.d a) i0 _).const_mul 4)
  have iR (a : Fin 3) := truncated_integrable (S := S) χ.val j (iX a)
  calc ‖correction S (ForceBalance.tagCutJet i0 θ) v‖^2
      = ∫ q, ‖correction S (ForceBalance.tagCutJet i0 θ) v q‖^2 ∂μ := (integral_norm_sq_Lp _).symm
    _ ≤ ∫ q, (3/2) * ∑ a, shellCutoff j (∑ k, χ.val (q k).1) ^ 2 *
        (θ.dd a (q i0).1 ^ 2 * ‖u q‖^2 + 4 * (θ.d a (q i0).1 ^ 2 * ‖WeightedDerivatives.first S u i0 a q‖^2)) ∂μ :=
        integral_mono_ae (Lp.memLp _).norm.integrable_sq
          ((integrable_finsetSum _ fun a _ => iR a).const_mul _) point
    _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ => iR a]

theorem countShell_val {S : Lattice} {N : ℕ} (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S N) :
    (countShell S N χ j u).val =
      mult S (mapRep (shellCutoff j) (shellCutoff_smooth j).continuous (profileCount (N := N) χ)) u.val := by
  apply Lp.ext
  have hs := countMultiplier_ae S χ
    ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩ u
  filter_upwards [hs, mult_ae S (mapRep (shellCutoff j) (shellCutoff_smooth j).continuous (profileCount (N := N) χ)) u.val]
    with q h₁ h₂
  change (countShell S N χ j u).val q = ((shellCutoff j (∑ i, χ (q i).1) : ℝ) : ℂ) * u.val q at h₁
  rw [h₁, h₂]
  simp [mapRep, profileCount_value]

end ThermalCrystals.Interacting
