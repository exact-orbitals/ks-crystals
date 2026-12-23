module

public import ThermalCrystals.StateMixture
public import ThermalCrystals.TaggedHessianAnchorTerms
public import ThermalCrystals.TaggedHessianHeat
public import ThermalCrystals.L2Norm

/-! # Sums over the plane waves for one shell of the count -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-! ### The shells of the count -/

section Shell
variable {S : Lattice} {n : ℕ}

theorem shell_sq_ae (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S n) :
    ∀ᵐ q ∂fermionConfigMeasure S n,
      ‖(countShell S n χ j u).val q‖^2 = shellCutoff j (∑ i, χ (q i).1) ^ 2 * ‖u.val q‖^2 := by
  filter_upwards [countMultiplier_ae S χ
    ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩ u]
    with q h
  change (countShell S n χ j u).val q = ((shellCutoff j (∑ i, χ (q i).1) : ℝ) : ℂ) * u.val q at h
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem shell_norm_sq (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S n) :
    ‖countShell S n χ j u‖^2 =
      ∫ q, shellCutoff j (∑ i, χ (q i).1) ^ 2 * ‖u.val q‖^2 ∂fermionConfigMeasure S n := by
  rw [show ‖countShell S n χ j u‖ = ‖(countShell S n χ j u).val‖ from rfl,
    ← integral_norm_sq_Lp]
  exact integral_congr_ae (shell_sq_ae χ j u)

theorem shell_norm_le (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S n) :
    ‖countShell S n χ j u‖^2 ≤ ‖u‖^2 := by
  rw [shell_norm_sq, show ‖u‖ = ‖u.val‖ from rfl, ← integral_norm_sq_Lp]
  refine integral_mono_of_nonneg (.of_forall fun q => by positivity) (Lp.memLp _).norm.integrable_sq
    (.of_forall fun q => ?_)
  exact mul_le_of_le_one_left (sq_nonneg _) (cutoff_sq_le_one j _)

theorem shell_norm_sum (χ : C(Cell,ℝ)) (hχ : ∀ x, 0 ≤ χ x) (F : Finset ℕ) (u : FermionSpace S n) :
    ∑ j ∈ F, ‖countShell S n χ j u‖^2 ≤ 5 * ‖u‖^2 := by
  simp only [shell_norm_sq]
  have hi := (Lp.memLp u.val).norm.integrable_sq
  rw [← integral_finsetSum _ fun j _ => truncated_integrable (S := S) χ j hi, show ‖u‖ = ‖u.val‖ from rfl,
    ← integral_norm_sq_Lp, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ => truncated_integrable (S := S) χ j hi) (hi.const_mul 5)
    fun q => ?_
  dsimp only
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (shell_overlap (Finset.sum_nonneg fun i _ => hχ _) F) (sq_nonneg _)

/-- The sum over the spins and plane waves of the squared norms after the moves is at most the
bound of the squared norms of the new orbitals times `∫ ∑ᵢ θ(xᵢ)² |v|²`. -/
theorem kinetic_modes (hN : 1 ≤ n) (θ : C(Cell,ℝ)) (g : Fin 2 → SpinOrbital S) {D : ℝ}
    (bd : ∀ s, ‖g s‖^2 ≤ D) (v : FermionSpace S n) :
    Summable (fun p : Fin 2 × (Fin 3 → ℤ) =>
        ‖taggedReplacement S (cutoffPlaneWave S θ p.1 p.2) (g p.1) n v‖^2) ∧
      ∑' p : Fin 2 × (Fin 3 → ℤ), ‖taggedReplacement S (cutoffPlaneWave S θ p.1 p.2) (g p.1) n v‖^2 ≤
        D * ∫ q, (∑ i, θ (q i).1 ^ 2) * ‖v.val q‖^2 ∂fermionConfigMeasure S n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  obtain ⟨sm, le⟩ := localized_replacement_sum S θ g bd v
  have ta : ‖timesAmplitude S n (θ.comp ⟨Prod.fst, continuous_fst⟩) v.val‖^2 =
      ∫ q, θ (q 0).1 ^ 2 * ‖v.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
    rw [← integral_norm_sq_Lp]
    refine integral_congr_ae ?_
    filter_upwards [timesAmplitude_ae S n (θ.comp ⟨Prod.fst, continuous_fst⟩) v.val] with q hq
    rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  have perm := sum_window_perm (fun i k => mass_window_perm v.val v.prop (fun x => θ x ^ 2) i k) 0
  have key : ((n:ℝ)+1) * ‖timesAmplitude S n (θ.comp ⟨Prod.fst, continuous_fst⟩) v.val‖^2 =
      ∫ q, (∑ i, θ (q i).1 ^ 2) * ‖v.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
    rw [ta]
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => cut_sq_integrable θ i v.val, perm]
    push_cast; ring
  exact ⟨sm, le.trans_eq (congrArg (D * ·) key)⟩

theorem tagSum_integrable (θ : C(Cell,ℝ)) (w : SpaceSpinL2 S n) :
    Integrable (fun q => (∑ i, θ (q i).1 ^ 2) * ‖w q‖^2) (fermionConfigMeasure S n) := by
  simp only [Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => cut_sq_integrable θ i w

end Shell

/-! ### Elementary sums -/

theorem fin_two_tsum {ι : Type*} (g : ι → ℝ) (hg : ∀ p, 0 ≤ g p) (sg : Summable g) :
    Summable (fun e : Fin 2 × ι => g e.2) ∧ ∑' e : Fin 2 × ι, g e.2 = 2 * ∑' p, g p := by
  have hs : Summable (fun e : Fin 2 × ι => g e.2) :=
    (summable_prod_of_nonneg (fun e => hg e.2)).mpr ⟨fun _ => sg, Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' (fun _ => sg), tsum_fintype, Fin.sum_univ_two]
  ring

theorem average_le {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) {b : ℝ} (h : ∀ k, X k ≤ b) :
    ((n:ℝ))⁻¹ * ∑ k, X k ≤ b := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc ((n:ℝ))⁻¹ * ∑ k, X k ≤ ((n:ℝ))⁻¹ * ∑ _k : Fin n, b :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h k) (by positivity)
    _ = b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn'.ne', one_mul]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-! ### The reverse moves -/

/-- The reverse moves are at most the squared norm of the removed orbital times the mass of the
shell. -/
theorem StateMixture.heat_column_le (B : StateMixture M β l hl) (f g : SpinOrbital S) (unit : ‖g‖ = 1)
    (χ : C(Cell,ℝ)) (j : ℕ)
    (sf : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → f t = 0)
    (sg : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → g t = 0) {K : ℝ} (mf : ‖f‖^2 ≤ K) :
    (∑' t, B.weight t *
      ‖(truncatedReplacement S N f g χ ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩).adjoint (B.ψ t)‖^2) ≤
      K * ∑' t, B.weight t * ‖countShell S N χ j (B.fermionKet t)‖^2 := by
  let p := B.weight
  have hp (t : ℕ) : 0 ≤ p t := (B.weight_nonneg _)
  have unitψ (t : ℕ) : ‖B.fermionKet t‖ = 1 := B.ortho.1 t
  have sG : Summable (fun t => p t * ‖countShell S N χ j (B.fermionKet t)‖^2) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (hp t) (sq_nonneg _))
      (fun t => by
        have := shell_norm_le χ j (B.fermionKet t)
        rw [unitψ t, one_pow] at this
        exact mul_le_of_le_one_right (hp t) this)
      (B.weight_sum.summable)
  have bound (t : ℕ) : p t *
      ‖(truncatedReplacement S N f g χ ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩).adjoint (B.ψ t)‖^2 ≤
      K * (p t * ‖countShell S N χ j (B.fermionKet t)‖^2) := by
    have h := truncatedReplacement_reverse S f g unit χ ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩ sf sg
      (B.fermionKet t)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at h2
    have hK : 0 ≤ ‖countShell S N χ j (B.fermionKet t)‖^2 := sq_nonneg _
    calc p t * ‖(truncatedReplacement S N f g χ ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩).adjoint
          (B.ψ t)‖^2 ≤ p t * (‖f‖^2 * ‖countShell S N χ j (B.fermionKet t)‖^2) :=
          mul_le_mul_of_nonneg_left h2 (hp t)
      _ ≤ p t * (K * ‖countShell S N χ j (B.fermionKet t)‖^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mf hK) (hp t)
      _ = _ := by ring
  have sR := sG.mul_left K
  have sL := Summable.of_nonneg_of_le (fun t => mul_nonneg (hp t) (sq_nonneg _)) bound sR
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum bound sL sR

end ThermalCrystals.Interacting
