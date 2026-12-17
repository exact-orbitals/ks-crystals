import ThermalCrystals.Uniqueness.Heat
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- A first moment of an exponential on a fixed lower half-line is dominated
by an exponential with half the decay rate. -/
theorem abs_mul_exp_le {β C x : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hx : -C ≤ x) :
    |x| * Real.exp (-(β*x)) ≤
      ((2/β+C)*Real.exp (β/2*C)) * Real.exp (-(β/2*x)) := by
  let y := β/2*(x+C)
  have hy : 0 ≤ y := mul_nonneg (by positivity) (by linarith)
  have he : 1 ≤ Real.exp y := Real.one_le_exp_iff.mpr hy
  have hlin : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hbound : x+C ≤ (2/β)*Real.exp y := by
    have hh := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2/β by positivity)
    dsimp [y] at hh
    rw [← mul_assoc, show (2/β)*(β/2) = 1 by field_simp, one_mul] at hh
    exact hh
  have habs : |x| ≤ x+2*C := (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hbound' : |x| ≤ (2/β+C)*Real.exp y := by
    nlinarith [mul_le_mul_of_nonneg_left he hC]
  have hh := mul_le_mul_of_nonneg_right hbound' (Real.exp_pos (-(β*x))).le
  calc
    _ ≤ (2/β+C)*Real.exp y*Real.exp (-(β*x)) := hh
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [y]
      ring

/-- Heat summability gives FD trace, signed energy and entropy summability.
The lower bound controls the negative energy half-line explicitly. -/
theorem fd_spectral_summability {ι : Type*} (ε : ι → ℝ) {β : ℝ} (hβ : 0 < β)
    (μ C : ℝ) (hC : 0 ≤ C) (hε : ∀ i, -C ≤ ε i)
    (hheat : ∀ t > (0 : ℝ), Summable fun i => Real.exp (-(t*ε i))) :
    Summable (fun i => fd β μ (ε i)) ∧
    Summable (fun i => ε i * fd β μ (ε i)) ∧
    Summable (fun i => fdEntropy (fd β μ (ε i))) ∧
    Summable (fun i => (ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β) := by
  have ht : Summable (fun i => fd β μ (ε i)) :=
    Summable.of_nonneg_of_le (fun _ => (fd_pos _ _ _).le)
      (fun i => fd_le_two_exp β μ (ε i)) ((hheat β hβ).mul_left _)
  have hE : Summable (fun i => ε i * fd β μ (ε i)) := by
    apply Summable.of_norm_bounded
      ((hheat (β/2) (by positivity)).mul_left
        ((2*Real.exp (β*μ))*((2/β+C)*Real.exp (β/2*C))))
    intro i
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (fd_pos _ _ _).le]
    calc
      _ ≤ |ε i| * (2*Real.exp (β*μ)*Real.exp (-(β*ε i))) :=
        mul_le_mul_of_nonneg_left (fd_le_two_exp β μ (ε i)) (abs_nonneg _)
      _ = (2*Real.exp (β*μ))*(|ε i| *Real.exp (-(β*ε i))) := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (abs_mul_exp_le hβ hC (hε i))
          (show 0 ≤ 2*Real.exp (β*μ) by positivity)
        simpa only [mul_assoc] using hh
  have hG : Summable (fun i => (ε i - μ) * fd β μ (ε i) - fdEntropy (fd β μ (ε i)) / β) := by
    apply Summable.of_norm_bounded ((hheat β hβ).mul_left ((2/β)*Real.exp (β*μ)))
    intro i
    rw [fd_gibbs_value hβ μ (ε i), norm_mul, Real.norm_eq_abs,
      abs_of_neg (neg_neg_of_pos (div_pos (by norm_num) hβ) : -(2/β) < 0)]
    have hlog : 0 ≤ Real.log (1 + Real.exp (-(β*(ε i-μ)))) :=
      Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hlog]
    have hh := Real.log_le_sub_one_of_pos
      (show 0 < 1+Real.exp (-(β*(ε i-μ))) by positivity)
    calc
      _ ≤ (2/β)*Real.exp (-(β*(ε i-μ))) := by nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2/β by positivity)]
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hshift : Summable (fun i => (ε i-μ)*fd β μ (ε i)) := by
    convert hE.sub (ht.mul_left μ) using 1; funext i; ring
  have hS : Summable (fun i => fdEntropy (fd β μ (ε i))) := by
    convert (hshift.sub hG).mul_left β using 1
    funext i
    field_simp [hβ.ne']
    ring
  exact ⟨ht,hE,hS,hG⟩

/-- All Gibbs scalar series are summable for every canonical Kato eigenbasis. -/
theorem kato_fd_summability (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    {v : Cell → ℝ} (hv : ThermalCrystals.Kato L v) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (E : Eigenbasis L v κ) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    Summable (fun i => fd β μ (E.ε i)) ∧
    Summable (fun i => E.ε i * fd β μ (E.ε i)) ∧
    Summable (fun i => fdEntropy (fd β μ (E.ε i))) ∧
    Summable (fun i => (E.ε i-μ)*fd β μ (E.ε i)-fdEntropy (fd β μ (E.ε i))/β) := by
  obtain ⟨a,ha,C,hC,hheat⟩ := kato_uniform_heat_trace L hInput hv
  obtain ⟨D,hD,hlower⟩ := kato_uniform_eigenvalue_lower L hInput hv
  exact fd_spectral_summability E.ε hβ μ D hD (hlower κ hκ E)
    (fun t ht => (hheat κ hκ E t ht).1)

/-- The Kato FD state has finite canonical H1 energy, before any potential or
entropy cancellation. -/
theorem kato_fd_h1_summable (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    {v : Cell → ℝ} (hv : ThermalCrystals.Kato L v) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (E : Eigenbasis L v κ) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    Summable fun i => fd β μ (E.ε i) *
      (∑' n : Fin 3 → ℤ, (1+∑ j, (n j : ℝ)^2)*‖coeff (E.φ i) n‖^2) := by
  obtain ⟨a,ha,C,hC,hb⟩ := kato_uniform_h1_coercivity L hInput hv
  obtain ⟨ht,hE,hS,hG⟩ := kato_fd_summability L hInput hv hκ E hβ μ
  have hmajor : Summable fun i => (E.ε i*fd β μ (E.ε i)+C*fd β μ (E.ε i))/a :=
    (hE.add (ht.mul_left C)).div_const a
  apply Summable.of_nonneg_of_le
    (fun i => mul_nonneg (fd_pos _ _ _).le (tsum_nonneg fun n => by positivity))
    (fun i => ?_) hmajor
  have hh := hb κ hκ _ (E.eigen i).1.1
  rw [eigenbasis_integral_norm_sq] at hh
  have he := congrArg Complex.re ((E.eigen i).2 _ (E.eigen i).1)
  rw [E.orthonormal i i, ite_eq_left rfl, mul_one, Complex.ofReal_re] at he
  rw [he, mul_one] at hh
  apply (le_div_iff₀ ha).mpr
  have hm := mul_le_mul_of_nonneg_left hh (fd_pos β μ (E.ε i)).le
  nlinarith
end ThermalCrystals.Uniqueness
