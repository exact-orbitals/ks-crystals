import ThermalCrystals.CutoffCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Derivatives of the spectator multiplier

A partial derivative
holds every coordinate but the tagged one fixed. The estimates use the same positive
parameter as the multiplier and hold for every finite set of coordinate labels.
-/

open Filter Function InnerProductSpace Set
open scoped ContDiff InnerProductSpace Laplacian

noncomputable section
namespace ThermalCrystals

/-- The kinetic spectator weight on a finite configuration. -/
def spectatorWeight {ι : Type*} [Fintype ι] (ε : ℝ) (h : Phys → ℝ) (X : ι → Phys) : ℝ :=
  Real.exp (-ε * (∑ i, h (X i) ^ 4))

private theorem fderiv_scalar_comp {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t)
    {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u) (x : Phys) :
    fderiv ℝ (F ∘ u) x = F' (u x) • fderiv ℝ u x :=
  ((hF (u x)).comp_hasFDerivAt x ((hu.differentiable (by simp) x).hasFDerivAt)).fderiv

private theorem gradient_scalar_comp {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t)
    {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u) (x : Phys) :
    gradient (F ∘ u) x = F' (u x) • gradient u x := by
  simp only [gradient, fderiv_scalar_comp hF hu, map_smul]

private theorem laplacian_scalar_comp {F F' F'' : ℝ → ℝ}
    (hFs : ContDiff ℝ ∞ F) (hF's : ContDiff ℝ ∞ F')
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : ∀ t, HasDerivAt F' (F'' t) t)
    {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u) (x : Phys) :
    Δ (F ∘ u) x = F'' (u x) * ‖gradient u x‖ ^ 2 + F' (u x) * Δ u x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdir (v : Phys) :
      fderiv ℝ (fun y => fderiv ℝ (F ∘ u) y v) x v =
        F'' (u x) * (fderiv ℝ u x v) ^ 2 +
          F' (u x) * fderiv ℝ (fun y => fderiv ℝ u y v) x v := by
    simp_rw [fderiv_scalar_comp hF hu, smul_apply, smul_eq_mul]
    change fderiv ℝ ((F' ∘ u) * (fun y => fderiv ℝ u y v)) x v = _
    rw [AdjointCoulomb.directional_mul (hF's.comp hu) (CoulombSystems.LocalH1.contDiff_dir hu v),
      fderiv_scalar_comp hF' hu, smul_apply, smul_eq_mul]
    simp only [Function.comp_apply]
    ring
  rw [CoulombSystems.LocalH1.laplacian_eq_sum_dir ((hFs.comp hu).of_le (by simp)),
    CoulombSystems.LocalH1.laplacian_eq_sum_dir (hu.of_le (by simp)),
    ← real_inner_self_eq_norm_sq, CoulombSystems.LocalH1.inner_gradient_eq_sum]
  change (∑ i, fderiv ℝ (fun y => fderiv ℝ (F ∘ u) y (e i)) x (e i)) = _
  simp_rw [hdir, Finset.sum_add_distrib, ← Finset.mul_sum, pow_two, e]

private theorem fourth_power_derivatives {h : Phys → ℝ} (hh : ContDiff ℝ ∞ h) (x : Phys) :
    gradient (fun y => h y ^ 4) x = (4 * h x ^ 3) • gradient h x ∧
      Δ (fun y => h y ^ 4) x = 12 * h x ^ 2 * ‖gradient h x‖ ^ 2 +
        4 * h x ^ 3 * Δ h x := by
  have h₁ (t : ℝ) : HasDerivAt (fun r : ℝ => r ^ 4) (4 * t ^ 3) t := by
    have hid : HasDerivAt (fun r : ℝ => r) 1 t := hasDerivAt_id t
    convert hid.pow 4 using 1 <;> norm_num [Pi.pow_apply]
  have h₂ (t : ℝ) : HasDerivAt (fun r : ℝ => 4 * r ^ 3) (12 * t ^ 2) t := by
    convert ((hasDerivAt_id t).pow 3).const_mul (4 : ℝ) using 1 <;> simp <;> ring
  exact ⟨gradient_scalar_comp h₁ hh x,
    laplacian_scalar_comp (by fun_prop) (by fun_prop) h₁ h₂ hh x⟩

/-- The fourth power of a fixed cutoff controls both of its squared derivative terms. -/
theorem spectator_fourth_power_bound {h : Phys → ℝ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x,
      ‖gradient (fun y => h y ^ 4) x‖ ^ 2 + |Δ (fun y => h y ^ 4) x| ^ 2 ≤ C * h x ^ 4 := by
  obtain ⟨M, hM, hbound⟩ := AdjointCoulomb.smooth_cutoff_bounds hh hc
  refine ⟨16 * M ^ 2 + (12 * M ^ 2 + 4 * M) ^ 2, by positivity, fun x => ?_⟩
  have hhx := h0 x
  obtain ⟨hgrad, hlap⟩ := fourth_power_derivatives hh x
  have hp : h x ^ 3 ≤ h x ^ 2 := by
    calc h x ^ 3 = h x ^ 2 * h x := by ring
      _ ≤ h x ^ 2 * 1 := mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)
      _ = _ := mul_one _
  have hnorm : ‖gradient h x‖ ^ 2 ≤ M ^ 2 := by gcongr; exact (hbound x).2.1
  have hG : ‖gradient (fun y => h y ^ 4) x‖ ≤ (4 * M) * h x ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (4 * h x ^ 2) * M := mul_le_mul (by linarith) (hbound x).2.1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hL : |Δ (fun y => h y ^ 4) x| ≤ (12 * M ^ 2 + 4 * M) * h x ^ 2 := by
    rw [hlap]
    calc
      _ ≤ |12 * h x ^ 2 * ‖gradient h x‖ ^ 2| + |4 * h x ^ 3 * Δ h x| := abs_add_le _ _
      _ = 12 * h x ^ 2 * ‖gradient h x‖ ^ 2 + 4 * h x ^ 3 * |Δ h x| := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 12 * h x ^ 2 * ‖gradient h x‖ ^ 2),
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * h x ^ 3)]
      _ ≤ 12 * h x ^ 2 * M ^ 2 + 4 * h x ^ 2 * M := by
        gcongr
        exact (hbound x).2.2
      _ = _ := by ring
  calc
    _ ≤ ((4 * M) * h x ^ 2) ^ 2 + ((12 * M ^ 2 + 4 * M) * h x ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

/-- Exact coordinate gradient and Laplacian of the spectator weight. -/
theorem spectatorWeight_derivatives {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) {h : Phys → ℝ} (hh : ContDiff ℝ ∞ h) (X : ι → Phys) (i : ι) :
    let g := fun y => h y ^ 4
    let J := spectatorWeight ε h X
    gradient (fun y => spectatorWeight ε h (Function.update X i y)) (X i) =
        (-ε * J) • gradient g (X i) ∧
      Δ (fun y => spectatorWeight ε h (Function.update X i y)) (X i) =
        J * (ε ^ 2 * ‖gradient g (X i)‖ ^ 2 - ε * Δ g (X i)) := by
  let g := fun y => h y ^ 4
  let c : ℝ := ∑ j ∈ Finset.univ.erase i, g (X j)
  let F := fun t : ℝ => Real.exp (-ε * (c + t))
  have hF (t : ℝ) : HasDerivAt F (-ε * F t) t := by
    convert ((((hasDerivAt_id t).const_add c).const_mul (-ε)).exp) using 1 <;> simp [F] <;> ring
  have hF' (t : ℝ) : HasDerivAt (fun t => -ε * F t) (ε ^ 2 * F t) t := by
    convert (hF t).const_mul (-ε) using 1 <;> ring
  have hU : (fun y => spectatorWeight ε h (Function.update X i y)) = F ∘ g := by
    funext y
    change Real.exp (-ε * (∑ j, g (Function.update X i y j))) = Real.exp (-ε * (c + g y))
    congr 2
    rw [← Finset.sum_erase_add Finset.univ (fun j => g (Function.update X i y j)) (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hJ : F (g (X i)) = spectatorWeight ε h X := by
    rw [← Function.comp_apply (f := F) (g := g), ← hU]
    change spectatorWeight ε h (Function.update X i (X i)) = _
    rw [Function.update_eq_self]
  dsimp only
  rw [hU, gradient_scalar_comp hF (hh.pow 4),
    laplacian_scalar_comp (by unfold F; fun_prop) (by unfold F; fun_prop) hF hF' (hh.pow 4), hJ]
  exact ⟨rfl, by ring⟩

private theorem power_mul_exp_bound {a : ℝ} (ha : 0 < a) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k * Real.exp (-(a * x)) ≤ (k.factorial : ℝ) / a ^ k := by
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  calc
    _ = ((a * x) ^ k / (k.factorial : ℝ)) * Real.exp (-(a * x)) *
        ((k.factorial : ℝ) / a ^ k) := by rw [mul_pow]; field_simp
    _ ≤ Real.exp (a * x) * Real.exp (-(a * x)) * ((k.factorial : ℝ) / a ^ k) := by
      gcongr
      exact Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx) k
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Finite Cauchy–Schwarz, with the absolute value of each pairing bounded by the two norms. -/
private theorem sum_inner_sq_le {ι : Type*} (t : Finset ι) (a b : ι → Phys) :
    (∑ i ∈ t, ⟪a i, b i⟫_ℝ) ^ 2 ≤ (∑ i ∈ t, ‖a i‖ ^ 2) * (∑ i ∈ t, ‖b i‖ ^ 2) := by
  have h : |∑ i ∈ t, ⟪a i, b i⟫_ℝ| ≤ ∑ i ∈ t, ‖a i‖ * ‖b i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ => by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (a i) (b i)
  rw [← sq_abs (∑ i ∈ t, ⟪a i, b i⟫_ℝ)]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq t _ _)

/-- Both derivative bounds hold with one constant depending on `ε` and the cutoff.
Support indicators count tagged coordinates, including repeated positions. -/
theorem spectator_weight_bounds {ε : ℝ} (hε : 0 < ε) {h : Phys → ℝ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (X : Fin N → Phys),
      (∀ v : Fin N → Phys,
        (∑ i, ⟪gradient (fun y => spectatorWeight ε h (Function.update X i y)) (X i), v i⟫_ℝ) ^ 2 ≤
          K * (∑ i, (tsupport h).indicator (fun _ => ‖v i‖ ^ 2) (X i))) ∧
      (∑ i, Δ (fun y => spectatorWeight ε h (Function.update X i y)) (X i)) ^ 2 ≤
        K * (1 + (∑ i, (tsupport h).indicator (fun _ => (1 : ℝ)) (X i))) := by
  classical
  obtain ⟨C, hC, hpoint⟩ := spectator_fourth_power_bound hh hc h0 h1
  let B₁ : ℝ := 1 / (2 * ε)
  let B₂ : ℝ := 2 / (2 * ε) ^ 2
  have hB₁ : 0 < B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 < B₂ := by dsimp [B₂]; positivity
  let K₁ := ε ^ 2 * C * B₁
  let K₂ := 2 * ε ^ 4 * C ^ 2 * B₂
  let K₃ := 2 * ε ^ 2 * C * B₁
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  have hK₃ : 0 < K₃ := by dsimp [K₃]; positivity
  refine ⟨K₁ + K₂ + K₃, by positivity, fun N X => ?_⟩
  let g := fun y => h y ^ 4
  let s := ∑ i, g (X i)
  let J := spectatorWeight ε h X
  let t := Finset.univ.filter fun i => X i ∈ tsupport h
  let G := fun i : Fin N => gradient g (X i)
  let D := fun i : Fin N => Δ g (X i)
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by dsimp [g]; positivity
  have hJ : J ^ 2 = Real.exp (-(2 * ε * s)) := by
    change (Real.exp (-ε * s)) ^ 2 = _
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hd₁ : s * J ^ 2 ≤ B₁ := by
    rw [hJ]
    simpa [B₁] using power_mul_exp_bound (a := 2 * ε) (by positivity) 1 hs
  have hd₂ : s ^ 2 * J ^ 2 ≤ B₂ := by
    rw [hJ]
    simpa [B₂, Nat.factorial] using power_mul_exp_bound (a := 2 * ε) (by positivity) 2 hs
  have hG : (∑ i, ‖G i‖ ^ 2) ≤ C * s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hpoint (X i))
  have hD : (∑ i, (D i) ^ 2) ≤ C * s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have hx := hpoint (X i)
      rw [sq_abs] at hx
      exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) hx
  have hout (i : Fin N) (hi : X i ∉ tsupport h) : G i = 0 ∧ D i = 0 := by
    have hzero : h (X i) = 0 := image_eq_zero_of_notMem_tsupport hi
    obtain ⟨hg, hd⟩ := fourth_power_derivatives hh (X i)
    exact ⟨by simpa [G, g, hzero] using hg, by simpa [D, g, hzero] using hd⟩
  have sum_on_support (f : Fin N → ℝ) (hf : ∀ i, X i ∉ tsupport h → f i = 0) :
      (∑ i, f i) = ∑ i ∈ t, f i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    exact hf i fun hx => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
  have sum_indicator (f : Fin N → ℝ) :
      (∑ i ∈ t, f i) = ∑ i, (tsupport h).indicator (fun _ => f i) (X i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : X i ∈ tsupport h <;> simp [hi]
  have hgrad (i : Fin N) := (spectatorWeight_derivatives ε hh X i).1
  have hlap (i : Fin N) := (spectatorWeight_derivatives ε hh X i).2
  change (∀ v : Fin N → Phys,
    (∑ i, ⟪gradient (fun y => spectatorWeight ε h (Function.update X i y)) (X i), v i⟫_ℝ) ^ 2 ≤ _) ∧ _
  constructor
  · intro v
    have hCS : (∑ i, ⟪G i, v i⟫_ℝ) ^ 2 ≤ (C * s) * (∑ i ∈ t, ‖v i‖ ^ 2) := by
      rw [sum_on_support (fun i => ⟪G i, v i⟫_ℝ) (fun i hi => by simp [(hout i hi).1])]
      exact (sum_inner_sq_le t G v).trans (mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hG)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    simp_rw [hgrad, real_inner_smul_left, ← Finset.mul_sum]
    change ((-ε * J) * (∑ i, ⟪G i, v i⟫_ℝ)) ^ 2 ≤ _
    rw [mul_pow, mul_pow, neg_sq]
    calc
      _ ≤ (ε ^ 2 * J ^ 2) * (C * s * (∑ i ∈ t, ‖v i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = (ε ^ 2 * C) * (s * J ^ 2) * (∑ i ∈ t, ‖v i‖ ^ 2) := by ring
      _ ≤ K₁ * (∑ i ∈ t, ‖v i‖ ^ 2) := by dsimp [K₁]; gcongr
      _ ≤ _ := by rw [← sum_indicator]; gcongr; linarith
  · have hCS : (∑ i, D i) ^ 2 ≤ (t.card : ℝ) * (C * s) := by
      rw [sum_on_support D (fun i hi => (hout i hi).2)]
      have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) D
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hD)
        (by positivity))
    have hL : (∑ i, Δ (fun y => spectatorWeight ε h (Function.update X i y)) (X i)) =
        J * (ε ^ 2 * (∑ i, ‖G i‖ ^ 2) - ε * (∑ i, D i)) := by
      simp_rw [hlap]
      change (∑ i, J * (ε ^ 2 * ‖G i‖ ^ 2 - ε * D i)) = _
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hGsq : (∑ i, ‖G i‖ ^ 2) ^ 2 ≤ (C * s) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hG 2
    rw [hL, mul_pow]
    calc
      _ ≤ J ^ 2 * (2 * ε ^ 4 * (∑ i, ‖G i‖ ^ 2) ^ 2 + 2 * ε ^ 2 * (∑ i, D i) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith [sq_nonneg (ε ^ 2 * (∑ i, ‖G i‖ ^ 2) + ε * (∑ i, D i))]
      _ ≤ J ^ 2 * (2 * ε ^ 4 * (C * s) ^ 2 + 2 * ε ^ 2 * ((t.card : ℝ) * (C * s))) := by gcongr
      _ = (2 * ε ^ 4 * C ^ 2) * (s ^ 2 * J ^ 2) +
            (2 * ε ^ 2 * C) * (s * J ^ 2) * (t.card : ℝ) := by ring
      _ ≤ K₂ + K₃ * (t.card : ℝ) := by dsimp [K₂, K₃]; gcongr
      _ ≤ (K₁ + K₂ + K₃) * (1 + (t.card : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) t.card]
      _ = _ := by rw [← sum_indicator]; simp

end ThermalCrystals
