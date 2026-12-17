import ThermalCrystals.Ground.TheoremJBSourceExpand

/-!
# Theorem J (R-inst-B): Taylor coefficients and remainders of the first-tag symbol

On a set `G` of spectator configurations the symbol is `f(x, p) = u_q(x) + P(x)` with
`u_q(0) = 0`, `P(0) = 0` (`q = p.2.2.2`), and the derivatives of `u_q` at `0` are bounded
multiples `C_m γ_{j,ι}(q)` of configuration gates. With the coefficient symbols
`a_{j,ι}(p) = C_m γ_{j,ι}(q) + D^j P(0)[e_ι]` (`a_{0,ι} = 0`):

* `taylorPolyAt_zero_eq_sum`: the Taylor polynomial at `0` in coordinates;
* `symbol_taylor_rem_le`: the remainder `f(x, p) − Σ_{j ≤ N} Σ_ι x^ι a_{j,ι}(p)/j!` is at most
  `(C_u + C_P) ‖x‖^{N+1}` on `G`;
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat
namespace ThermalCrystals.Ground

/-- The coordinate unit vectors of a multi-index. -/
def unitVecs {j : ℕ} (ι : Fin j → Fin 3) : Fin j → Phys :=
  fun t => EuclideanSpace.single (ι t) (1 : ℝ)

/-- **The Taylor polynomial at `0` in coordinates.** -/
theorem taylorPolyAt_zero_eq_sum (f : Phys → ℝ) (N : ℕ) (x : Phys) :
    taylorPolyAt f N 0 x = ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
      ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * iteratedFDeriv ℝ j f 0 (unitVecs ι) := by
  unfold taylorPolyAt
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multilinear_apply_diag_eq_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [smul_eq_mul]
  show _ = ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * iteratedFDeriv ℝ j f 0 (unitVecs ι)
  unfold unitVecs
  ring

private theorem segment_mem {ρ : ℝ} {x : Phys} (hx : x ∈ ball (0 : Phys) ρ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (0 : Phys) + t • x ∈ ball (0 : Phys) ρ := by
  rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (mem_ball_zero_iff.1 hx)

/-- Taylor remainder bound on a ball centred at `0`. -/
theorem taylor_remainder_ball_le {f : Phys → ℝ} {N : ℕ} {ρ C : ℝ}
    (hf : ContDiffOn ℝ (N + 1) f (ball 0 ρ))
    (hb : ∀ x ∈ ball (0 : Phys) ρ, ‖iteratedFDeriv ℝ (N + 1) f x‖ ≤ C)
    {x : Phys} (hx : x ∈ ball (0 : Phys) ρ) :
    |f x - taylorPolyAt f N 0 x| ≤ C * ‖x‖ ^ (N + 1) := by
  have h := taylor_remainder_le (f := f) (n := N) (a := 0) (y := x) (C := C)
    (fun t ht => hf.contDiffAt (isOpen_ball.mem_nhds (segment_mem hx ht)))
    (fun t ht => hb _ (segment_mem hx ht))
  rw [zero_add, Real.norm_eq_abs] at h
  exact h

/-- The coefficient symbols of the Taylor split. -/
def symbolCoeff {n : ℕ} (Cm : ℝ) (γ : (j : ℕ) → (Fin j → Fin 3) → SectorConfig n → ℝ)
    (P : Phys → ℝ) (j : ℕ) (ι : Fin j → Fin 3) (p : ColumnIndex' n) : ℝ :=
  if j = 0 then 0 else Cm * γ j ι p.2.2.2 + iteratedFDeriv ℝ j P 0 (unitVecs ι)

section
variable {n N : ℕ} {G : Set (ColumnIndex' n)} {ρ Cm : ℝ}
  {u : SectorConfig n → Phys → ℝ} {γ : (j : ℕ) → (Fin j → Fin 3) → SectorConfig n → ℝ}

/-- On `G` the coefficient symbols are the Taylor coefficients of `u_q + P`. -/
theorem symbolCoeff_eq {P : Phys → ℝ} {p : ColumnIndex' n} (hu0 : u p.2.2.2 0 = 0) (hP0 : P 0 = 0)
    (hγ : ∀ j, 1 ≤ j → j ≤ N → ∀ ι : Fin j → Fin 3,
      iteratedFDeriv ℝ j (u p.2.2.2) 0 (unitVecs ι) = Cm * γ j ι p.2.2.2)
    {j : ℕ} (hj : j ≤ N) (ι : Fin j → Fin 3) :
    symbolCoeff Cm γ P j ι p =
      iteratedFDeriv ℝ j (u p.2.2.2) 0 (unitVecs ι) + iteratedFDeriv ℝ j P 0 (unitVecs ι) := by
  unfold symbolCoeff
  by_cases h0 : j = 0
  · subst h0
    simp only [ite_true, iteratedFDeriv_zero_apply, hu0, hP0, add_zero]
  · rw [if_neg h0, hγ j (Nat.one_le_iff_ne_zero.2 h0) hj ι]

/-- The Taylor split of `u_q + P` with the coefficient symbols. -/
theorem symbol_taylor_rem_eq {f : Phys → ColumnIndex' n → ℝ} {P : Phys → ℝ}
    {p : ColumnIndex' n} {x : Phys} (hf : f x p = u p.2.2.2 x + P x)
    (hu0 : u p.2.2.2 0 = 0) (hP0 : P 0 = 0)
    (hγ : ∀ j, 1 ≤ j → j ≤ N → ∀ ι : Fin j → Fin 3,
      iteratedFDeriv ℝ j (u p.2.2.2) 0 (unitVecs ι) = Cm * γ j ι p.2.2.2) :
    f x p - ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
        ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * symbolCoeff Cm γ P j ι p =
      (u p.2.2.2 x - taylorPolyAt (u p.2.2.2) N 0 x) + (P x - taylorPolyAt P N 0 x) := by
  rw [taylorPolyAt_zero_eq_sum, taylorPolyAt_zero_eq_sum, hf]
  have hs : ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
        ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * symbolCoeff Cm γ P j ι p =
      (∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
        ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * iteratedFDeriv ℝ j (u p.2.2.2) 0 (unitVecs ι)) +
      ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
        ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * iteratedFDeriv ℝ j P 0 (unitVecs ι) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [symbolCoeff_eq hu0 hP0 hγ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) ι]
    ring
  rw [hs]
  ring

/-- **Remainder bound of the first-tag symbol on `G`.** -/
theorem symbol_taylor_rem_le {f : Phys → ColumnIndex' n → ℝ} {P : Phys → ℝ} {Cu CP : ℝ}
    (hfG : ∀ p ∈ G, ∀ x ∈ ball (0 : Phys) ρ, f x p = u p.2.2.2 x + P x)
    (hu : ∀ p ∈ G, ContDiffOn ℝ (N + 1) (u p.2.2.2) (ball 0 ρ))
    (hub : ∀ p ∈ G, ∀ x ∈ ball (0 : Phys) ρ, ‖iteratedFDeriv ℝ (N + 1) (u p.2.2.2) x‖ ≤ Cu)
    (hu0 : ∀ p ∈ G, u p.2.2.2 0 = 0)
    (hγ : ∀ p ∈ G, ∀ j, 1 ≤ j → j ≤ N → ∀ ι : Fin j → Fin 3,
      iteratedFDeriv ℝ j (u p.2.2.2) 0 (unitVecs ι) = Cm * γ j ι p.2.2.2)
    (hP : ContDiffOn ℝ (N + 1) P (ball 0 ρ))
    (hPb : ∀ x ∈ ball (0 : Phys) ρ, ‖iteratedFDeriv ℝ (N + 1) P x‖ ≤ CP) (hP0 : P 0 = 0)
    {p : ColumnIndex' n} (hp : p ∈ G) {x : Phys} (hx : x ∈ ball (0 : Phys) ρ) :
    |f x p - ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
        ((j ! : ℝ)⁻¹ * ∏ t, x (ι t)) * symbolCoeff Cm γ P j ι p| ≤ (Cu + CP) * ‖x‖ ^ (N + 1) := by
  rw [symbol_taylor_rem_eq (hfG p hp x hx) (hu0 p hp) hP0 (hγ p hp), add_mul]
  exact (abs_add_le _ _).trans (add_le_add (taylor_remainder_ball_le (hu p hp) (hub p hp) hx)
    (taylor_remainder_ball_le hP hPb hx))

end

/-- A measurable set carrying an almost-everywhere support condition. -/
theorem exists_measurable_support {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → ℂ} (hv : Measurable v) {Q : α → Prop} (h : ∀ᵐ p ∂μ, v p ≠ 0 → Q p) :
    ∃ G : Set α, MeasurableSet G ∧ (∀ p ∈ G, Q p) ∧ ∀ᵐ p ∂μ, v p ≠ 0 → p ∈ G := by
  let A := {p | v p ≠ 0}
  have hA : MeasurableSet A := (measurableSet_singleton 0).compl.preimage hv
  let Z := toMeasurable μ {p | ¬ (v p ≠ 0 → Q p)}
  have hZ : μ Z = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  refine ⟨A \ Z, hA.diff (measurableSet_toMeasurable _ _), fun p hp => ?_, ?_⟩
  · by_contra hq
    exact hp.2 (subset_toMeasurable μ _ fun h' => hq (h' hp.1))
  · have : ∀ᵐ p ∂μ, p ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ
    filter_upwards [this] with p hp hne
    exact ⟨hne, hp⟩

end ThermalCrystals.Ground
