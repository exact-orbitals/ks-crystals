import ThermalCrystals.LatticeSums

/-!
# Volume order of the free canonical entropy bound

The canonical free trace is no greater than the
grand-canonical free trace at zero chemical potential, whose logarithm is bounded by the
one-particle heat sum `tr e^{-β(-Δ/2)/4} = O(M)`, `M = L³`.

On the torus `ℝ³ / LΛ` the Fourier mode `n` has kinetic symbol `kin A 0 n / L²`, so the
single-spin Boltzmann weight of the free operator `T/4` is `exp (−β kin A 0 n / (4L²))`.

* `free_mode_heat_bound`: `(Σₙ 2 exp (−β kin A 0 n/(4L²))) ≤ C(A,β) L³` for all integers `L ≥ 1`.
  The proof uses the coercive lower bound `kin_ge_of_mem_BZ` (a Frobenius-norm lower bound for the
  smallest singular value of `A⁻ᵀ`) and the 1D comparison of the decreasing Gaussian with its
  integral, `Σ_{k∈ℤ} e^{−ak²} ≤ 1 + √(π/a)`.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

noncomputable section

namespace ThermalCrystals

/-! ## One-dimensional Gaussian comparison -/

/-- The 1D decreasing Gaussian sum is bounded by its integral: `Σ_{k∈ℤ} e^{−ak²} ≤ 1 + √(π/a)`. -/
theorem tsum_int_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) :
    (∑' k : ℤ, Real.exp (-(a * (k : ℝ) ^ 2))) ≤ 1 + Real.sqrt (Real.pi / a) := by
  set f : ℝ → ℝ := fun x => Real.exp (-a * x ^ 2) with hf
  have hfnn : ∀ x, 0 ≤ f x := fun x => (Real.exp_pos _).le
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    simp only [hf]
    apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ y ^ 2 := by
      have hx0 : (0:ℝ) ≤ x := hx
      nlinarith
    nlinarith
  have hint : Integrable f := integrable_exp_neg_mul_sq ha
  -- partial sums of the positive half
  have hpart : ∀ m : ℕ, (∑ i ∈ Finset.range m, f ((i : ℝ) + 1)) ≤ Real.sqrt (Real.pi / a) / 2 := by
    intro m
    have h1 := AntitoneOn.sum_le_integral (x₀ := 0) (a := m)
      (hanti.mono (by simpa using (Icc_subset_Ici_self : Icc (0:ℝ) m ⊆ Ici 0)))
    simp only [zero_add] at h1
    calc (∑ i ∈ Finset.range m, f ((i : ℝ) + 1))
        = ∑ i ∈ Finset.range m, f (((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; rfl
      _ ≤ ∫ x in (0:ℝ)..(m:ℝ), f x := h1
      _ = ∫ x in Ioc (0:ℝ) m, f x := intervalIntegral.integral_of_le (Nat.cast_nonneg m)
      _ ≤ ∫ x in Ioi (0:ℝ), f x :=
          setIntegral_mono_set hint.integrableOn (Eventually.of_forall hfnn)
            (Eventually.of_forall Ioc_subset_Ioi_self)
      _ = Real.sqrt (Real.pi / a) / 2 := integral_gaussian_Ioi a
  have hsplus : Summable fun n : ℕ => f ((n : ℝ) + 1) :=
    summable_of_sum_range_le (fun n => hfnn _) hpart
  have htplus : (∑' n : ℕ, f ((n : ℝ) + 1)) ≤ Real.sqrt (Real.pi / a) / 2 :=
    Real.tsum_le_of_sum_range_le (fun n => hfnn _) hpart
  have heq : ∀ k : ℤ, Real.exp (-(a * (k : ℝ) ^ 2)) = f k := fun k => by
    simp only [hf]; congr 1; ring
  simp_rw [heq]
  have hnat : Summable fun n : ℕ => f ((n : ℤ) : ℝ) := by
    rw [← summable_nat_add_iff 1]
    refine hsplus.congr fun n => ?_
    push_cast; rfl
  have hneg : Summable fun n : ℕ => f (((-((n : ℤ) + 1)) : ℤ) : ℝ) := by
    refine hsplus.congr fun n => ?_
    simp only [hf]; push_cast; congr 1; ring
  have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => f (k : ℝ)) hnat hneg
  rw [hsplit, hnat.tsum_eq_zero_add]
  have h0 : f (((0 : ℕ) : ℤ) : ℝ) = 1 := by simp [hf]
  have hn1 : (∑' n : ℕ, f ((((n + 1 : ℕ)) : ℤ) : ℝ)) = ∑' n : ℕ, f ((n : ℝ) + 1) := by
    congr 1; ext n; push_cast; rfl
  have hn2 : (∑' n : ℕ, f (((-((n : ℤ) + 1)) : ℤ) : ℝ)) = ∑' n : ℕ, f ((n : ℝ) + 1) := by
    congr 1; ext n; simp only [hf]; push_cast; congr 1; ring
  rw [h0, hn1, hn2]
  linarith

/-- The product Gaussian over `ℤ³` is the cube of the 1D sum, bounded via finite boxes. -/
theorem tsum_prod_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) :
    (∑' n : Fin 3 → ℤ, ∏ i : Fin 3, Real.exp (-(a * (n i : ℝ) ^ 2))) ≤
      (1 + Real.sqrt (Real.pi / a)) ^ 3 := by
  classical
  set g : ℤ → ℝ := fun k => Real.exp (-(a * (k : ℝ) ^ 2))
  have hg0 : ∀ k, 0 ≤ g k := fun k => (Real.exp_pos _).le
  have hgs : Summable g := summable_exp_neg_mul_int_sq ha
  have h1 := tsum_int_exp_neg_mul_sq_le ha
  refine Real.tsum_le_of_sum_le (fun n => Finset.prod_nonneg fun i _ => hg0 _) fun u => ?_
  set T : Finset ℤ := Finset.univ.biUnion fun i : Fin 3 => u.image fun n => n i
  have hsub : u ⊆ Fintype.piFinset fun _ : Fin 3 => T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩
  calc (∑ n ∈ u, ∏ i : Fin 3, g (n i))
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin 3 => T), ∏ i : Fin 3, g (n i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => Finset.prod_nonneg fun i _ => hg0 _)
    _ = ∏ _i : Fin 3, ∑ k ∈ T, g k := (Finset.prod_univ_sum _ _).symm
    _ ≤ (1 + Real.sqrt (Real.pi / a)) ^ 3 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hg0 k)
          ((hgs.sum_le_tsum T (fun k _ => hg0 k)).trans h1) 3

/-! ## The free heat sum on the torus `ℝ³ / LΛ` -/

/-- Single-spin Boltzmann weight `exp (−β kin A 0 n / (4L²))` of the spin-mode `m = (n, s)` of the
free operator `T/4` on the torus `ℝ³ / LΛ`. It does not depend on the spin label `s`. -/
def spinModeWeight (L : Lattice) (β : ℝ) (Lsz : ℕ) (m : (Fin 3 → ℤ) × Fin 2) : ℝ :=
  Real.exp (-(β * L.kin 0 m.1) / (4 * (Lsz : ℝ) ^ 2))

lemma exp_kin_torus_eq (L : Lattice) (β : ℝ) (Lsz : ℕ) (n : Fin 3 → ℤ) :
    Real.exp (-(β * L.kin 0 n) / (4 * (Lsz : ℝ) ^ 2)) =
      Real.exp (-((β / (4 * (Lsz : ℝ) ^ 2)) * L.kin 0 n)) := by
  congr 1; ring

lemma zero_mem_BZ : (0 : Fin 3 → ℝ) ∈ BZ := by
  intro i _
  simp

/-- **Free heat sum, volume order.** For an invertible lattice `A`, `β > 0` and spin
multiplicity `2`, there is `C(A, β)` with `(Σₙ 2 exp (−β kin A 0 n / (4L²))) ≤ C L³` for every
integer `L ≥ 1`; the series is summable. -/
theorem free_mode_heat_bound (L : Lattice) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ Lsz : ℕ, 1 ≤ Lsz →
      Summable (fun n : Fin 3 → ℤ => 2 * Real.exp (-(β * L.kin 0 n) / (4 * (Lsz : ℝ) ^ 2))) ∧
      (∑' n : Fin 3 → ℤ, 2 * Real.exp (-(β * L.kin 0 n) / (4 * (Lsz : ℝ) ^ 2))) ≤
        C * (Lsz : ℝ) ^ 3 := by
  set c := kinCoercConst L with hcdef
  have hc : 0 < c := kinCoercConst_pos L
  set K : ℝ := 1 + 2 * Real.sqrt (Real.pi / (β * c)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2 * Real.exp (6 * (β / 4) * c) * K ^ 3, by positivity, fun Lsz hL => ?_⟩
  have hL1 : (1 : ℝ) ≤ Lsz := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < Lsz := by linarith
  set t : ℝ := β / (4 * (Lsz : ℝ) ^ 2) with ht
  have ht0 : 0 < t := by positivity
  have htle : t ≤ β / 4 := by
    rw [ht]
    apply div_le_div_of_nonneg_left hβ.le (by norm_num)
    nlinarith
  have hmaj : ∀ n, 2 * Real.exp (-(β * L.kin 0 n) / (4 * (Lsz : ℝ) ^ 2)) ≤
      2 * expKinMajorant L t n := by
    intro n
    rw [exp_kin_torus_eq]
    have := exp_neg_kin_le_expKinMajorant L ht0 zero_mem_BZ n
    linarith
  have hms : Summable fun n => 2 * expKinMajorant L t n :=
    (expKinMajorant_summable L ht0).mul_left 2
  have hs : Summable (fun n : Fin 3 → ℤ =>
      2 * Real.exp (-(β * L.kin 0 n) / (4 * (Lsz : ℝ) ^ 2))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hmaj hms
  refine ⟨hs, ?_⟩
  have hsq : Real.sqrt (Real.pi / (t * c)) = 2 * Lsz * Real.sqrt (Real.pi / (β * c)) := by
    have : Real.pi / (t * c) = (2 * Lsz) ^ 2 * (Real.pi / (β * c)) := by
      rw [ht]; field_simp; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hcube : (1 + Real.sqrt (Real.pi / (t * c))) ≤ K * Lsz := by
    rw [hsq, hK]
    have : 0 ≤ Real.sqrt (Real.pi / (β * c)) := Real.sqrt_nonneg _
    nlinarith
  calc (∑' n : Fin 3 → ℤ, 2 * Real.exp (-(β * L.kin 0 n) / (4 * (Lsz : ℝ) ^ 2)))
      ≤ ∑' n, 2 * expKinMajorant L t n := hs.tsum_le_tsum hmaj hms
    _ = 2 * Real.exp (6 * t * c) *
          ∑' n : Fin 3 → ℤ, ∏ i : Fin 3, Real.exp (-(t * c * (n i : ℝ) ^ 2)) := by
        unfold expKinMajorant
        rw [tsum_mul_left, tsum_mul_left]; ring
    _ ≤ 2 * Real.exp (6 * (β / 4) * c) * (K * Lsz) ^ 3 := by
        gcongr
        · exact (tsum_prod_exp_neg_mul_sq_le (mul_pos ht0 hc)).trans
            (pow_le_pow_left₀ (by positivity) hcube 3)
    _ = 2 * Real.exp (6 * (β / 4) * c) * K ^ 3 * (Lsz : ℝ) ^ 3 := by ring

/-! ## Canonical traces: sums of products over finite sets of modes -/

/-- Spin-mode weights: summable, with total `Σₙ 2 exp (−β kin A 0 n / (4L²))`. -/
theorem spinModeWeight_summable_tsum (L : Lattice) {β : ℝ} (hβ : 0 < β) {Lsz : ℕ}
    (hL : 1 ≤ Lsz) :
    Summable (spinModeWeight L β Lsz) ∧
      (∑' m, spinModeWeight L β Lsz m) =
        ∑' n : Fin 3 → ℤ, 2 * Real.exp (-(β * L.kin 0 n) / (4 * (Lsz : ℝ) ^ 2)) := by
  obtain ⟨C, -, hC⟩ := free_mode_heat_bound L hβ
  have hs := (hC Lsz hL).1
  have hnn : 0 ≤ spinModeWeight L β Lsz := fun m => (Real.exp_pos _).le
  have hfib : ∀ n : Fin 3 → ℤ, (∑' s : Fin 2, spinModeWeight L β Lsz (n, s)) =
      2 * Real.exp (-(β * L.kin 0 n) / (4 * (Lsz : ℝ) ^ 2)) := by
    intro n
    rw [tsum_fintype]
    simp [spinModeWeight]
  have hsum : Summable (spinModeWeight L β Lsz) :=
    (summable_prod_of_nonneg hnn).mpr
      ⟨fun n => (hasSum_fintype _).summable, by simp_rw [hfib]; exact hs⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' (fun n => (hasSum_fintype _).summable)]
  simp_rw [hfib]

/-! ## Probes -/

/-- The `1`-element sets of a type correspond to its elements. -/
def singletonEquiv (ι : Type*) : ι ≃ {S : Finset ι // S.card = 1} :=
  Equiv.ofBijective (fun a => ⟨{a}, Finset.card_singleton a⟩)
    ⟨fun a b h => Finset.singleton_injective (congrArg Subtype.val h), fun S => by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp S.2
      exact ⟨a, Subtype.ext ha.symm⟩⟩

@[simp] lemma singletonEquiv_val {ι : Type*} (a : ι) : (singletonEquiv ι a).1 = {a} := rfl

end ThermalCrystals
