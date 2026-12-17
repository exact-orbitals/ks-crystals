import ThermalCrystals.Ground.TheoremJDipoleAlgebra

/-!
# Theorem J, row 6: the `y`-expansion of `Π₁[E_i ψ_i]`

For one scalar `ψ` with `CuspData ζ ψ β` and one component `E` of the pair field,
`E(y) = E₀ − h·y + Q(y) + O(s³)` with `Q` even and quadratic,
`Π₁[Eψ](y) = E₀ (1 − ζs/2) β·y − (h·y)(1 − ζs) ψ(0) + O(s^{5/2})`
(`theoremJ_pw1_pair_cusp`). The proof: `Π₁[E₀ψ] = E₀ Π₁ψ`; `Π₁` sees only the odd part of
`(E − E₀)ψ`, which is `ℓψ₀` plus `O(s^{5/2})` with `ℓ = −h·y` and `ψ₀` the mean; and
`Π₁[ℓψ₀] = ℓψ₀` exactly.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground

/-! ## Power bounds in `y` -/

theorem theoremJ_ynorm_rpow_mul {f g : Phys → ℂ} {p q : ℝ} (hpq : p + q ≠ 0)
    (hf : f =O[𝓝 0] fun y => ‖y‖ ^ p) (hg : g =O[𝓝 0] fun y => ‖y‖ ^ q) :
    (fun y => f y * g y) =O[𝓝 0] fun y => ‖y‖ ^ (p + q) :=
  (hf.mul hg).congr_right fun y => (Real.rpow_add' (norm_nonneg y) hpq).symm

/-- `s^p = O(s^q)` at the origin for `0 ≤ q ≤ p`. -/
theorem theoremJ_ynorm_rpow_mono {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    (fun y : Phys => ‖y‖ ^ p) =O[𝓝 0] fun y => ‖y‖ ^ q := by
  refine Asymptotics.IsBigO.of_bound 1
    (Filter.eventually_of_mem (ball_mem_nhds (0 : Phys) one_pos) fun y hy => ?_)
  have hy1 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hy1 hq hqp

theorem theoremJ_isBigO_comp_neg {f : Phys → ℂ} {p : ℝ} (h : f =O[𝓝 0] fun y => ‖y‖ ^ p) :
    (fun y => f (-y)) =O[𝓝 0] fun y => ‖y‖ ^ p := by
  have ht : Tendsto (fun y : Phys => -y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : Phys))
  exact (h.comp_tendsto ht).congr_right fun y => by simp

theorem theoremJ_isBigO_one_of_continuous {f : Phys → ℂ} (hf : Continuous f) :
    f =O[𝓝 0] fun y => ‖y‖ ^ (0 : ℝ) :=
  ((hf.tendsto 0).isBigO_one ℝ).congr_right fun y => by simp

theorem theoremJ_dipole_isBigO (w : Fin 3 → ℂ) :
    (fun y => cornerParent_dipole w y) =O[𝓝 0] fun y : Phys => ‖y‖ ^ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound ‖cornerParent_dipole w‖ (Eventually.of_forall fun y => ?_)
  rw [Real.rpow_one, norm_norm]
  exact (cornerParent_dipole w).le_opNorm y

theorem theoremJ_continuous_slice {u : Phys → ℂ}
    (hu : Continuous u) (s : ℝ) :
    Integrable (fun ω : sphere (0 : Phys) 1 => u (s • (ω : Phys))) sphMeasure :=
  theoremJ_sphere_continuous_integrable (hu.comp (by fun_prop))

/-! ## The pair-cusp expansion -/

theorem theoremJ_pw1_pair_cusp {ζ : ℝ} {ψ : Phys → ℂ} {β : Fin 3 → ℂ} (hψ : CuspData ζ ψ β)
    {E : Phys → ℝ} {E₀ : ℝ} {h : Fin 3 → ℝ} {Q : Phys → ℝ} (hE : Continuous E)
    (hQe : ∀ y, Q (-y) = Q y) {CQ : ℝ} (hQb : ∀ y, |Q y| ≤ CQ * ‖y‖ ^ 2)
    (hrem : (fun y => E y - (E₀ - ∑ j : Fin 3, h j * y j + Q y)) =O[𝓝 0] fun y => ‖y‖ ^ (3 : ℝ)) :
    (fun y => partialWave 1 (fun x => (E x : ℂ) * ψ x) y -
        ((E₀ : ℂ) * ((1 - ζ / 2 * ‖y‖ : ℝ) • cornerParent_dipole β y) -
          ((∑ j : Fin 3, h j * y j : ℝ) : ℂ) * ((1 - ζ * ‖y‖ : ℝ) • ψ 0)))
      =O[𝓝 0] fun y => ‖y‖ ^ (5/2 : ℝ) := by
  -- atoms
  set ℓ : Phys → ℝ := fun y => -∑ j : Fin 3, h j * y j with hℓ
  set e₃ : Phys → ℝ := fun y => E y - (E₀ - ∑ j : Fin 3, h j * y j + Q y) with he₃
  set ψ₀ : Phys → ℂ := partialWave 0 ψ with hψ₀
  set ψ₁ : Phys → ℂ := partialWave 1 ψ with hψ₁
  set ψr : Phys → ℂ := fun y => ψ y - ψ₀ y - ψ₁ y with hψr
  set f : Phys → ℂ := fun x => ((E x - E₀ : ℝ) : ℂ) * ψ x with hf
  set fo : Phys → ℂ := fun x => (f x - f (-x)) / 2 with hfo
  set fe : Phys → ℂ := fun x => (f x + f (-x)) / 2 with hfe
  set R : Phys → ℂ := fun x => fo x - (ℓ x : ℂ) * ψ₀ x with hR
  clear_value R fo fe f ψr ψ₁ ψ₀ e₃ ℓ
  have hψc := hψ.cont
  have hfc : Continuous f := by
    simp only [hf]; exact (Complex.continuous_ofReal.comp (hE.sub continuous_const)).mul hψc
  have hfoc : Continuous fo := by simp only [hfo]; fun_prop
  have hfec : Continuous fe := by simp only [hfe]; fun_prop
  have hℓc : Continuous ℓ := by simp only [hℓ]; fun_prop
  have sl : ∀ {u : Phys → ℂ}, Continuous u → ∀ s : ℝ,
      Integrable (fun ω : sphere (0 : Phys) 1 => u (s • (ω : Phys))) sphMeasure :=
    fun hu s => theoremJ_continuous_slice hu s
  -- the mean is radial
  have hψ₀r : ∀ x, ψ₀ x = Yk ⟨0, 0⟩ 0 • angCoeff ⟨0, 0⟩ ψ ‖x‖ := fun x => by rw [hψ₀]; exact partialWave_zero_eq ψ x
  have hℓψ₀sl : ∀ s : ℝ, Integrable (fun ω : sphere (0 : Phys) 1 =>
      (ℓ (s • (ω : Phys)) : ℂ) * ψ₀ (s • (ω : Phys))) sphMeasure := fun s => by
    have : (fun ω : sphere (0 : Phys) 1 => (ℓ (s • (ω : Phys)) : ℂ) * ψ₀ (s • (ω : Phys))) =
        fun ω : sphere (0 : Phys) 1 =>
          (ℓ (s • (ω : Phys)) : ℂ) * (Yk ⟨0, 0⟩ 0 • angCoeff ⟨0, 0⟩ ψ |s|) := by
      funext ω; rw [hψ₀r, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs]
    rw [this]
    refine theoremJ_sphere_continuous_integrable (Continuous.mul ?_ continuous_const)
    exact Complex.continuous_ofReal.comp (hℓc.comp
      (by fun_prop : Continuous fun ω : sphere (0 : Phys) 1 => s • (ω : Phys)))
  -- (a) split off E₀ψ
  have ha : ∀ y, partialWave 1 (fun x => (E x : ℂ) * ψ x) y = (E₀ : ℂ) * ψ₁ y + partialWave 1 f y := by
    intro y
    have heq : (fun x => (E x : ℂ) * ψ x) = fun x => (E₀ : ℂ) • ψ x + f x := by
      funext x; simp only [hf, smul_eq_mul]; push_cast; ring
    rw [heq, partialWave_add_of_integrable 1 (sl (u := fun x => (E₀ : ℂ) • ψ x) (by fun_prop) _)
      (sl hfc _)]
    rw [partialWave_smul 1 (E₀ : ℂ) ψ, hψ₁]
    simp only [smul_eq_mul]
  -- (b) only the odd part counts
  have hb : ∀ y, partialWave 1 f y = partialWave 1 fo y := by
    intro y
    have heq : f = fun x => fo x + fe x := by funext x; simp only [hfo, hfe]; ring
    conv_lhs => rw [heq]
    rw [partialWave_add_of_integrable 1 (sl hfoc _) (sl hfec _),
      partialWave_one_eq_zero_of_even fe (fun x => by simp only [hfe, neg_neg]; ring) y, add_zero]
  -- (c), (d) the odd part is ℓψ₀ + R, and Π₁ fixes ℓψ₀
  have hc : ∀ y, partialWave 1 fo y = (ℓ y : ℂ) * ψ₀ y + partialWave 1 R y := by
    intro y
    have heq : fo = fun x => (ℓ x : ℂ) * ψ₀ x + R x := by funext x; simp only [hR]; ring
    conv_lhs => rw [heq]
    rw [partialWave_add_of_integrable 1 (hℓψ₀sl _)
      (by rw [hR]; exact (sl hfoc _).sub (hℓψ₀sl _))]
    congr 1
    have hlin : ∀ x, (ℓ x : ℂ) = cornerParent_dipole (fun j => -(h j : ℂ)) x := fun x => by
      rw [cornerParent_dipole_apply]; simp only [hℓ]; push_cast
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have hrad := partialWave_one_radial_dipole (fun t => Yk ⟨0, 0⟩ 0 • angCoeff ⟨0, 0⟩ ψ t)
      (fun j => -(h j : ℂ)) y
    have heq2 : (fun x => (ℓ x : ℂ) * ψ₀ x) = fun x =>
        (fun t => Yk ⟨0, 0⟩ 0 • angCoeff ⟨0, 0⟩ ψ t) ‖x‖ *
          cornerParent_dipole (fun j => -(h j : ℂ)) x := by
      funext x; rw [hlin, hψ₀r, mul_comm]
    rw [heq2, hrad, ← hlin, ← hψ₀r, mul_comm]
  -- (e) R = O(s^{5/2})
  have hRid : ∀ y, R y = (1/2 : ℂ) * ((ℓ y : ℂ) * (ψr y + ψr (-y)) + 2 * (Q y : ℂ) * ψ₁ y +
      (Q y : ℂ) * (ψr y - ψr (-y)) + (e₃ y : ℂ) * ψ y - (e₃ (-y) : ℂ) * ψ (-y)) := by
    intro y
    have h1 : f y = ((ℓ y : ℂ) + Q y + e₃ y) * (ψ₀ y + ψ₁ y + ψr y) := by
      simp only [hf, hψr, he₃, hℓ]; push_cast; ring
    have hℓn : ℓ (-y) = -ℓ y := by
      simp only [hℓ, PiLp.neg_apply]; rw [← Finset.sum_neg_distrib]
      simp only [mul_neg, Finset.sum_neg_distrib]
    have h0n : ψ₀ (-y) = ψ₀ y := by rw [hψ₀]; exact partialWave_zero_neg ψ y
    have h1n : ψ₁ (-y) = -ψ₁ y := by rw [hψ₁]; exact partialWave_one_neg ψ y
    have h2 : f (-y) = (-(ℓ y : ℂ) + Q y + e₃ (-y)) * (ψ₀ y - ψ₁ y + ψr (-y)) := by
      have : f (-y) = ((ℓ (-y) : ℂ) + Q (-y) + e₃ (-y)) * (ψ₀ (-y) + ψ₁ (-y) + ψr (-y)) := by
        simp only [hf, hψr, he₃, hℓ]; push_cast; ring
      rw [this, hℓn, hQe, h0n, h1n]; push_cast; ring
    have hψy : ψ y = ψ₀ y + ψ₁ y + ψr y := by simp only [hψr]; ring
    have hψny : ψ (-y) = ψ₀ y - ψ₁ y + ψr (-y) := by
      rw [← h0n, ← neg_neg (ψ₁ y), ← h1n]; simp only [hψr]; ring
    simp only [hR, hfo]
    rw [h1, h2, hψy, hψny]
    ring
  have hRO : R =O[𝓝 0] fun y => ‖y‖ ^ (5/2 : ℝ) := by
    have hℓO : (fun y => (ℓ y : ℂ)) =O[𝓝 0] fun y : Phys => ‖y‖ ^ (1 : ℝ) := by
      have hlin : ∀ x, (ℓ x : ℂ) = cornerParent_dipole (fun j => -(h j : ℂ)) x := fun x => by
        rw [cornerParent_dipole_apply]; simp only [hℓ]; push_cast
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hlin]; exact theoremJ_dipole_isBigO _
    have hrO : ψr =O[𝓝 0] fun y => ‖y‖ ^ (3/2 : ℝ) := by rw [hψr, hψ₀, hψ₁]; exact hψ.rest
    have hrnO := theoremJ_isBigO_comp_neg hrO
    have hQO : (fun y => (Q y : ℂ)) =O[𝓝 0] fun y : Phys => ‖y‖ ^ (2 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound CQ (Eventually.of_forall fun y => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact_mod_cast hQb y
    have h1O : ψ₁ =O[𝓝 0] fun y => ‖y‖ ^ (1 : ℝ) := by
      have hd := hψ.dipole
      have hmain : (fun y : Phys => (1 - ζ / 2 * ‖y‖ : ℝ) • cornerParent_dipole β y)
          =O[𝓝 0] fun y => ‖y‖ ^ (1 : ℝ) := by
        have hc : Continuous fun y : Phys => ((1 - ζ / 2 * ‖y‖ : ℝ) : ℂ) := by fun_prop
        have := theoremJ_ynorm_rpow_mul (p := 0) (q := 1) (by norm_num)
          (theoremJ_isBigO_one_of_continuous hc) (theoremJ_dipole_isBigO β)
        simpa [Complex.real_smul] using this
      have := (hd.trans (theoremJ_ynorm_rpow_mono (by norm_num) (by norm_num))).add hmain
      rw [hψ₁]; simpa using this
    have heO : (fun y => (e₃ y : ℂ)) =O[𝓝 0] fun y : Phys => ‖y‖ ^ (3 : ℝ) := by
      refine Asymptotics.IsBigO.of_norm_left ?_
      simpa [Complex.norm_real] using hrem.norm_left
    have heOn := theoremJ_isBigO_comp_neg heO
    have hψO := theoremJ_isBigO_one_of_continuous hψc
    have hψnO := theoremJ_isBigO_comp_neg hψO
    have t1 := theoremJ_ynorm_rpow_mul (by norm_num) hℓO (hrO.add hrnO)
    have t2 := theoremJ_ynorm_rpow_mul (by norm_num)
      (theoremJ_ynorm_rpow_mul (p := 0) (by norm_num)
        (theoremJ_isBigO_one_of_continuous (continuous_const : Continuous fun _ : Phys => (2 : ℂ)))
        hQO) h1O
    have t3 := theoremJ_ynorm_rpow_mul (by norm_num) hQO (hrO.sub hrnO)
    have t4 := theoremJ_ynorm_rpow_mul (by norm_num) heO hψO
    have t5 := theoremJ_ynorm_rpow_mul (by norm_num) heOn hψnO
    have m : ∀ {p : ℝ}, 5/2 ≤ p → (fun y : Phys => ‖y‖ ^ p) =O[𝓝 0] fun y => ‖y‖ ^ (5/2 : ℝ) :=
      fun hp => theoremJ_ynorm_rpow_mono (by norm_num) hp
    have hsum := ((((t1.trans (m (by norm_num))).add (t2.trans (m (by norm_num)))).add
      (t3.trans (m (by norm_num)))).add (t4.trans (m (by norm_num)))).sub
      (t5.trans (m (by norm_num)))
    have := hsum.const_mul_left (1/2 : ℂ)
    refine this.congr_left fun y => ?_
    rw [hRid y]
  -- (f) combine
  have hpt : ∀ y, partialWave 1 (fun x => (E x : ℂ) * ψ x) y -
        ((E₀ : ℂ) * ((1 - ζ / 2 * ‖y‖ : ℝ) • cornerParent_dipole β y) -
          ((∑ j : Fin 3, h j * y j : ℝ) : ℂ) * ((1 - ζ * ‖y‖ : ℝ) • ψ 0)) =
      (E₀ : ℂ) * (ψ₁ y - (1 - ζ / 2 * ‖y‖ : ℝ) • cornerParent_dipole β y) +
        (ℓ y : ℂ) * (ψ₀ y - (1 - ζ * ‖y‖ : ℝ) • ψ 0) + partialWave 1 R y := by
    intro y
    rw [ha, hb, hc, hℓ]
    simp only [Complex.real_smul]; push_cast; ring
  subst hψ₀ hψ₁
  have hA := (hψ.dipole.const_mul_left (E₀ : ℂ))
  have hB : (fun y => (ℓ y : ℂ) * (partialWave 0 ψ y - (1 - ζ * ‖y‖ : ℝ) • ψ 0)) =O[𝓝 0]
      fun y => ‖y‖ ^ (5/2 : ℝ) := by
    have hlin : ∀ x, (ℓ x : ℂ) = cornerParent_dipole (fun j => -(h j : ℂ)) x := fun x => by
      rw [cornerParent_dipole_apply]; simp only [hℓ]; push_cast
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have := theoremJ_ynorm_rpow_mul (by norm_num)
      ((theoremJ_dipole_isBigO (fun j => -(h j : ℂ))).congr_left fun x => (hlin x).symm)
      hψ.mean
    exact this.trans (theoremJ_ynorm_rpow_mono (p := 1 + 2) (q := 5/2) (by norm_num) (by norm_num))
  exact ((hA.add hB).add (partialWave_one_isBigO hRO)).congr_left fun y => (hpt y).symm

end ThermalCrystals.Ground
