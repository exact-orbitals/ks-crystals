import ThermalCrystals.SharedWardPairHardy
import ThermalCrystals.SharedWardTagSquareCubic

/-! # The tag `H¹` cost of the partner gradient of a cut-off pair column (WF)

For an `H²` wave `ψ`, distinct electrons `t ≠ c` and a smooth pair profile `P` of the
relative position, put `w = P(x_c - x_t) ψ` and `v_e = ∂_{c,e} w`. The folded cubic
Sobolev bound `tag_square_cubic` controls `v_e` at the tag `t` by the tag `H¹` energy
`‖v_e‖² + ½ Σ_a ‖∂_{t,a} v_e‖²`. The mixed derivative `∂_{t,a} ∂_{c,e} w` is paid by the
two directional pure second derivatives (`mixed_graph_bound`, the Fourier inequality
`2|ξ|²|η|² ≤ |ξ|⁴ + |η|⁴`), and the product rule localizes every term to the support of
the pair profile. The result is the pair-localized directional `H²` density of `ψ` in both
tags, with a constant depending only on the profile. -/

noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.SharedWard
open PhysicalBoundary
variable {N : ℕ}

private theorem parseval_sq (S : Lattice) (u : SpaceSpinL2 S N) :
    HasSum (fun p : SectorSpin N × SectorFreq N => ‖sectorCoeff S u p.1 p.2‖^2) (‖u‖^2) := by
  have eq (z : ℂ) : (conj z*z).re = ‖z‖^2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have ip : (inner ℂ u u).re = ‖u‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]; change ((‖u‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [eq, ip] using Complex.hasSum_re (sector_parseval S u u)

/-- The tag `H¹` energy of `tag_square_cubic` is the norm plus half the tag gradient. -/
theorem tag_energy_hasSum (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) (i : Fin N) :
    HasSum (fun p : SectorSpin N × SectorFreq N => (1 + S.kin 0 (p.2 i)) * ‖sectorCoeff S u p.1 p.2‖^2)
      (‖u‖^2 + (1/2) * ∑ a, ‖WardPilot.first S u i a‖^2) := by
  have g (a : Fin 3) : HasSum (fun p : SectorSpin N × SectorFreq N =>
      S.momentum 0 (p.2 i) a ^ 2 * ‖sectorCoeff S u p.1 p.2‖^2) (‖WardPilot.first S u i a‖^2) := by
    refine (parseval_sq S (WardPilot.first S u i a)).congr_fun fun p => ?_
    rw [first_coefficient S u hu]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have all := (parseval_sq S u).add ((hasSum_sum (s := Finset.univ) fun a _ => g a).mul_left (1/2))
  refine all.congr_fun fun p => ?_
  simp only [Lattice.kin, ← Finset.sum_mul]
  ring

private theorem two_term (α β x y : ℂ) {m : ℝ} (hα : ‖α‖ ≤ m) (hβ : ‖β‖ ≤ m) :
    ‖α*x + β*y‖^2 ≤ 2*m^2*(‖x‖^2 + ‖y‖^2) := by
  have h := norm_add_le (α*x) (β*y)
  rw [norm_mul, norm_mul] at h
  have m0 : 0 ≤ m := (norm_nonneg _).trans hα
  have a := mul_le_mul_of_nonneg_right hα (norm_nonneg x)
  have b := mul_le_mul_of_nonneg_right hβ (norm_nonneg y)
  have s : ‖α*x + β*y‖ ≤ m*‖x‖ + m*‖y‖ := h.trans (add_le_add a b)
  have s2 := pow_le_pow_left₀ (norm_nonneg _) s 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg m0 m0]

private theorem three_term (α β γ x y z : ℂ) {m : ℝ} (hα : ‖α‖ ≤ m) (hβ : ‖β‖ ≤ m) (hγ : ‖γ‖ ≤ m) :
    ‖α*x + 2*β*y + γ*z‖^2 ≤ 12*m^2*(‖x‖^2 + ‖y‖^2 + ‖z‖^2) := by
  have m0 : 0 ≤ m := (norm_nonneg _).trans hα
  have h1 := norm_add_le (α*x + 2*β*y) (γ*z)
  have h2 := norm_add_le (α*x) (2*β*y)
  simp only [norm_mul, Complex.norm_ofNat] at h1 h2
  have a := mul_le_mul_of_nonneg_right hα (norm_nonneg x)
  have b := mul_le_mul_of_nonneg_right hβ (norm_nonneg y)
  have c := mul_le_mul_of_nonneg_right hγ (norm_nonneg z)
  have s : ‖α*x + 2*β*y + γ*z‖ ≤ m*‖x‖ + 2*(m*‖y‖) + m*‖z‖ := by
    calc _ ≤ ‖α*x + 2*β*y‖ + ‖γ‖*‖z‖ := by simpa [norm_mul] using norm_add_le (α*x + 2*β*y) (γ*z)
      _ ≤ (‖α‖*‖x‖ + 2*(‖β‖*‖y‖)) + ‖γ‖*‖z‖ := by
          gcongr
          simpa [norm_mul, mul_assoc] using norm_add_le (α*x) (2*β*y)
      _ ≤ _ := by gcongr
  have s2 := pow_le_pow_left₀ (norm_nonneg _) s 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖), mul_nonneg m0 m0,
    mul_nonneg (mul_nonneg m0 m0) (sq_nonneg (‖x‖ - 2*‖y‖)), mul_nonneg (mul_nonneg m0 m0) (sq_nonneg (2*‖y‖ - ‖z‖)),
    mul_nonneg (mul_nonneg m0 m0) (sq_nonneg (‖x‖ - ‖z‖))]

/-- The pair-localized directional `H²` density of a column `u` at the tag `t`, on the
partners `c` whose relative chart position lies within `ρ`. -/
def pairNear (S : Lattice) (b : Fin 3 → ℝ) (ρ : ℝ) (t c : Fin N) (q : SectorConfig N) : ℝ :=
  if ‖hardyChartPosition S b ((q c).1 - (q t).1)‖ ≤ ρ then 1 else 0

/-- The directional `H²` density of the tag `t`. -/
def tagH2Density (S : Lattice) (u : SpaceSpinL2 S N) (t : Fin N) (q : SectorConfig N) : ℝ :=
  ‖u q‖^2 + ∑ j, ‖WardPilot.first S u t j q‖^2 + ∑ j, ‖WardPilot.second S u t j q‖^2

theorem tagH2Density_nonneg (S : Lattice) (u : SpaceSpinL2 S N) (t : Fin N) (q : SectorConfig N) :
    0 ≤ tagH2Density S u t q := by unfold tagH2Density; positivity

/-- A profile of the relative position supported in the chart ball of radius `ρ`, with
value and diagonal derivatives bounded by `M`. -/
structure PairProfileBound (S : Lattice) (b : Fin 3 → ℝ) (P : WardPilot.Profile S) (ρ M : ℝ) : Prop where
  val : ∀ θ, |P.val θ| ≤ M
  d : ∀ j θ, |P.d j θ| ≤ M
  dd : ∀ j θ, |P.dd j θ| ≤ M
  out : ∀ θ, ρ < ‖hardyChartPosition S b θ‖ → P.val θ = 0 ∧ (∀ j, P.d j θ = 0) ∧ ∀ j, P.dd j θ = 0

private theorem local_bound {S : Lattice} {b : Fin 3 → ℝ} {P : WardPilot.Profile S} {ρ M : ℝ}
    (hP : PairProfileBound S b P ρ M) (f : C(Cell, ℝ)) (hf : f = P.val ∨ (∃ j, f = P.d j) ∨ ∃ j, f = P.dd j)
    (θ : Cell) :
    ‖(f θ : ℂ)‖ ≤ M * (if ‖hardyChartPosition S b θ‖ ≤ ρ then 1 else 0) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  split_ifs with h
  · rw [mul_one]
    rcases hf with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hP.val θ
    · exact hP.d j θ
    · exact hP.dd j θ
  · have o := hP.out θ (not_le.mp h)
    rw [mul_zero]
    rcases hf with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [o.1, abs_zero]
    · rw [o.2.1 j, abs_zero]
    · rw [o.2.2 j, abs_zero]

/-- **Column cost.** The tag `H¹` energies at `t` of the three partner derivatives of the cut-off
column are bounded by the pair-localized directional `H²` densities of `ψ` at both tags. -/
theorem pair_column_cost (S : Lattice) (b : Fin 3 → ℝ) {t c : Fin N} (ht : t ≠ c)
    {P : WardPilot.Profile S} {ρ M : ℝ} (hP : PairProfileBound S b P ρ M)
    (ψ : SpaceSpinL2 S N) (hψ : sectorMemH2 S ψ) :
    let w := GateKinetic.mult S (pairProfile c t P.val) ψ
    sectorMemH2 S w ∧
    ENNReal.ofReal (∑ e, (‖WardPilot.first S w c e‖^2 +
        (1/2) * ∑ a, ‖WardPilot.first S (WardPilot.first S w c e) t a‖^2)) ≤
      ENNReal.ofReal (48 * M^2) * ∫⁻ q, ENNReal.ofReal (pairNear S b ρ t c q *
        (tagH2Density S ψ t q + tagH2Density S ψ c q)) ∂fermionConfigMeasure S N := by
  intro w
  let G := pairProfileDerivatives S c t ht P
  obtain ⟨hw, -⟩ := GateKinetic.graph_mult S G ψ hψ
  refine ⟨hw, ?_⟩
  -- the mixed derivatives are paid by the pure second derivatives
  have mixed (e a : Fin 3) : (1/2) * ‖WardPilot.first S (WardPilot.first S w c e) t a‖^2 ≤
      (1/4) * (‖WardPilot.second S w t a‖^2 + ‖WardPilot.second S w c e‖^2) := by
    have := mixed_graph_bound S w hw t c a e
    linarith
  have step1 : (∑ e, (‖WardPilot.first S w c e‖^2 +
        (1/2) * ∑ a, ‖WardPilot.first S (WardPilot.first S w c e) t a‖^2)) ≤
      ∑ e, ‖WardPilot.first S w c e‖^2 + ∑ a, ‖WardPilot.second S w t a‖^2 +
        ∑ e, ‖WardPilot.second S w c e‖^2 := by
    have n1 (i : Fin N) (a : Fin 3) : 0 ≤ ‖WardPilot.second S w i a‖^2 := sq_nonneg _
    simp only [Fin.sum_univ_three]
    linarith [mixed 0 0, mixed 0 1, mixed 0 2, mixed 1 0, mixed 1 1, mixed 1 2, mixed 2 0, mixed 2 1,
      mixed 2 2, n1 t 0, n1 t 1, n1 t 2, n1 c 0, n1 c 1, n1 c 2]
  -- pointwise product rule on the support of the profile
  let near := pairNear S b ρ t c
  let rel (q : SectorConfig N) : Cell := (q c).1 - (q t).1
  have bnd (f : C(Cell, ℝ)) (hf : f = P.val ∨ (∃ j, f = P.d j) ∨ ∃ j, f = P.dd j) (q : SectorConfig N) :
      ‖(f (rel q) : ℂ)‖ ≤ M * near q := local_bound hP f hf (rel q)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hP.val 0)
  have firstAE (i : Fin N) (j : Fin 3) : ∀ᵐ q ∂fermionConfigMeasure S N,
      WardPilot.first S w i j q = (pairSign c t i * P.d j (rel q) : ℝ) * ψ q +
        (P.val (rel q) : ℂ) * WardPilot.first S ψ i j q := by
    rw [(GateKinetic.directional_product S G ψ hψ i j).1]
    filter_upwards [Lp.coeFn_add (GateKinetic.mult S (G.d i j) ψ)
        (GateKinetic.mult S (pairProfile c t P.val) (WardPilot.first S ψ i j)),
      GateKinetic.mult_ae S (G.d i j) ψ,
      GateKinetic.mult_ae S (pairProfile c t P.val) (WardPilot.first S ψ i j)] with q h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
    simp [G, pairProfileDerivatives, pairProfile, rel]
  have secondAE (i : Fin N) (j : Fin 3) : ∀ᵐ q ∂fermionConfigMeasure S N,
      WardPilot.second S w i j q = (pairSign c t i * (pairSign c t i * P.dd j (rel q)) : ℝ) * ψ q +
        2 * (pairSign c t i * P.d j (rel q) : ℝ) * WardPilot.first S ψ i j q +
        (P.val (rel q) : ℂ) * WardPilot.second S ψ i j q := by
    rw [(GateKinetic.directional_product S G ψ hψ i j).2]
    filter_upwards [Lp.coeFn_add (GateKinetic.mult S (G.dd i j) ψ + (2:ℂ) • GateKinetic.mult S (G.d i j)
        (WardPilot.first S ψ i j)) (GateKinetic.mult S (pairProfile c t P.val) (WardPilot.second S ψ i j)),
      Lp.coeFn_add (GateKinetic.mult S (G.dd i j) ψ) ((2:ℂ) • GateKinetic.mult S (G.d i j) (WardPilot.first S ψ i j)),
      Lp.coeFn_smul (2:ℂ) (GateKinetic.mult S (G.d i j) (WardPilot.first S ψ i j)),
      GateKinetic.mult_ae S (G.dd i j) ψ, GateKinetic.mult_ae S (G.d i j) (WardPilot.first S ψ i j),
      GateKinetic.mult_ae S (pairProfile c t P.val) (WardPilot.second S ψ i j)] with q h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅, h₆, smul_eq_mul]
    simp [G, pairProfileDerivatives, pairProfile, rel, mul_assoc]
  have sgn (i : Fin N) : |pairSign c t i| ≤ 1 := by
    unfold pairSign; split_ifs <;> norm_num
  have nn (q : SectorConfig N) : 0 ≤ near q ∧ near q ≤ 1 ∧ near q * near q = near q := by
    simp only [near, pairNear]; split_ifs <;> norm_num
  have sb (i : Fin N) (x : ℝ) (q : SectorConfig N) (hx : ‖(x : ℂ)‖ ≤ M * near q) :
      ‖((pairSign c t i * x : ℝ) : ℂ)‖ ≤ M * near q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rw [Complex.norm_real, Real.norm_eq_abs] at hx
    exact (mul_le_of_le_one_left (abs_nonneg _) (sgn i)).trans hx
  have pd (j : Fin 3) (q : SectorConfig N) := bnd (P.d j) (Or.inr (Or.inl ⟨j, rfl⟩)) q
  have pdd (j : Fin 3) (q : SectorConfig N) := bnd (P.dd j) (Or.inr (Or.inr ⟨j, rfl⟩)) q
  have pv (q : SectorConfig N) := bnd P.val (Or.inl rfl) q
  have fb (e : Fin 3) : ∀ᵐ q ∂fermionConfigMeasure S N, ‖WardPilot.first S w c e q‖^2 ≤
      2*(M * near q)^2*(‖ψ q‖^2 + ‖WardPilot.first S ψ c e q‖^2) := by
    filter_upwards [firstAE c e] with q h
    rw [h]
    exact two_term _ _ _ _ (sb c _ q (pd e q)) (pv q)
  have sbd (i : Fin N) (a : Fin 3) : ∀ᵐ q ∂fermionConfigMeasure S N, ‖WardPilot.second S w i a q‖^2 ≤
      12*(M * near q)^2*(‖ψ q‖^2 + ‖WardPilot.first S ψ i a q‖^2 + ‖WardPilot.second S ψ i a q‖^2) := by
    filter_upwards [secondAE i a] with q h
    rw [h]
    exact three_term _ _ _ _ _ _ (sb i _ q (sb i _ q (pdd a q))) (sb i _ q (pd a q)) (pv q)
  have point : ∀ᵐ q ∂fermionConfigMeasure S N,
      (∑ e, ‖WardPilot.first S w c e q‖^2) + (∑ a, ‖WardPilot.second S w t a q‖^2) +
        (∑ e, ‖WardPilot.second S w c e q‖^2) ≤
      48 * M^2 * (near q * (tagH2Density S ψ t q + tagH2Density S ψ c q)) := by
    filter_upwards [ae_all_iff.mpr fb, ae_all_iff.mpr (sbd t), ae_all_iff.mpr (sbd c)] with q h1 h2 h3
    obtain ⟨n0, n1, n2⟩ := nn q
    have K : (M * near q)^2 = M^2 * near q := by rw [mul_pow, sq (near q), n2]
    simp only [K] at h1 h2 h3
    set k := M^2 * near q with hk
    have k0 : 0 ≤ k := by positivity
    have lin : (∑ e : Fin 3, ‖WardPilot.first S w c e q‖^2) + (∑ a : Fin 3, ‖WardPilot.second S w t a q‖^2) +
        (∑ e : Fin 3, ‖WardPilot.second S w c e q‖^2) ≤
        k * (78 * ‖ψ q‖^2 + 14 * (‖WardPilot.first S ψ c 0 q‖^2 + ‖WardPilot.first S ψ c 1 q‖^2 +
          ‖WardPilot.first S ψ c 2 q‖^2) + 12 * (‖WardPilot.first S ψ t 0 q‖^2 + ‖WardPilot.first S ψ t 1 q‖^2 +
          ‖WardPilot.first S ψ t 2 q‖^2) + 12 * (‖WardPilot.second S ψ t 0 q‖^2 + ‖WardPilot.second S ψ t 1 q‖^2 +
          ‖WardPilot.second S ψ t 2 q‖^2) + 12 * (‖WardPilot.second S ψ c 0 q‖^2 +
          ‖WardPilot.second S ψ c 1 q‖^2 + ‖WardPilot.second S ψ c 2 q‖^2)) := by
      simp only [Fin.sum_univ_three]
      linarith [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2, h3 0, h3 1, h3 2]
    have hX : (78 * ‖ψ q‖^2 + 14 * (‖WardPilot.first S ψ c 0 q‖^2 + ‖WardPilot.first S ψ c 1 q‖^2 +
          ‖WardPilot.first S ψ c 2 q‖^2) + 12 * (‖WardPilot.first S ψ t 0 q‖^2 + ‖WardPilot.first S ψ t 1 q‖^2 +
          ‖WardPilot.first S ψ t 2 q‖^2) + 12 * (‖WardPilot.second S ψ t 0 q‖^2 + ‖WardPilot.second S ψ t 1 q‖^2 +
          ‖WardPilot.second S ψ t 2 q‖^2) + 12 * (‖WardPilot.second S ψ c 0 q‖^2 +
          ‖WardPilot.second S ψ c 1 q‖^2 + ‖WardPilot.second S ψ c 2 q‖^2)) ≤
        48 * (tagH2Density S ψ t q + tagH2Density S ψ c q) := by
      simp only [tagH2Density, Fin.sum_univ_three]
      nlinarith [sq_nonneg ‖ψ q‖, sq_nonneg ‖WardPilot.first S ψ c 0 q‖, sq_nonneg ‖WardPilot.first S ψ c 1 q‖,
        sq_nonneg ‖WardPilot.first S ψ c 2 q‖, sq_nonneg ‖WardPilot.first S ψ t 0 q‖,
        sq_nonneg ‖WardPilot.first S ψ t 1 q‖, sq_nonneg ‖WardPilot.first S ψ t 2 q‖,
        sq_nonneg ‖WardPilot.second S ψ t 0 q‖, sq_nonneg ‖WardPilot.second S ψ t 1 q‖,
        sq_nonneg ‖WardPilot.second S ψ t 2 q‖, sq_nonneg ‖WardPilot.second S ψ c 0 q‖,
        sq_nonneg ‖WardPilot.second S ψ c 1 q‖, sq_nonneg ‖WardPilot.second S ψ c 2 q‖]
    calc _ ≤ _ := lin
      _ ≤ k * (48 * (tagH2Density S ψ t q + tagH2Density S ψ c q)) := mul_le_mul_of_nonneg_left hX k0
      _ = _ := by rw [hk]; ring
  -- integrate
  have sqL (f : SpaceSpinL2 S N) : ENNReal.ofReal (‖f‖^2) =
      ∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂fermionConfigMeasure S N := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp f).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
      (ae_of_all _ fun _ => by positivity)]
    congr 1
    let : InnerProductSpace ℝ ℂ := InnerProductSpace.complexToReal
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  have ms (f : SpaceSpinL2 S N) : Measurable fun q => ENNReal.ofReal (‖f q‖^2) :=
    ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal
  have total : ENNReal.ofReal ((∑ e, ‖WardPilot.first S w c e‖^2) + (∑ a, ‖WardPilot.second S w t a‖^2) +
        (∑ e, ‖WardPilot.second S w c e‖^2)) =
      ∫⁻ q, ENNReal.ofReal ((∑ e, ‖WardPilot.first S w c e q‖^2) + (∑ a, ‖WardPilot.second S w t a q‖^2) +
        (∑ e, ‖WardPilot.second S w c e q‖^2)) ∂fermionConfigMeasure S N := by
    have p1 (q : SectorConfig N) : ENNReal.ofReal ((∑ e, ‖WardPilot.first S w c e q‖^2) +
        (∑ a, ‖WardPilot.second S w t a q‖^2) + (∑ e, ‖WardPilot.second S w c e q‖^2)) =
        (∑ e, ENNReal.ofReal (‖WardPilot.first S w c e q‖^2)) + (∑ a, ENNReal.ofReal (‖WardPilot.second S w t a q‖^2)) +
        (∑ e, ENNReal.ofReal (‖WardPilot.second S w c e q‖^2)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    have e1 := lintegral_add_left (μ := fermionConfigMeasure S N)
      (f := fun q => (∑ e, ENNReal.ofReal (‖WardPilot.first S w c e q‖^2)) +
        ∑ a, ENNReal.ofReal (‖WardPilot.second S w t a q‖^2))
      ((Finset.measurable_sum _ fun e _ => ms (WardPilot.first S w c e)).add
        (Finset.measurable_sum _ fun a _ => ms (WardPilot.second S w t a)))
      (fun q => ∑ e, ENNReal.ofReal (‖WardPilot.second S w c e q‖^2))
    have e2 := lintegral_add_left (μ := fermionConfigMeasure S N)
      (f := fun q => ∑ e, ENNReal.ofReal (‖WardPilot.first S w c e q‖^2))
      (Finset.measurable_sum _ fun e _ => ms (WardPilot.first S w c e))
      (fun q => ∑ a, ENNReal.ofReal (‖WardPilot.second S w t a q‖^2))
    rw [lintegral_congr p1, e1, e2,
      lintegral_finsetSum _ fun e _ => ms (WardPilot.first S w c e),
      lintegral_finsetSum _ fun e _ => ms (WardPilot.second S w t e),
      lintegral_finsetSum _ fun e _ => ms (WardPilot.second S w c e),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp only [sqL]
  calc _ ≤ ENNReal.ofReal ((∑ e, ‖WardPilot.first S w c e‖^2) + (∑ a, ‖WardPilot.second S w t a‖^2) +
        (∑ e, ‖WardPilot.second S w c e‖^2)) := ENNReal.ofReal_le_ofReal step1
    _ = _ := total
    _ ≤ ∫⁻ q, ENNReal.ofReal (48 * M^2) * ENNReal.ofReal (near q * (tagH2Density S ψ t q + tagH2Density S ψ c q))
          ∂fermionConfigMeasure S N := by
      apply lintegral_mono_ae
      filter_upwards [point] with q hq
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hq.trans_eq (by ring))
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end ThermalCrystals.SharedWard
