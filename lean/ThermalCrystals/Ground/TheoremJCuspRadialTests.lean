import ThermalCrystals.Ground.TheoremJCuspLeavesStatements
import ThermalCrystals.Ground.AngularHardyTransferBase
import Mathlib

/-!
# Weak Coulomb equation to low-mode radial identities

Test the weak equation `-½ Δψ - (ζ/|x|) ψ = q` with `Φ = η(|x|) P(x)`, where `P` is the solid
harmonic of degree `d` and `η(r) = φ(r) / r^d`, so that `Φ = φ(|x|) Y_k(x̂)` away from the origin.
Then

* `lap_radTest`: `Δ Φ = (η'' + (2 + 2d) η' / r) P` for `P` harmonic and homogeneous;
* `eta_lap_profile`: `r^(d+2) (η'' + (2+2d) η'/r) = r² φ'' + 2 r φ' - d (d+1) φ`;
* `polar_coefficient`: polar coordinates turn `∫ η(|x|) P(x) f(x)` into the radial integral of the
  angular coefficient `angCoeff`;
* `ibp_compact`, `radial_final`: one-dimensional integration by parts against `a = angCoeff k ψ`,
  which is `C¹` on `(0, R)`, and combination into the identity of `LowModeRadialTests`.
-/

noncomputable section
open Set Metric Filter MeasureTheory MvPolynomial
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.CuspRadialTests

theorem lap_sum_dir {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (y : Phys) :
    Laplacian.laplacian f y = ∑ a : Fin 3, fderiv ℝ (fun x => fderiv ℝ f x (EuclideanSpace.single a 1)) y
      (EuclideanSpace.single a 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hd y) (differentiableAt_const _)]
  simp

/-- The radial derivative divided by the radius is again a smooth compactly supported profile. -/
theorem div_radius {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ioi 0) :
    ContDiff ℝ ∞ (fun r => η r / r) ∧ HasCompactSupport (fun r => η r / r) ∧
      tsupport (fun r => η r / r) ⊆ tsupport η := by
  obtain ⟨h1, h2, h3⟩ := div_pow_radial_test hη hc hs 1
  simp only [pow_one] at h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  apply closure_mono
  exact fun r hr hz => hr (by simp [hz])

theorem lap_radTest {d : ℕ} {p : Poly3} (hp : p ∈ harmSpace d) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioi 0) {x : Phys}
    (hx : x ≠ 0) :
    Laplacian.laplacian (radTest η p) x =
      (deriv (deriv η) ‖x‖ + (2 + 2 * d : ℝ) * deriv η ‖x‖ / ‖x‖) * peval p x := by
  obtain ⟨hhom, hlap⟩ := mem_harmSpace.1 hp
  have hh : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hhc : HasCompactSupport (deriv η) := hc.deriv
  have hhs : tsupport (deriv η) ⊆ Ioi 0 := tsupport_deriv_subset.trans hs
  obtain ⟨hθ, hθc, hθs⟩ := div_radius hh hhc hhs
  have hθs' : tsupport (fun r => deriv η r / r) ⊆ Ioi 0 := hθs.trans hhs
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  -- first derivatives as radial tests
  have hfirst : ∀ c : Fin 3, (fun y => fderiv ℝ (radTest η p) y (EuclideanSpace.single c 1)) =
      fun y => radTest (fun r => deriv η r / r) (X c * p) y + radTest η (pderiv c p) y := by
    intro c; funext y
    rw [fderiv_radTest hη hs hc]
    simp only [radTest, peval_mul, peval_X]
    ring
  rw [lap_sum_dir (contDiff_radTest hη hs hc p) x]
  simp_rw [hfirst]
  have hd1 : ∀ c : Fin 3, Differentiable ℝ (radTest (fun r => deriv η r / r) (X c * p)) :=
    fun c => (contDiff_radTest hθ hθs' hθc _).differentiable (by simp)
  have hd2 : ∀ c : Fin 3, Differentiable ℝ (radTest η (pderiv c p)) :=
    fun c => (contDiff_radTest hη hs hc _).differentiable (by simp)
  have hdθ : deriv (fun r => deriv η r / r) ‖x‖ =
      (deriv (deriv η) ‖x‖ * ‖x‖ - deriv η ‖x‖ * 1) / ‖x‖ ^ 2 := by
    exact ((hh.differentiable (by simp) ‖x‖).hasDerivAt.div (hasDerivAt_id' ‖x‖) hxn.ne').deriv
  have he := peval_euler hhom x
  have hn := EuclideanSpace.real_norm_sq_eq x
  have hz : ∑ c : Fin 3, peval (pderiv c (pderiv c p)) x = 0 := by
    have h0 := congrArg (fun q => peval q x) hlap
    simp only [polyLap_apply, peval_sum, peval_zero] at h0
    exact h0
  have hterm : ∀ c : Fin 3,
      fderiv ℝ (fun y => radTest (fun r => deriv η r / r) (X c * p) y + radTest η (pderiv c p) y) x
        (EuclideanSpace.single c 1) =
      deriv (fun r => deriv η r / r) ‖x‖ * (x c / ‖x‖) * (x c * peval p x) +
        deriv η ‖x‖ / ‖x‖ * (peval p x + x c * peval (pderiv c p) x) +
      (deriv η ‖x‖ * (x c / ‖x‖) * peval (pderiv c p) x + η ‖x‖ * peval (pderiv c (pderiv c p)) x) := by
    intro c
    rw [show (fun y => radTest (fun r => deriv η r / r) (X c * p) y + radTest η (pderiv c p) y) =
        radTest (fun r => deriv η r / r) (X c * p) + radTest η (pderiv c p) from rfl,
      fderiv_add (hd1 c x) (hd2 c x), add_apply,
      fderiv_radTest hθ hθs' hθc, fderiv_radTest hη hs hc]
    simp only [radTest, Derivation.leibniz, pderiv_X, smul_eq_mul, peval_add, peval_mul, peval_X,
      peval_one, Pi.single_eq_same, mul_one]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ c : Fin 3, deriv (fun r => deriv η r / r) ‖x‖ * (x c / ‖x‖) * (x c * peval p x) =
      deriv (fun r => deriv η r / r) ‖x‖ * peval p x / ‖x‖ * ‖x‖ ^ 2 := by
    rw [hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have s2 : ∑ c : Fin 3, deriv η ‖x‖ * (x c / ‖x‖) * peval (pderiv c p) x =
      deriv η ‖x‖ / ‖x‖ * (d * peval p x) := by
    rw [← he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [s1, s2, hz, hdθ, he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  push_cast
  ring

theorem eta_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (d : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (fun s => φ s / s ^ d) r = (r * deriv φ r - d * φ r) / r ^ (d + 1) := by
  have h := div_pow_radial_deriv hφ d hr
  have hrd : r ^ d ≠ 0 := pow_ne_zero _ hr.ne'
  rw [eq_div_iff (pow_ne_zero _ hr.ne')]
  field_simp at h ⊢
  linear_combination h

theorem eta_lap_profile {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (d : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ (d + 2) * (deriv (deriv (fun s => φ s / s ^ d)) r +
        (2 + 2 * d : ℝ) * deriv (fun s => φ s / s ^ d) r / r) =
      r ^ 2 * deriv (deriv φ) r + 2 * r * deriv φ r - (d * (d + 1) : ℝ) * φ r := by
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  let N : ℝ → ℝ := fun s => s * deriv φ s - d * φ s
  have hev : deriv (fun s => φ s / s ^ d) =ᶠ[nhds r] fun s => N s / s ^ (d + 1) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact eta_deriv hφ d hs
  have hN : HasDerivAt N (deriv φ r + r * deriv (deriv φ) r - d * deriv φ r) r := by
    have h1 := (hasDerivAt_id r).mul (hφ'.differentiable (by simp) r).hasDerivAt
    have h2 := (hφ.differentiable (by simp) r).hasDerivAt.const_mul (d : ℝ)
    have h3 : HasDerivAt N (1 * deriv φ r + r * deriv (deriv φ) r - d * deriv φ r) r := h1.sub h2
    simpa using h3
  have hD := hN.div (hasDerivAt_pow (d + 1) r) (pow_ne_zero _ hr.ne')
  have hDeq : deriv (fun s => N s / s ^ (d + 1)) r = _ := hD.deriv
  rw [hev.deriv_eq, hDeq, hev.eq_of_nhds]
  simp only [N, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hrd : r ^ d ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp
  ring

theorem integrable_of_compact {R : ℝ} {F : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hKs : K ⊆ Ioo 0 R) (hF : ContinuousOn F (Ioo 0 R)) (hz : ∀ r, r ∉ K → F r = 0) :
    Integrable F := by
  have h1 : IntegrableOn F K := (hF.mono hKs).integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).1 h1
  intro r hr
  by_contra h
  exact hr (hz r h)

theorem ibp_compact {R : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo 0 R) {a : ℝ → ℂ} (ha : ContDiffOn ℝ 1 a (Ioo 0 R)) :
    Integrable (fun r => (2 * r * deriv φ r + r ^ 2 * deriv (deriv φ) r) • a r +
      (r ^ 2 * deriv φ r) • deriv a r) ∧
    ∫ r, ((2 * r * deriv φ r + r ^ 2 * deriv (deriv φ) r) • a r +
      (r ^ 2 * deriv φ r) • deriv a r) = 0 := by
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ'' : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hφ').2
  have hK : IsCompact (tsupport φ) := hc
  have hz0 : ∀ r, r ∉ tsupport φ → φ r = 0 := fun r hr => image_eq_zero_of_notMem_tsupport hr
  have hz1 : ∀ r, r ∉ tsupport φ → deriv φ r = 0 := fun r hr => by
    simpa using deriv_of_notMem_tsupport hr
  have hz2 : ∀ r, r ∉ tsupport φ → deriv (deriv φ) r = 0 := fun r hr =>
    deriv_of_notMem_tsupport (fun h => hr (tsupport_deriv_subset h))
  set G : ℝ → ℂ := fun r => (r ^ 2 * deriv φ r) • a r with hG
  set G' : ℝ → ℂ := fun r => (2 * r * deriv φ r + r ^ 2 * deriv (deriv φ) r) • a r +
      (r ^ 2 * deriv φ r) • deriv a r with hG'
  have hder : ∀ r, HasDerivAt G (G' r) r := by
    intro r
    by_cases hr : r ∈ tsupport φ
    · have hr' : r ∈ Ioo 0 R := hs hr
      have hA : HasDerivAt a (deriv a r) r :=
        ((ha.contDiffAt (Ioo_mem_nhds hr'.1 hr'.2)).differentiableAt (by simp)).hasDerivAt
      have hB : HasDerivAt (fun r : ℝ => r ^ 2 * deriv φ r)
          (2 * r * deriv φ r + r ^ 2 * deriv (deriv φ) r) r := by
        have h := (hasDerivAt_pow 2 r).mul (hφ'.differentiable (by simp) r).hasDerivAt
        exact h.congr_deriv (by simp)
      have := hB.smul hA
      simp only [hG, hG']
      convert this using 1
      rw [add_comm]
    · have hev : G =ᶠ[nhds r] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hr] with s hs'
        simp [hG, hz1 s hs']
      have h0 : G' r = 0 := by simp [hG', hz1 r hr, hz2 r hr]
      rw [h0]
      exact (hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hev
  have hGint : Integrable G := by
    have hcont : Continuous G := continuous_iff_continuousAt.2 fun r => (hder r).continuousAt
    refine hcont.integrable_of_hasCompactSupport ?_
    refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro r hr
    by_contra h
    exact hr (by simp [hG, hz1 r h])
  have hG'int : Integrable G' := by
    refine integrable_of_compact (R := R) hK hs ?_ ?_
    · have hd : ContinuousOn (deriv a) (Ioo 0 R) :=
        ha.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
      have hc0 : ContinuousOn a (Ioo 0 R) := ha.continuousOn
      simp only [hG']
      have : Continuous (fun r : ℝ => 2 * r * deriv φ r + r ^ 2 * deriv (deriv φ) r) := by
        have h1 := hφ'.continuous
        have h2 := hφ''.continuous
        fun_prop
      have h3 : Continuous (fun r : ℝ => r ^ 2 * deriv φ r) := by
        have h1 := hφ'.continuous
        fun_prop
      exact (this.continuousOn.smul hc0).add (h3.continuousOn.smul hd)
    · intro r hr
      simp [hG', hz1 r hr, hz2 r hr]
  exact ⟨hG'int, integral_eq_zero_of_hasDerivAt_of_integrable hder hG'int hGint⟩

theorem radial_final {R ζ lam : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo 0 R) {a b : ℝ → ℂ} (ha : ContDiffOn ℝ 1 a (Ioo 0 R))
    (hb : ContinuousOn b (Ioo 0 R))
    (E : ∫ r in Ioi (0 : ℝ), (-(1 / 2 : ℝ) * (r ^ 2 * deriv (deriv φ) r + 2 * r * deriv φ r -
        lam * φ r) - ζ * r * φ r) • a r = ∫ r in Ioi (0 : ℝ), (r ^ 2 * φ r) • b r) :
    (∫ s, deriv φ s • (s ^ 2 • deriv a s)) =
      -∫ s, φ s • (((lam - 2 * ζ * s) • a s) - (2 * s ^ 2) • b s) := by
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ'' : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hφ').2
  have hK : IsCompact (tsupport φ) := hc
  have hz0 : ∀ r, r ∉ tsupport φ → φ r = 0 := fun r hr => image_eq_zero_of_notMem_tsupport hr
  have hz1 : ∀ r, r ∉ tsupport φ → deriv φ r = 0 := fun r hr => by
    simpa using deriv_of_notMem_tsupport hr
  have hz2 : ∀ r, r ∉ tsupport φ → deriv (deriv φ) r = 0 := fun r hr =>
    deriv_of_notMem_tsupport (fun h => hr (tsupport_deriv_subset h))
  have c0 := hφ.continuous
  have c1 := hφ'.continuous
  have c2 := hφ''.continuous
  have ha0 : ContinuousOn a (Ioo 0 R) := ha.continuousOn
  have ha1 : ContinuousOn (deriv a) (Ioo 0 R) :=
    ha.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  obtain ⟨hG'int, hG'⟩ := ibp_compact hφ hc hs ha
  have hA : Integrable (fun r : ℝ => (-(1 / 2 : ℝ) * (r ^ 2 * deriv (deriv φ) r + 2 * r * deriv φ r -
        lam * φ r) - ζ * r * φ r) • a r) :=
    integrable_of_compact hK hs (by fun_prop) (fun r hr => by simp [hz0 r hr, hz1 r hr, hz2 r hr])
  have hB : Integrable (fun r : ℝ => (r ^ 2 * φ r) • b r) :=
    integrable_of_compact hK hs (by fun_prop) (fun r hr => by simp [hz0 r hr])
  have hT : Integrable (fun s : ℝ => deriv φ s • (s ^ 2 • deriv a s)) :=
    integrable_of_compact hK hs (by fun_prop) (fun r hr => by simp [hz1 r hr])
  have hU : Integrable (fun s : ℝ => φ s • (((lam - 2 * ζ * s) • a s) - (2 * s ^ 2) • b s)) :=
    integrable_of_compact hK hs (by fun_prop) (fun r hr => by simp [hz0 r hr])
  have hIoi : ∀ F : ℝ → ℂ, (∀ r, r ∉ tsupport φ → F r = 0) →
      ∫ r in Ioi (0 : ℝ), F r = ∫ r, F r := by
    intro F hF
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => hF r fun h => hr (hs h).1
  rw [hIoi _ (fun r hr => by simp [hz0 r hr, hz1 r hr, hz2 r hr]),
    hIoi _ (fun r hr => by simp [hz0 r hr])] at E
  have hid : ∀ r : ℝ, deriv φ r • (r ^ 2 • deriv a r) +
      φ r • (((lam - 2 * ζ * r) • a r) - (2 * r ^ 2) • b r) =
      ((2 * r * deriv φ r + r ^ 2 * deriv (deriv φ) r) • a r + (r ^ 2 * deriv φ r) • deriv a r) +
      (2 : ℝ) • ((-(1 / 2 : ℝ) * (r ^ 2 * deriv (deriv φ) r + 2 * r * deriv φ r - lam * φ r) -
        ζ * r * φ r) • a r) - (2 : ℝ) • ((r ^ 2 * φ r) • b r) := by
    intro r
    module
  have key : (∫ s, deriv φ s • (s ^ 2 • deriv a s)) +
      ∫ s, φ s • (((lam - 2 * ζ * s) • a s) - (2 * s ^ 2) • b s) = 0 := by
    rw [← integral_add hT hU]
    simp_rw [hid]
    have h2A : Integrable (fun r : ℝ => (2 : ℝ) • ((-(1 / 2 : ℝ) * (r ^ 2 * deriv (deriv φ) r +
        2 * r * deriv φ r - lam * φ r) - ζ * r * φ r) • a r)) := hA.smul (2 : ℝ)
    have h2B : Integrable (fun r : ℝ => (2 : ℝ) • ((r ^ 2 * φ r) • b r)) := hB.smul (2 : ℝ)
    have h3 : Integrable (fun r : ℝ => ((2 * r * deriv φ r + r ^ 2 * deriv (deriv φ) r) • a r +
        (r ^ 2 * deriv φ r) • deriv a r) + (2 : ℝ) • ((-(1 / 2 : ℝ) * (r ^ 2 * deriv (deriv φ) r +
        2 * r * deriv φ r - lam * φ r) - ζ * r * φ r) • a r)) := hG'int.add h2A
    rw [integral_sub h3 h2B, integral_add hG'int h2A, hG', integral_smul, integral_smul, E]
    simp
  exact eq_neg_of_add_eq_zero_left key

/-- A smooth radial profile with compact support in `(0, R)`. -/
def Good (R : ℝ) (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo 0 R

theorem Good.deriv {R : ℝ} {f : ℝ → ℝ} (h : Good R f) : Good R (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2, h.2.1.deriv, tsupport_deriv_subset.trans h.2.2⟩

theorem Good.div {R : ℝ} {f : ℝ → ℝ} (h : Good R f) : Good R (fun r => f r / r) := by
  obtain ⟨h1, h2, h3⟩ := div_radius h.1 h.2.1 (h.2.2.trans Ioo_subset_Ioi_self)
  exact ⟨h1, h2, h3.trans h.2.2⟩

theorem Good.const_mul {R : ℝ} {f : ℝ → ℝ} (h : Good R f) (c : ℝ) : Good R (fun r => c * f r) := by
  refine ⟨contDiff_const.mul h.1, h.2.1.comp_left (g := fun y => c * y) (by simp), ?_⟩
  refine Subset.trans (closure_mono ?_) h.2.2
  intro r hr hz
  exact hr (by simp [hz])

theorem Good.add {R : ℝ} {f g : ℝ → ℝ} (hf : Good R f) (hg : Good R g) :
    Good R (fun r => f r + g r) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  have : tsupport (fun r => f r + g r) ⊆ tsupport f ∪ tsupport g := by
    refine closure_minimal ?_ (isClosed_closure.union isClosed_closure)
    refine (Function.support_add f g).trans ?_
    exact union_subset_union subset_closure subset_closure
  exact this.trans (union_subset hf.2.2 hg.2.2)

theorem Good.sub {R : ℝ} {f g : ℝ → ℝ} (hf : Good R f) (hg : Good R g) :
    Good R (fun r => f r - g r) := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

theorem tsupport_radTest_subset {θ : ℝ → ℝ} (p : Poly3) :
    tsupport (radTest θ p) ⊆ {x : Phys | ‖x‖ ∈ tsupport θ} := by
  refine (tsupport_mul_subset_left (f := fun y : Phys => θ ‖y‖) (g := peval p)).trans ?_
  refine closure_minimal ?_ ((isClosed_tsupport θ).preimage continuous_norm)
  intro x hx
  exact subset_tsupport θ (fun h => hx (by simp [h]))

theorem integrable_radTest_smul {R : ℝ} {θ : ℝ → ℝ} (hθ : Good R θ) (p : Poly3) {f : Phys → ℂ}
    (hf : ContinuousOn f (ball 0 R)) :
    Integrable (fun x : Phys => (θ ‖x‖ * peval p x) • f x) := by
  have hs : tsupport θ ⊆ Ioi 0 := hθ.2.2.trans Ioo_subset_Ioi_self
  have hΦ := contDiff_radTest hθ.1 hs hθ.2.1 p
  have hΦc := hasCompactSupport_radTest hs hθ.2.1 p
  have hsub : tsupport (radTest θ p) ⊆ ball 0 R := by
    intro x hx
    have := hθ.2.2 (tsupport_radTest_subset p hx)
    simpa using this.2
  have h1 : IntegrableOn (fun x : Phys => radTest θ p x • f x) (tsupport (radTest θ p)) :=
    (hΦ.continuous.continuousOn.smul (hf.mono hsub)).integrableOn_compact hΦc
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (radTest θ p)) ?_).1 h1
  intro x hx
  by_contra h
  have h0 : radTest θ p x = 0 := image_eq_zero_of_notMem_tsupport h
  exact hx (by simp only [radTest] at h0; simp [h0])

theorem polar_coefficient (d : ℕ) (Y : Fin (2 * d + 1)) {η : ℝ → ℝ} {f : Phys → ℂ}
    (hi : Integrable (fun x : Phys => (η ‖x‖ * sphHarm d Y x) • f x)) :
    (∫ x, (η ‖x‖ * sphHarm d Y x) • f x) =
      ∫ r in Ioi (0 : ℝ), (r ^ (d + 2) * η r) • angCoeff ⟨d, Y⟩ f r := by
  rw [integral_polar hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r (hr : 0 < r)
  dsimp only
  rw [angCoeff, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one,
    sphHarm_smul, smul_smul, Yk]
  congr 1
  ring

theorem core {ζ R : ℝ} {ψ q : Phys → ℂ}
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ * ‖x‖) • ψ x) (ball 0 R))
    (hq : ContinuousOn q (ball 0 R))
    (weak : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x) • ψ x) =
        ∫ x, φ x • q x)
    (d : ℕ) (Y : Fin (2 * d + 1)) {φ : ℝ → ℝ} (hφ : Good R φ) :
    (∫ s, deriv φ s • (s ^ 2 • deriv (angCoeff ⟨d, Y⟩ ψ) s)) =
      -∫ s, φ s • ((((d : ℝ) * (d + 1) - 2 * ζ * s) • angCoeff ⟨d, Y⟩ ψ s) -
        (2 * s ^ 2) • angCoeff ⟨d, Y⟩ q s) := by
  have hp : sphHarmPoly d Y ∈ harmSpace d := sphHarmPoly_mem d Y
  have hψc : ContinuousOn ψ (ball 0 R) := by
    have h1 : ContinuousOn (fun x : Phys => Real.exp (-ζ * ‖x‖) •
        (Real.exp (ζ * ‖x‖) • ψ x)) (ball 0 R) :=
      (by fun_prop : Continuous fun x : Phys => Real.exp (-ζ * ‖x‖)).continuousOn.smul reg.continuousOn
    refine h1.congr fun x _ => ?_
    simp only [smul_smul, ← Real.exp_add]
    simp
  let η : ℝ → ℝ := fun r => φ r / r ^ d
  have hη : Good R η := by
    obtain ⟨h1, h2, h3⟩ := div_pow_radial_test hφ.1 hφ.2.1 (hφ.2.2.trans Ioo_subset_Ioi_self) d
    refine ⟨h1, h2, ?_⟩
    refine Subset.trans (closure_mono ?_) hφ.2.2
    intro r hr hz
    exact hr (by simp [η, hz])
  let θ : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * (deriv (deriv η) r + (2 + 2 * d : ℝ) * (deriv η r / r)) -
    ζ * (η r / r)
  have hθ : Good R θ :=
    ((hη.deriv.deriv.add (hη.deriv.div.const_mul (2 + 2 * d : ℝ))).const_mul (-(1 / 2 : ℝ))).sub
      (hη.div.const_mul ζ)
  have hηs : tsupport η ⊆ Ioi 0 := hη.2.2.trans Ioo_subset_Ioi_self
  have hΦ := contDiff_radTest hη.1 hηs hη.2.1 (sphHarmPoly d Y)
  have hΦc := hasCompactSupport_radTest hηs hη.2.1 (sphHarmPoly d Y)
  have hΦs : tsupport (radTest η (sphHarmPoly d Y)) ⊆ ball 0 R := by
    intro x hx
    have := hη.2.2 (tsupport_radTest_subset _ hx)
    simpa using this.2
  have W := weak _ hΦ hΦc hΦs
  have hae : ∀ᵐ x : Phys ∂volume, x ≠ 0 := by
    have := (Set.countable_singleton (0 : Phys)).ae_notMem (volume : Measure Phys)
    filter_upwards [this] with x hx using hx
  have hL : (∫ x, (-(1 / 2 : ℝ) * Laplacian.laplacian (radTest η (sphHarmPoly d Y)) x -
      (ζ / ‖x‖) * radTest η (sphHarmPoly d Y) x) • ψ x) =
      ∫ x, (θ ‖x‖ * sphHarm d Y x) • ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [lap_radTest hp hη.1 hη.2.1 hηs hx]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    congr 1
    simp only [radTest, θ, sphHarm]
    field_simp
  have hiL : Integrable (fun x : Phys => (θ ‖x‖ * sphHarm d Y x) • ψ x) volume :=
    integrable_radTest_smul hθ (sphHarmPoly d Y) hψc
  have hiR : Integrable (fun x : Phys => (η ‖x‖ * sphHarm d Y x) • q x) volume :=
    integrable_radTest_smul hη (sphHarmPoly d Y) hq
  have hLint := polar_coefficient d Y hiL
  have hRint := polar_coefficient d Y hiR
  have hW : ∫ r in Ioi (0 : ℝ), (r ^ (d + 2) * θ r) • angCoeff ⟨d, Y⟩ ψ r =
      ∫ r in Ioi (0 : ℝ), (r ^ (d + 2) * η r) • angCoeff ⟨d, Y⟩ q r := by
    rw [← hLint, ← hRint, ← hL]
    exact W
  have h1 : ∀ r ∈ Ioi (0 : ℝ), (r ^ (d + 2) * θ r) • angCoeff ⟨d, Y⟩ ψ r =
      (-(1 / 2 : ℝ) * (r ^ 2 * deriv (deriv φ) r + 2 * r * deriv φ r -
        ((d : ℝ) * (d + 1)) * φ r) - ζ * r * φ r) • angCoeff ⟨d, Y⟩ ψ r := by
    intro r (hr : 0 < r)
    congr 1
    have hprof := eta_lap_profile hφ.1 d hr
    have hF : r ^ (d + 2) * η r = r ^ 2 * φ r := by
      simp only [η]
      have : r ^ d ≠ 0 := pow_ne_zero _ hr.ne'
      field_simp
      ring
    have : r ^ (d + 2) * θ r = -(1 / 2 : ℝ) * (r ^ (d + 2) * (deriv (deriv η) r +
        (2 + 2 * d : ℝ) * deriv η r / r)) - ζ * ((r ^ (d + 2) * η r) / r) := by
      simp only [θ]
      ring
    rw [this, hprof, hF]
    field_simp
  have h2 : ∀ r ∈ Ioi (0 : ℝ), (r ^ (d + 2) * η r) • angCoeff ⟨d, Y⟩ q r =
      (r ^ 2 * φ r) • angCoeff ⟨d, Y⟩ q r := by
    intro r (hr : 0 < r)
    congr 1
    simp only [η]
    have : r ^ d ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_congr_fun measurableSet_Ioi h2] at hW
  exact radial_final hφ.1 hφ.2.1 hφ.2.2 (raw_angCoeff_contDiffOn_pos ⟨d, Y⟩ reg)
    ((angCoeff_continuousOn_radius ⟨d, Y⟩ hq).mono fun r hr => ⟨by linarith [hr.1, hr.2], hr.2⟩) hW

theorem radialTests : theoremJ_cusp_radialTests_statement := by
  intro ζ R hR ψ q reg hq weak k hk φ hφ hφc hφs
  obtain ⟨d, Y⟩ := k
  exact core reg hq weak d Y ⟨hφ, hφc, hφs⟩

end ThermalCrystals.Ground.CuspRadialTests

namespace ThermalCrystals.Ground

/-- The weak Coulomb equation on a ball gives the low-mode radial identities. -/
theorem theoremJ_cusp_radialTests_holds : theoremJ_cusp_radialTests_statement :=
  CuspRadialTests.radialTests

end ThermalCrystals.Ground
