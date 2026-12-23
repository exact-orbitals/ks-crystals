module

public import ThermalCrystals.Ground.AveragedResolvents
public import ThermalCrystals.Ground.WeakEquationRestriction
public import ThermalCrystals.Ground.WeakPoissonProducts

/-! # Limits of weak Poisson equations with bounded errors

If the solutions and the main parts of the sources converge and the errors have one common bound,
the limit solves the equation with an error of the same bound (`exists_limit_error`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace ThermalCrystals.Ground
open AxisBootstrap Interacting Transport

section Bounded

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A function that is a weak limit of functions bounded by `h` is bounded by `h`. -/
private theorem weak_limit_bound {F : Filter ℕ} [F.NeBot] {h : α → ℝ} (h0 : ∀ x, 0 ≤ h x)
    (hh : MemLp h 2 μ) {X : ℕ → Lp ℂ 2 μ} {y : Lp ℂ 2 μ}
    (hX : ∀ n, ∀ᵐ x ∂μ, ‖X n x‖ ≤ h x)
    (weak : ∀ z, Tendsto (fun k => inner ℂ (X k) z) F (𝓝 (inner ℂ y z))) :
    ∀ᵐ x ∂μ, ‖y x‖ ≤ h x := by
  obtain ⟨h', mh, eh⟩ := hh.aestronglyMeasurable
  let A := {x | h' x < ‖y x‖}
  have mA : MeasurableSet A :=
    measurableSet_lt mh.measurable (Lp.stronglyMeasurable y).measurable.norm
  have mθ : MemLp (A.indicator y) 2 μ := (Lp.memLp y).indicator mA.nullMeasurableSet
  let θ := mθ.toLp _
  have cθ : θ =ᵐ[μ] A.indicator y := mθ.coeFn_toLp
  have iθ : Integrable (fun x => h x * ‖θ x‖) μ := hh.integrable_mul (Lp.memLp θ).norm
  have bound (n) : ‖inner ℂ (X n) θ‖ ≤ ∫ x, h x * ‖θ x‖ ∂μ := by
    rw [L2.inner_def]
    refine norm_integral_le_of_norm_le iθ ?_
    filter_upwards [hX n] with x hx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have lim : ‖inner ℂ y θ‖ ≤ ∫ x, h x * ‖θ x‖ ∂μ :=
    le_of_tendsto (weak θ).norm (Eventually.of_forall bound)
  have self : inner ℂ y θ = ((∫ x, ‖θ x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [cθ] with x hx
    rw [hx]
    by_cases hA : x ∈ A
    · rw [indicator_of_mem hA, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    · rw [indicator_of_notMem hA, inner_zero_right, norm_zero]
      norm_num
  have iq : Integrable (fun x => ‖θ x‖ ^ 2) μ := (Lp.memLp θ).norm.integrable_sq
  have nonneg : 0 ≤ᵐ[μ] fun x => ‖θ x‖ ^ 2 - h x * ‖θ x‖ := by
    filter_upwards [cθ, eh] with x hx he
    rw [hx]
    by_cases hA : x ∈ A
    · have lt : h x < ‖y x‖ := he.trans_lt hA
      rw [indicator_of_mem hA]
      have := norm_nonneg (y x)
      show 0 ≤ ‖y x‖ ^ 2 - h x * ‖y x‖
      nlinarith
    · rw [indicator_of_notMem hA]
      simp
  have zero : ∫ x, (‖θ x‖ ^ 2 - h x * ‖θ x‖) ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae nonneg)
    rw [integral_sub iq iθ, sub_nonpos]
    refine le_trans (le_abs_self _) ?_
    rwa [self, Complex.norm_real] at lim
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nonneg (iq.sub iθ)).mp zero, cθ, eh]
    with x hx hc he
  by_contra hA
  have lt : h x < ‖y x‖ := not_le.mp hA
  have mem : x ∈ A := he.symm.trans_lt lt
  rw [hc, indicator_of_mem mem] at hx
  have := h0 x
  have hx' : ‖y x‖ ^ 2 - h x * ‖y x‖ = 0 := hx
  nlinarith

/-- Errors with one square integrable bound have a limit with the same bound that represents every
limit of their pairings. -/
theorem exists_bounded_limit {e : ℕ → α → ℂ} {h : α → ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : MemLp h 2 μ)
    (he : ∀ᶠ n in atTop, AEStronglyMeasurable (e n) μ ∧ ∀ᵐ x ∂μ, ‖e n x‖ ≤ h x) :
    ∃ E : α → ℂ, AEStronglyMeasurable E μ ∧ (∀ᵐ x ∂μ, ‖E x‖ ≤ h x) ∧
      ∀ (φ : α → ℝ) (ℓ : ℂ), MemLp φ 2 μ →
        Tendsto (fun n => ∫ x, φ x • e n x ∂μ) atTop (𝓝 ℓ) → ∫ x, φ x • E x ∂μ = ℓ := by
  classical
  let good (n : ℕ) := AEStronglyMeasurable (e n) μ ∧ ∀ᵐ x ∂μ, ‖e n x‖ ≤ h x
  let f (n : ℕ) : α → ℂ := if good n then e n else 0
  have hf (n) : AEStronglyMeasurable (f n) μ ∧ ∀ᵐ x ∂μ, ‖f n x‖ ≤ h x := by
    by_cases g : good n
    · simpa only [f, ite_eq_left g] using g
    · simp only [f, ite_eq_right g, Pi.zero_apply, norm_zero]
      exact ⟨aestronglyMeasurable_zero, ae_of_all _ h0⟩
  have mf (n) : MemLp (f n) 2 μ := hh.of_le (hf n).1 (by
    filter_upwards [(hf n).2] with x hx
    rwa [Real.norm_of_nonneg (h0 x)])
  let X (n : ℕ) : Lp ℂ 2 μ := (mf n).toLp _
  have hX (n) : ∀ᵐ x ∂μ, ‖X n x‖ ≤ h x := by
    filter_upwards [(mf n).coeFn_toLp, (hf n).2] with x hx hb
    rwa [hx]
  have cap (n) : ‖X n‖ ≤ ‖hh.toLp h‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [hX n, hh.coeFn_toLp] with x hx hc
    rwa [hc, Real.norm_of_nonneg (h0 x)])
  obtain ⟨y, -, weak⟩ := exists_weak_limit (hyperfilter ℕ) cap
  refine ⟨y, Lp.aestronglyMeasurable y, weak_limit_bound h0 hh hX weak, fun φ ℓ hφ lim => ?_⟩
  have mΦ : MemLp (fun x => (φ x : ℂ)) 2 μ := hφ.ofReal
  have pair (w : Lp ℂ 2 μ) : inner ℂ w (mΦ.toLp _) = conj (∫ x, φ x • w x ∂μ) := by
    rw [L2.inner_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [mΦ.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have t := weak (mΦ.toLp _)
  simp only [pair] at t
  have t' := (Complex.continuous_conj.tendsto _).comp t
  simp only [Function.comp_def, Complex.conj_conj] at t'
  refine tendsto_nhds_unique t' ((lim.mono_left Nat.hyperfilter_le_atTop).congr' ?_)
  filter_upwards [Nat.hyperfilter_le_atTop he] with n hn
  refine integral_congr_ae ?_
  filter_upwards [(mf n).coeFn_toLp] with x hx
  rw [hx]
  simp only [f, good, ite_eq_left hn]

end Bounded

section Equation

variable {d : ℕ}

/-- The weight of the two Coulomb poles in the tested equation. -/
private def poleWeight (Z ζ : ℝ) (ψ φ : Chart d → ℝ) (z : Chart d) : ℝ :=
  ψ z - (Z * pole (2 * d + 1) z.1 + ζ * pole 1 z.2) * φ z

private theorem poleWeight_bound (T Z ζ : ℝ) {ψ φ : Chart d → ℝ} (cψ : Continuous ψ)
    (cφ : Continuous φ) :
    Measurable (poleWeight Z ζ ψ φ) ∧ ∃ w : Chart d → ℝ, (∀ z, 0 ≤ w z) ∧
      IntegrableOn w (ball 0 T) ∧ ∀ z ∈ ball (0 : Chart d) T, |poleWeight Z ζ ψ φ z| ≤ w z := by
  obtain ⟨a, ha⟩ := (isCompact_closedBall (0 : Chart d) T).exists_bound_of_continuousOn
    cψ.continuousOn
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : Chart d) T).exists_bound_of_continuousOn
    cφ.continuousOn
  have mp (k : ℕ) : Measurable (pole k) := measurable_norm.inv
  have p0 (z : Chart d) : 0 ≤ poles z := add_nonneg (pole_nonneg _ _) (pole_nonneg _ _)
  refine ⟨cψ.measurable.sub (((((mp _).comp measurable_fst).const_mul Z).add
      (((mp _).comp measurable_snd).const_mul ζ)).mul cφ.measurable),
    fun z => |a| + (|Z| + |ζ|) * |b| * poles z,
    fun z => add_nonneg (abs_nonneg a) (mul_nonneg (by positivity) (p0 z)),
    (integrableOn_const measure_ball_lt_top.ne).add
      ((poles_integrableOn (0 : Chart d) T).const_mul _), fun z hz => ?_⟩
  have hz' := ball_subset_closedBall hz
  have h₁ : |ψ z| ≤ |a| := (ha z hz').trans (le_abs_self a)
  have h₂ : |φ z| ≤ |b| := (hb z hz').trans (le_abs_self b)
  have q₁ := pole_nonneg (2 * d + 1) z.1
  have q₂ := pole_nonneg 1 z.2
  have h₃ : |Z * pole (2 * d + 1) z.1 + ζ * pole 1 z.2| ≤ (|Z| + |ζ|) * poles z := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg q₁, abs_of_nonneg q₂, poles]
    nlinarith [abs_nonneg Z, abs_nonneg ζ, mul_nonneg (abs_nonneg Z) q₂,
      mul_nonneg (abs_nonneg ζ) q₁]
  refine (abs_sub _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul]
  exact (mul_le_mul h₃ h₂ (abs_nonneg _) (mul_nonneg (by positivity) (p0 z))).trans_eq (by ring)

private theorem poleWeight_integrable {T A : ℝ} (Z ζ : ℝ) {ψ φ : Chart d → ℝ}
    (cψ : Continuous ψ) (cφ : Continuous φ) {v : Chart d → ℂ}
    (mv : AEStronglyMeasurable v (volume.restrict (ball 0 T)))
    (bv : ∀ᵐ z ∂volume.restrict (ball 0 T), ‖v z‖ ≤ A) :
    IntegrableOn (fun z => poleWeight Z ζ ψ φ z • v z) (ball 0 T) := by
  obtain ⟨m, w, h0, iw, hw⟩ := poleWeight_bound T Z ζ cψ cφ
  refine (iw.mul_const A).mono' (m.aestronglyMeasurable.smul mv) ?_
  filter_upwards [bv, ae_restrict_mem measurableSet_ball] with z hz hb
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hw z hb) hz (norm_nonneg _) (h0 z)

/-- The two Coulomb poles and bounded functions pass to pointwise limits. -/
private theorem tendsto_poleWeight {T A : ℝ} (Z ζ : ℝ) {ψ φ : Chart d → ℝ} (cψ : Continuous ψ)
    (cφ : Continuous φ) {u : ℕ → Chart d → ℂ} {v : Chart d → ℂ}
    (hu : ∀ᶠ n in atTop, AEStronglyMeasurable (u n) (volume.restrict (ball 0 T)) ∧
      ∀ᵐ z ∂volume.restrict (ball 0 T), ‖u n z‖ ≤ A)
    (lim : ∀ᵐ z ∂volume.restrict (ball 0 T), Tendsto (fun n => u n z) atTop (𝓝 (v z))) :
    Tendsto (fun n => ∫ z in ball (0 : Chart d) T, poleWeight Z ζ ψ φ z • u n z) atTop
      (𝓝 (∫ z in ball (0 : Chart d) T, poleWeight Z ζ ψ φ z • v z)) := by
  obtain ⟨m, w, h0, iw, hw⟩ := poleWeight_bound T Z ζ cψ cφ
  refine tendsto_integral_filter_of_dominated_convergence (fun z => w z * A)
    (hu.mono fun n hn => m.aestronglyMeasurable.smul hn.1) (hu.mono fun n hn => ?_)
    (iw.mul_const A) (lim.mono fun z hz => tendsto_const_nhds.smul hz)
  filter_upwards [hn.2, ae_restrict_mem measurableSet_ball] with z hz hb
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hw z hb) hz (norm_nonneg _) (h0 z)

private theorem integral_split {μ : Measure (Chart d)} {a b f k : Chart d → ℂ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hf : Integrable f μ) (hk : Integrable k μ) :
    ∫ z, ((-(1 / 2 : ℝ)) • a z - b z + f z + k z) ∂μ =
      (-(1 / 2 : ℝ)) • (∫ z, a z ∂μ) - (∫ z, b z ∂μ) + (∫ z, f z ∂μ) + ∫ z, k z ∂μ := by
  have ha' : Integrable (fun z => (-(1 / 2 : ℝ)) • a z) μ := ha.smul (-(1 / 2 : ℝ))
  have i₁ : Integrable (fun z => (-(1 / 2 : ℝ)) • a z - b z) μ := ha'.sub hb
  have i₂ : Integrable (fun z => (-(1 / 2 : ℝ)) • a z - b z + f z) μ := i₁.add hf
  rw [integral_add i₂ hk, integral_add i₁ hf, integral_sub ha' hb, integral_smul]

/-- **Passage to the limit.** The functions `u n` solve the tested Coulomb equation with sources
`g n + e n`. If `u n` and `g n` are bounded and converge almost everywhere on the ball, and the
errors `e n` have a common square integrable bound `h`, then the limit solves the equation with
source `G + E`, where `E` has the bound `h`. -/
theorem exists_limit_error {T Z ζ A : ℝ} {u g e : ℕ → Chart d → ℂ} {v G : Chart d → ℂ}
    {h : Chart d → ℝ}
    (hu : ∀ᶠ n in atTop, AEStronglyMeasurable (u n) (volume.restrict (ball 0 T)) ∧
      ∀ᵐ z ∂volume.restrict (ball 0 T), ‖u n z‖ ≤ A)
    (limu : ∀ᵐ z ∂volume.restrict (ball 0 T), Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (hg : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) (volume.restrict (ball 0 T)) ∧
      ∀ᵐ z ∂volume.restrict (ball 0 T), ‖g n z‖ ≤ A)
    (limg : ∀ᵐ z ∂volume.restrict (ball 0 T), Tendsto (fun n => g n z) atTop (𝓝 (G z)))
    (h0 : ∀ z, 0 ≤ h z) (hh : MemLp h 2 (volume.restrict (ball 0 T)))
    (he : ∀ᶠ n in atTop, AEStronglyMeasurable (e n) (volume.restrict (ball 0 T)) ∧
      ∀ᵐ z ∂volume.restrict (ball 0 T), ‖e n z‖ ≤ h z)
    (eqn : ∀ φ : Chart d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 T →
      ∀ᶠ n in atTop, ∫ z, (-(1 / 2 : ℝ) * (coordinateLaplacian (fun X => φ (X, z.2)) z.1 +
          coordinateLaplacian (fun y => φ (z.1, y)) z.2) -
        (Z / ‖z.1‖ + ζ / ‖z.2‖) * φ z) • u n z = ∫ z, φ z • (g n z + e n z)) :
    ∃ E : Chart d → ℂ, AEStronglyMeasurable E (volume.restrict (ball 0 T)) ∧
      (∀ᵐ z ∂volume.restrict (ball 0 T), ‖E z‖ ≤ h z) ∧
      WeakPoissonOn (ball 0 T) v
        (fun z => (Z * pole (2 * d + 1) z.1 + ζ * pole 1 z.2) • v z + G z + E z) := by
  obtain ⟨E, mE, bE, rep⟩ := exists_bounded_limit h0 hh he
  refine ⟨E, mE, bE, fun φ hφ hc hs => ?_⟩
  have limit_bound {u : ℕ → Chart d → ℂ} {v : Chart d → ℂ}
      (hu : ∀ᶠ n in atTop, AEStronglyMeasurable (u n) (volume.restrict (ball 0 T)) ∧
        ∀ᵐ z ∂volume.restrict (ball 0 T), ‖u n z‖ ≤ A)
      (lim : ∀ᵐ z ∂volume.restrict (ball 0 T), Tendsto (fun n => u n z) atTop (𝓝 (v z))) :
      AEStronglyMeasurable v (volume.restrict (ball 0 T)) ∧
        ∀ᵐ z ∂volume.restrict (ball 0 T), ‖v z‖ ≤ A := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hu
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hN (n + N) (by omega)).1)
      (lim.mono fun z hz => hz.comp (tendsto_add_atTop_nat N)), ?_⟩
    filter_upwards [lim, ae_all_iff.mpr fun n => (hN (n + N) (by omega)).2] with z hz hb
    exact le_of_tendsto' (hz.comp (tendsto_add_atTop_nat N)).norm hb
  obtain ⟨mv, bv⟩ := limit_bound hu limu
  obtain ⟨mG, bG⟩ := limit_bound hg limg
  have cL := (laplacian_smooth hφ).continuous
  have cφ := hφ.continuous
  let ψ := fun z : Chart d => -(1 / 2 : ℝ) * laplacian φ z
  have cψ : Continuous ψ := cL.const_mul _
  have c0 : Continuous fun _ : Chart d => (0 : ℝ) := continuous_const
  have tu := tendsto_poleWeight Z ζ cψ cφ hu limu
  have tg := tendsto_poleWeight 0 0 cφ c0 hg limg
  have mφ : MemLp φ 2 (volume.restrict (ball 0 T)) :=
    (cφ.memLp_of_hasCompactSupport hc).restrict _
  have pairing {f : Chart d → ℂ} (mf : AEStronglyMeasurable f (volume.restrict (ball 0 T)))
      (bf : ∀ᵐ z ∂volume.restrict (ball 0 T), ‖f z‖ ≤ h z) :
      IntegrableOn (fun z => φ z • f z) (ball 0 T) := by
    have m : MemLp f 2 (volume.restrict (ball 0 T)) := hh.of_le mf (bf.mono fun z hz => by
      rwa [Real.norm_of_nonneg (h0 z)])
    exact memLp_one_iff_integrable.mp (mφ.smul (r := 1) m)
  have plain (z : Chart d) : poleWeight 0 0 φ (fun _ => 0) z = φ z := by
    simp only [poleWeight, mul_zero, sub_zero]
  simp only [plain] at tg
  have finite : ∀ᶠ n in atTop, (∫ z in ball 0 T, poleWeight Z ζ ψ φ z • u n z) -
      ∫ z in ball 0 T, φ z • g n z = ∫ z in ball 0 T, φ z • e n z := by
    filter_upwards [eqn φ hφ hc hs, hg, he] with n hn gn en
    have off {z : Chart d} (hz : z ∉ ball (0 : Chart d) T) : φ z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hz (hs h)
    have left : ∫ z in ball 0 T, poleWeight Z ζ ψ φ z • u n z =
        ∫ z, poleWeight Z ζ ψ φ z • u n z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [poleWeight, off hz, mul_zero, sub_zero]
        simp only [ψ]
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs (laplacian_tsupport _ h)), mul_zero, zero_smul]
    have right : ∫ z in ball 0 T, φ z • (g n z + e n z) = ∫ z, φ z • (g n z + e n z) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [off hz, zero_smul]
    have same (z : Chart d) : poleWeight Z ζ ψ φ z =
        -(1 / 2 : ℝ) * (coordinateLaplacian (fun X => φ (X, z.2)) z.1 +
          coordinateLaplacian (fun y => φ (z.1, y)) z.2) -
        (Z / ‖z.1‖ + ζ / ‖z.2‖) * φ z := by
      simp only [poleWeight, ψ, laplacian_eq_slices hφ, pole, div_eq_mul_inv]
    have ig : IntegrableOn (fun z => φ z • g n z) (ball 0 T) := by
      simpa only [plain] using poleWeight_integrable 0 0 cφ c0 gn.1 gn.2
    have ie : IntegrableOn (fun z => φ z • e n z) (ball 0 T) := pairing en.1 en.2
    simp only [← same] at hn
    rw [left, hn, ← right, sub_eq_iff_eq_add', ← integral_add ig ie]
    simp only [smul_add]
  have value := rep φ _ mφ ((tu.sub tg).congr' finite)
  have iv : IntegrableOn (fun z => laplacian φ z • v z) (ball 0 T) := by
    have i := poleWeight_integrable 0 0 cL c0 mv bv
    simpa only [poleWeight, mul_zero, sub_zero] using i
  have iw := poleWeight_integrable Z ζ cψ cφ mv bv
  have iG : IntegrableOn (fun z => φ z • G z) (ball 0 T) := by
    simpa only [plain] using poleWeight_integrable 0 0 cφ c0 mG bG
  have iE : IntegrableOn (fun z => φ z • E z) (ball 0 T) := pairing mE bE
  have split (z : Chart d) :
      φ z • ((Z * pole (2 * d + 1) z.1 + ζ * pole 1 z.2) • v z + G z + E z) =
        ((-(1 / 2 : ℝ)) • (laplacian φ z • v z) - poleWeight Z ζ ψ φ z • v z) +
          φ z • G z + φ z • E z := by
    simp only [poleWeight, ψ]
    module
  simp only [split]
  rw [integral_split iv iw iG iE, value]
  module

end Equation

end ThermalCrystals.Ground
