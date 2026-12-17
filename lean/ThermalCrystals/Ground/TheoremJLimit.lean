import ThermalCrystals.Ground.TheoremJLimitStatements
import ThermalCrystals.Ground.TheoremJRow6
import ThermalCrystals.Ground.TheoremJRows34
import ThermalCrystals.Ground.TheoremJLemmaA
import ThermalCrystals.Ground.TheoremJPi1Continuity

/-!
# Theorem J, limit layer: proofs

* `theoremJ_sourceClasses`: the three source classes give local integrability, `O(T^{3/2})`
  and `Π₁ = o(T²)`.
* `theoremJ_instance`: a limit instance gives the inputs of Lemma A.
* `theoremJ_limit`: the limit data give `cornerParent_theoremJ` (through Lemma A, the six rows
  and the scalar assembly).
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-! ## Elementary bounds -/

theorem theoremJ_fst_rpow_continuous {q : ℝ} (hq : 0 ≤ q) :
    Continuous (fun z : Chart d => ‖z.1‖ ^ q) :=
  (continuous_norm.comp continuous_fst).rpow_const fun _ => Or.inr hq

theorem theoremJ_fst_rpow_isBigO_radius {p : ℝ} (hp : 0 ≤ p) :
    (fun z : Chart d => ‖z.1‖ ^ p) =O[𝓝 0] fun z => radius z ^ p := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (theoremJ_fst_le_radius z) hp

/-- A bound on the chart ball by a nonnegative weight gives an `O` statement at the origin. -/
theorem theoremJ_isBigO_of_ball_le {E : Type*} [NormedAddCommGroup E] {L : ℝ} (hL : 0 < L)
    {f : Chart d → E} {G : Chart d → ℝ} {C : ℝ} (hG : ∀ z, 0 ≤ G z)
    (h : ∀ z ∈ ball (0 : Chart d) L, ‖f z‖ ≤ C * G z) : f =O[𝓝 0] G := by
  refine Asymptotics.IsBigO.of_bound |C| ?_
  filter_upwards [ball_mem_nhds (0 : Chart d) hL] with z hz
  rw [Real.norm_of_nonneg (hG z)]
  exact (h z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hG z))

/-- The sphere bound of `Π₁` from a bound on the chart ball by a `y`-spherical weight. -/
theorem theoremJ_pi1_le_of_ball {L : ℝ} {f : Chart d → ℂ} {G : Chart d → ℝ} (hG : YSpherical G)
    (h : ∀ w ∈ ball (0 : Chart d) L, ‖f w‖ ≤ G w) {z : Chart d} (hz : z ∈ ball (0 : Chart d) L) :
    ‖chartPi1 f z‖ ≤ pi1Const * G z := by
  refine chartPi1_norm_le f z fun ω => ?_
  have := h _ (theoremJ_sphere_point_mem_ball hz ω)
  rwa [ySpherical_sphere_point hG z ω] at this

/-- The mixed weight `r^a s^b` with `a + b > 2` is `o(T²)`. -/
theorem theoremJ_mixed_isLittleO_two' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 < a + b) :
    (fun z : Chart d => ‖z.1‖ ^ a * ‖z.2‖ ^ b) =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (theoremJ_radius_rpow_isLittleO (by norm_num) hab)
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
  rw [one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
  exact theoremJ_mixed_le_radius z ha hb

/-- The part of `f` that is constant in `y` does not contribute to `Π₁` (continuous case). -/
theorem theoremJ_pi1_sub_axis {L : ℝ} {f : Chart d → ℂ} (hf : ContinuousOn f (ball 0 L))
    {z : Chart d} (hz : z ∈ ball (0 : Chart d) L) :
    chartPi1 f z = chartPi1 (fun w => f w - f (w.1, 0)) z := by
  have h0 : ContinuousOn (fun w : Chart d => f (w.1, 0)) (ball 0 L) :=
    hf.comp (by fun_prop) fun w hw => theoremJ_fst_zero_mem_ball hw
  exact chartPi1_eq_of_even_part (Fe := fun w => f (w.1, 0))
    (theoremJ_slice_integrable_of_continuousOn (hf.sub h0) hz)
    (theoremJ_slice_integrable_of_continuousOn h0 hz) (fun _ => rfl)

/-! ## Class A -/

theorem theoremJ_classA_isBigO {q : ℝ} (hq : 0 ≤ q) {c : Phys → ℂ} (hc : Continuous c)
    {h : Chart d → ℂ} (hh : CentredGain h) :
    (fun z : Chart d => ((‖z.1‖ ^ q : ℝ) : ℂ) * c z.2 * h z) =O[𝓝 0]
      fun z => radius z ^ (3/2 : ℝ) := by
  have hr := theoremJ_fst_rpow_continuous (d := d) hq
  have hF : Continuous (fun z : Chart d => ((‖z.1‖ ^ q : ℝ) : ℂ) * c z.2) := by
    fun_prop
  have h1 : (fun z : Chart d => ((‖z.1‖ ^ q : ℝ) : ℂ) * c z.2) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (hF.tendsto 0).isBigO_one ℝ
  have h2 : h =O[𝓝 0] fun z => radius z ^ (3/2 : ℝ) :=
    hh.small.isBigO.trans (theoremJ_fst_rpow_isBigO_radius (by norm_num))
  exact (h1.mul h2).congr_right fun z => one_mul _

/-- `Π₁ [c(y) h] = o(T²)` for `c` Lipschitz at `0` and `h` with the centred gain. -/
theorem theoremJ_pi1_lip_centred {L : ℝ} (hL : 0 < L) {c : Phys → ℂ} (hc : Continuous c)
    {Cc : ℝ} (hlip : ∀ y : Phys, ‖c y - c 0‖ ≤ Cc * ‖y‖) {h : Chart d → ℂ}
    (hcont : ContinuousOn h (ball 0 L)) (hh : CentredGain h) :
    chartPi1 (fun z => c z.2 * h z) =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
  set A : Chart d → ℂ := fun z => c z.2 * (h z - h (z.1, 0))
  set B : Chart d → ℂ := fun z => h (z.1, 0) * c z.2
  have hcc : Continuous fun z : Chart d => c z.2 := hc.comp continuous_snd
  have h0 : ContinuousOn (fun z : Chart d => h (z.1, 0)) (ball 0 L) :=
    hcont.comp (by fun_prop) fun z hz => theoremJ_fst_zero_mem_ball hz
  have hAc : ContinuousOn A (ball 0 L) := hcc.continuousOn.mul (hcont.sub h0)
  have hBc : ContinuousOn B (ball 0 L) := h0.mul hcc.continuousOn
  have hsplit : ∀ z ∈ ball (0 : Chart d) L,
      chartPi1 (fun z => c z.2 * h z) z = chartPi1 A z + chartPi1 B z := fun z hz => by
    have : (fun z : Chart d => c z.2 * h z) = fun z => A z + B z := by
      funext z; simp only [A, B]; ring
    rw [this, chartPi1_add_at (theoremJ_slice_integrable_of_continuousOn hAc hz)
      (theoremJ_slice_integrable_of_continuousOn hBc hz)]
  refine theoremJ_isLittleO_congr_ball hL hsplit (Asymptotics.IsLittleO.add ?_ ?_)
  · refine theoremJ_mixed_isLittleO_two (chartPi1_isLittleO (ySpherical_mixed _ _) ?_)
    have hb : (fun z : Chart d => c z.2) =O[𝓝 0] fun _ => (1 : ℝ) := (hcc.tendsto 0).isBigO_one ℝ
    exact (hb.mul_isLittleO hh.holder).congr_right fun z => one_mul _
  · have hB : chartPi1 B = fun z => h (z.1, 0) * chartPi1 (fun z : Chart d => c z.2) z :=
      chartPi1_mul_left (fun X => h (X, 0)) _
    rw [hB]
    have hbound : ∀ z : Chart d, ‖chartPi1 (fun z : Chart d => c z.2) z‖ ≤
        (pi1Const * Cc) * ‖z.2‖ := by
      intro z
      have hint : ∀ F : Chart d → ℂ, Continuous F →
          Integrable (fun ω : sphere (0 : Phys) 1 => F (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure :=
        fun F hF => theoremJ_sphere_continuous_integrable (by fun_prop)
      rw [chartPi1_eq_of_even_part (Fe := fun _ => c 0) (hint _ (by fun_prop))
        (hint _ continuous_const) (fun _ => rfl)]
      rw [mul_assoc]
      refine chartPi1_norm_le _ z fun ω => ?_
      have := hlip (‖z.2‖ • (ω : Phys))
      simpa [norm_smul, norm_eq_of_mem_sphere ω] using this
    have h1 : chartPi1 (fun z : Chart d => c z.2) =O[𝓝 0] fun z => radius z ^ (1 : ℝ) :=
      theoremJ_isBigO_of_snd_bound hbound
    have h2 : (fun z : Chart d => h (z.1, 0)) =o[𝓝 0] fun z => radius z ^ (3/2 : ℝ) :=
      (theoremJ_centred_zero_isLittleO hh).trans_isBigO
        (theoremJ_fst_rpow_isBigO_radius (by norm_num))
    have := theoremJ_isLittleO_rpow_mul (p := 1) (q := 3/2) (by norm_num) h1 h2
    exact (this.congr_left fun z => mul_comm _ _).trans_isBigO
      (theoremJ_radius_rpow_mono (by norm_num) (by norm_num))

theorem theoremJ_classA_pi1 {L : ℝ} (hL : 0 < L) {q : ℝ} (hq : 0 ≤ q) {c : Phys → ℂ}
    (hc : Continuous c) {Cc : ℝ} (hlip : ∀ y : Phys, ‖c y - c 0‖ ≤ Cc * ‖y‖) {h : Chart d → ℂ}
    (hcont : ContinuousOn h (ball 0 L)) (hh : CentredGain h) :
    chartPi1 (fun z : Chart d => ((‖z.1‖ ^ q : ℝ) : ℂ) * c z.2 * h z) =o[𝓝 0]
      fun z => radius z ^ (2 : ℝ) := by
  have e : (fun z : Chart d => ((‖z.1‖ ^ q : ℝ) : ℂ) * c z.2 * h z) =
      fun z => ((‖z.1‖ ^ q : ℝ) : ℂ) * (c z.2 * h z) := by
    funext z; ring
  have hm : chartPi1 (fun z : Chart d => ((‖z.1‖ ^ q : ℝ) : ℂ) * (c z.2 * h z)) =
      fun z => ((‖z.1‖ ^ q : ℝ) : ℂ) * chartPi1 (fun z : Chart d => c z.2 * h z) z :=
    chartPi1_mul_left (fun X => ((‖X‖ ^ q : ℝ) : ℂ)) _
  rw [e, hm]
  have hr := theoremJ_fst_rpow_continuous (d := d) hq
  have h1 : (fun z : Chart d => ((‖z.1‖ ^ q : ℝ) : ℂ)) =O[𝓝 0] fun _ => (1 : ℝ) :=
    ((Complex.continuous_ofReal.comp hr).tendsto 0).isBigO_one ℝ
  exact (h1.mul_isLittleO (theoremJ_pi1_lip_centred hL hc hlip hcont hh)).congr_right
    fun z => one_mul _

/-! ## Classes B and C -/

theorem theoremJ_classB {L : ℝ} (hL : 0 < L) {q : ℝ} (hq : 2 ≤ q) {f : Chart d → ℂ}
    (hcont : ContinuousOn f (ball 0 L)) {CB : ℝ}
    (hb : ∀ z ∈ ball (0 : Chart d) L, ‖f z‖ ≤ CB * ‖z.1‖ ^ q ∧
      ‖f z - f (z.1, 0)‖ ≤ CB * ‖z.1‖ ^ q * ‖z.2‖ ^ (1/2 : ℝ)) :
    (f =O[𝓝 0] fun z => radius z ^ (3/2 : ℝ)) ∧
    (chartPi1 f =o[𝓝 0] fun z => radius z ^ (2 : ℝ)) := by
  constructor
  · have h1 : f =O[𝓝 0] fun z => ‖z.1‖ ^ q :=
      theoremJ_isBigO_of_ball_le hL (fun z => Real.rpow_nonneg (norm_nonneg _) _)
        fun z hz => (hb z hz).1
    exact (h1.trans (theoremJ_fst_rpow_isBigO_radius (by linarith))).trans
      (theoremJ_radius_rpow_isLittleO (by norm_num) (by linarith)).isBigO
  · have hG : YSpherical (fun z : Chart d => |CB| * (‖z.1‖ ^ q * ‖z.2‖ ^ (1/2 : ℝ))) :=
      fun X y y' hy => by simp only [hy]
    have hle : ∀ w ∈ ball (0 : Chart d) L, ‖(fun w => f w - f (w.1, 0)) w‖ ≤
        |CB| * (‖w.1‖ ^ q * ‖w.2‖ ^ (1/2 : ℝ)) := fun w hw => by
      refine (hb w hw).2.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self CB) (by positivity)
    have h1 : chartPi1 f =O[𝓝 0] fun z => ‖z.1‖ ^ q * ‖z.2‖ ^ (1/2 : ℝ) := by
      refine theoremJ_isBigO_of_ball_le hL (C := pi1Const * |CB|) (fun z => by positivity)
        fun z hz => ?_
      rw [theoremJ_pi1_sub_axis hcont hz, mul_assoc]
      exact theoremJ_pi1_le_of_ball hG hle hz
    exact h1.trans_isLittleO (theoremJ_mixed_isLittleO_two' (by linarith) (by norm_num)
      (by linarith))

theorem theoremJ_classC {L : ℝ} (hL : 0 < L) {f : Chart d → ℂ} {CC : ℝ}
    (hb : ∀ z ∈ ball (0 : Chart d) L, ‖f z‖ ≤ CC * ‖z.2‖ * ‖z.1‖ ^ (3/2 : ℝ)) :
    (f =O[𝓝 0] fun z => radius z ^ (3/2 : ℝ)) ∧
    (chartPi1 f =o[𝓝 0] fun z => radius z ^ (2 : ℝ)) := by
  have hG : YSpherical (fun z : Chart d => |CC| * (‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1 : ℝ))) :=
    fun X y y' hy => by simp only [hy]
  have hle : ∀ w ∈ ball (0 : Chart d) L, ‖f w‖ ≤
      |CC| * (‖w.1‖ ^ (3/2 : ℝ) * ‖w.2‖ ^ (1 : ℝ)) := fun w hw => by
    have e : CC * ‖w.2‖ * ‖w.1‖ ^ (3/2 : ℝ) = CC * (‖w.1‖ ^ (3/2 : ℝ) * ‖w.2‖ ^ (1 : ℝ)) := by
      rw [Real.rpow_one]; ring
    refine (hb w hw).trans (e ▸ ?_)
    exact mul_le_mul_of_nonneg_right (le_abs_self CC) (by positivity)
  have hO : f =O[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1 : ℝ) :=
    theoremJ_isBigO_of_ball_le hL (C := |CC|) (fun z => by positivity) hle
  have hsmall := theoremJ_mixed_isLittleO_two' (d := d) (a := 3/2) (b := 1) (by norm_num)
    (by norm_num) (by norm_num)
  constructor
  · exact hO.trans (hsmall.isBigO.trans (theoremJ_radius_rpow_mono (by norm_num) (by norm_num)))
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hsmall
    refine theoremJ_isBigO_of_ball_le hL (C := pi1Const * |CC|) (fun z => by positivity)
      fun z hz => ?_
    rw [mul_assoc]
    exact theoremJ_pi1_le_of_ball hG hle hz

/-! ## Source classes and instances -/

theorem theoremJ_sourceClasses : theoremJ_sourceClasses_statement := by
  intro d L g hL hS
  obtain ⟨nA, nB, nC, qA, cA, hA, qB, fB, fC, Cc, CB, CC, hsplit, hqA, hcA, hlip, hhc, hhg,
    hqB, hfBc, hfB, hfCc, hfC⟩ := hS.split
  let A : Fin nA → Chart d → ℂ := fun i z => ((‖z.1‖ ^ qA i : ℝ) : ℂ) * cA i z.2 * hA i z
  have hAc : ∀ i, ContinuousOn (A i) (ball 0 L) := fun i => by
    have hr := theoremJ_fst_rpow_continuous (d := d) (hqA i)
    have hc := hcA i
    exact (Continuous.continuousOn (by fun_prop)).mul (hhc i)
  have hsA : ContinuousOn (fun z => ∑ i, A i z) (ball 0 L) :=
    continuousOn_finsetSum _ fun i _ => hAc i
  have hsB : ContinuousOn (fun z => ∑ i, fB i z) (ball 0 L) :=
    continuousOn_finsetSum _ fun i _ => hfBc i
  have hsC : ContinuousOn (fun z => ∑ i, fC i z) (ball 0 L) :=
    continuousOn_finsetSum _ fun i _ => hfCc i
  have hsplit' : ∀ z ∈ ball (0 : Chart d) L,
      g z = (∑ i, A i z) + (∑ i, fB i z) + ∑ i, fC i z := hsplit
  have hgc : ContinuousOn g (ball 0 L) := ((hsA.add hsB).add hsC).congr hsplit'
  refine ⟨hgc.locallyIntegrableOn measurableSet_ball, ?_, ?_⟩
  · refine theoremJ_isBigO_congr_ball hL hsplit' ?_
    have o1 : (fun z => ∑ i, A i z) =O[𝓝 0] fun z : Chart d => radius z ^ (3/2 : ℝ) :=
      (Asymptotics.IsBigO.sum (A := A) (s := Finset.univ) fun i _ =>
        theoremJ_classA_isBigO (d := d) (hqA i) (hcA i) (hhg i)).congr_left
          fun z => Finset.sum_apply z _ _
    have o2 : (fun z => ∑ i, fB i z) =O[𝓝 0] fun z : Chart d => radius z ^ (3/2 : ℝ) :=
      (Asymptotics.IsBigO.sum (A := fB) (s := Finset.univ) fun i _ =>
        (theoremJ_classB hL (hqB i) (hfBc i) (hfB i)).1).congr_left fun z => Finset.sum_apply z _ _
    have o3 : (fun z => ∑ i, fC i z) =O[𝓝 0] fun z : Chart d => radius z ^ (3/2 : ℝ) :=
      (Asymptotics.IsBigO.sum (A := fC) (s := Finset.univ) fun i _ =>
        (theoremJ_classC hL (hfC i)).1).congr_left fun z => Finset.sum_apply z _ _
    exact (o1.add o2).add o3
  · have hP : ∀ z ∈ ball (0 : Chart d) L, chartPi1 g z =
        (∑ i, chartPi1 (A i) z) + (∑ i, chartPi1 (fB i) z) + ∑ i, chartPi1 (fC i) z := by
      intro z hz
      rw [chartPi1_congr_ball (g := fun z => (∑ i, A i z) + (∑ i, fB i z) + ∑ i, fC i z)
        hsplit' hz]
      rw [chartPi1_add_at ((theoremJ_slice_integrable_of_continuousOn hsA hz).add
          (theoremJ_slice_integrable_of_continuousOn hsB hz))
          (theoremJ_slice_integrable_of_continuousOn hsC hz),
        chartPi1_add_at (theoremJ_slice_integrable_of_continuousOn hsA hz)
          (theoremJ_slice_integrable_of_continuousOn hsB hz),
        chartPi1_finsetSum_at _ fun i _ => theoremJ_slice_integrable_of_continuousOn (hAc i) hz,
        chartPi1_finsetSum_at _ fun i _ => theoremJ_slice_integrable_of_continuousOn (hfBc i) hz,
        chartPi1_finsetSum_at _ fun i _ => theoremJ_slice_integrable_of_continuousOn (hfCc i) hz]
    refine theoremJ_isLittleO_congr_ball hL hP ?_
    have o1 : (fun z => ∑ i, chartPi1 (A i) z) =o[𝓝 0] fun z : Chart d => radius z ^ (2 : ℝ) :=
      (Asymptotics.IsLittleO.sum (A := fun i => chartPi1 (A i)) (s := Finset.univ) fun i _ =>
        theoremJ_classA_pi1 hL (hqA i) (hcA i) (hlip i) (hhc i) (hhg i)).congr_left
          fun z => Finset.sum_apply z _ _
    have o2 : (fun z => ∑ i, chartPi1 (fB i) z) =o[𝓝 0] fun z : Chart d => radius z ^ (2 : ℝ) :=
      (Asymptotics.IsLittleO.sum (A := fun i => chartPi1 (fB i)) (s := Finset.univ) fun i _ =>
        (theoremJ_classB hL (hqB i) (hfBc i) (hfB i)).2).congr_left fun z => Finset.sum_apply z _ _
    have o3 : (fun z => ∑ i, chartPi1 (fC i) z) =o[𝓝 0] fun z : Chart d => radius z ^ (2 : ℝ) :=
      (Asymptotics.IsLittleO.sum (A := fun i => chartPi1 (fC i)) (s := Finset.univ) fun i _ =>
        (theoremJ_classC hL (hfC i)).2).congr_left fun z => Finset.sum_apply z _ _
    exact (o1.add o2).add o3

theorem theoremJ_instance : theoremJ_instance_statement := by
  intro d Z ζ L a g h
  obtain ⟨hi, hO, hP⟩ := theoremJ_sourceClasses d L g h.pos h.src
  exact ⟨h.pos, h.eqn, h.cont, h.radial, h.axis, hi,
    h.gain.small.isBigO.trans (theoremJ_fst_rpow_isBigO_radius (by norm_num)), hO, hP⟩

/-- The centred gain gives the dipole gain (continuous case). -/
theorem theoremJ_dipoleGain_of_centred {L : ℝ} (hL : 0 < L) {h : Chart d → ℂ}
    (hcont : ContinuousOn h (ball 0 L)) (hh : CentredGain h) : DipoleGain h :=
  theoremJ_isLittleO_congr_ball hL (fun z hz => theoremJ_pi1_sub_axis hcont hz)
    (chartPi1_isLittleO (ySpherical_mixed _ _) hh.holder)

/-- Sphere slices of a function continuous on the chart ball are integrable. -/
theorem theoremJ_sphereSlice_of_continuousOn {L : ℝ} {f : Chart d → ℂ}
    (hf : ContinuousOn f (ball 0 L)) : SphereSliceIntegrable f L := by
  intro X hX s hs hsL
  refine theoremJ_sphere_continuous_integrable (hf.comp_continuous (by fun_prop) fun ω => ?_)
  rw [mem_ball_zero_iff, Prod.norm_def]
  simp only [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hs]
  exact max_lt hX hsL

/-! ## Theorem J at the limit -/

theorem theoremJ_limit : theoremJ_limit_statement := by
  intro hW hI k Z ζ L D i δ₀ hZ hζ hu
  have hC := theoremJ_pi1_continuousOn
  have out : ∀ {e : ℕ} {a g : Chart e → ℂ}, TheoremJInstance e Z ζ L a g →
      TheoremJLemmaAOutput e Z ζ L a g :=
    fun h => theoremJ_lemmaA hW hC hI _ Z ζ L _ _ (theoremJ_instance _ _ _ _ _ _ h)
  have hL : 0 < L := D.instΞ.pos
  have hsnd : ∀ b : Fin 3, Continuous fun z : Chart k => ((z.2 b : ℝ) : ℂ) := fun b => by
    fun_prop
  -- the six rows
  let f₁ : Chart k → ℂ := fun z => D.C * D.aΞ z
  let f₂ : Chart k → ℂ := fun z => -D.aA z
  let f₃ : Chart k → ℂ := fun z => -((∑ b : Fin 3, (z.2 b : ℂ) * D.aE b z) +
      (∑ b : Fin 3, ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * D.σ b c z) +
      D.w z.2 * D.aΞ z + D.r₃ z)
  let f₄ : Chart k → ℂ := fun z =>
      (∑ i : Fin D.n₀, D.c₀ i * radialTransfer (D.e₀ i) k (D.a₀ i) z) +
      (∑ i : Fin D.n₁, D.p₁ i z.2 * radialTransfer (D.e₁ i) k (D.a₁ i) z) +
      (∑ i : Fin D.n₂, (‖z.1‖ ^ D.q₂ i : ℝ) * D.h₂ i z)
  let f₆ : Chart k → ℂ := fun z =>
      ((-(2*(k:ℝ)+3)⁻¹ * ‖z.1‖ ^ 2 * Real.exp (-(Z/((k:ℝ)+2)) * ‖z.1‖) : ℝ) : ℂ) *
        ((∑ i : Fin 3, (D.E i z.2 : ℂ) * (D.ψ i z.2 + D.ρψ i z)) +
          ∑ a : Fin 3, (D.φ a z.2 + D.ρφ a z))
  have c₁ : ContinuousOn f₁ (ball 0 L) := continuousOn_const.mul D.instΞ.cont
  have c₂ : ContinuousOn f₂ (ball 0 L) := D.instA.cont.neg
  have c₃ : ContinuousOn f₃ (ball 0 L) := by
    have hw : Continuous fun z : Chart k => D.w z.2 := D.w_cont.comp continuous_snd
    refine ((((continuousOn_finsetSum _ fun b _ =>
      (hsnd b).continuousOn.mul (D.instE b).cont).add
      (continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun c _ =>
        ((hsnd b).continuousOn.mul (hsnd c).continuousOn).mul (D.σ_cont b c))).add
      (hw.continuousOn.mul D.instΞ.cont)).add D.r₃_cont).neg
  have c₄ : ContinuousOn f₄ (ball 0 L) := by
    refine ((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (theoremJ_radialTransfer_continuousOn (D.inst₀ i).cont)).add
      (continuousOn_finsetSum _ fun i _ => ((D.p₁_cont i).comp continuous_snd).continuousOn.mul
        (theoremJ_radialTransfer_continuousOn (D.inst₁ i).cont))).add
      (continuousOn_finsetSum _ fun i _ => ?_)
    have hr := theoremJ_fst_rpow_continuous (d := k) (show 0 ≤ D.q₂ i by linarith [D.q₂_ge i])
    exact (Complex.continuous_ofReal.comp hr).continuousOn.mul (D.h₂_cont i)
  have c₆ : ContinuousOn f₆ (ball 0 L) := by
    have hE : ∀ i, Continuous fun z : Chart k => (D.E i z.2 : ℂ) := fun i => by
      have := D.pair.cont i; fun_prop
    have hψ : ∀ i, Continuous fun z : Chart k => D.ψ i z.2 := fun i =>
      (D.cuspψ i).cont.comp continuous_snd
    have hφ : ∀ a, Continuous fun z : Chart k => D.φ a z.2 := fun a =>
      (D.cuspφ a).cont.comp continuous_snd
    have hpre : Continuous fun z : Chart k =>
        (((-(2*(k:ℝ)+3)⁻¹ * ‖z.1‖ ^ 2 * Real.exp (-(Z/((k:ℝ)+2)) * ‖z.1‖) : ℝ) : ℂ)) := by
      fun_prop
    exact hpre.continuousOn.mul ((continuousOn_finsetSum _ fun i _ =>
      (hE i).continuousOn.mul ((hψ i).continuousOn.add (D.ρψ_cont i))).add
      (continuousOn_finsetSum _ fun a _ => (hφ a).continuousOn.add (D.ρφ_cont a)))
  have r₅ : chartPi1 D.f₅ =O[𝓝 0] fun z => ‖z.1‖ ^ (4 - D.ε) * ‖z.2‖ ^ (1/2 : ℝ) := by
    have hG : YSpherical (fun z : Chart k => |D.C₅| * (‖z.1‖ ^ (4 - D.ε) * ‖z.2‖ ^ (1/2 : ℝ))) :=
      fun X y y' hy => by simp only [hy]
    have hle : ∀ w ∈ ball (0 : Chart k) L, ‖(fun w => D.f₅ w - D.f₅ (w.1, 0)) w‖ ≤
        |D.C₅| * (‖w.1‖ ^ (4 - D.ε) * ‖w.2‖ ^ (1/2 : ℝ)) := fun w hw => by
      refine (D.f₅_bound w hw).2.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    refine theoremJ_isBigO_of_ball_le hL (C := pi1Const * |D.C₅|) (fun z => by positivity)
      fun z hz => ?_
    rw [theoremJ_pi1_sub_axis D.f₅_cont hz, mul_assoc]
    exact theoremJ_pi1_le_of_ball hG hle hz
  have hR : TheoremJRows k Z ζ L D.gΞ D.α D.u := by
    refine ⟨⟨f₁, f₂, f₃, f₄, D.f₅, f₆, fun z hz => D.split z hz, ?_,
      theoremJ_sphereSlice_of_continuousOn D.f₅_cont,
      theoremJ_row1 k Z ζ L D.C D.aΞ D.gΞ (out D.instΞ),
      theoremJ_row2 k Z ζ L D.aA D.gA (out D.instA),
      theoremJ_row3 k Z ζ L D.aE D.gE D.σ D.w D.aΞ D.gΞ D.r₃ D.Cw D.C₃ hL
        (fun b => out (D.instE b)) (fun b => (D.instE b).cont) D.σ_cont D.σ_gain
        (out D.instΞ) D.instΞ.cont D.w_cont D.w_bound D.r₃_cont D.r₃_bound,
      theoremJ_row4 k Z ζ L D.n₀ D.n₁ D.n₂ D.e₀ D.c₀ D.a₀ D.g₀ D.e₁ D.p₁ D.a₁ D.g₁ D.Cp D.q₂
        D.h₂ hL D.e₀_le (fun i => out (D.inst₀ i)) (fun i => (D.inst₀ i).cont) D.e₁_le
        (fun i => out (D.inst₁ i)) (fun i => (D.inst₁ i).cont) D.p₁_cont D.p₁_lip D.q₂_ge
        D.h₂_cont (fun i => theoremJ_dipoleGain_of_centred hL (D.h₂_cont i) (D.h₂_gain i)),
      theoremJ_row5 k D.f₅ D.ε D.ε_nonneg D.ε_lt r₅,
      theoremJ_row6 k Z ζ L D.E D.E₀ D.H D.Q D.ψ D.φ D.βψ D.βφ D.ρψ D.ρφ hL D.pair D.cuspψ
        D.cuspφ D.ρψ_cont D.ρψ_gain D.ρφ_cont D.ρφ_gain⟩⟩
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    exacts [c₁, c₂, c₃, c₄, c₆]
  exact theoremJ_assembly hW hC hI k Z ζ L D.aΞ D.gΞ D.α D.u i δ₀ hZ hζ
    (theoremJ_instance _ _ _ _ _ _ D.instΞ) hR hu

end ThermalCrystals.Ground
