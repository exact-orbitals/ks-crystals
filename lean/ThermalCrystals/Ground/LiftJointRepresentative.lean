module

public import Mathlib

/-!
# Joint representatives of `L²(Phys; L²(Phys; B))`

Every element `q` of `Lp (Lp B 2 ν) 2 μ` has a strongly measurable joint representative
`v : α × β → B` in `L²(μ.prod ν; B)` whose `x`-slices are the values `q x`.

Route: approximate `q` by simple functions `φₙ`; each simple function has an explicit joint
function `(x, y) ↦ (φₙ x) y`. By Tonelli, the `L²` norm of a joint representative of `p` equals
`‖p‖`. So the joint functions of a fast Cauchy sequence form a Cauchy sequence in
`L²(μ.prod ν; B)`. Its limit is the representative; the slice identity follows from a
summable-squares argument along the sequence.
-/

@[expose] public noncomputable section

open MeasureTheory Set ENNReal

universe u

namespace ThermalCrystals.Ground

namespace JointRepresentative

theorem eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) (by norm_num) hf
  simpa using this

theorem eLpNorm_prod_sq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] [NormedAddCommGroup E]
    (w : α × β → E) (hw : StronglyMeasurable w) :
    eLpNorm w 2 (μ.prod ν) ^ 2 = ∫⁻ x, eLpNorm (fun y => w (x, y)) 2 ν ^ 2 ∂μ := by
  rw [eLpNorm_two_sq hw.aestronglyMeasurable,
    lintegral_prod _ ((hw.eNorm.pow_const 2).aemeasurable)]
  refine lintegral_congr fun x => ?_
  rw [eLpNorm_two_sq]
  exact (hw.comp_measurable measurable_prodMk_left).aestronglyMeasurable

section
variable {α β B : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup B]

/-- `v` is a strongly measurable joint representative of `q`. -/
def Wit (q : Lp (Lp B 2 ν) 2 μ) (v : α × β → B) : Prop :=
  StronglyMeasurable v ∧ ∀ᵐ x ∂μ, ⇑(q x) =ᵐ[ν] fun y => v (x, y)

theorem sq_inj {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  have := congrArg (fun t : ℝ≥0∞ => t ^ (1 / 2 : ℝ)) h
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show ((2:ℕ):ℝ) * (1/2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at this

theorem Wit.eLpNorm_eq [SFinite μ] [SFinite ν] {q : Lp (Lp B 2 ν) 2 μ} {v : α × β → B}
    (h : Wit q v) : eLpNorm v 2 (μ.prod ν) = ‖q‖ₑ := by
  apply sq_inj
  rw [eLpNorm_prod_sq v h.1, Lp.eNorm_def, eLpNorm_two_sq (Lp.aestronglyMeasurable q)]
  refine lintegral_congr_ae ?_
  filter_upwards [h.2] with x hx
  rw [Lp.eNorm_def, eLpNorm_congr_ae hx]

theorem Wit.sub {q q' : Lp (Lp B 2 ν) 2 μ} {v v' : α × β → B} (h : Wit q v) (h' : Wit q' v') :
    Wit (q - q') (v - v') := by
  refine ⟨h.1.sub h'.1, ?_⟩
  filter_upwards [Lp.coeFn_sub q q', h.2, h'.2] with x h1 h2 h3
  have e : (⇑(q - q') x) = q x - q' x := h1
  rw [e]
  filter_upwards [Lp.coeFn_sub (q x) (q' x), h2, h3] with y a b c
  rw [Pi.sub_apply] at a
  rw [Pi.sub_apply, ← b, ← c, ← a]

/-- Simple functions into `Lp` have strongly measurable joint representatives. -/
theorem simple_wit (φ : SimpleFunc α (Lp B 2 ν)) :
    ∃ v : α × β → B, StronglyMeasurable v ∧ ∀ x, ⇑(φ x) =ᵐ[ν] fun y => v (x, y) := by
  induction φ with
  | const c =>
    exact ⟨fun p => (c : β → B) p.2,
      (Lp.stronglyMeasurable c).comp_measurable measurable_snd, fun x => by simp⟩
  | @pcw f g s hs h1 h2 =>
    obtain ⟨v1, m1, e1⟩ := h1
    obtain ⟨v2, m2, e2⟩ := h2
    classical
    refine ⟨fun p => if p.1 ∈ s then v1 p else v2 p,
      StronglyMeasurable.piecewise (s := {p : α × β | p.1 ∈ s}) (hs.preimage measurable_fst) m1 m2,
      fun x => ?_⟩
    by_cases hx : x ∈ s
    · simpa [SimpleFunc.piecewise_apply, hx] using e1 x
    · simpa [SimpleFunc.piecewise_apply, hx] using e2 x

theorem ae_tendsto_zero_of_tsum_lintegral {γ : Type*} [MeasurableSpace γ] {m : Measure γ}
    {f : ℕ → γ → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) m) (hs : ∑' n, ∫⁻ x, f n x ∂m ≠ ⊤) :
    ∀ᵐ x ∂m, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds 0) := by
  have h1 : ∫⁻ x, ∑' n, f n x ∂m ≠ ⊤ := by rwa [lintegral_tsum hf]
  have h2 := ae_lt_top' (AEMeasurable.tsum hf) h1
  filter_upwards [h2] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne

theorem tendsto_zero_of_sq {f : ℕ → ℝ≥0∞} (h : Filter.Tendsto (fun n => f n ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h
  have e : ∀ n, (f n ^ 2) ^ (1 / 2 : ℝ) = f n := fun n => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  have e2 : ((fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) ∘ fun n => f n ^ 2) = f := funext e
  rw [e2] at this
  simpa using this

/-- A Bochner L² family of L² functions admits a strongly measurable square-integrable joint
representative. -/
theorem uncurry_exists [SFinite μ] [SFinite ν] [CompleteSpace B] (q : Lp (Lp B 2 ν) 2 μ) :
    ∃ v : α × β → B, StronglyMeasurable v ∧ MemLp v 2 (μ.prod ν) ∧
      ∀ᵐ x ∂μ, ⇑(q x) =ᵐ[ν] fun y => v (x, y) := by
  classical
  -- simple approximants
  set ε : ℕ → ℝ≥0∞ := fun n => (2⁻¹ : ℝ≥0∞) ^ n with hε
  have hε0 : ∀ n, ε n ≠ 0 := fun n => pow_ne_zero _ (by simp)
  have hex : ∀ n, ∃ g : SimpleFunc α (Lp B 2 ν),
      eLpNorm (⇑q - ⇑g) 2 μ < ε n ∧ MemLp g 2 μ := fun n =>
    (Lp.memLp q).exists_simpleFunc_eLpNorm_sub_lt (by norm_num) (hε0 n)
  choose φ hφ hφm using hex
  let qn : ℕ → Lp (Lp B 2 ν) 2 μ := fun n => (hφm n).toLp (φ n)
  have hqn_ae : ∀ n, ⇑(qn n) =ᵐ[μ] ⇑(φ n) := fun n => (hφm n).coeFn_toLp
  have hqq : ∀ n, ‖qn n - q‖ₑ ≤ ε n := by
    intro n
    rw [Lp.eNorm_def]
    refine le_trans (le_of_eq ?_) (hφ n).le
    rw [← eLpNorm_sub_comm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (qn n) q, hqn_ae n] with x h1 h2
    rw [h1]
    simp only [Pi.sub_apply, h2]
  have hεt : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hv : ∀ n, ∃ w : α × β → B, Wit (qn n) w := by
    intro n
    obtain ⟨w, hwm, hwe⟩ := simple_wit (φ n)
    refine ⟨w, hwm, ?_⟩
    filter_upwards [hqn_ae n] with x hx
    rw [hx]; exact hwe x
  choose v hv using hv
  have hmem : ∀ n, MemLp (v n) 2 (μ.prod ν) := by
    intro n
    show eLpNorm (v n) 2 (μ.prod ν) < ⊤
    rw [(hv n).eLpNorm_eq]; exact eNorm_lt_top
  let V : ℕ → Lp B 2 (μ.prod ν) := fun n => (hmem n).toLp (v n)
  have hV_ae : ∀ n, ⇑(V n) =ᵐ[μ.prod ν] v n := fun n => (hmem n).coeFn_toLp
  have hVsub : ∀ n m, ‖V n - V m‖ₑ = eLpNorm (v n - v m) 2 (μ.prod ν) := by
    intro n m
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (V n) (V m), hV_ae n, hV_ae m] with p a b c
    rw [a]
    simp only [Pi.sub_apply, b, c]
  have hVdist : ∀ n m, edist (V n) (V m) = edist (qn n) (qn m) := by
    intro n m
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, hVsub, ← ((hv n).sub (hv m)).eLpNorm_eq]
  have hqt : Filter.Tendsto qn Filter.atTop (nhds q) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεt (fun n => zero_le) ?_
    intro n
    show edist (qn n) q ≤ ε n
    rw [eDist_eq_eNorm_sub]; exact hqq n
  have hVc : CauchySeq V := by
    rw [EMetric.cauchySeq_iff]
    intro e he
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hqt.cauchySeq e he
    exact ⟨N, fun m hm n hn => by rw [hVdist]; exact hN m hm n hn⟩
  obtain ⟨Vl, hVt⟩ := cauchySeq_tendsto_of_complete hVc
  have hVq : ∀ n, edist (V n) Vl = edist (qn n) q := by
    intro n
    have h1 := (Filter.Tendsto.edist tendsto_const_nhds hVt : Filter.Tendsto (fun m => edist (V n) (V m)) Filter.atTop _)
    have h2 := (Filter.Tendsto.edist tendsto_const_nhds hqt : Filter.Tendsto (fun m => edist (qn n) (qn m)) Filter.atTop _)
    simp only [hVdist] at h1
    exact tendsto_nhds_unique h1 h2
  have hvm : StronglyMeasurable (⇑Vl) := Lp.stronglyMeasurable Vl
  refine ⟨⇑Vl, hvm, Lp.memLp Vl, ?_⟩
  let a : ℕ → α → ℝ≥0∞ := fun n x => ‖q x - qn n x‖ₑ
  let b : ℕ → α → ℝ≥0∞ := fun n x => eLpNorm (fun y => v n (x, y) - (⇑Vl) (x, y)) 2 ν
  have hε2 : ∑' n, ε n ^ 2 ≠ ⊤ := by
    have : ∀ n, ε n ^ 2 = ((2⁻¹ : ℝ≥0∞) ^ 2) ^ n := fun n => by
      rw [hε]; simp only; rw [← pow_mul, ← pow_mul, mul_comm]
    simp_rw [this]
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.mpr ?_
    intro h
    have h2 : (1 : ℝ≥0∞) ≤ (2⁻¹) ^ 2 := tsub_eq_zero_iff_le.mp h
    have h3 : ((2⁻¹ : ℝ≥0∞)) ^ 2 < 1 := pow_lt_one' (by norm_num) (by norm_num)
    exact absurd h2 (not_le.mpr h3)
  have hAint : ∀ n, ∫⁻ x, a n x ^ 2 ∂μ ≤ ε n ^ 2 := by
    intro n
    have hm : AEStronglyMeasurable (fun x => q x - qn n x) μ :=
      (Lp.aestronglyMeasurable q).sub (Lp.aestronglyMeasurable (qn n))
    have h1 := eLpNorm_two_sq hm
    have h2 : eLpNorm (fun x => q x - qn n x) 2 μ = ‖qn n - q‖ₑ := by
      rw [← eNorm_sub_rev, Lp.eNorm_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub q (qn n)] with x hx
      exact hx.symm
    show ∫⁻ x, ‖q x - qn n x‖ₑ ^ 2 ∂μ ≤ _
    rw [← h1, h2]
    exact pow_le_pow_left' (hqq n) 2
  have hBint : ∀ n, ∫⁻ x, b n x ^ 2 ∂μ ≤ ε n ^ 2 := by
    intro n
    have hw : StronglyMeasurable (v n - ⇑Vl) := (hv n).1.sub hvm
    have h1 := eLpNorm_prod_sq (μ := μ) (ν := ν) _ hw
    have h2 : eLpNorm (v n - ⇑Vl) 2 (μ.prod ν) = ‖V n - Vl‖ₑ := by
      rw [Lp.eNorm_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (V n) Vl, hV_ae n] with p a' b'
      rw [a']
      simp only [Pi.sub_apply, b']
    show ∫⁻ x, eLpNorm (fun y => (v n - ⇑Vl) (x, y)) 2 ν ^ 2 ∂μ ≤ _
    rw [← h1, h2, ← eDist_eq_eNorm_sub, hVq]
    refine pow_le_pow_left' ?_ 2
    rw [eDist_eq_eNorm_sub]; exact hqq n
  have hAm : ∀ n, AEMeasurable (fun x => a n x ^ 2) μ := fun n =>
    (((Lp.aestronglyMeasurable q).sub (Lp.aestronglyMeasurable (qn n))).eNorm.pow_const 2)
  have hBm : ∀ n, AEMeasurable (fun x => b n x ^ 2) μ := by
    intro n
    have hw : StronglyMeasurable (v n - ⇑Vl) := (hv n).1.sub hvm
    have : (fun x => b n x ^ 2) = fun x => ∫⁻ y, ‖(v n - ⇑Vl) (x, y)‖ₑ ^ 2 ∂ν := by
      funext x
      exact eLpNorm_two_sq (hw.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    rw [this]
    exact ((hw.eNorm.pow_const 2).lintegral_prod_right').aemeasurable
  have hAt := ae_tendsto_zero_of_tsum_lintegral hAm
    (ne_top_of_le_ne_top hε2 (tsum_le_tsum hAint))
  have hBt := ae_tendsto_zero_of_tsum_lintegral hBm
    (ne_top_of_le_ne_top hε2 (tsum_le_tsum hBint))
  have hsl : ∀ᵐ x ∂μ, ∀ n, ⇑(qn n x) =ᵐ[ν] fun y => v n (x, y) :=
    ae_all_iff.mpr fun n => (hv n).2
  filter_upwards [hAt, hBt, hsl] with x hAx hBx hsx
  have hA0 := tendsto_zero_of_sq (f := fun n => a n x) hAx
  have hB0 := tendsto_zero_of_sq (f := fun n => b n x) hBx
  have hF : ∀ n, eLpNorm (⇑(q x) - fun y => (⇑Vl) (x, y)) 2 ν ≤ a n x + b n x := by
    intro n
    have e : (⇑(q x) - fun y => (⇑Vl) (x, y)) =
        (⇑(q x) - ⇑(qn n x)) + (⇑(qn n x) - fun y => (⇑Vl) (x, y)) := by
      funext y; simp
    rw [e]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · show _ = ‖q x - qn n x‖ₑ
      rw [Lp.eNorm_def]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (q x) (qn n x)).symm
    · exact eLpNorm_congr_ae ((hsx n).sub (Filter.EventuallyEq.refl _ _))
  have hF0 : eLpNorm (⇑(q x) - fun y => (⇑Vl) (x, y)) 2 ν ≤ 0 := by
    refine ge_of_tendsto' (by simpa using hA0.add hB0) hF
  have hF1 : eLpNorm (⇑(q x) - fun y => (⇑Vl) (x, y)) 2 ν = 0 := le_antisymm hF0 zero_le
  rw [eLpNorm_eq_zero_iff (by norm_num)] at hF1
  filter_upwards [hF1] with y hy
  simpa [sub_eq_zero] using hy

end

end JointRepresentative

end ThermalCrystals.Ground
