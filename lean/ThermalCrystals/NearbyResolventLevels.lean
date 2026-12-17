import ThermalCrystals.NearbyWeightedSobolev
import ThermalCrystals.NearbyMagneticTruncation
import ThermalCrystals.NearbyWeakResolvent

/-! Weighted radial truncations and the level-set estimate at exponent 9/8. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ThermalCrystals.Nearby

/-- Closed superlevels accommodate radial truncations specified on the open inactive set. -/
def activeMass (g : Cell → ℝ) (u : Cell → ℂ) (a : ℝ) : ℝ :=
  ∫ x in {x | a ≤ ‖u x‖}, (g x)^2 ∂μcell

def levelExcess (u : Cell → ℂ) (a : ℝ) (x : Cell) : ℝ := max (‖u x‖-a) 0

theorem activeMass_nonneg (g : Cell → ℝ) (u : Cell → ℂ) (a : ℝ) :
    0 ≤ activeMass g u a := integral_nonneg fun _ => sq_nonneg _

theorem activeMass_antitone {g : Cell → ℝ} (hg : Integrable (fun x => g x^2) μcell)
    (u : Cell → ℂ) : Antitone (activeMass g u) := by
  intro a b hab
  exact setIntegral_mono_set hg.integrableOn (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun x hx => hab.trans hx)

/-- The moment of the truncation at a controls the mass at the higher threshold b. -/
theorem activeMass_le_truncation {g : Cell → ℝ} {u : Cell → ℂ}
    (hg : Integrable (fun x => g x^2) μcell) (hu : AEStronglyMeasurable u μcell)
    {a b : ℝ} (hab : a < b)
    (hi : Integrable (fun x => g x^2 * |levelExcess u a x|^(9/4:ℝ)) μcell) :
    (b-a)^2 * (activeMass g u b)^(8/9:ℝ) ≤
      (∫ x, g x^2 * |levelExcess u a x|^(9/4:ℝ) ∂μcell)^(8/9:ℝ) := by
  let H (x : Cell) := g x^2 * |levelExcess u a x|^(9/4:ℝ)
  let s := {x | b ≤ ‖u x‖}
  have hs : NullMeasurableSet s μcell := nullMeasurableSet_le aemeasurable_const hu.norm.aemeasurable
  have hba := sub_pos.mpr hab
  have h : (b-a)^(9/4:ℝ) * activeMass g u b ≤ ∫ x, H x ∂μcell := by
    calc
      _ = ∫ x in s, (b-a)^(9/4:ℝ) * g x^2 ∂μcell := by rw [integral_const_mul]; rfl
      _ ≤ ∫ x in s, H x ∂μcell := by
        apply integral_mono_ae (hg.integrableOn.const_mul _) hi.integrableOn
        filter_upwards [ae_restrict_mem₀ hs] with x hx
        change b ≤ ‖u x‖ at hx
        have hz : b-a ≤ |levelExcess u a x| := by
          unfold levelExcess
          rw [abs_of_nonneg (le_max_right _ _)]
          exact (sub_le_sub_right hx _).trans (le_max_left _ _)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hba.le hz (by norm_num)) (sq_nonneg _)
      _ ≤ _ := setIntegral_le_integral hi (.of_forall fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  have h' := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hba.le _) (activeMass_nonneg g u b)) h
    (by norm_num : 0 ≤ (8/9:ℝ))
  rwa [Real.mul_rpow (Real.rpow_nonneg hba.le _) (activeMass_nonneg g u b),
    ← Real.rpow_mul hba.le,show (9/4:ℝ)*(8/9)=2 by norm_num,Real.rpow_two] at h'

/-- Constant 512 comes from levels b(1−2⁻ⁿ) and a mass decreasing as 2⁻¹⁸ⁿ.
This statement includes zero forcing. -/
theorem zero_mass_of_level_recurrence {M : ℝ → ℝ} (hm : Antitone M)
    (hn : ∀ a, 0 ≤ M a) (h0 : M 0 ≤ 1) {G : ℝ} (hG : 0 ≤ G)
    (hstep : ∀ a b : ℝ, 0 ≤ a → a < b → (b-a)^2 * (M b)^(8/9:ℝ) ≤ G^2*M a)
    {b : ℝ} (hb : 512*G < b) : M b = 0 := by
  let t (n : ℕ) := (1/2 : ℝ)^n
  let l (n : ℕ) := b*(1-t n)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htu (n : ℕ) : t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hts (n : ℕ) : t (n+1) = t n / 2 := by dsimp [t]; rw [pow_succ]; ring
  have hb0 : 0 < b := lt_of_le_of_lt (by positivity) hb
  have hgap (n : ℕ) : l (n+1)-l n = b*t n/2 := by dsimp only [l]; rw [hts]; ring
  have hdec (n : ℕ) : M (l n) ≤ (t n)^18 := by
    induction n with
    | zero => simpa [l,t] using h0
    | succ n ih =>
      have hp : 0 < l (n+1)-l n := by rw [hgap]; positivity
      have h := (hstep (l n) (l (n+1)) (mul_nonneg hb0.le (sub_nonneg.mpr (htu n)))
        (sub_pos.mp hp)).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg G))
      have hB : G^2 ≤ (b/512)^2 := by
        apply pow_le_pow_left₀ hG _ 2
        linarith
      have hbound : (M (l (n+1)))^(8/9:ℝ) ≤ (t (n+1))^16 := by
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
        refine h.trans ((mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ t n ^ 18)).trans_eq ?_)
        rw [hgap,hts]; ring
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg (hn _) _) hbound (by norm_num : 0 ≤ (9/8:ℝ))
      rw [← Real.rpow_mul (hn _),show (8/9:ℝ)*(9/8)=1 by norm_num,Real.rpow_one,
        ← Real.rpow_natCast (t (n+1)) 16,← Real.rpow_mul (ht _).le] at hh
      norm_num1 at hh
      simpa only [Real.rpow_ofNat] using hh
  have hlim : Tendsto (fun n => (t n)^18) atTop (𝓝 0) := by
    simpa [t] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1:ℝ)/2<1)).pow 18
  apply le_antisymm _ (hn _)
  apply ge_of_tendsto' hlim
  intro n
  exact (hm (show l n ≤ b by dsimp [l]; nlinarith [mul_nonneg hb0.le (ht n).le])).trans (hdec n)

/-- The recurrence on the actual weighted superlevel mass implies an a.e. bound on
the underlying cell. The lower bound on the weight only transports null sets. -/
theorem ae_norm_le_of_level_recurrence {g : Cell → ℝ} {u : Cell → ℂ}
    (hg : Integrable (fun x => g x^2) μcell) (hmass : (∫ x, g x^2 ∂μcell) ≤ 1)
    {d G : ℝ} (hd : 0 < d) (hfloor : ∀ᵐ x ∂μcell, d ≤ g x^2) (hG : 0 ≤ G)
    (hstep : ∀ a b : ℝ, 0 ≤ a → a < b →
      (b-a)^2 * (activeMass g u b)^(8/9:ℝ) ≤ G^2*activeMass g u a) :
    ∀ᵐ x ∂μcell, ‖u x‖ ≤ 512*G := by
  have h0 : activeMass g u 0 ≤ 1 :=
    (setIntegral_le_integral hg (.of_forall fun _ => sq_nonneg _)).trans hmass
  have hlevel (b : ℝ) (hb : 512*G < b) : ∀ᵐ x ∂μcell, ‖u x‖ ≤ b := by
    let s := {x | b ≤ ‖u x‖}
    have hM := zero_mass_of_level_recurrence (activeMass_antitone hg u) (activeMass_nonneg g u)
      h0 hG hstep hb
    have hh : μcell.real s * d ≤ activeMass g u b := by
      rw [← smul_eq_mul,← setIntegral_const]
      exact integral_mono_ae (integrable_const _) hg.integrableOn (ae_restrict_of_ae hfloor)
    have hnull : μcell s = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top μcell _)).mp
      nlinarith [measureReal_nonneg (μ := μcell) (s := s)]
    have hno : ∀ᵐ x ∂μcell, x ∉ s := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hnull
    exact hno.mono fun x hx => le_of_lt (lt_of_not_ge hx)
  have hs : ∀ n : ℕ, ∀ᵐ x ∂μcell, ‖u x‖ ≤ 512*G + 1/((n:ℝ)+1) :=
    fun n => hlevel _ (lt_add_of_pos_right _ (by positivity))
  filter_upwards [ae_all_iff.mpr hs] with x hx
  have hlim := (tendsto_const_nhds (x:=512*G)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  simpa using ge_of_tendsto' hlim hx

open scoped InnerProductSpace ComplexConjugate
open ThermalCrystals.Quotient

/-- Twice the real part of the weak equation for the error u=Rκ1−1.
The physical gradient of the constant one is i k; η is the radial test. -/
def radialWeakDensity (L : Lattice) (κ : Fin 3 → ℝ) {u η : Cell → ℂ}
    (hu : MemH1 u) (hη : MemH1 η) (x : Cell) : ℝ :=
  (∑ i, ⟪covGrad L κ hu i x + Complex.I*(L.momentum κ 0 i : ℂ), covGrad L κ hη i x⟫_ℝ) +
    2 * ⟪u x,η x⟫_ℝ

private theorem realInner_integrable {u v : Cell → ℂ} (hu : MemLp u 2 μcell)
    (hv : MemLp v 2 μcell) : Integrable (fun x => ⟪u x,v x⟫_ℝ) μcell := by
  simpa only [Complex.inner,mul_comm,RCLike.re_to_complex] using (Uniqueness.inner2_pair_integrable hu hv).re

theorem radialWeakDensity_integrable (L : Lattice) (κ : Fin 3 → ℝ) {u η : Cell → ℂ}
    (hu : MemH1 u) (hη : MemH1 η) : Integrable (radialWeakDensity L κ hu hη) μcell := by
  exact (integrable_finsetSum _ fun i _ => realInner_integrable
    ((Lp.memLp (covGrad L κ hu i)).add (memLp_const _)) (Lp.memLp _)).add
    ((realInner_integrable hu.1 hη.1).const_mul 2)

/-- Test the differential equation with the radial truncation η. Firm monotonicity
controls the radial gradient and the test gradient; the latter absorbs the forcing
i k by Young's inequality. Its support is contained in the closed active set. -/
theorem truncation_energy_of_radial_test (L : Lattice) (κ : Fin 3 → ℝ)
    {g : Cell → ℝ} {u η : Cell → ℂ} {a : ℝ}
    (hu : MemH1 u) (hη : MemH1 η) (hz : MemH1 (fun x => (levelExcess u a x : ℂ)))
    (hgb : MemLp (fun x => g x^2) ∞ μcell)
    (hzero : (∫ x, g x^2 * radialWeakDensity L κ hu hη x ∂μcell) = 0)
    (hmass : ∀ᵐ x ∂μcell, (levelExcess u a x)^2 ≤ ⟪u x,η x⟫_ℝ)
    (hgrad : ∀ᵐ x ∂μcell, ∀ i,
      ‖covGrad L 0 hz i x‖^2 ≤ ⟪covGrad L κ hu i x,covGrad L κ hη i x⟫_ℝ ∧
      ‖covGrad L κ hη i x‖^2 ≤ ⟪covGrad L κ hu i x,covGrad L κ hη i x⟫_ℝ)
    (hsupport : ∀ᵐ x ∂μcell, ‖u x‖ < a → ∀ i, covGrad L κ hη i x = 0) :
    (∫ x, g x^2 * gradientEnergy L hz x ∂μcell) ≤ (2*L.kin κ 0)*activeMass g u a := by
  classical
  let s := {x | a ≤ ‖u x‖}
  have hs : NullMeasurableSet s μcell := nullMeasurableSet_le aemeasurable_const hu.1.aestronglyMeasurable.norm.aemeasurable
  let K := 2*L.kin κ 0
  have hK : K = ∑ i, (L.momentum κ 0 i)^2 := by unfold K Lattice.kin; ring
  let P (x : Cell) := g x^2 * radialWeakDensity L κ hu hη x
  have hP : Integrable P μcell := (radialWeakDensity_integrable L κ hu hη).mul_of_top_right hgb
  have hg := (hgb.mono_exponent (show (1:ℝ≥0∞) ≤ ∞ from le_top)).integrable (by norm_num)
  have hi : Integrable (fun x => K * s.indicator (fun y => g y ^2) x) μcell :=
    (hg.indicator₀ hs).const_mul K
  have h : (∫ x, g x^2 * gradientEnergy L hz x ∂μcell) ≤
      ∫ x, K*s.indicator (fun y => g y^2) x + 2*P x ∂μcell := by
    apply integral_mono_ae (weighted_gradientEnergy_integrable L hz hgb) (hi.add (hP.const_mul _))
    filter_upwards [hmass,hgrad,hsupport] with x hm hgr hsup
    have hsingle (i : Fin 3) :
        ‖covGrad L 0 hz i x‖^2 ≤ (if x ∈ s then (L.momentum κ 0 i)^2 else 0) +
          2*⟪covGrad L κ hu i x + Complex.I*(L.momentum κ 0 i : ℂ),covGrad L κ hη i x⟫_ℝ := by
      rw [inner_add_left]
      by_cases hx : x ∈ s
      · rw [ite_eq_left hx]
        let p := Complex.I*(L.momentum κ 0 i : ℂ)
        let v := covGrad L κ hη i x
        have hcross : -(‖p‖*‖v‖) ≤ ⟪p,v⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm p v)).1
        have hnorm : ‖p‖^2 = (L.momentum κ 0 i)^2 := by simp [p,Real.norm_eq_abs]
        nlinarith only [(hgr i).1,(hgr i).2,hcross,sq_nonneg (‖p‖-‖v‖),hnorm]
      · have hv := hsup (lt_of_not_ge hx) i
        simpa [hx,hv] using (hgr i).1
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsingle i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
    have hpoint : gradientEnergy L hz x ≤ (if x ∈ s then K else 0) + 2*radialWeakDensity L κ hu hη x := by
      unfold gradientEnergy radialWeakDensity
      simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      by_cases hx : x ∈ s <;> simp only [hx,ite_true,ite_false,Finset.sum_const_zero,←hK] at hsum ⊢ <;>
        linarith only [hsum,hm,sq_nonneg (levelExcess u a x)]
    have hh := mul_le_mul_of_nonneg_left hpoint (sq_nonneg (g x))
    change _ ≤ K * s.indicator _ x + 2*(g x^2 * radialWeakDensity L κ hu hη x)
    by_cases hx : x ∈ s <;> simp [hx,Set.indicator_of_mem,Set.indicator_of_notMem] at hh ⊢ <;>
      linarith only [hh]
  rw [integral_add hi (hP.const_mul _),integral_const_mul,integral_const_mul,
    integral_indicator₀ hs,show (∫ x, P x ∂μcell) = 0 from hzero,mul_zero,add_zero] at h
  exact h

/-- From the integrated truncated weighted energy to the uniform radial bound. The
individual essential upper bound of the weight is used only to justify integrals. -/
theorem ae_norm_le_of_truncation_energy (L : Lattice) {g : Cell → ℝ} {u : Cell → ℂ}
    (hg : Integrable (fun x => g x^2) μcell) (hmass : (∫ x, g x^2 ∂μcell) ≤ 1)
    (hu : AEStronglyMeasurable u μcell) (hgb : MemLp (fun x => g x^2) ∞ μcell)
    {d W k : ℝ} (hd : 0 < d) (hW : 0 ≤ W) (hk : 0 ≤ k)
    (hfloor : ∀ᵐ x ∂μcell, d ≤ g x^2)
    (hweight : eLpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W)
    (hz : ∀ a : ℝ, 0 ≤ a → MemH1 (fun x => (levelExcess u a x : ℂ)))
    (he : ∀ (a : ℝ) (ha : 0 ≤ a),
      (∫ x, g x^2 * gradientEnergy L (hz a ha) x ∂μcell) ≤ k^2 * activeMass g u a) :
    ∀ᵐ x ∂μcell, ‖u x‖ ≤ 512*(Real.sqrt (W^(8/9:ℝ)*gradientSobolevConst L/d)*k) := by
  let S := W^(8/9:ℝ)*gradientSobolevConst L/d
  have hS : 0 ≤ S := div_nonneg (mul_nonneg (Real.rpow_nonneg hW _) (gradientSobolevConst_pos L).le) hd.le
  apply ae_norm_le_of_level_recurrence hg hmass hd hfloor (mul_nonneg (Real.sqrt_nonneg S) hk)
  intro a b ha hab
  have hsob := weighted_sobolev_of_integrable L hd hW hfloor hweight (hz a ha)
    (weighted_gradientEnergy_integrable L (hz a ha) hgb)
  have hi := (weighted_sobolev L hd hW hfloor hweight (hz a ha)).1
  refine (activeMass_le_truncation hg hu hab hi).trans (hsob.trans ?_)
  change S*_ ≤ _
  rw [mul_pow,Real.sq_sqrt hS,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he a ha) hS

private theorem coeff_constant (z : ℂ) (n : Fin 3 → ℤ) :
    coeff (fun _ => z) n = if n = 0 then z else 0 := by
  have he : (fun _ : Cell => z) = z • (fun x => UnitAddTorus.mFourier (0 : Fin 3 → ℤ) x) := by
    funext x
    simp [UnitAddTorus.mFourier_zero]
  rw [he,coeff_smul (memH1_mFourier 0).1,coeff_mFourier]
  split_ifs <;> simp

private theorem memH1_error {U : Cell → ℂ} (hU : MemH1 U) : MemH1 (fun x => U x - 1) := by
  have hc := memH1_smul (memH1_mFourier (0 : Fin 3 → ℤ)) (-1)
  convert memH1_add hU hc using 1
  funext x
  simp [sub_eq_add_neg,UnitAddTorus.mFourier_zero]

/-- Removing the constant one subtracts precisely the physical Bloch connection. -/
theorem covGrad_error (L : Lattice) (κ : Fin 3 → ℝ) {U : Cell → ℂ} (hU : MemH1 U)
    (hu : MemH1 (fun x => U x-1)) (i : Fin 3) :
    (fun x => covGrad L κ hu i x + Complex.I*(L.momentum κ 0 i : ℂ)) =ᵐ[μcell] covGrad L κ hU i := by
  let d := covGrad L κ hu i
  let k := Complex.I*(L.momentum κ 0 i : ℂ)
  have hm : MemLp (fun x => d x+k) 2 μcell := (Lp.memLp d).add (memLp_const k)
  have hd : covGrad L κ hU i = hm.toLp _ := by
    apply covGrad_eq_of_coeff
    intro n
    have h₁ : coeff (fun x => d x+k) n = coeff d n + (if n=0 then k else 0) := by
      exact (coeff_add (Lp.memLp d) (memLp_const k) n).trans (by rw [coeff_constant])
    have h₂ : coeff (fun x => U x-1) n = coeff U n + (if n=0 then -1 else 0) := by
      rw [show (fun x => U x-1) = U + (fun _ => (-1 : ℂ)) by funext x; simp [sub_eq_add_neg],
        coeff_add hU.1 (memLp_const (-1:ℂ)),coeff_constant]
    refine (coeff_congr_ae hm.coeFn_toLp n).trans (h₁.trans ?_)
    rw [show coeff d n = _ from coeff_covGrad L κ hu i n,h₂]
    by_cases hn : n = 0
    · subst n; simp only [ite_true]; dsimp [k]; ring
    · simp [hn]
  rw [hd]
  exact hm.coeFn_toLp.symm

private def weightedPair (g : Cell → ℝ) (f v : Cell → ℂ) : ℂ :=
  ∫ x, (g x : ℂ)^2 * (conj (f x)*v x) ∂μcell

private theorem weighted_real_integrable {g : Cell → ℝ} {f v : Cell → ℂ}
    (hgb : MemLp (fun x => g x^2) ∞ μcell) (hf : MemLp f 2 μcell) (hv : MemLp v 2 μcell) :
    Integrable (fun x => g x^2 * ⟪f x,v x⟫_ℝ) μcell :=
  (realInner_integrable hf hv).mul_of_top_right hgb

private theorem weighted_real_pair {g : Cell → ℝ} {f v : Cell → ℂ}
    (hgb : MemLp (fun x => g x^2) ∞ μcell) (hf : MemLp f 2 μcell) (hv : MemLp v 2 μcell) :
    (∫ x, g x^2 * ⟪f x,v x⟫_ℝ ∂μcell) = (weightedPair g f v).re := by
  have hm : MemLp (fun x => (g x:ℂ)^2) ∞ μcell := by
    have hh : MemLp (fun x => ((g x^2 : ℝ) : ℂ)) ∞ μcell := hgb.ofReal
    simpa only [Complex.ofReal_pow] using hh
  have hi : Integrable (fun x => (g x:ℂ)^2 * (conj (f x)*v x)) μcell :=
    (Uniqueness.inner2_pair_integrable hf hv).mul_of_top_right hm
  change _ = (∫ x, (g x:ℂ)^2 * (conj (f x)*v x) ∂μcell).re
  rw [← RCLike.re_to_complex, ← integral_re hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [RCLike.re_to_complex,←Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.inner,mul_comm (v x)]

/-- Convert the original complex weak equation with input one into the real
weighted radial equation for its error, including the connection on constants. -/
theorem error_radial_weak_of_complex (L : Lattice) (κ : Fin 3 → ℝ)
    {g : Cell → ℝ} {U η : Cell → ℂ} (hU : MemH1 U) (hη : MemH1 η)
    (hgb : MemLp (fun x => g x^2) ∞ μcell)
    (hw : (1/2:ℂ) * (∑ i, ∫ x, (g x:ℂ)^2 * (conj (covGrad L κ hU i x)*covGrad L κ hη i x) ∂μcell) +
      (∫ x, (g x:ℂ)^2 * (conj (U x)*η x) ∂μcell) = ∫ x, (g x:ℂ)^2*(conj (1:ℂ)*η x) ∂μcell) :
    ∀ hu : MemH1 (fun x => U x-1), (∫ x, g x^2 * radialWeakDensity L κ hu hη x ∂μcell) = 0 := by
  intro hu
  let d (i : Fin 3) := covGrad L κ hU i
  let h (i : Fin 3) := covGrad L κ hη i
  have hd (i : Fin 3) := weighted_real_integrable hgb (Lp.memLp (d i)) (Lp.memLp (h i))
  have h₁ := weighted_real_integrable hgb hU.1 hη.1
  have h₂ := weighted_real_integrable hgb (memLp_const (1:ℂ)) hη.1
  have heq : (fun x => g x^2 * radialWeakDensity L κ hu hη x) =ᵐ[μcell]
      fun x => (∑ i, g x^2 * ⟪d i x,h i x⟫_ℝ) +
        2 * (g x^2 * ⟪U x,η x⟫_ℝ - g x^2 * ⟪(1:ℂ),η x⟫_ℝ) := by
    filter_upwards [ae_all_iff.mpr (covGrad_error L κ hU hu)] with x hx
    simp only [radialWeakDensity,hx,inner_sub_left,Finset.mul_sum,mul_add,mul_sub]
    dsimp only [d,h]
    ring
  have hi : Integrable (fun x => 2*(g x^2 * ⟪U x,η x⟫_ℝ - g x^2 * ⟪(1:ℂ),η x⟫_ℝ)) μcell :=
    (h₁.sub h₂).const_mul 2
  rw [integral_congr_ae heq,integral_add (integrable_finsetSum Finset.univ fun i _ => hd i) hi,
    integral_finsetSum _ fun i _ => hd i,integral_const_mul,integral_sub h₁ h₂,
    weighted_real_pair hgb hU.1 hη.1,weighted_real_pair hgb (memLp_const (1:ℂ)) hη.1]
  simp_rw [weighted_real_pair hgb (Lp.memLp _) (Lp.memLp _)]
  change (1/2:ℂ)* (∑ i, weightedPair g (d i) (h i)) + weightedPair g U η = weightedPair g (fun _ => 1) η at hw
  have hr := congrArg Complex.re hw
  rw [Complex.add_re,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, Complex.re_ofReal_mul,Complex.re_sum] at hr
  linarith

open ThermalCrystals.NearbyTruncation

/-- Replace the input by an a.e.-equal representative, in particular the
pointwise constant one for the L² representative of that constant. -/
theorem IsMagneticResolvent.congr_input {L : Lattice} {κ : Fin 3 → ℝ} {g : Cell → ℝ} {h : ℝ}
    {f f' U : Cell → ℂ} (hR : IsMagneticResolvent L κ g h f U) (he : f =ᵐ[μcell] f') :
    IsMagneticResolvent L κ g h f' U := by
  obtain ⟨hU,hw⟩ := hR
  refine ⟨hU,fun η hη => (hw η hη).trans (integral_congr_ae ?_)⟩
  filter_upwards [he] with x hx
  rw [hx]

/-- The actual weighted unit-step magnetic resolvent applied to one is uniformly
close to one at small physical momentum. Its ground-mass normalization is ≤1;
the numerical essential upper bound of the individual weight is absent from C. -/
theorem magnetic_resolvent_one_error (L : Lattice) (κ : Fin 3 → ℝ)
    {g : Cell → ℝ} {U : Cell → ℂ} {d W : ℝ}
    (hR : IsMagneticResolvent L κ g 1 (fun _ => 1) U)
    (hgb : MemLp (fun x => g x^2) ∞ μcell) (hmass : (∫ x, g x^2 ∂μcell) ≤ 1)
    (hd : 0 < d) (hW : 0 ≤ W) (hfloor : ∀ᵐ x ∂μcell, d ≤ g x^2)
    (hweight : eLpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W) :
    let C := 512*Real.sqrt (W^(8/9:ℝ)*gradientSobolevConst L/d)
    let k := Real.sqrt (2*L.kin κ 0)
    (∀ᵐ x ∂μcell, ‖U x-1‖ ≤ C*k) ∧ eLpNorm (fun x => U x-1) ∞ μcell ≤ ENNReal.ofReal (C*k) := by
  intro C k
  obtain ⟨hU,hw⟩ := hR
  let u := fun x => U x-1
  have hu : MemH1 u := memH1_error hU
  have hk : 0 ≤ 2*L.kin κ 0 := by unfold Lattice.kin; positivity
  have hi : Integrable (fun x => g x^2) μcell := memLp_one_iff_integrable.mp (hgb.mono_exponent le_top)
  have hb := ae_norm_le_of_truncation_energy L hi hmass hu.1.aestronglyMeasurable hgb hd hW
    (Real.sqrt_nonneg (2*L.kin κ 0)) hfloor hweight (fun _ ha => height_memH1 ha hu) (by
      intro a ha
      rw [Real.sq_sqrt hk]
      let η := fun x => radial a (u x)
      have hη : MemH1 η := radial_memH1 ha hu
      have htest := error_radial_weak_of_complex L κ hU hη hgb (by simpa only [Complex.ofReal_one] using hw η hη) hu
      apply truncation_energy_of_radial_test L κ hu hη (height_memH1 ha hu) hgb htest
        (.of_forall fun x => mass_pair ha (u x))
      · filter_upwards [ae_all_iff.2 (covGrad_truncation L κ hu ha)] with x hx i
        have h := hx i
        have h₂ : ‖covGrad L κ hη i x‖^2 ≤ ⟪covGrad L κ hu i x,covGrad L κ hη i x⟫_ℝ := by
          rw [Complex.inner,mul_comm]
          exact h.2.1
        exact ⟨h.1.trans h₂,h₂⟩
      · filter_upwards [ae_all_iff.2 (covGrad_truncation L κ hu ha)] with x hx hlt i
        exact (hx i).2.2 hlt)
  have hsup : ∀ᵐ x ∂μcell, ‖U x-1‖ ≤ C*k := by
    simpa only [C,k,u,mul_assoc] using hb
  refine ⟨hsup,?_⟩
  rw [eLpNorm_exponent_top hu.1.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound hsup

end ThermalCrystals.Nearby
