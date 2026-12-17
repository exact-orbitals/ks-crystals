import ThermalCrystals.Ground.CoolingBottomBoxTruncation
import ThermalCrystals.Ground.CoolingBottomHolder
import ThermalCrystals.ContinuumTargetGroundUpper
import ThermalCrystals.ContinuumTargetCoolingWindow
import ThermalCrystals.ContinuumTargetExactGround

/-! The cooling-uniform upper bound of the bottom orbital of a fixed positive target.

Near the zone centre every fibre has an occupied band whose orbital dominates a fixed fraction
of the bottom orbital `g`. Averaging the Fermi–Dirac density over a small cube of fibres then
bounds `g²` by a multiple of the target density. All constants depend on the lattice and on
the target only: its floor, its maximum and the `L²` norm of its Laplacian. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Ground
open ContinuumTarget ForwardRegularity ThermalCrystals.Quotient GridMinimizer

local notation "V" => Lp ℝ 2 μcell

/-- Some band of every fibre lies within the twist energy of the bottom energy at `Γ`. -/
theorem exists_low_band {L : Lattice} {v g : Cell → ℝ} {e : ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (he : IsWeakEigen L v 0 (fun x => (g x : ℂ)) e)
    (hn : (∫ x, g x^2 ∂μcell) = 1) : ∃ i, E.ε i - e ≤ L.kin κ 0 := by
  by_contra hne
  have hcon : ∀ i, L.kin κ 0 < E.ε i - e := fun i => not_le.mp fun h => hne ⟨i, h⟩
  have hgap := real_gamma_gap_hasSum E he hn
  have hgL : MemLp (fun x => (g x : ℂ)) 2 μcell := he.1.1.1
  have hpar := Uniqueness.canonical_parseval E hgL
  have hone : (inner2 (fun x => (g x : ℂ)) (fun x => (g x : ℂ))).re = 1 := by
    rw [Uniqueness.inner2_self_re hgL]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact hn
  rw [hone] at hpar
  have hzero : HasSum (fun n =>
      (E.ε n - e - L.kin κ 0) * ‖inner2 (E.φ n) (fun x => (g x : ℂ))‖^2) 0 := by
    have hdiff := hgap.sub (hpar.mul_left (L.kin κ 0))
    convert hdiff using 1
    · funext n; ring
    · ring
  have hall := (hasSum_zero_iff_of_nonneg (fun n =>
    mul_nonneg (sub_nonneg.mpr (hcon n).le) (sq_nonneg _))).mp hzero
  have hu0 : ∀ n, ‖inner2 (E.φ n) (fun x => (g x : ℂ))‖^2 = 0 := fun n => by
    rcases mul_eq_zero.mp (congrFun hall n) with h | h
    · exact absurd h (sub_pos.mpr (hcon n)).ne'
    · exact h
  have h1 : (1:ℝ) = 0 := hpar.unique (by simpa only [hu0] using hasSum_zero)
  exact one_ne_zero h1

/-- Near `Γ` an orbital within the twist energy of the bottom dominates a fixed fraction of
the bottom orbital. The threshold `K₀` depends on the lattice, the floor `m` of the bottom
orbital and the `L^{8/5}` bound `W` of its square only. -/
theorem nearby_orbital_lower (L : Lattice) {m W : ℝ} (hm : 0 < m) (hW : 0 ≤ W) :
    ∃ K₀ > (0:ℝ), ∀ {v g : Cell → ℝ} {κ : Fin 3 → ℝ} {e : ℝ} (E : Eigenbasis L v κ),
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) e → (∫ x, g x^2 ∂μcell) = 1 →
      MemLp (fun x => (g x : ℂ)) ∞ μcell → (∀ᵐ x ∂μcell, m ≤ g x) →
      eLpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W →
      (∀ i, MemLp (E.φ i) ∞ μcell) → (∀ i, e ≤ E.ε i) → 2 * L.kin κ 0 ≤ K₀ →
      ∃ i, E.ε i ≤ e + L.kin κ 0 ∧ ∀ᵐ x ∂μcell, (1/16) * g x^2 ≤ ‖E.φ i x‖^2 := by
  have hd : 0 < m^2 := by positivity
  obtain ⟨P, hP, hdev⟩ := weighted_mean_deviation L hd hW
  obtain ⟨K₁, hK₁, hnear⟩ := quotient_near_one L hd hW (P := 4*P) (by positivity)
  refine ⟨min K₁ (1/(4*P+1)), lt_min hK₁ (by positivity), ?_⟩
  intro v g κ e E hg hn hgB hfloor hweight hφB hbot hK
  obtain ⟨j, hj⟩ := exists_low_band E hg hn
  refine ⟨j, by linarith only [hj], ?_⟩
  let Kk := 2 * L.kin κ 0
  have hKk0 : 0 ≤ Kk := by unfold Kk Lattice.kin; positivity
  have hKk1 : Kk ≤ K₁ := hK.trans (min_le_left _ _)
  have hKkP : Kk * (4*P+1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hK.trans (min_le_right _ _))
  have hlam : 0 ≤ E.ε j - e := sub_nonneg.mpr (hbot j)
  have hgR : MemLp g ∞ μcell := by simpa using hgB.re
  have hgb : MemLp (fun x => g x^2) ∞ μcell := by
    simpa only [pow_two] using hgR.fun_mul (r := ∞) hgR
  have hg2 : Integrable (fun x => g x^2) μcell :=
    memLp_one_iff_integrable.mp (hgb.mono_exponent le_top)
  have hfloor2 : ∀ᵐ x ∂μcell, m^2 ≤ g x^2 :=
    hfloor.mono fun x hx => pow_le_pow_left₀ hm.le hx 2
  let χ : Cell → ℂ := fun x => E.φ j x / (g x : ℂ)
  obtain ⟨hχ, heq⟩ := weak_quotient_equation hg (E.eigen j) hgB (hφB j) hm hfloor
  have hχB : MemLp χ ∞ μcell := by
    have h : MemLp (fun x => E.φ j x * (g x : ℂ)⁻¹) ∞ μcell :=
      (hφB j).mul (memLp_top_inv_of_floor hg.1.1 hm hfloor)
    have h' : MemLp (fun x => E.φ j x / (g x : ℂ)) ∞ μcell := by
      simpa only [div_eq_mul_inv] using h
    exact h'
  have hχnorm : ∀ᵐ x ∂μcell, g x^2 * ‖χ x‖^2 = ‖E.φ j x‖^2 := by
    filter_upwards [hfloor] with x hx
    have hgx : 0 < g x := hm.trans_le hx
    simp only [χ, norm_div, Complex.norm_real, Real.norm_of_nonneg hgx.le]
    field_simp
  have hχi : Integrable (fun x => g x^2 * ‖χ x‖^2) μcell :=
    (hχ.1.integrable_norm_pow (p := 2) (by decide)).mul_of_top_right hgb
  have hχmass : (∫ x, g x^2 * ‖χ x‖^2 ∂μcell) = 1 := by
    rw [integral_congr_ae hχnorm]
    exact Uniqueness.eigenbasis_integral_norm_sq E j
  let c := coeff χ 0
  have hdev' : (∫ x, g x^2 * ‖χ x - c‖^2 ∂μcell) ≤ P * Kk :=
    hdev hχ hχB hgb hn.le hχmass.le hfloor2 hweight hlam hj heq
  have hwi : Integrable (fun x => g x^2 * ‖χ x - c‖^2) μcell :=
    ((hχ.1.sub (memLp_const c)).integrable_norm_pow (p := 2) (by decide)).mul_of_top_right hgb
  have hD0 : 0 ≤ ∫ x, g x^2 * ‖χ x - c‖^2 ∂μcell :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- the spatial mean of the quotient is not small
  have hc : 1/4 ≤ ‖c‖^2 := by
    have hpt : ∀ x, g x^2 * ‖χ x‖^2 ≤ 2 * (g x^2 * ‖χ x - c‖^2) + 2 * ‖c‖^2 * g x^2 := by
      intro x
      have h1 : ‖χ x‖ ≤ ‖χ x - c‖ + ‖c‖ := by
        have h := norm_add_le (χ x - c) c
        rwa [sub_add_cancel] at h
      have h2 : ‖χ x‖^2 ≤ 2*‖χ x - c‖^2 + 2*‖c‖^2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith only [h, sq_nonneg (‖χ x - c‖ - ‖c‖)]
      nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (g x))]
    have hint : (∫ x, g x^2 * ‖χ x‖^2 ∂μcell) ≤
        ∫ x, 2 * (g x^2 * ‖χ x - c‖^2) + 2 * ‖c‖^2 * g x^2 ∂μcell :=
      integral_mono hχi ((hwi.const_mul 2).add (hg2.const_mul _)) hpt
    rw [integral_add (hwi.const_mul 2) (hg2.const_mul _), integral_const_mul,
      integral_const_mul, hχmass, hn] at hint
    nlinarith only [hint, hdev', hKkP, hKk0, hP, mul_nonneg hP hKk0]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    norm_num at hc
  have hcn : 1/2 ≤ ‖c‖ := by
    by_contra hlt
    nlinarith only [hc, not_le.mp hlt, norm_nonneg c]
  let U : Cell → ℂ := c⁻¹ • χ
  have hU : MemH1 U := memH1_smul hχ c⁻¹
  have hUB : MemLp U ∞ μcell := hχB.const_smul c⁻¹
  have hgradU (i : Fin 3) : covGrad L κ hU i = c⁻¹ • covGrad L κ hχ i := by
    apply covGrad_eq_of_coeff
    intro n
    rw [coeff_congr_ae (Lp.coeFn_smul c⁻¹ (covGrad L κ hχ i)) n, coeff_smul (Lp.memLp _),
      coeff_covGrad, coeff_smul hχ.1]
    ring
  have hwU : ∀ (η : Cell → ℂ) (hη : MemH1 η), MemLp η ∞ μcell →
      (∑ i, ∫ x, ((g x : ℂ)^2) * (conj (covGrad L κ hU i x) * covGrad L κ hη i x) ∂μcell) =
        (2 * ((E.ε j - e : ℝ) : ℂ)) * ∫ x, (g x : ℂ)^2 * (conj (U x) * η x) ∂μcell := by
    intro η hη hηB
    have h := heq η hη hηB
    have hL (i : Fin 3) :
        (∫ x, ((g x : ℂ)^2) * (conj (covGrad L κ hU i x) * covGrad L κ hη i x) ∂μcell) =
          conj c⁻¹ *
            ∫ x, ((g x : ℂ)^2) * (conj (covGrad L κ hχ i x) * covGrad L κ hη i x) ∂μcell := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      rw [hgradU i]
      filter_upwards [Lp.coeFn_smul c⁻¹ (covGrad L κ hχ i)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    have hR : (∫ x, (g x : ℂ)^2 * (conj (U x) * η x) ∂μcell) =
        conj c⁻¹ * ∫ x, (g x : ℂ)^2 * (conj (χ x) * η x) ∂μcell := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [U, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    simp_rw [hL]
    rw [← Finset.mul_sum, h, hR]
    ring
  have hclose : (∫ x, g x^2 * ‖U x - 1‖^2 ∂μcell) ≤ 4*P * (2 * L.kin κ 0) := by
    have hpt : ∀ x, g x^2 * ‖U x - 1‖^2 = ‖c⁻¹‖^2 * (g x^2 * ‖χ x - c‖^2) := by
      intro x
      have h : U x - 1 = c⁻¹ * (χ x - c) := by
        simp only [U, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [h, norm_mul]
      ring
    rw [integral_congr_ae (.of_forall hpt), integral_const_mul]
    have hinv : ‖c⁻¹‖^2 ≤ 4 := by
      rw [norm_inv, inv_pow]
      have h := inv_anti₀ (by norm_num : (0:ℝ) < 1/4) hc
      norm_num at h
      exact h
    calc ‖c⁻¹‖^2 * (∫ x, g x^2 * ‖χ x - c‖^2 ∂μcell) ≤ 4 * (P * Kk) :=
          mul_le_mul hinv hdev' hD0 (by norm_num)
      _ = 4*P * (2 * L.kin κ 0) := by
          change 4 * (P * Kk) = 4*P*Kk
          ring
  have hres := hnear hU hUB hgb hn.le hfloor2 hweight hlam hj hKk1 hwU hclose
  filter_upwards [hres, hfloor] with x hx hfl
  have hgx : 0 < g x := hm.trans_le hfl
  have hgC : (g x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgx.ne'
  have hUx : 1/2 ≤ ‖U x‖ := by
    have h := norm_sub_le (U x) (U x - 1)
    rw [sub_sub_cancel, norm_one] at h
    linarith only [h, hx]
  have hφ : E.φ j x = (g x : ℂ) * (c * U x) := by
    simp only [U, χ, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hφ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hgx.le]
  have h4 : 1/4 ≤ ‖c‖ * ‖U x‖ := by
    nlinarith only [hcn, hUx, norm_nonneg c, norm_nonneg (U x)]
  have h16 : 1/16 ≤ (‖c‖ * ‖U x‖)^2 := by nlinarith only [h4]
  nlinarith only [mul_le_mul_of_nonneg_left h16 (sq_nonneg (g x))]

/-- Energy bound and floor of every bottom orbital at `Γ`, uniformly along the cooling of a
fixed positive target. The existing statement `uniform_exact_gamma_floor` gives this for one
chosen bottom orbital; here the orbital is arbitrary. -/
theorem cooling_bottom_floor (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ Aε ≥ (0:ℝ), ∃ a > (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ (v : V) {d l : Cell → ℝ},
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ (B : BlochFDRep L β 0 v d) (i : ℕ) (g : Cell → ℝ), (∀ x, g x = ‖(B.E 0).φ i x‖) →
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) →
      (∀ κ ∈ BZ, ∀ j, (B.E 0).ε i ≤ (B.E κ).ε j) →
      |(B.E 0).ε i| ≤ Aε ∧ ∀ᵐ x ∂μcell, a ≤ g x := by
  obtain ⟨C, _, budget⟩ := exact_target_physical_energy L (M:=M) (K:=K) hb hm
  let P := m⁻¹*(Real.sqrt (C/L.vol)+|K|)
  have hP : 0 ≤ P :=
    mul_nonneg (inv_pos.mpr hm).le (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  obtain ⟨A, hA, ground⟩ := exact_target_ground_energy L (M:=M) (K:=K) hb hm
  obtain ⟨a, ha, moser⟩ := uniform_torus_ground_floor L (p:=2) (W:=2*(P+A)) (by norm_num)
    (by positivity)
  refine ⟨A, hA, a, ha, fun {β} hβ v {d l} lap box hK B i g hgid heig hdiam => ?_⟩
  have hv : MemLp (v : Cell → ℝ) 2 μcell := Lp.memLp v
  have eqn := physical_forward_orbital_eq (hb.trans_le hβ) B lap
  have he := cell_energy_norm _ (budget hβ hv lap box hK B)
  have hp := positive_norm_of_product hm (Real.sqrt_nonneg _) hv hK he
    (.of_forall fun x => (box x).1) (eqn.mono fun _ => And.left) (eqn.mono fun _ => And.right)
  obtain ⟨i', _, he', -, -, -, -, hmin'⟩ := ground hβ hv lap box hK B
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
  have hεeq : (B.E 0).ε i = (B.E 0).ε i' := le_antisymm (hdiam 0 h0 i') (hmin' 0 h0 i)
  have hεA : |(B.E 0).ε i| ≤ A := by rw [hεeq]; exact he'
  have hp' : eLpNorm (fun x => max (v x) 0) (ENNReal.ofReal 2) μcell ≤ ENNReal.ofReal P := by
    simpa using hp
  have maj := (groundMajorant_norm (t:=2) (by norm_num) hP hεA
    (hp'.trans_lt ENNReal.ofReal_lt_top) hp').2
  obtain ⟨U, _, bound⟩ := eigenbasis_uniform_bound L hv
  have top : MemLp g ∞ μcell := by
    have idg : g = fun x => ‖(B.E 0).φ i x‖ := funext hgid
    rw [idg]
    apply memLp_top_of_bound (B.E 0 |>.memL2 i).aestronglyMeasurable.norm
      (U*(1+|(B.E 0).ε i|))
    simpa only [norm_norm] using bound ⟨0, h0⟩ (B.E 0) i
  have hpos : ∀ x, 0 ≤ g x := fun x => by rw [hgid]; exact norm_nonneg _
  have hn : (∫ x, g x^2 ∂μcell) = 1 := by
    simp_rw [hgid]
    exact Uniqueness.eigenbasis_integral_norm_sq (B.E 0) i
  exact ⟨hεA, moser v g _ (hv.integrable (by norm_num)) heig hpos hn top maj⟩

/-- Estimate (1): the essential upper bound of the bottom orbital at `Γ`, uniform in the
inverse temperature `β ≥ β₀`, in the potential and in the Bloch representation of the fixed
positive target `n`. -/
theorem cooling_bottom_upper (A : Lattice) {n g₀ : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g₀)
    (hg₀ : MemLp g₀ 2 μcell) :
    ∃ β₀ > (0:ℝ), ∃ U ≥ (0:ℝ), ∀ {β : ℝ}, β₀ ≤ β → ∀ (v : V) (B : BlochFDRep A β 0 v n)
      (i : ℕ) (g : Cell → ℝ),
      (∀ x, g x = ‖(B.E 0).φ i x‖) → IsWeakEigen A v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) →
      (∀ κ ∈ BZ, ∀ j, (B.E 0).ε i ≤ (B.E κ).ε j) →
      ∀ᵐ x ∂μcell, g x ≤ U := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hn.continuousOn
  have box (x : Cell) : m ≤ n x ∧ n x ≤ n x₀ := ⟨floor x, hx₀ (mem_univ x)⟩
  have hM0 : 0 ≤ n x₀ := hm.le.trans (floor x₀)
  have hK : eLpNorm g₀ 2 μcell ≤ ENNReal.ofReal (eLpNorm g₀ 2 μcell).toReal := by
    rw [ENNReal.ofReal_toReal hg₀.ne]
  obtain ⟨δ, hδ, β₁, hβ₁, _, _, occ⟩ := fixed_target_occupied_gamma A lap hm box hK
  obtain ⟨_, _, a, ha, fl⟩ := cooling_bottom_floor A (M := n x₀)
    (K := (eLpNorm g₀ 2 μcell).toReal) hβ₁ hm
  obtain ⟨D, hD, wt⟩ := FixedTargetCooling.gamma_weight_of_occupied_window A hδ one_pos hM0
  let W := (1+24*D^(2/3:ℝ))^(5/8:ℝ)
  have hW : 0 ≤ W := by positivity
  obtain ⟨K₀, hK₀, low⟩ := nearby_orbital_lower A ha hW
  -- a small cube of fibres around the zone centre
  let Ks := min K₀ (2*δ)
  have hKs : 0 < Ks := lt_min hK₀ (by positivity)
  obtain ⟨r, hr, hball⟩ : ∃ r > (0:ℝ), ∀ κ : Fin 3 → ℝ, ‖κ‖ < r → 2 * A.kin κ 0 < Ks := by
    have h0 : 2 * A.kin 0 0 < Ks := by
      rw [show A.kin 0 0 = 0 by simp [Lattice.kin, Lattice.momentum, Matrix.mulVec, dotProduct]]
      simpa using hKs
    have hev : ∀ᶠ κ in 𝓝 (0 : Fin 3 → ℝ), 2 * A.kin κ 0 < Ks :=
      (continuous_const.mul (continuous_kin A 0)).continuousAt.eventually (Iio_mem_nhds h0)
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨r, hr, fun κ hκ => h (by simpa using hκ)⟩
  let ρ := min 1 r
  have hρ : 0 < ρ := lt_min one_pos hr
  let S : Set (Fin 3 → ℝ) := Set.pi univ fun _ => Set.Ico (0:ℝ) ρ
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have inside : S ⊆ BZ := fun k hk i hi =>
    ⟨(hk i hi).1, lt_of_lt_of_le (hk i hi).2 (min_le_left _ _)⟩
  have hvol : volume.real S = ρ^3 := by
    change (volume (Set.pi univ fun _ : Fin 3 => Set.Ico (0:ℝ) ρ)).toReal = ρ^3
    rw [Real.volume_pi_Ico]
    simp [hρ.le, ENNReal.toReal_pow]
  have zone : 0 < volume.real S := by rw [hvol]; positivity
  have hsm : ∀ k ∈ S, 2 * A.kin k 0 < Ks := fun k hk => hball k
    ((pi_norm_lt_iff hr).mpr fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hk i (mem_univ i)).1]
      exact lt_of_lt_of_le (hk i (mem_univ i)).2 (min_le_right _ _))
  refine ⟨β₁, hβ₁, Real.sqrt (A.vol * n x₀ / (volume.real S * 1 * (1/16))),
    Real.sqrt_nonneg _, fun {β} hβ v B i g hgid heig hdiam => ?_⟩
  have hβ0 : 0 < β := hβ₁.trans_le hβ
  obtain ⟨i', _, hocc, -, -, -, hmin', -⟩ := occ hβ B
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
  have hεeq : (B.E 0).ε i = (B.E 0).ε i' := le_antisymm (hdiam 0 h0 i') (hmin' 0 h0 i)
  have hεδ : (B.E 0).ε i + δ ≤ 0 := by rw [hεeq]; exact hocc
  have hflg := (fl hβ v lap box hK B i g hgid heig hdiam).2
  have hnorm : (∫ x, g x^2 ∂μcell) = 1 := by
    simp_rw [hgid]
    exact Uniqueness.eigenbasis_integral_norm_sq (B.E 0) i
  obtain ⟨-, hw1, hw2⟩ := wt B hβ0 (BottomLower.fd_ge_one_of_nonpos hβ0 hεδ) heig hnorm hdiam
    lap.1 (.of_forall fun x => (box x).2)
  have hweight : eLpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤
      ENNReal.ofReal W := by
    rw [← ofReal_lpNorm hw1]
    exact ENNReal.ofReal_le_ofReal hw2
  obtain ⟨Cb, _, bound⟩ := eigenbasis_uniform_bound A (Lp.memLp v)
  have hφB (κ : Fin 3 → ℝ) (hκ : κ ∈ BZ) (j : ℕ) : MemLp ((B.E κ).φ j) ∞ μcell :=
    memLp_top_of_bound ((B.E κ).memL2 j).aestronglyMeasurable _ (bound ⟨κ, hκ⟩ (B.E κ) j)
  have hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell := by
    refine memLp_top_of_bound heig.1.1.1.aestronglyMeasurable (Cb*(1+|(B.E 0).ε i|)) ?_
    filter_upwards [bound ⟨0, h0⟩ (B.E 0) i] with x hx
    rw [Complex.norm_real, hgid, norm_norm]
    exact hx
  have hgL2 : MemLp g 2 μcell := by simpa using heig.1.1.1.re
  have nearby : ∀ k ∈ S, ∃ j, 1 ≤ fd β 0 ((B.E k).ε j) ∧
      ∀ᵐ x ∂μcell, (1/16)*g x^2 ≤ ‖(B.E k).φ j x‖^2 := by
    intro k hk
    have hkBZ := inside hk
    have hsmall := hsm k hk
    obtain ⟨j, hj, hlow⟩ := low (B.E k) heig hnorm hgB hflg hweight (hφB k hkBZ)
      (hdiam k hkBZ) (hsmall.le.trans (min_le_left _ _))
    refine ⟨j, BottomLower.fd_ge_one_of_nonpos hβ0 ?_, hlow⟩
    have hkδ : 2 * A.kin k 0 ≤ 2*δ := hsmall.le.trans (min_le_right _ _)
    linarith only [hj, hkδ, hεδ]
  have hup := ground_upper_of_nearby_orbital one_pos (by norm_num : (0:ℝ) < 1/16) B lap.1 hgL2
    hS inside zone nearby
  filter_upwards [hup] with x hx
  refine (le_abs_self _).trans (Real.abs_le_sqrt (hx.trans ?_))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (box x).2 (vol_pos A).le) (by positivity)

end ThermalCrystals.Ground
