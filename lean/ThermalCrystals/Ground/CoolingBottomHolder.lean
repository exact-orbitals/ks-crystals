import ThermalCrystals.Ground.CoolingHolderBounds
import ThermalCrystals.Ground.FibreQuotientHolder
import ThermalCrystals.PrescribedDensityHolder

/-!
# Hölder continuity of the bottom weight from the ground box

Local De Giorgi estimates give Hölder norms polynomial in energy.
Summing gives Hölder control of `S = ∫ Σ f |χ|² = d/a` and a positive lower bound. Then
`a = d/S` is uniformly Hölder.

* `cooling_bottom_square_holder`: for a continuous H² target with a positive floor, a box
  `d ≤ g² ≤ b` of the actual bottom orbital at all large β gives a continuous representative
  of `g²` with one Hölder modulus, uniform in β and in the potential. The proof sums the fibre
  Hölder bounds (`fibre_holder_quotient`) over bands with the cooling-uniform Fermi moments
  (`cooling_moment_majorant`) and integrates over the zone; `n` is `1/4`-Hölder by the warm
  `Quotient.prescribedDensity_holder_of_mesh_bounds_of_continuous`.
* `CoolingBottomBoxGradient A n`: the hypothesis of this file: an essential upper bound on the bottom
  orbital and an L⁶ bound on its gradient, uniform at large β.
* `coolingHolderBounds_of_box_gradient`.
-/

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.Ground
open ContinuumTarget ForwardRegularity ThermalCrystals.Quotient

local notation "V" => Lp ℝ 2 μcell

attribute [local instance] Measure.Subtype.measureSpace
private local instance : IsProbabilityMeasure (volume : Measure BZ) :=
  ⟨(Measure.Subtype.volume_univ measurableSet_BZ.nullMeasurableSet).trans volume_BZ⟩
private local instance : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance

/-- A closed condition that holds almost everywhere holds everywhere. -/
theorem forall_of_ae_of_isClosed {P : Cell → Prop} (hP : IsClosed {x | P x})
    (h : ∀ᵐ x ∂μcell, P x) : ∀ x, P x := by
  intro x
  by_contra hx
  have hopen : IsOpen {x | ¬ P x} := by simpa [Set.compl_def] using hP.isOpen_compl
  have hzero : μcell {x | ¬ P x} = 0 := ae_iff.mp h
  exact (hopen.measure_pos μcell ⟨x, hx⟩).ne' hzero

theorem gap_pow_le' {A ε ε₀ : ℝ} (hA : 0 ≤ A) (h₀ : -A ≤ ε₀) (hg : ε₀ ≤ ε) (j : ℕ) :
    (1 + (ε - ε₀))^j ≤ (1 + A)^j * (1 + |ε|)^j := by
  have h2 : 1 + (ε - ε₀) ≤ (1 + A) * (1 + |ε|) := by
    nlinarith [le_abs_self ε, abs_nonneg ε]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) h2 j

/-- **Hölder continuity of the bottom weight, uniformly in cooling.** -/
theorem cooling_bottom_square_holder (A : Lattice) {n g₀ : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g₀)
    (hg₀ : MemLp g₀ 2 μcell) {β₀ d b : ℝ} (hβ₀ : 0 < β₀) (hd : 0 < d) (hb : 0 < b) :
    ∃ α > (0:ℝ), α ≤ 1/4 ∧ ∃ H ≥ (0:ℝ), ∀ {β : ℝ}, β₀ ≤ β → ∀ (v : V)
      (B : BlochFDRep A β 0 v n) (i : ℕ) (g : Cell → ℝ),
      (∀ x, g x = ‖(B.E 0).φ i x‖) → IsWeakEigen A v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) →
      (∀ κ ∈ BZ, ∀ j, (B.E 0).ε i ≤ (B.E κ).ε j) →
      (∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) →
      ∃ w : Cell → ℝ, w =ᵐ[μcell] (fun x => g x^2) ∧ ∀ x y, |w x - w y| ≤ H * dist x y^α := by
  obtain ⟨x₀,-,hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hn.continuousOn
  set M := n x₀
  have box (x : Cell) : m ≤ n x ∧ n x ≤ M := ⟨floor x, hx₀ (mem_univ x)⟩
  have hM : 0 < M := hm.trans_le (box x₀).1
  set K := (eLpNorm g₀ 2 μcell).toReal
  have hK : eLpNorm g₀ 2 μcell ≤ ENNReal.ofReal K := by rw [ENNReal.ofReal_toReal hg₀.ne]
  obtain ⟨α,hα,hα4,Hq,hHq,hrep⟩ := fibre_holder_quotient A hd hb
  obtain ⟨Aε,hAε,_,_,gamma⟩ := uniform_exact_gamma_floor A (M := M) (K := K) hβ₀ hm
  obtain ⟨C₁,hC₁,mom⟩ := cooling_moment_majorant A (M := M) (K := K) hβ₀ hm 12
  obtain ⟨Cn,hCn,hnhold⟩ := prescribedDensity_holder_of_mesh_bounds_of_continuous A M K
  have hn4 := hnhold (p := 2) (m := m) le_rfl hm.le hn lap box (by simpa using hK)
  have hnα (x y : Cell) : |n x - n y| ≤ (Cn + 2 * max M 0) * dist x y^α :=
    QuotientThermal.smaller_holder hCn hα hα4 (fun x => by rw [abs_of_pos (hm.trans_le (box x).1)]; exact (box x).2)
      hn4 x y
  have hvol : 0 < A.vol := vol_pos A
  -- the Hölder constant of `T = Σ f |χ|²` and of `w = n / T`
  set CT := A.vol⁻¹ * (2 * Hq^2 * (1 + Aε)^12 * C₁) with hCT
  have hCT0 : 0 ≤ CT := by positivity
  set Tlo := m / b
  set Thi := M / d
  have hTlo : 0 < Tlo := div_pos hm hb
  set H := (Cn + 2 * max M 0) / Tlo + M * CT / Tlo^2
  refine ⟨α,hα,hα4,H,by positivity,fun {β} hβ v B i g hgid heig hdiam hbox => ?_⟩
  have hβ' := hβ₀.trans_le hβ
  -- lower bound of the bottom energy
  obtain ⟨i₁,_,hlo,_,_,_,_,hdiam₁,_⟩ := gamma hβ v lap box hK B
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
  have hε₀ : -Aε ≤ (B.E 0).ε i := by
    have := hdiam₁ 0 h0 i
    have := hdiam 0 h0 i₁
    linarith [(abs_le.mp hlo).1]
  -- continuous representative of the bottom orbital
  obtain ⟨_,_,ho⟩ := continuousOrbital_ball A (lpNorm_nonneg (f:=(v : Cell → ℝ)) (p:=2) (μ:=μcell))
  have hoκ (κ : BZ) (j : ℕ) := (ho (Lp.memLp v) le_rfl κ (B.E κ.val) j).1
  let gc : Cell → ℝ := fun x => ‖continuousOrbital (B.E 0) i x‖
  have hgc : Continuous gc := (continuousOrbital (B.E 0) i).continuous.norm
  have hgcg : gc =ᵐ[μcell] g := by
    filter_upwards [hoκ ⟨0,h0⟩ i] with x hx
    simp only [gc, hgid]
    exact congrArg norm hx
  have hpos : ∀ x, 0 ≤ g x := fun x => by rw [hgid]; exact norm_nonneg _
  have hboxc : ∀ x, d ≤ gc x^2 ∧ gc x^2 ≤ b := by
    apply forall_of_ae_of_isClosed
    · exact (isClosed_le continuous_const (hgc.pow 2)).inter (isClosed_le (hgc.pow 2) continuous_const)
    · filter_upwards [hgcg, hbox] with x h1 h2; rw [h1]; exact h2
  have hgcpos (x : Cell) : 0 < gc x := by
    have := (hboxc x).1
    have : 0 < gc x ^ 2 := hd.trans_le this
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; simp at this)
  have hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell := by
    refine memLp_top_of_bound heig.1.1.1.aestronglyMeasurable (Real.sqrt b) ?_
    filter_upwards [hbox] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (hpos x)]
    exact Real.le_sqrt_of_sq_le hx.2
  obtain ⟨Cv,_,hCv⟩ := eigenbasis_uniform_bound A (Lp.memLp v)
  -- per fibre: the continuous quotients have the Hölder bounds
  have hq (κ : BZ) (j : ℕ) :
      let χ := fun x => (continuousOrbital (B.E κ.val) j x) / (gc x : ℂ)
      (∀ x, ‖χ x‖ ≤ Hq*(1+((B.E κ.val).ε j - (B.E 0).ε i))^6) ∧
      ∀ x y, ‖χ x - χ y‖ ≤ Hq*(1+((B.E κ.val).ε j - (B.E 0).ε i))^6*dist x y^α := by
    intro χ
    have hφB : MemLp ((B.E κ.val).φ j) ∞ μcell :=
      memLp_top_of_bound ((B.E κ.val).memL2 j).aestronglyMeasurable _ (hCv κ (B.E κ.val) j)
    obtain ⟨χ',hχ',hc',hs',hh'⟩ := hrep κ.property ((B.E κ.val).eigen j) hφB
      (Uniqueness.eigenbasis_integral_norm_sq _ j) heig hpos hgB (hdiam κ.val κ.property j) hbox
    have hχc : Continuous χ := by
      apply (continuousOrbital (B.E κ.val) j).continuous.div (continuous_ofReal.comp hgc)
      intro x; exact ofReal_ne_zero.mpr (hgcpos x).ne'
    have heq : χ' = χ := by
      refine (hc'.ae_eq_iff_eq μcell hχc).mp ?_
      filter_upwards [hχ', hoκ κ j, hgcg] with x h1 h2 h3
      rw [h1]; simp only [χ, h2, h3]
    rw [← heq]
    exact ⟨hs', hh'⟩
  -- the density fibres and the zone density
  have hint := (integrable_fibre_fields (μ:=0) hβ' (Lp.memLp v) (fun k : BZ => B.E k.val)).1
  set r := physicalZoneField A (fun k : BZ => densityFibre (B.E k.val) β 0)
  have hrn : ∀ x, r x = n x := by
    have hae := density_average_ae hβ' (Lp.memLp v) B
    exact congrFun ((r.continuous.ae_eq_iff_eq μcell hn).mp hae)
  have hrval (x : Cell) : r x = A.vol⁻¹ * ∫ k : BZ, densityFibre (B.E k.val) β 0 x := by
    change (A.vol⁻¹ • ∫ k : BZ, densityFibre (B.E k.val) β 0) x = _
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    congr 1
    exact ((ContinuousMap.evalCLM ℝ x).integral_comp_comm hint).symm
  have hpt (k : BZ) (x : Cell) : HasSum (fun j => fd β 0 ((B.E k.val).ε j) *
      ‖continuousOrbital (B.E k.val) j x‖^2) (densityFibre (B.E k.val) β 0 x) :=
    ((ContinuousMap.evalCLM ℝ x).hasSum (fibreOrbital_sums (μ:=0) hβ' (Lp.memLp v) k
      (B.E k.val)).1)
  -- the quotient density
  let T : Cell → ℝ := fun x => r x / gc x^2
  obtain ⟨G,hGi,hGC,hG0,hGs⟩ := mom hβ (Lp.memLp v) lap box hK B
  have hGsub : Integrable (fun κ : BZ => G κ.val) (volume : Measure BZ) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_BZ).mp hGi
  have hGint : (∫ κ : BZ, G κ.val) ≤ C₁ :=
    (le_of_eq (integral_subtype_comap (μ := volume) measurableSet_BZ G)).trans hGC
  have hevint (x : Cell) : Integrable (fun k : BZ => densityFibre (B.E k.val) β 0 x) :=
    (ContinuousMap.evalCLM ℝ x).integrable_comp hint
  have hThold (x y : Cell) : |T x - T y| ≤ CT * dist x y^α := by
    have hdiff : T x - T y = A.vol⁻¹ * ∫ k : BZ, (densityFibre (B.E k.val) β 0 x / gc x^2 -
        densityFibre (B.E k.val) β 0 y / gc y^2) := by
      simp only [T, hrval]
      rw [integral_sub ((hevint x).div_const _) ((hevint y).div_const _), integral_div,
        integral_div]
      ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hvol), hCT, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hvol).le
    have hD : 0 ≤ dist x y^α := Real.rpow_nonneg dist_nonneg _
    refine (abs_integral_le_integral_abs).trans ?_
    have hmaj : ∀ k : BZ, |densityFibre (B.E k.val) β 0 x / gc x^2 -
        densityFibre (B.E k.val) β 0 y / gc y^2| ≤
        (2 * Hq^2 * (1 + Aε)^12) * G k.val * dist x y^α := by
      intro k
      obtain ⟨hsum,hle⟩ := hGs k.val k.property
      set E := B.E k.val
      let χ := fun j x => (continuousOrbital E j x) / (gc x : ℂ)
      have hsx : HasSum (fun j => fd β 0 (E.ε j) * ‖χ j x‖^2)
          (densityFibre E β 0 x / gc x^2) := by
        have := (hpt k x).div_const (gc x^2)
        convert this using 1
        funext j; simp only [χ, norm_div, Complex.norm_real, Real.norm_of_nonneg (hgcpos x).le]
        ring
      have hsy : HasSum (fun j => fd β 0 (E.ε j) * ‖χ j y‖^2)
          (densityFibre E β 0 y / gc y^2) := by
        have := (hpt k y).div_const (gc y^2)
        convert this using 1
        funext j; simp only [χ, norm_div, Complex.norm_real, Real.norm_of_nonneg (hgcpos y).le]
        ring
      have hterm (j : ℕ) : |fd β 0 (E.ε j) * ‖χ j x‖^2 - fd β 0 (E.ε j) * ‖χ j y‖^2| ≤
          (2 * Hq^2 * (1 + Aε)^12) * dist x y^α * (fd β 0 (E.ε j) * (1 + |E.ε j|)^12) := by
        have hf := (fd_pos β 0 (E.ε j)).le
        set t := 1 + (E.ε j - (B.E 0).ε i)
        have ht : 0 ≤ t := by have := hdiam k.val k.property j; simp only [t]; linarith
        have hx := (hq k j).1 x
        have hy := (hq k j).1 y
        have hxy := (hq k j).2 x y
        have hsq : |‖χ j x‖^2 - ‖χ j y‖^2| ≤ 2 * (Hq * t^6) * (Hq * t^6 * dist x y^α) := by
          rw [sq_sub_sq, abs_mul]
          have h1 : |‖χ j x‖ - ‖χ j y‖| ≤ Hq * t^6 * dist x y^α :=
            (abs_norm_sub_norm_le _ _).trans hxy
          have h2 : |‖χ j x‖ + ‖χ j y‖| ≤ 2 * (Hq * t^6) := by
            rw [abs_of_nonneg (by positivity)]; linarith
          exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        have hgp : t^12 ≤ (1 + Aε)^12 * (1 + |E.ε j|)^12 :=
          gap_pow_le' hAε hε₀ (hdiam k.val k.property j) 12
        rw [← mul_sub, abs_mul, abs_of_nonneg hf]
        calc fd β 0 (E.ε j) * |‖χ j x‖^2 - ‖χ j y‖^2|
            ≤ fd β 0 (E.ε j) * (2 * (Hq * t^6) * (Hq * t^6 * dist x y^α)) :=
              mul_le_mul_of_nonneg_left hsq hf
          _ = (2 * Hq^2 * dist x y^α) * (fd β 0 (E.ε j) * t^12) := by ring
          _ ≤ (2 * Hq^2 * dist x y^α) * (fd β 0 (E.ε j) * ((1 + Aε)^12 * (1 + |E.ε j|)^12)) := by
              gcongr
          _ = _ := by ring
      have hsd := hsx.sub hsy
      have hbd := hsum.hasSum.mul_left ((2 * Hq^2 * (1 + Aε)^12) * dist x y^α)
      rw [← hsd.tsum_eq]
      have htb := tsum_of_norm_bounded hbd fun j => by rw [Real.norm_eq_abs]; exact hterm j
      rw [Real.norm_eq_abs] at htb
      refine htb.trans ?_
      calc (2 * Hq^2 * (1 + Aε)^12) * dist x y^α * ∑' j, fd β 0 (E.ε j) * (1 + |E.ε j|)^12
          ≤ (2 * Hq^2 * (1 + Aε)^12) * dist x y^α * G k.val :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    calc (∫ k : BZ, |densityFibre (B.E k.val) β 0 x / gc x^2 -
          densityFibre (B.E k.val) β 0 y / gc y^2|)
        ≤ ∫ k : BZ, (2 * Hq^2 * (1 + Aε)^12) * G k.val * dist x y^α := by
          refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ?_ (.of_forall hmaj)
          exact (hGsub.const_mul _).mul_const _
      _ = (2 * Hq^2 * (1 + Aε)^12) * (∫ k : BZ, G k.val) * dist x y^α := by
          rw [integral_mul_const, integral_const_mul]
      _ ≤ (2 * Hq^2 * (1 + Aε)^12) * C₁ * dist x y^α := by gcongr
      _ = 2 * Hq ^ 2 * (1 + Aε) ^ 12 * C₁ * dist x y ^ α := rfl
  -- bounds on T and the Hölder estimate of w = gc² = n / T
  have hTx (x : Cell) : T x = n x / gc x^2 := by simp only [T, hrn]
  have hTlo' (x : Cell) : Tlo ≤ T x := by
    rw [hTx]
    exact div_le_div₀ (hm.trans_le (box x).1).le (box x).1 (hd.trans_le (hboxc x).1) (hboxc x).2
  have hw (x : Cell) : gc x^2 = n x / T x := by
    rw [hTx]; field_simp [(hgcpos x).ne', (hm.trans_le (box x).1).ne']
  refine ⟨fun x => gc x^2, hgcg.mono fun x hx => by simp only [hx], fun x y => ?_⟩
  simp only [hw]
  have hTx0 := hTlo.trans_le (hTlo' x)
  have hTy0 := hTlo.trans_le (hTlo' y)
  have hid : n x / T x - n y / T y = (n x - n y) / T x + n y * (T y - T x) / (T x * T y) := by
    field_simp; ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  have hny : 0 ≤ n y := (hm.trans_le (box y).1).le
  have hD : 0 ≤ dist x y^α := Real.rpow_nonneg dist_nonneg _
  have e1 : |(n x - n y) / T x| ≤ (Cn + 2 * max M 0) / Tlo * dist x y^α := by
    rw [abs_div, abs_of_pos hTx0, div_mul_eq_mul_div]
    rw [div_le_div_iff₀ hTx0 hTlo]
    calc |n x - n y| * Tlo ≤ ((Cn + 2 * max M 0) * dist x y^α) * T x :=
          mul_le_mul (hnα x y) (hTlo' x) hTlo.le (by positivity)
      _ = _ := by ring
  have e2 : |n y * (T y - T x) / (T x * T y)| ≤ M * CT / Tlo^2 * dist x y^α := by
    rw [abs_div, abs_mul, abs_of_nonneg hny, abs_of_pos (mul_pos hTx0 hTy0), abs_sub_comm]
    rw [div_le_iff₀ (mul_pos hTx0 hTy0)]
    have hT2 : Tlo^2 ≤ T x * T y := by
      rw [sq]; exact mul_le_mul (hTlo' x) (hTlo' y) hTlo.le hTx0.le
    calc n y * |T x - T y| ≤ M * (CT * dist x y^α) :=
          mul_le_mul (box y).2 (hThold x y) (abs_nonneg _) hM.le
      _ = M * CT / Tlo^2 * dist x y^α * Tlo^2 := by field_simp
      _ ≤ M * CT / Tlo^2 * dist x y^α * (T x * T y) :=
          mul_le_mul_of_nonneg_left hT2 (by positivity)
  calc _ ≤ (Cn + 2 * max M 0) / Tlo * dist x y^α + M * CT / Tlo^2 * dist x y^α := add_le_add e1 e2
    _ = H * dist x y^α := by simp only [H]; ring

/-- The cooling-uniform upper bound and gradient bound of the bottom orbital, which
`cooling_bottom_square_holder` does not discharge. -/
def CoolingBottomBoxGradient (A : Lattice) (n : Cell → ℝ) : Prop :=
  ∃ β₀ > (0:ℝ), ∃ U ≥ (0:ℝ), ∃ W ≥ (0:ℝ),
    ∀ {β : ℝ}, β₀ ≤ β → ∀ (v : V) (B : BlochFDRep A β 0 v n), ∀ (i : ℕ) (g : Cell → ℝ),
      (∀ x, g x = ‖(B.E 0).φ i x‖) → IsWeakEigen A v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) →
      (∀ κ ∈ BZ, ∀ j, (B.E 0).ε i ≤ (B.E κ).ε j) →
      (∀ᵐ x ∂μcell, g x ≤ U) ∧
      (∀ (hg : MemH1 (fun x => (g x : ℂ))) a,
        eLpNorm (covGrad A 0 hg a : Cell → ℂ) 6 μcell ≤ ENNReal.ofReal W)

/-- The floor is cooling-uniform and the Hölder modulus follows from the box: only the upper
bound and the gradient bound remain. -/
theorem coolingHolderBounds_of_box_gradient (A : Lattice) {n g₀ : Cell → ℝ}
    (hn : Continuous n) {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x)
    (lap : IsLaplacian A n g₀) (hg₀ : MemLp g₀ 2 μcell) (hbg : CoolingBottomBoxGradient A n) :
    CoolingHolderBounds A n := by
  obtain ⟨β₀,hβ₀,U,hU,W,hW,R⟩ := hbg
  obtain ⟨x₀,-,hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hn.continuousOn
  have box (x : Cell) : m ≤ n x ∧ n x ≤ n x₀ := ⟨floor x, hx₀ (mem_univ x)⟩
  have hK : eLpNorm g₀ 2 μcell ≤ ENNReal.ofReal (eLpNorm g₀ 2 μcell).toReal := by
    rw [ENNReal.ofReal_toReal hg₀.ne]
  obtain ⟨_,_,c,hc,gamma⟩ := uniform_exact_gamma_floor A (M := n x₀)
    (K := (eLpNorm g₀ 2 μcell).toReal) hβ₀ hm
  have hd : 0 < c^2 := by positivity
  have hb : 0 < max (U^2) (c^2) := hd.trans_le (le_max_right _ _)
  obtain ⟨α,hα,hα4,H,hH,hol⟩ := cooling_bottom_square_holder A hn hm floor lap hg₀ hβ₀ hd hb
  refine ⟨β₀,hβ₀,c^2,hd,max (U^2) (c^2),hb,W,hW,α,hα,hα4,H,hH,
    fun {β} hβ v B => ?_⟩
  obtain ⟨i,g,_,hgid,hpos,_,heig,hdiam,hfl⟩ := gamma hβ v lap box hK B
  obtain ⟨hup,hgrad⟩ := R hβ v B i g hgid heig hdiam
  have hbox : ∀ᵐ x ∂μcell, c^2 ≤ g x^2 ∧ g x^2 ≤ max (U^2) (c^2) := by
    filter_upwards [hfl, hup] with x h1 h2
    exact ⟨pow_le_pow_left₀ hc.le h1 2,
      (pow_le_pow_left₀ (hpos x) h2 2).trans (le_max_left _ _)⟩
  obtain ⟨w,hw,hhold⟩ := hol hβ v B i g hgid heig hdiam hbox
  exact ⟨i,g,heig.1.1,heig,hdiam,hpos,hbox,hgrad heig.1.1,w,hw,hhold⟩

end ThermalCrystals.Ground
