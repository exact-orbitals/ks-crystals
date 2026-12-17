import ThermalCrystals.Ground.CoolingBottomBoxTranslation
import ThermalCrystals.Ground.CoolingBottomBoxUpper
import ThermalCrystals.QuotientGroundGradient

/-! The cooling-uniform `L⁶` bound on the gradient of the bottom orbital.

With the box `d ≤ g² ≤ b` the quotients `χ = φ / g` have gradient
bounds polynomial in the energy; summing over bands and integrating over the zone gives a
bounded gradient of `S = Σ ∫ f |χ|² = vol · n / g²`, and `g = √(vol · n / S)` inherits an `L⁶`
gradient bound from the `H²` target.

The zone sum is taken on increments along a physical direction, as in
`cooling_bottom_square_holder`: an essential gradient bound of each quotient is a Lipschitz
bound along the direction (`translation_le_of_gradient`), these are summed with the cooling
Fermi moments (`cooling_moment_majorant`), and the Lipschitz bound of `S` is an essential bound
on its gradient (`gradient_le_of_translation`). No measurability in the fibre of gradient
fields is needed. The last step is the product rule `ground_gradient_L6`. -/

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.Ground
open ContinuumTarget ForwardRegularity ThermalCrystals.Quotient

local notation "V" => Lp ℝ 2 μcell

attribute [local instance] Measure.Subtype.measureSpace
private local instance zoneProbabilityGradient : IsProbabilityMeasure (volume : Measure BZ) :=
  ⟨(Measure.Subtype.volume_univ measurableSet_BZ.nullMeasurableSet).trans volume_BZ⟩
private local instance cellOpenPosGradient : μcell.IsOpenPosMeasure := by
  unfold μcell; infer_instance

/-- Polynomial sup and Lipschitz bounds of the continuous quotient `φ / g` on every fibre of
the zone, given the box of the bottom orbital and a Hölder modulus of its square. -/
theorem fibre_quotient_lipschitz (L : Lattice) {d b α H : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hα : 0 < α) (hα4 : α ≤ 1/4) (hH : 0 ≤ H) :
    ∃ Γ ≥ (0:ℝ), ∃ k : ℕ, ∀ {v g a : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ} {ε ε₀ : ℝ},
      κ ∈ BZ → IsWeakEigen L v κ φ ε → MemLp φ ∞ μcell → (∫ x, ‖φ x‖^2 ∂μcell) = 1 →
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀ → (∀ x, 0 ≤ g x) →
      MemLp (fun x => (g x : ℂ)) ∞ μcell → ε₀ ≤ ε →
      (∀ᵐ z ∂μcell, d ≤ g z^2 ∧ g z^2 ≤ b) →
      a =ᵐ[μcell] (fun z => g z^2) → (∀ x y, |a x-a y| ≤ H*dist x y^α) →
      ∀ {χ : Cell → ℂ}, χ =ᵐ[μcell] (fun x => φ x / (g x : ℂ)) → Continuous χ →
      (∀ x, ‖χ x‖ ≤ Γ*(1+(ε-ε₀))^k) ∧
      ∀ i t x, ‖χ (physStep L i t + x) - χ x‖ ≤ Γ*(1+(ε-ε₀))^k*|t| := by
  obtain ⟨_, _, _, Hq, hHq, hrep⟩ := fibre_holder_quotient L hd hb
  obtain ⟨P, hP, k, camp⟩ := fibre_campanato_gradient L hd hb hα hα4 hH
  -- the twist is bounded on the zone
  obtain ⟨Q, hQ, hmomQ⟩ : ∃ Q ≥ (0:ℝ), ∀ κ ∈ BZ, ∀ i, |L.momentum κ 0 i| ≤ Q := by
    have hK : IsCompact (Set.pi univ fun _ : Fin 3 => Icc (0:ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨κ₀, -, hmax⟩ := hK.exists_isMaxOn ⟨0, fun i _ => ⟨le_rfl, zero_le_one⟩⟩
      (continuous_kin L 0).continuousOn
    refine ⟨Real.sqrt (2 * L.kin κ₀ 0), Real.sqrt_nonneg _, fun κ hκ i => ?_⟩
    have h1 : L.kin κ 0 ≤ L.kin κ₀ 0 := hmax (fun j hj => ⟨(hκ j hj).1, (hκ j hj).2.le⟩)
    apply Real.abs_le_sqrt
    have h2 : (L.momentum κ 0 i)^2 ≤ 2 * L.kin κ 0 := by
      unfold Lattice.kin
      have h := Finset.single_le_sum (f := fun i => (L.momentum κ 0 i)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      linarith only [h]
    linarith only [h1, h2]
  refine ⟨Hq + P + Q*Hq, by positivity, k+6, ?_⟩
  intro v g a κ φ ε ε₀ hκ hφ hφB hunit hg hpos hgB hgap hbox ha hhold χ hr hχc
  have hlam : 0 ≤ ε - ε₀ := sub_nonneg.mpr hgap
  have h1lam : 1 ≤ 1 + (ε - ε₀) := by linarith only [hlam]
  have hp6 : (1+(ε-ε₀))^6 ≤ (1+(ε-ε₀))^(k+6) := pow_le_pow_right₀ h1lam (by omega)
  have hpk : (1+(ε-ε₀))^k ≤ (1+(ε-ε₀))^(k+6) := pow_le_pow_right₀ h1lam (by omega)
  have ht0 : 0 ≤ (1+(ε-ε₀))^(k+6) := by positivity
  -- the sup bound, from the Hölder representative
  obtain ⟨χ', hχ', hc', hs', -⟩ := hrep hκ hφ hφB hunit hg hpos hgB hgap hbox
  have heq : χ' = χ := (hc'.ae_eq_iff_eq μcell hχc).mp (hχ'.trans hr.symm)
  have hsup (x : Cell) : ‖χ x‖ ≤ Hq * (1+(ε-ε₀))^6 := by rw [← heq]; exact hs' x
  -- the quotient is in `H¹` and its covariant gradient is essentially bounded
  have hfloor : ∀ᵐ x ∂μcell, Real.sqrt d ≤ g x := by
    filter_upwards [hbox] with x hx
    rw [← Real.sqrt_sq (hpos x)]
    exact Real.sqrt_le_sqrt hx.1
  obtain ⟨hχ₀, -⟩ := weak_quotient_equation hg hφ hgB hφB (Real.sqrt_pos.mpr hd) hfloor
  have hχH : MemH1 χ := GridMinimizer.memH1_congr_ae hr.symm hχ₀
  have hctrl := camp hφ hφB hunit hg hpos hgB hgap hbox ha hhold hr hχH
  have hgradκ (i : Fin 3) : ∀ᵐ x ∂μcell, ‖covGrad L κ hχH i x‖ ≤ P*(1+(ε-ε₀))^k := by
    have h := Interior.cell_gradient_bound_of_physical_balls L κ _
      (QuotientRegularity.energyRadius_bounds L _).1 (hctrl i)
    filter_upwards [h] with x hx
    rwa [abs_of_nonneg hlam] at hx
  have hgrad0 (i : Fin 3) : ∀ᵐ x ∂μcell,
      ‖covGrad L 0 hχH i x‖ ≤ (Hq + P + Q*Hq)*(1+(ε-ε₀))^(k+6) := by
    have hsum : (covGrad L κ hχH i : Cell → ℂ) =ᵐ[μcell] fun x =>
        covGrad L 0 hχH i x + (I * (L.momentum κ 0 i : ℂ)) * χ x := by
      rw [covGrad_eq_zero_add L κ hχH i]
      filter_upwards [Lp.coeFn_add (covGrad L 0 hχH i)
          ((I * (L.momentum κ 0 i : ℂ)) • hχH.1.toLp χ),
        Lp.coeFn_smul (I * (L.momentum κ 0 i : ℂ)) (hχH.1.toLp χ),
        hχH.1.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
    filter_upwards [hsum, hgradκ i] with x hx hg'
    have hD0 : covGrad L 0 hχH i x =
        covGrad L κ hχH i x - (I * (L.momentum κ 0 i : ℂ)) * χ x := by
      rw [hx]; ring
    rw [hD0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖covGrad L κ hχH i x‖ + |L.momentum κ 0 i| * ‖χ x‖
        ≤ P*(1+(ε-ε₀))^k + Q * (Hq * (1+(ε-ε₀))^6) :=
          add_le_add hg' (mul_le_mul (hmomQ κ hκ i) (hsup x) (norm_nonneg _) hQ)
      _ ≤ P*(1+(ε-ε₀))^(k+6) + Q * (Hq * (1+(ε-ε₀))^(k+6)) :=
          add_le_add (mul_le_mul_of_nonneg_left hpk hP)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp6 hHq) hQ)
      _ ≤ (Hq + P + Q*Hq)*(1+(ε-ε₀))^(k+6) := by
          nlinarith only [mul_nonneg hHq ht0]
  refine ⟨fun x => ?_, fun i t x => ?_⟩
  · calc ‖χ x‖ ≤ Hq * (1+(ε-ε₀))^6 := hsup x
      _ ≤ Hq * (1+(ε-ε₀))^(k+6) := mul_le_mul_of_nonneg_left hp6 hHq
      _ ≤ (Hq + P + Q*Hq)*(1+(ε-ε₀))^(k+6) := by
          nlinarith only [mul_nonneg hP ht0, mul_nonneg (mul_nonneg hQ hHq) ht0]
  · have hae := translation_le_of_gradient L hχH i (hgrad0 i) t
    have hclosed : IsClosed {x | ‖χ (physStep L i t + x) - χ x‖ ≤
        (Hq + P + Q*Hq)*(1+(ε-ε₀))^(k+6) * |t|} :=
      isClosed_le ((hχc.comp (continuous_const.add continuous_id)).sub hχc).norm
        continuous_const
    exact forall_of_ae_of_isClosed hclosed hae x

/-- Estimate (2): the `L⁶` bound on the gradient of the bottom orbital at `Γ`, uniform in the
inverse temperature `β ≥ β₀`, in the potential and in the Bloch representation of the fixed
positive target `n`, given the box `d ≤ g² ≤ b`. -/
theorem cooling_bottom_gradient (A : Lattice) {n g₀ : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g₀)
    (hg₀ : MemLp g₀ 2 μcell) {β₀ d b : ℝ} (hβ₀ : 0 < β₀) (hd : 0 < d) (hb : 0 < b) :
    ∃ W ≥ (0:ℝ), ∀ {β : ℝ}, β₀ ≤ β → ∀ (v : V) (B : BlochFDRep A β 0 v n) (i : ℕ)
      (g : Cell → ℝ),
      (∀ x, g x = ‖(B.E 0).φ i x‖) → IsWeakEigen A v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) →
      (∀ κ ∈ BZ, ∀ j, (B.E 0).ε i ≤ (B.E κ).ε j) →
      (∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) →
      ∀ (hg : MemH1 (fun x => (g x : ℂ))) a,
        eLpNorm (covGrad A 0 hg a : Cell → ℂ) 6 μcell ≤ ENNReal.ofReal W := by
  obtain ⟨x₀,-,hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hn.continuousOn
  set M := n x₀
  have box (x : Cell) : m ≤ n x ∧ n x ≤ M := ⟨floor x, hx₀ (mem_univ x)⟩
  have hM : 0 < M := hm.trans_le (box x₀).1
  set K := (eLpNorm g₀ 2 μcell).toReal
  have hK : eLpNorm g₀ 2 μcell ≤ ENNReal.ofReal K := by rw [ENNReal.ofReal_toReal hg₀.ne]
  obtain ⟨α,hα,hα4,H,hH,hold⟩ := cooling_bottom_square_holder A hn hm floor lap hg₀ hβ₀ hd hb
  obtain ⟨Γ,hΓ,k,lip⟩ := fibre_quotient_lipschitz A hd hb hα hα4 hH
  obtain ⟨Aε,hAε,_,_,fl⟩ := cooling_bottom_floor A (M := M) (K := K) hβ₀ hm
  obtain ⟨C₁,hC₁,mom⟩ := cooling_moment_majorant A (M := M) (K := K) hβ₀ hm (2*k)
  obtain ⟨C₆,hC₆,g6⟩ := ground_gradient_L6
  have hvol : 0 < A.vol := vol_pos A
  have hn2 : MemLp n 2 μcell :=
    MemLp.of_bound hn.aestronglyMeasurable M (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hm.le.trans (box x).1)]; exact (box x).2)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  -- the Lipschitz constant of `S = vol · n / g²`
  set Λ := 2 * Γ^2 * (1 + Aε)^(2*k) * C₁ with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set s₀ := A.vol * m / b
  have hs₀ : 0 < s₀ := div_pos (mul_pos hvol hm) hb
  set W := (A.vol * (C₆ * Real.sqrt (densityGradFactor A) *
    (lpNorm n 2 μcell + lpNorm g₀ 2 μcell)) + (Real.sqrt b)^2 * Λ) / (2 * Real.sqrt d * s₀)
  have hW : 0 ≤ W :=
    div_nonneg (add_nonneg (mul_nonneg hvol.le (mul_nonneg (mul_nonneg hC₆.le
      (Real.sqrt_nonneg _)) (add_nonneg lpNorm_nonneg lpNorm_nonneg))) (by positivity))
      (by positivity)
  refine ⟨W, hW, fun {β} hβ v B i g hgid heig hdiam hbox hg a => ?_⟩
  have hβ' := hβ₀.trans_le hβ
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
  -- lower bound of the bottom energy
  have hε₀ : -Aε ≤ (B.E 0).ε i := (abs_le.mp (fl hβ v lap box hK B i g hgid heig hdiam).1).1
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
    · exact (isClosed_le continuous_const (hgc.pow 2)).inter
        (isClosed_le (hgc.pow 2) continuous_const)
    · filter_upwards [hgcg, hbox] with x h1 h2; rw [h1]; exact h2
  have hgcpos (x : Cell) : 0 < gc x := by
    have h1 : 0 < gc x ^ 2 := hd.trans_le (hboxc x).1
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at h1; simp at h1)
  have hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell := by
    refine memLp_top_of_bound heig.1.1.1.aestronglyMeasurable (Real.sqrt b) ?_
    filter_upwards [hbox] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (hpos x)]
    exact Real.le_sqrt_of_sq_le hx.2
  obtain ⟨Cv,_,hCv⟩ := eigenbasis_uniform_bound A (Lp.memLp v)
  obtain ⟨w, hw, hwh⟩ := hold hβ v B i g hgid heig hdiam hbox
  -- per fibre: the continuous quotients have sup and Lipschitz bounds
  have hq (κ : BZ) (j : ℕ) :
      let χ := fun x => (continuousOrbital (B.E κ.val) j x) / (gc x : ℂ)
      (∀ x, ‖χ x‖ ≤ Γ*(1+((B.E κ.val).ε j - (B.E 0).ε i))^k) ∧
      ∀ c t x, ‖χ (physStep A c t + x) - χ x‖ ≤
        Γ*(1+((B.E κ.val).ε j - (B.E 0).ε i))^k*|t| := by
    intro χ
    have hφB : MemLp ((B.E κ.val).φ j) ∞ μcell :=
      memLp_top_of_bound ((B.E κ.val).memL2 j).aestronglyMeasurable _ (hCv κ (B.E κ.val) j)
    have hχc : Continuous χ := by
      apply (continuousOrbital (B.E κ.val) j).continuous.div (continuous_ofReal.comp hgc)
      intro x; exact ofReal_ne_zero.mpr (hgcpos x).ne'
    have hr : χ =ᵐ[μcell] fun x => (B.E κ.val).φ j x / (g x : ℂ) := by
      filter_upwards [hoκ κ j, hgcg] with x h2 h3
      simp only [χ, h2, h3]
    exact lip κ.property ((B.E κ.val).eigen j) hφB (Uniqueness.eigenbasis_integral_norm_sq _ j)
      heig hpos hgB (hdiam κ.val κ.property j) hbox hw hwh hr hχc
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
  obtain ⟨G,hGi,hGC,hG0,hGs⟩ := mom hβ (Lp.memLp v) lap box hK B
  have hGsub : Integrable (fun κ : BZ => G κ.val) (volume : Measure BZ) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_BZ).mp hGi
  have hGint : (∫ κ : BZ, G κ.val) ≤ C₁ :=
    (le_of_eq (integral_subtype_comap (μ := volume) measurableSet_BZ G)).trans hGC
  have hevint (x : Cell) : Integrable (fun k : BZ => densityFibre (B.E k.val) β 0 x) :=
    (ContinuousMap.evalCLM ℝ x).integrable_comp hint
  -- the quotient density `S = vol · n / g²`
  let S : Cell → ℝ := fun x => A.vol * n x / gc x^2
  have hSval (x : Cell) : S x = ∫ k : BZ, densityFibre (B.E k.val) β 0 x / gc x^2 := by
    have h1 : A.vol * n x = ∫ k : BZ, densityFibre (B.E k.val) β 0 x := by
      rw [← hrn x, hrval x]
      field_simp
    rw [integral_div, ← h1]
  have hSlip (c : Fin 3) (t : ℝ) (x : Cell) : |S (physStep A c t + x) - S x| ≤ Λ * |t| := by
    set y := physStep A c t + x
    have hdiff : S y - S x = ∫ k : BZ, (densityFibre (B.E k.val) β 0 y / gc y^2 -
        densityFibre (B.E k.val) β 0 x / gc x^2) := by
      rw [hSval, hSval, integral_sub ((hevint y).div_const _) ((hevint x).div_const _)]
    rw [hdiff]
    refine (abs_integral_le_integral_abs).trans ?_
    have hmaj : ∀ q : BZ, |densityFibre (B.E q.val) β 0 y / gc y^2 -
        densityFibre (B.E q.val) β 0 x / gc x^2| ≤
        (2 * Γ^2 * (1 + Aε)^(2*k)) * G q.val * |t| := by
      intro κ
      obtain ⟨hsum,hle⟩ := hGs κ.val κ.property
      set E := B.E κ.val
      let χ := fun j x => (continuousOrbital E j x) / (gc x : ℂ)
      have hsy : HasSum (fun j => fd β 0 (E.ε j) * ‖χ j y‖^2)
          (densityFibre E β 0 y / gc y^2) := by
        have h := (hpt κ y).div_const (gc y^2)
        convert h using 1
        funext j
        simp only [χ, norm_div, Complex.norm_real, Real.norm_of_nonneg (hgcpos y).le]
        ring
      have hsx : HasSum (fun j => fd β 0 (E.ε j) * ‖χ j x‖^2)
          (densityFibre E β 0 x / gc x^2) := by
        have h := (hpt κ x).div_const (gc x^2)
        convert h using 1
        funext j
        simp only [χ, norm_div, Complex.norm_real, Real.norm_of_nonneg (hgcpos x).le]
        ring
      have hterm (j : ℕ) : |fd β 0 (E.ε j) * ‖χ j y‖^2 - fd β 0 (E.ε j) * ‖χ j x‖^2| ≤
          (2 * Γ^2 * (1 + Aε)^(2*k)) * |t| * (fd β 0 (E.ε j) * (1 + |E.ε j|)^(2*k)) := by
        have hf := (fd_pos β 0 (E.ε j)).le
        set τ := 1 + (E.ε j - (B.E 0).ε i)
        have hτ : 0 ≤ τ := by
          have h := hdiam κ.val κ.property j
          simp only [τ]
          linarith only [h]
        have hy' := (hq κ j).1 y
        have hx' := (hq κ j).1 x
        have hxy := (hq κ j).2 c t x
        have hsq : |‖χ j y‖^2 - ‖χ j x‖^2| ≤ 2 * (Γ * τ^k) * (Γ * τ^k * |t|) := by
          rw [sq_sub_sq, abs_mul]
          have h1 : |‖χ j y‖ - ‖χ j x‖| ≤ Γ * τ^k * |t| :=
            (abs_norm_sub_norm_le _ _).trans hxy
          have h2 : |‖χ j y‖ + ‖χ j x‖| ≤ 2 * (Γ * τ^k) := by
            rw [abs_of_nonneg (by positivity)]
            linarith only [hy', hx']
          exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        have hgp : τ^(2*k) ≤ (1 + Aε)^(2*k) * (1 + |E.ε j|)^(2*k) :=
          Ground.gap_pow_le' hAε hε₀ (hdiam κ.val κ.property j) (2*k)
        rw [← mul_sub, abs_mul, abs_of_nonneg hf]
        calc fd β 0 (E.ε j) * |‖χ j y‖^2 - ‖χ j x‖^2|
            ≤ fd β 0 (E.ε j) * (2 * (Γ * τ^k) * (Γ * τ^k * |t|)) :=
              mul_le_mul_of_nonneg_left hsq hf
          _ = (2 * Γ^2 * |t|) * (fd β 0 (E.ε j) * τ^(2*k)) := by ring
          _ ≤ (2 * Γ^2 * |t|) *
                (fd β 0 (E.ε j) * ((1 + Aε)^(2*k) * (1 + |E.ε j|)^(2*k))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgp hf) (by positivity)
          _ = _ := by ring
      have hsd := hsy.sub hsx
      have hbd := hsum.hasSum.mul_left ((2 * Γ^2 * (1 + Aε)^(2*k)) * |t|)
      rw [← hsd.tsum_eq]
      have htb := tsum_of_norm_bounded hbd fun j => by rw [Real.norm_eq_abs]; exact hterm j
      rw [Real.norm_eq_abs] at htb
      refine htb.trans ?_
      calc (2 * Γ^2 * (1 + Aε)^(2*k)) * |t| * ∑' j, fd β 0 (E.ε j) * (1 + |E.ε j|)^(2*k)
          ≤ (2 * Γ^2 * (1 + Aε)^(2*k)) * |t| * G κ.val :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    calc (∫ q : BZ, |densityFibre (B.E q.val) β 0 y / gc y^2 -
          densityFibre (B.E q.val) β 0 x / gc x^2|)
        ≤ ∫ q : BZ, (2 * Γ^2 * (1 + Aε)^(2*k)) * G q.val * |t| := by
          refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ?_ (.of_forall hmaj)
          exact (hGsub.const_mul _).mul_const _
      _ = (2 * Γ^2 * (1 + Aε)^(2*k)) * (∫ q : BZ, G q.val) * |t| := by
          rw [integral_mul_const, integral_const_mul]
      _ ≤ (2 * Γ^2 * (1 + Aε)^(2*k)) * C₁ * |t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGint (by positivity))
            (abs_nonneg _)
      _ = Λ * |t| := by rw [hΛ]
  -- `S` is in `H¹`, bounded, bounded below, with bounded gradient
  have hfloor : ∀ᵐ x ∂μcell, Real.sqrt d ≤ g x := by
    filter_upwards [hbox] with x hx
    rw [← Real.sqrt_sq (hpos x)]
    exact Real.sqrt_le_sqrt hx.1
  have hceil : ∀ᵐ x ∂μcell, g x ≤ Real.sqrt b :=
    hbox.mono fun x hx => Real.le_sqrt_of_sq_le hx.2
  have hnH : MemH1 (fun x => (n x : ℂ)) := memH1_of_isLaplacian_L2 A lap hn2 hg₀
  have hnB : MemLp (fun x => (n x : ℂ)) ∞ μcell :=
    memLp_top_of_bound hnH.1.aestronglyMeasurable M (.of_forall fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hm.le.trans (box x).1)]; exact (box x).2)
  have hinvH : MemH1 (fun x => (g x : ℂ)⁻¹) := memH1_inv_of_floor hg hsd hfloor
  have hinvB : MemLp (fun x => (g x : ℂ)⁻¹) ∞ μcell := memLp_top_inv_of_floor hg hsd hfloor
  have hinv2H : MemH1 (fun x => (g x : ℂ)⁻¹ * (g x : ℂ)⁻¹) := memH1_mul hinvH hinvH hinvB hinvB
  have hinv2B : MemLp (fun x => (g x : ℂ)⁻¹ * (g x : ℂ)⁻¹) ∞ μcell :=
    hinvB.fun_mul (r := ∞) hinvB
  have hprod : MemH1 (fun x => (n x : ℂ) * ((g x : ℂ)⁻¹ * (g x : ℂ)⁻¹)) :=
    memH1_mul hnH hinv2H hnB hinv2B
  have hS : MemH1 (fun x => (S x : ℂ)) := by
    refine GridMinimizer.memH1_congr_ae ?_ (memH1_smul hprod (A.vol : ℂ))
    filter_upwards [hgcg] with x hx
    have hgx : (g x : ℂ) ≠ 0 := by
      rw [← hx]; exact ofReal_ne_zero.mpr (hgcpos x).ne'
    simp only [S, Pi.smul_apply, smul_eq_mul, hx]
    push_cast
    field_simp
  have hSle (x : Cell) : S x ≤ A.vol * M / d :=
    div_le_div₀ (mul_nonneg hvol.le hM.le) (mul_le_mul_of_nonneg_left (box x).2 hvol.le) hd
      (hboxc x).1
  have hSge (x : Cell) : s₀ ≤ S x :=
    div_le_div₀ (mul_nonneg hvol.le (hm.le.trans (box x).1))
      (mul_le_mul_of_nonneg_left (box x).1 hvol.le) (hd.trans_le (hboxc x).1) (hboxc x).2
  have hSB : MemLp (fun x => (S x : ℂ)) ∞ μcell :=
    memLp_top_of_bound hS.1.aestronglyMeasurable (A.vol * M / d) (.of_forall fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hs₀.le.trans (hSge x))]; exact hSle x)
  have hdS (c : Fin 3) : ∀ᵐ x ∂μcell, ‖covGrad A 0 hS c x‖ ≤ Λ :=
    gradient_le_of_translation A hS c fun t => .of_forall fun x => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hSlip c t x
  have hid : ∀ᵐ x ∂μcell, g x^2 * S x = A.vol * n x := by
    filter_upwards [hgcg] with x hx
    have hgx : g x ≠ 0 := by rw [← hx]; exact (hgcpos x).ne'
    simp only [S, hx]
    field_simp
  obtain ⟨hmem, hnorm⟩ := g6 A g S n g₀ hg hS hSB lap hn2 hg₀ (Real.sqrt d) s₀ (Real.sqrt b) Λ
    hsd hs₀ hfloor hceil (.of_forall hSge) hdS hid a
  rw [← ofReal_lpNorm hmem]
  exact ENNReal.ofReal_le_ofReal hnorm

end ThermalCrystals.Ground
