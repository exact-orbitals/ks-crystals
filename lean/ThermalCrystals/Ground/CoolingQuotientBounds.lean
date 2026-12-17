import ThermalCrystals.Ground.CoolingOrbitalBounds
import ThermalCrystals.InteriorOrbitalBound
import ThermalCrystals.ContinuumTargetExactGround

/-!
# Polynomial orbital bounds from the ground box and quotient gradients

For every band write `χ = φ/g`: each orbital is the bottom
orbital `g` times the quotient `χ`, which solves the weighted equation
`-div(g² ∇χ) = 2λ g² χ` with `λ = ε - ε₀`.

* `CoolingGroundBounds A n`: beyond some inverse temperature, every exact zero-gauge
  representation of `n` has a positive weak bottom eigenfunction `g` at `κ = 0` with a
  two-sided box `d ≤ g² ≤ b`, an L⁶ bound `W` on `∇g`, and polynomial essential bounds
  `P (1 + λ)^k` on the covariant gradients of all its quotients `φ/g`. The constants do not
  depend on β, on the potential, on the zone point or on the band.
* `coolingOrbitalBounds_of_ground_bounds`: `CoolingGroundBounds A n` implies
  `CoolingOrbitalBounds A n`. The quotient sup bound is the proved weighted Moser bound
  `Interior.orbital_bound` (fifth power of `1 + λ`); the gradient bound is the product rule
  `∇φ = g ∇χ + χ ∇g`.
-/

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Ground
open ContinuumTarget ForwardRegularity ThermalCrystals.Quotient

local notation "V" => Lp ℝ 2 μcell

private local instance : IsProbabilityMeasure μcell := by unfold μcell; infer_instance

/-- Cooling-uniform ground box, ground gradient and quotient-gradient bounds. -/
def CoolingGroundBounds (A : Lattice) (n : Cell → ℝ) : Prop :=
  ∃ β₀ > (0:ℝ), ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ W ≥ (0:ℝ), ∃ P ≥ (0:ℝ), ∃ k : ℕ,
    ∀ {β : ℝ}, β₀ ≤ β → ∀ (v : V) (B : BlochFDRep A β 0 v n),
    ∃ (i₀ : ℕ) (g : Cell → ℝ) (hg : MemH1 (fun x => (g x : ℂ))),
      IsWeakEigen A v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i₀) ∧
      (∀ κ ∈ BZ, ∀ i, (B.E 0).ε i₀ ≤ (B.E κ).ε i) ∧ (∀ x, 0 ≤ g x) ∧
      (∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) ∧
      (∀ a, eLpNorm (covGrad A 0 hg a : Cell → ℂ) 6 μcell ≤ ENNReal.ofReal W) ∧
      ∀ κ ∈ BZ, ∀ i, ∀ χ : Cell → ℂ, χ =ᵐ[μcell] (fun x => (B.E κ).φ i x / (g x : ℂ)) →
        ∀ hχ : MemH1 χ, ∀ a, ∀ᵐ x ∂μcell,
          ‖covGrad A κ hχ a x‖ ≤ P * (1 + ((B.E κ).ε i - (B.E 0).ε i₀))^k

private theorem gap_pow_le {A ε ε₀ : ℝ} (hA : 0 ≤ A) (h₀ : -A ≤ ε₀) (hg : ε₀ ≤ ε) {j K : ℕ}
    (hj : j ≤ K) : (1 + (ε - ε₀))^j ≤ (1 + A)^K * (1 + |ε|)^K := by
  have h1 : 1 ≤ 1 + (ε - ε₀) := by linarith
  have h2 : 1 + (ε - ε₀) ≤ (1 + A) * (1 + |ε|) := by
    nlinarith [le_abs_self ε, abs_nonneg ε]
  calc (1 + (ε - ε₀))^j ≤ (1 + (ε - ε₀))^K := pow_le_pow_right₀ h1 hj
    _ ≤ ((1 + A) * (1 + |ε|))^K := pow_le_pow_left₀ (by linarith) h2 K
    _ = (1 + A)^K * (1 + |ε|)^K := mul_pow _ _ _

/-- **Orbital bounds from the ground box and quotient gradients.** -/
theorem coolingOrbitalBounds_of_ground_bounds (A : Lattice) {n : Cell → ℝ}
    (hn : Continuous n) {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) {g₀ : Cell → ℝ}
    (lap : IsLaplacian A n g₀) (hg₀ : MemLp g₀ 2 μcell) (hgb : CoolingGroundBounds A n) :
    CoolingOrbitalBounds A n := by
  obtain ⟨β₀,hβ₀,d,hd,b,hb,W,hW,P,hP,k,H⟩ := hgb
  obtain ⟨x₀,-,hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hn.continuousOn
  have box (x : Cell) : m ≤ n x ∧ n x ≤ n x₀ := ⟨floor x, hx₀ (mem_univ x)⟩
  have hK : eLpNorm g₀ 2 μcell ≤ ENNReal.ofReal (eLpNorm g₀ 2 μcell).toReal := by
    rw [ENNReal.ofReal_toReal hg₀.ne]
  obtain ⟨Aε,hAε,_,_,gamma⟩ := uniform_exact_gamma_floor A (M := n x₀)
    (K := (eLpNorm g₀ 2 μcell).toReal) hβ₀ hm
  let Cob := Interior.orbitalBoundConst A d b
  have hCob : 0 ≤ Cob := by
    change 0 ≤ 2*(2048*(1+b^(8/9:ℝ)*Nearby.gradientSobolevConst A/d))^9
    have := Nearby.gradientSobolevConst_pos A
    positivity
  let U := Real.sqrt b
  let Kx := max k 5
  let P' := (U*Cob + U*P + Cob*W) * (1 + Aε)^Kx
  have hP' : 0 ≤ P' := by positivity
  refine ⟨β₀,hβ₀,P',hP',Kx,fun {β} hβ v B κ hκ i => ?_⟩
  obtain ⟨i₀,g,hg,heig,hdiam,hpos,hbox,hgrad,hqgrad⟩ := H hβ v B
  -- the bottom energy is bounded below
  obtain ⟨i₁,_,hlo,_,_,_,_,hdiam₁,_⟩ := gamma hβ v lap box hK B
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
  have hε₀ : -Aε ≤ (B.E 0).ε i₀ := by
    have := hdiam₁ 0 h0 i₀
    have := hdiam 0 h0 i₁
    linarith [(abs_le.mp hlo).1]
  let E := B.E κ
  let ε := E.ε i
  let gap := ε - (B.E 0).ε i₀
  have hgap : 0 ≤ gap := sub_nonneg.mpr (hdiam κ hκ i)
  -- elementary facts on g
  have hfloor : ∀ᵐ x ∂μcell, Real.sqrt d ≤ g x :=
    hbox.mono fun x hx => Real.sqrt_le_iff.mpr ⟨hpos x, hx.1⟩
  have hceil : ∀ᵐ x ∂μcell, g x ≤ U :=
    hbox.mono fun x hx => Real.le_sqrt_of_sq_le hx.2
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell := by
    refine memLp_top_of_bound hg.1.aestronglyMeasurable U ?_
    filter_upwards [hceil] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (hpos x)]; exact hx
  have hg2 : MemLp (fun x => g x^2) ∞ μcell := by
    refine memLp_top_of_bound ?_ b ?_
    · exact (Complex.continuous_re.comp_aestronglyMeasurable hg.1.aestronglyMeasurable).pow 2
        |>.congr (.of_forall fun x => by simp)
    · filter_upwards [hbox] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx.2
  -- the orbital is bounded
  obtain ⟨Cv,_,hCv⟩ := eigenbasis_uniform_bound A (Lp.memLp v)
  have hφB : MemLp (E.φ i) ∞ μcell :=
    memLp_top_of_bound (E.memL2 i).aestronglyMeasurable _ (hCv ⟨κ,hκ⟩ E i)
  -- the quotient and its weighted equation
  let χ := fun x => E.φ i x / (g x : ℂ)
  obtain ⟨hχ,heq⟩ := weak_quotient_equation heig (E.eigen i) hgB hφB hsd hfloor
  have hinv := memLp_top_inv_of_floor hg hsd hfloor
  have hχB : MemLp χ ∞ μcell := by
    simpa only [χ,div_eq_mul_inv] using hφB.fun_mul (r := ∞) hinv
  have hunit : (∫ x, g x^2*‖χ x‖^2 ∂μcell) = 1 := by
    apply Eq.trans _ (Uniqueness.eigenbasis_integral_norm_sq E i)
    apply integral_congr_ae
    filter_upwards [hfloor] with x hx
    have hne := (hsd.trans_le hx).ne'
    simp only [χ,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]
    field_simp [hne]
  have hχsup := Interior.orbital_bound A κ hd hb hg2 hbox hχ hχB hgap hunit.le heq
  have hpow5 : (1 + gap)^5 ≤ (1 + Aε)^Kx * (1 + |ε|)^Kx :=
    gap_pow_le hAε hε₀ (hdiam κ hκ i) (le_max_right _ _)
  have hpowk : (1 + gap)^k ≤ (1 + Aε)^Kx * (1 + |ε|)^Kx :=
    gap_pow_le hAε hε₀ (hdiam κ hκ i) (le_max_left _ _)
  have hR : 0 ≤ (1 + Aε)^Kx * (1 + |ε|)^Kx := by positivity
  set R := (1 + Aε)^Kx * (1 + |ε|)^Kx with hRdef
  have hP'R : P' * (1 + |ε|)^Kx = (U*Cob + U*P + Cob*W) * R := by
    simp only [P', hRdef]; ring
  constructor
  · -- sup bound
    filter_upwards [hχsup, hceil, hfloor] with x hx hc hf
    have hne : (g x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hsd.trans_le hf).ne'
    have hφx : E.φ i x = (g x : ℂ) * χ x := by simp only [χ]; field_simp [hne]
    change ‖E.φ i x‖ ≤ P' * (1 + |ε|)^Kx
    rw [hφx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos x), hP'R]
    calc g x * ‖χ x‖ ≤ U * (Cob * (1 + gap)^5) :=
          mul_le_mul hc hx (norm_nonneg _) hU
      _ ≤ U * (Cob * R) := by gcongr
      _ ≤ (U*Cob + U*P + Cob*W) * R := by nlinarith [mul_nonneg hU hP, mul_nonneg hCob hW]
  · -- gradient bound
    intro a
    have hp := covGrad_div_of_floor A κ (E.eigen i).1.1 hφB hg hsd hfloor a
    have hq := hqgrad κ hκ i χ (by rfl) (memH1_div_of_floor (E.eigen i).1.1 hφB hg hsd hfloor) a
    let D := (covGrad A 0 hg a : Cell → ℂ)
    have hDm : MemLp D 6 μcell := (hgrad a).trans_lt ENNReal.ofReal_lt_top
    have hmaj : ∀ᵐ x ∂μcell, ‖(covGrad A κ (E.eigen i).1.1 a : Cell → ℂ) x‖ ≤
        U * (P * R) + Cob * R * ‖D x‖ := by
      filter_upwards [hp, hq, hχsup, hceil, hfloor] with x hx hqx hsx hc hf
      have hne : (g x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hsd.trans_le hf).ne'
      have hid : (covGrad A κ (E.eigen i).1.1 a : Cell → ℂ) x =
          (g x : ℂ) * covGrad A κ (memH1_div_of_floor (E.eigen i).1.1 hφB hg hsd hfloor) a x +
            χ x * D x := by
        rw [hx]; simp only [χ, D]; field_simp [hne]; ring
      rw [hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos x)]
        exact mul_le_mul hc (hqx.trans (by gcongr)) (norm_nonneg _) hU
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hsx.trans (by gcongr)) (norm_nonneg _)
    have hmeas := Lp.aestronglyMeasurable (covGrad A κ (E.eigen i).1.1 a)
    refine (eLpNorm_mono_ae_real hmeas hmaj).trans ?_
    have hadd := eLpNorm_add_le (f := fun _ : Cell => U * (P * R))
      (g := fun x => Cob * R * ‖D x‖) (p := 6) (μ := μcell) (by norm_num)
    refine hadd.trans ?_
    have hc1 : eLpNorm (fun _ : Cell => U * (P * R)) 6 μcell ≤ ENNReal.ofReal (U * (P * R)) := by
      refine (eLpNorm_le_of_ae_bound (aestronglyMeasurable_const) (.of_forall fun _ =>
        le_of_eq (Real.norm_of_nonneg (by positivity)))).trans ?_
      simp
    have hc2 : eLpNorm (fun x => Cob * R * ‖D x‖) 6 μcell ≤ ENNReal.ofReal (Cob * R * W) := by
      have h1 : eLpNorm (fun x => Cob * R * ‖D x‖) 6 μcell =
          ‖Cob * R‖ₑ * eLpNorm (fun x => ‖D x‖) 6 μcell :=
        eLpNorm_const_smul (Cob * R) (fun x => ‖D x‖) 6 μcell
      rw [h1, Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_mul' hW]
      exact mul_le_mul' le_rfl ((eLpNorm_mono hDm.aestronglyMeasurable.norm
        fun x => (norm_norm (D x)).le).trans (hgrad a))
    refine (add_le_add hc1 hc2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hP'R]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hU hCob, mul_nonneg hR hU]

end ThermalCrystals.Ground
