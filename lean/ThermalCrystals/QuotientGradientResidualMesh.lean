import ThermalCrystals.QuotientGradientResidualCampanato
import ThermalCrystals.QuotientSelectedCoefficient
import ThermalCrystals.InteriorPhysicalOrbitalH2

/-! At p=2 the uniform residual of one represented density uses the local
gradient estimate on the physical quotients of the very same ground. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient QuotientThermal QuotientRegularity GridMinimizer

theorem uniform_residual_of_campanato_of_continuous (L : Lattice) (hgrad : CanonicalCampanatoGradient L)
    {β m M K : ℝ} (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (_R : GridFDRep L β 0 v ρ G),
      0 < G → MemLp v 2 μcell → Continuous ρ → IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      MemLp (fun x => v x-lap x/(4*ρ x)) 3 μcell ∧
        eLpNorm (fun x => v x-lap x/(4*ρ x)) 3 μcell ≤ C := by
  obtain ⟨d,hd,b,hb,_,_,_,_,α,ha,ha4,H,hH,B,hB,Q,hQ,Hsel⟩ :=
    l2_selected_holder_coefficient_of_continuous L (M := M) (K := K) hβ hm
  obtain ⟨A,hA,k,hcamp⟩ := hgrad d b α H hd hb ha ha4 hH
  let A' := max A (orbitalBoundConst L d b)
  let k' := max k 5
  have hA' : 0 ≤ A' := hA.trans (le_max_left _ _)
  obtain ⟨C,hC,Hres⟩ := uniform_residual_of_quotient_gradients L (K := K)
    hβ hB hQ hA' hm hM (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr hb) k'
  refine ⟨C,hC,?_⟩
  intro v ρ lap G R hG hv hsm hΔ hρ hK
  obtain ⟨i₀,g,hg,hbox,he,hsum,hocc,_,χ,hr,_,_,heq,hh⟩ := Hsel R hG hv hsm hΔ hρ hK
  have hfloor j n := (abs_le.mp he).1.trans (hg.2.2.2.2.2 j n)
  have hub : ∀ᵐ z ∂μcell, ρ z ≤ M := .of_forall fun z => (hρ z).2
  have hg' := hbox.mono fun z hz =>
    And.intro (Real.sqrt_le_iff.mpr ⟨hg.2.1 z,hz.1⟩) (Real.le_sqrt_of_sq_le hz.2)
  let hχ (j : Fin 3 → Fin G) (n : ℕ) : MemH1 (χ j n) := GridMinimizer.memH1_congr_ae (hr j n).symm
    (memH1_div_of_floor ((R.E (gridPoint G j)).eigen n).1.1 (grid_orbital_memLp_top R hG hub j n)
      hg.2.2.2.1.1.1 (Real.sqrt_pos.mpr hd) (hg'.mono fun _ h => h.1))
  have lift_power {t : ℝ} (hl : 1 ≤ t) : ∀ {a : ℝ} {n : ℕ}, a ≤ A' → n ≤ k' → a*t^n ≤ A'*t^k' := by
    intro a n hle hn
    exact mul_le_mul hle (pow_le_pow_right₀ hl hn) (pow_nonneg (zero_le_one.trans hl) _) hA'
  apply Hres R hg.2.2.2.1.1.1 hG (hv.integrable (by norm_num)) hΔ (.of_forall hρ)
    hK hg' he hfloor hsum hocc χ hr hχ
  · intro j n
    have ht : 1 ≤ 1+|energy R j n-(R.E 0).ε i₀| := by linarith [abs_nonneg (energy R j n-(R.E 0).ε i₀)]
    filter_upwards [hr j n,canonical_orbital_bound R hG hub hg hd hb hbox j n] with x hx hsup
    rw [hx]
    have hgap := sub_nonneg.mpr (hg.2.2.2.2.2 j n)
    change ‖gridQuotient R g j n x‖ ≤ orbitalBoundConst L d b*(1+(energy R j n-(R.E 0).ε i₀))^5 at hsup
    rw [← abs_of_nonneg hgap] at hsup
    exact hsup.trans (lift_power ht (le_max_right _ _) (le_max_right _ _))
  · intro j n i c
    have ht : 1 ≤ 1+|energy R j n-(R.E 0).ε i₀| := by linarith [abs_nonneg (energy R j n-(R.E 0).ε i₀)]
    apply (hcamp R hG hub hg hbox heq hh j n (hr j n) (hχ j n) i c).mono
    exact fun x hx => hx.trans (lift_power ht (le_max_left _ _) (le_max_left _ _))

theorem uniform_residual_of_campanato (L : Lattice) (hgrad : CanonicalCampanatoGradient L)
    {β m M K : ℝ} (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (_R : GridFDRep L β 0 v ρ G),
      0 < G → MemLp v 2 μcell → IsSmoothCell ρ → IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      MemLp (fun x => v x-lap x/(4*ρ x)) 3 μcell ∧
        eLpNorm (fun x => v x-lap x/(4*ρ x)) 3 μcell ≤ C := by
  obtain ⟨C,hC,H⟩ := uniform_residual_of_campanato_of_continuous L (K:=K) hgrad hβ hm hM
  exact ⟨C,hC,fun {v ρ lap G} R hG hv hs => H R hG hv (continuous_of_isSmoothCell hs)⟩

end ThermalCrystals.Interior
