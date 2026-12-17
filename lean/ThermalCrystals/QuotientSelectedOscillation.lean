import ThermalCrystals.QuotientBallOscillation
import ThermalCrystals.QuotientOscillationHolderGrid

/-! Scale-uniform oscillation reduction on the selected Γ-ground quotients. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient QuotientThermal GridMinimizer QuotientRegularity

theorem forcing_mono {f : Phys → ℝ} {R θ q F F' : ℝ}
    (h : BallOscillationReduction f R θ q F) (hF : F ≤ F') :
    BallOscillationReduction f R θ q F' := by
  intro c r hr hR l w hw hi
  obtain ⟨l',hh⟩ := h c r hr hR l w hw hi
  refine ⟨l',?_⟩
  filter_upwards [hh] with x hx
  intro hb
  exact ⟨(hx hb).1,by linarith only [(hx hb).2,mul_le_mul_of_nonneg_right hF (sq_nonneg (r/R))]⟩

/-- The contraction and the forcing prefactor are fixed before the inverse and
mesh. The energy radius cancels one full spectral gap on the physical ball. -/
theorem selected_grid_oscillation (L : Lattice) {β m M K p : ℝ} {P : (Cell → ℝ) → Prop}
    (hbox : SelectedGroundBox L β m M K p P) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ q ∈ Set.Ioo (0:ℝ) 1, ∃ F ≥ (0:ℝ),
    ∀ ρ lap : Cell → ℝ, IsLaplacian L ρ lap → (∀ x, m ≤ ρ x ∧ ρ x ≤ M) →
    eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K → ∀ {G}, 0 < G →
    ∀ v, P v → ∀ R : GridFDRep L β 0 v ρ G, ∃ i₀ g,
      IsCanonicalGridGround R i₀ g ∧ (∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) ∧
      ∀ j n, GaugedOscillation L (gridPoint G j) (gridQuotient R g j n)
        (energy R j n-(R.E 0).ε i₀) (1/4) q F := by
  obtain ⟨d,hd,b,hb,H⟩ := selected_ball_level_energy L hbox
  obtain ⟨q,hq,hq1,hred⟩ := oscillation_of_signed_levels hd hb.le
  let C := orbitalBoundConst L d b
  let F := 2*b*C/d*(chartRadius L)^2
  have hCs : 0 ≤ C := by
    have := Nearby.gradientSobolevConst_pos L
    dsimp [C,orbitalBoundConst]; positivity
  refine ⟨d,hd,b,hb,q,⟨hq,hq1⟩,F,by dsimp [F]; positivity,?_⟩
  intro ρ lap hΔ hρ hK G hG v hv R
  obtain ⟨i₀,g,hg,hgb,Hg⟩ := H ρ lap hΔ hρ hK hG v hv R
  refine ⟨i₀,g,hg,hgb,?_⟩
  intro j n
  let κ := gridPoint G j
  let e := energy R j n-(R.E 0).ε i₀
  let A := C*(1+e)^5
  let Kf := 2*e*b*A
  let χ := gridQuotient R g j n
  have hχeq : χ = (fun t => (R.E κ).φ n t/(g t:ℂ)) := rfl
  let phase := gaugePhase (L.momentum κ 0)
  let U := fun x => phase x*L.lift χ x
  let r := 2*energyRadius L e
  have hgap : 0 ≤ e := sub_nonneg.mpr (hg.2.2.2.2.2 j n)
  have hr := (energyRadius_bounds L e).1
  have hAf : 0 ≤ A := by dsimp [A]; positivity
  have hk : 0 ≤ Kf := by dsimp [Kf]; positivity
  have hf : (Kf/d)*(r/2)^2 ≤ F*(1+|e|)^5 := by
    have hrad := (energyRadius_bounds L e).2.2
    rw [abs_of_nonneg hgap] at hrad ⊢
    have hs : (energyRadius L e)^2*e ≤ (chartRadius L)^2 := by nlinarith only [hrad,sq_nonneg (energyRadius L e)]
    dsimp [F,Kf,r,A]
    rw [show 2*energyRadius L e/2 = energyRadius L e by ring]
    calc _ = (2*b*C/d*(1+e)^5)*((energyRadius L e)^2*e) := by ring
         _ ≤ (2*b*C/d*(1+e)^5)*(chartRadius L)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
         _ = _ := by ring
  have hh (T : ℂ →L[ℝ] ℝ) (hT : ‖T‖=1) :
      BallOscillationReduction (fun x => T (U x)) r (1/4) q (F*(1+|e|)^5) := by
    apply forcing_mono _ hf
    apply hred (by dsimp [r]; positivity) hk
    · intro c
      obtain ⟨hχ,HT⟩ := Hg j n c
      have h := HT T
      refine ⟨_,h.1,?_⟩
      simpa only [r,e,U,phase,hχeq,κ,Kf,A,C,energy,hT,mul_one] using h.2
    · intro c
      obtain ⟨hχ,HT⟩ := Hg j n c
      have h := HT (-T)
      change ∃ D, (∀ i, HasWeakPartialOn (fun x => (-T) (U x)) (D i) (ball c r) i) ∧ BallLevelEnergy c r (fun x => (-T) (U x)) D d b Kf
      refine ⟨_,h.1,?_⟩
      simpa only [r,e,U,phase,hχeq,κ,Kf,A,C,energy,Pi.neg_apply,neg_apply,norm_neg,hT,mul_one] using h.2
  exact ⟨hh Complex.reCLM Complex.reCLM_norm,hh Complex.imCLM Complex.imCLM_norm⟩

end ThermalCrystals.Interior
