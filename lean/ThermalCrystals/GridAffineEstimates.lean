import ThermalCrystals.GridPotentialComparison

/-! Uniform estimates from testing each faithful affine perturbation at the
same represented potential. The Gibbs comparison itself is proved fibrewise. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- A fixed witness may test an arbitrary faithful grid state when its
absolute potential energy is finite. The concrete FD verification is separate. -/
def GridGibbsComparison {L : Lattice} {G : ℕ} (hG : 0 < G) {β : ℝ} (hβ : 0 < β)
    (v ρ : Cell → ℝ) (γ : GridStates L G) : Prop :=
  ∀ σ : Cell → ℝ, ∀ η : GridStates L G, HasGridDensity hG η σ →
    (∀ j, Function.Injective (η j).matrix.operator) →
    (∃ U : ℝ, ∀ᵐ x ∂μcell, σ x ≤ U) →
    gridObjective hG β hβ γ + L.vol * (∫ x, v x * ρ x ∂μcell) ≤
      gridObjective hG β hβ η + L.vol * (∫ x, v x * σ x ∂μcell)

/-- Mesh-independent bound from any one affine perturbation t(ρ+b).
All constants are selected before ρ, the inverse potential, and its grid. -/
theorem affine_gibbs_estimate (L : Lattice) {β t b m M K p : ℝ} (hβ : 0 < β)
    (ht : 0 < t) (hm : 0 < m+b) (hp : 1 < p) :
    ∃ A ≥ (0 : ℝ), ∀ ρ g : Cell → ℝ, IsLaplacian L ρ g →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∀ {G}, ∀ hG : 0 < G, ∀ (v : Cell → ℝ) (γ : GridStates L G),
      Integrable v μcell → Integrable (fun x => v x * ρ x) μcell →
      GridGibbsComparison hG hβ v ρ γ →
      (1/2 : ℝ)*gridKinetic hG γ ≤ A +
        (t-1)*(L.vol * (∫ x, v x * ρ x ∂μcell)) + (t*b)*(L.vol*(∫ x, v x ∂μcell)) := by
  obtain ⟨B,hB,htest⟩ := affine_target_grid_trial L (M := M) (K := K) ht hm hp
  obtain ⟨D,hD⟩ := gridObjective_coercive L hβ
  refine ⟨B+|D|, by positivity, ?_⟩
  intro ρ g hlap hρ hK G hG v γ hv hpair hcomp
  obtain ⟨η,hd,hi,hη⟩ := htest ρ g hlap hρ hK G hG
  have hc := hcomp _ η hd hi ⟨t*(M+b), Eventually.of_forall fun x =>
    mul_le_mul_of_nonneg_left (add_le_add_left (hρ x).2 b) ht.le⟩
  have he : (∫ x, v x * (t*(ρ x+b)) ∂μcell) =
      t*(∫ x, v x*ρ x ∂μcell) + (t*b)*(∫ x, v x ∂μcell) := by
    calc
      _ = ∫ x, t*(v x*ρ x)+(t*b)*v x ∂μcell := integral_congr_ae (Eventually.of_forall fun x => by ring)
      _ = _ := by rw [integral_add (hpair.const_mul t) (hv.const_mul (t*b)),integral_const_mul,integral_const_mul]
  rw [he] at hc
  nlinarith only [hc,hD G hG γ,hη β hβ,le_abs_self D]

/-- The original density and its four independent perturbations control
kinetic energy, the signed physical pairing, and the constant mode of v.
There is a single bound throughout the target class, before any spectral gap
or normalization of the potential has been obtained. -/
theorem uniform_gibbs_kinetic_and_means (L : Lattice) {β m M K p : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hp : 1 < p) :
    ∃ C ≥ (0 : ℝ), ∀ ρ g : Cell → ℝ, IsLaplacian L ρ g →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∀ {G}, ∀ hG : 0 < G, ∀ (v : Cell → ℝ) (γ : GridStates L G),
      Integrable v μcell → Integrable (fun x => v x * ρ x) μcell →
      GridGibbsComparison hG hβ v ρ γ →
      gridKinetic hG γ ≤ C ∧ |L.vol*(∫ x, v x*ρ x ∂μcell)| ≤ C ∧ |∫ x, v x ∂μcell| ≤ C := by
  have hem : 0 < m+(0:ℝ) := by simpa
  obtain ⟨A,hA,T⟩ := affine_gibbs_estimate L (M := M) (K := K) hβ (t := 1) zero_lt_one hem hp
  obtain ⟨B,hB,P⟩ := affine_gibbs_estimate L (M := M) (K := K) hβ (t := 1/2) (by norm_num) hem hp
  obtain ⟨D,hD,Q⟩ := affine_gibbs_estimate L (M := M) (K := K) hβ (t := 3/2) (by norm_num) hem hp
  obtain ⟨E,hE,U⟩ := affine_gibbs_estimate L (M := M) (K := K) hβ (t := 1) zero_lt_one
    (m := m) (b := -(m/2)) (by linarith) hp
  obtain ⟨F,hF,W⟩ := affine_gibbs_estimate L (M := M) (K := K) hβ (t := 1) zero_lt_one
    (m := m) (b := m/2) (by linarith) hp
  have hvpos := vol_pos L
  let C := 2*(A+B+D)+(E+F)/(m/2*L.vol)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ρ g hlap hρ hK G hG v γ hv hpair hγ
  have t := T ρ g hlap hρ hK hG v γ hv hpair hγ
  have p₁ := P ρ g hlap hρ hK hG v γ hv hpair hγ
  have p₂ := Q ρ g hlap hρ hK hG v γ hv hpair hγ
  have p₃ := U ρ g hlap hρ hK hG v γ hv hpair hγ
  have p₄ := W ρ g hlap hρ hK hG v γ hv hpair hγ
  have hn := gridKinetic_nonneg hG γ
  have hz : 0 ≤ (E+F)/(m/2*L.vol) := by positivity
  have hw : 0 < m/2*L.vol := by positivity
  have hu : (∫ x, v x ∂μcell) ≤ (E+F)/(m/2*L.vol) := by
    apply (le_div_iff₀ hw).2; nlinarith only [p₃,hn,hF]
  have hd : -(∫ x, v x ∂μcell) ≤ (E+F)/(m/2*L.vol) := by
    apply (le_div_iff₀ hw).2; nlinarith only [p₄,hn,hE]
  dsimp only [C]
  exact ⟨by linarith [t],abs_le.mpr ⟨by linarith [p₂],by linarith [p₁]⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

end ThermalCrystals.GridMinimizer
