import ThermalCrystals.QuotientGradientResidual
import ThermalCrystals.QuotientGradientDataGrid
import ThermalCrystals.QuotientGradientIterationEndpoint

/-! Specialize the scalar physical gradient estimate to both components of the
gauge-transformed orbital of each sampled fibre. -/
open MeasureTheory Filter Set Metric
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient QuotientThermal QuotientRegularity GridMinimizer

/-- Physical interior estimate to be supplied by the Campanato argument. The
coefficient is a representative of this particular Γ-ground squared. -/
def CanonicalCampanatoGradient (L : Lattice) : Prop :=
  ∀ d b α H : ℝ, 0 < d → 0 < b → 0 < α → α ≤ 1/4 → 0 ≤ H →
  ∃ A ≥ (0:ℝ), ∃ k : ℕ, ∀ {β M : ℝ} {v ρ g a : Cell → ℝ} {G i₀ : ℕ}
    (R : GridFDRep L β 0 v ρ G), 0 < G → (∀ᵐ z ∂μcell, ρ z ≤ M) →
    IsCanonicalGridGround R i₀ g → (∀ᵐ z ∂μcell, d ≤ g z^2 ∧ g z^2 ≤ b) →
    a =ᵐ[μcell] (fun z => g z^2) → (∀ x y, |a x-a y| ≤ H*dist x y^α) →
    ∀ j n {χ : Cell → ℂ}, χ =ᵐ[μcell] gridQuotient R g j n → ∀ hχ : MemH1 χ,
    PhysicalGradientControl L (gridPoint G j) hχ (energy R j n-(R.E 0).ε i₀) A k

/-- A bound for the scalar gradient under the normalized ball data, with the
constant preceding the source, initial energy, center and radius. -/
def ScalarBallGradientEstimate : Prop :=
  ∀ ell J α : ℝ, 0 < ell → 0 ≤ J → 0 < α → α ≤ 1 → ∃ Z > (0:ℝ),
  ∀ {R K E : ℝ} {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ} {A F : Phys → ℝ},
    0 < R → R ≤ 1 → 0 ≤ K →
    (∀ c : Phys, ∃ a : ℝ, GradientBallData c R U D A F a ell J α K E) →
    ∀ᵐ x ∂volume, ‖derivativeField D x‖ ≤ Z*(E+K)

/-- The two scalar gradient controls use the same gauge. The shift of the
spectral energy in the source contributes only one additional polynomial power. -/
theorem canonicalCampanatoGradient_of_scalar (L : Lattice) (h : ScalarBallGradientEstimate) :
    CanonicalCampanatoGradient L := by
  intro d b α H hd hb hα hα4 hH
  let J := H*(invCoordLip L)^α
  have hJ : 0 ≤ J := mul_nonneg hH (Real.rpow_nonneg (invCoordLip_nonneg L) _)
  obtain ⟨Z,hZ,Hscalar⟩ := h d J α hd hJ hα (by linarith)
  let X (T : ℂ →L[ℝ] ℝ) := ‖T‖*max 0 (orbitalBoundConst L d b)
  let C (T : ℂ →L[ℝ] ℝ) := Z*(gradientStartConst L d b (X T) + 2*b*X T)
  have hX T : 0 ≤ X T := mul_nonneg (norm_nonneg _) (le_max_left _ _)
  have hC T : 0 ≤ C T := mul_nonneg hZ.le (add_nonneg (Real.sqrt_nonneg _) (by
    exact mul_nonneg (mul_nonneg (by norm_num) hb.le) (hX T)))
  refine ⟨C Complex.reCLM+C Complex.imCLM,add_nonneg (hC _) (hC _),6,?_⟩
  intro β M v ρ g a G i₀ R hG hρ hg hbox heq hh j n χ hr hχ
  let κ := gridPoint G j
  let gap := energy R j n-(R.E 0).ε i₀
  have hgap : 0 ≤ gap := sub_nonneg.mpr (hg.2.2.2.2.2 j n)
  let r := energyRadius L gap
  have hr0 := (energyRadius_bounds L gap).1
  have hr1 : r ≤ 1 := ((energyRadius_bounds L gap).2.1.trans (chartRadius_bounds L).2.1).trans (by norm_num)
  let raw := gridQuotient R g j n
  let phase := gaugePhase (L.momentum κ 0)
  let rawH : MemH1 raw := GridMinimizer.memH1_congr_ae hr hχ
  let Gv (i : Fin 3) (x : Phys) := phase x * L.lift (covGrad L κ rawH i : Cell → ℂ) x
  let u (x : Phys) := phase x * L.lift raw x
  let A := L.lift (fun t => g t^2)
  have component (T : ℂ →L[ℝ] ℝ) (i : Fin 3) : ∀ᵐ x ∂volume, |T (Gv i x)| ≤ C T*(1+gap)^6 := by
    let D := fun j x => T (Gv j x)
    let S := fun x => T (u x)
    let F := fun x => (2*gap)*(A x*S x)
    let K := 2*gap*b*(X T*(1+gap)^5)
    let E := gradientStartConst L d b (X T)*(1+gap)^6
    have hK : 0 ≤ K := by dsimp [K]; positivity [hX T]
    have Hdata (c : Phys) : ∃ a₀, GradientBallData c r S D A F a₀ d J α K E := by
      obtain ⟨_,hh'⟩ := canonical_gradient_data R hG hρ hg hd hb hbox hα hH heq hh j n c
      exact ⟨L.lift a c,hh' T⟩
    have hp := Hscalar hr0 hr1 hK Hdata
    have hpower : gap*(1+gap)^5 ≤ (1+gap)^6 := by
      have he : gap ≤ 1+gap := by linarith
      simpa only [pow_succ (1+gap) 5,mul_comm gap _] using
        mul_le_mul_of_nonneg_left he (pow_nonneg (by linarith) 5)
    have hsrc : K ≤ (2*b*X T)*(1+gap)^6 := by
      exact (show K = (2*b*X T)*(gap*(1+gap)^5) by dsimp [K]; ring).le.trans
        (mul_le_mul_of_nonneg_left hpower (by positivity [hX T]))
    have hbound : Z*(E+K) ≤ C T*(1+gap)^6 := by
      apply (mul_le_mul_of_nonneg_left (add_le_add_right hsrc E) hZ.le).trans_eq
      dsimp [C,E]; ring
    filter_upwards [hp] with x hx
    have hcoord := PiLp.norm_apply_le (derivativeField D x) i
    rw [field_coord] at hcoord
    exact hcoord.trans (hx.trans hbound)
  intro i c
  apply ae_restrict_of_ae
  have hD : covGrad L κ hχ i = covGrad L κ rawH i := by
    apply covGrad_eq_of_coeff
    intro t
    rw [coeff_covGrad,coeff_congr_ae hr]
  filter_upwards [component Complex.reCLM i,component Complex.imCLM i] with x hre him
  change ‖phase x * L.lift (covGrad L κ hχ i : Cell → ℂ) x‖ ≤ _*(1+|gap|)^6
  rw [hD,abs_of_nonneg hgap]
  exact (Complex.norm_le_abs_re_add_abs_im (Gv i x)).trans
    ((add_le_add hre him).trans_eq (by rw [add_mul]))

/-- The normalized scalar gradient theorem applies to both physical components
of every canonical divided orbital. -/
theorem canonicalCampanatoGradient (L : Lattice) : CanonicalCampanatoGradient L :=
  canonicalCampanatoGradient_of_scalar L fun _ _ _ hd hJ ha ha1 =>
    GradientIteration.gradient_bound_of_ball_data hd hJ ha ha1

end ThermalCrystals.Interior
