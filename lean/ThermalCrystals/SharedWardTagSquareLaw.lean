import ThermalCrystals.SharedWardGibbsStress
import ThermalCrystals.GibbsPrimitiveDensity

/-! The actual tagged marginal of one many-body column, with both physical
spin states and unnormalized volume on its configuration space. -/
noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.SharedWard
open PhysicalBoundary
variable {N : ℕ} {l : ℕ} (L : Lattice) (hl : 1≤l)
local notation "S" => L.supercell l hl

/-- The integral of this measure is the squared physical norm of the column. -/
def tagSquareLaw (i : Fin N) (u : SpaceSpinL2 S N) : Measure Cell :=
  Measure.map (fun q : SectorConfig N => l • (q i).1)
    ((fermionConfigMeasure S N).withDensity (fun q => ENNReal.ofReal (‖u q‖^2)))

/-- The reduced-coordinate density includes the physical volume factor. -/
def tagSquareDensity (i : Fin N) (u : SpaceSpinL2 S N) (x : Cell) : ℝ :=
  ((tagSquareLaw L hl i u).rnDeriv μcell x).toReal

theorem tagSquareLaw_data (i : Fin N) (u : SpaceSpinL2 S N) :
    let ν := tagSquareLaw L hl i u
    let D := tagSquareDensity L hl i u
    IsFiniteMeasure ν ∧ ν = μcell.withDensity (fun x => ENNReal.ofReal (D x)) ∧
      Integrable D μcell ∧ ∀ k : Fin 3 → ℤ, tagCross S i (l • k) u u = coeff (fun x => (D x:ℂ)) (-k) := by
  intro ν D
  let μ := fermionConfigMeasure S N
  let V q := ENNReal.ofReal (‖u q‖^2)
  let τ (q : SectorConfig N) := l • (q i).1
  have sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  let : IsFiniteMeasure (μ.withDensity V) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable sq.aestronglyMeasurable (ae_of_all _ fun q => sq_nonneg _)).mpr sq)
  have νfinite : IsFiniteMeasure ν := by dsimp only [ν,tagSquareLaw]; exact Measure.isFiniteMeasure_map _ _
  let := νfinite
  have tag : QuasiMeasurePreserving τ μ μcell :=
    (cellFold_preserving l hl).quasiMeasurePreserving.comp
      (((Measure.quasiMeasurePreserving_fst (μ:=cellMeasure S) (ν:=(Measure.count : Measure (Fin 2)))).mono_right
        Measure.smul_absolutelyContinuous).comp (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => spaceSpinMeasure S) i))
  have ac : ν ≪ μcell := (tag.mono_left (withDensity_absolutelyContinuous μ V)).absolutelyContinuous
  have meas : Measurable D := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have rep : ν = μcell.withDensity (fun x => ENNReal.ofReal (D x)) :=
    (Measure.withDensity_rnDeriv_eq _ _ ac).symm.trans ((withDensity_congr_ae
      ((Measure.rnDeriv_lt_top ν μcell).mono fun x hx => (ENNReal.ofReal_toReal hx.ne).symm)))
  refine ⟨νfinite,rep,?_,?_⟩
  · exact integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (μ:=ν) (ν:=μcell) (measure_ne_top _ _))
  · intro k
    let χ := UnitAddTorus.mFourier k
    have mt : Measurable τ := by dsimp [τ]; fun_prop
    have source : (∫ x, χ x ∂ν) = tagCross S i (l • k) u u := by
      change (∫ x, χ x ∂Measure.map τ (μ.withDensity V)) = _
      rw [integral_map mt.aemeasurable χ.continuous.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),tagCross_integral]
      apply integral_congr_ae
      exact ae_of_all _ fun q => by
        simp only [τ,χ,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,folded_tag_mode,Complex.conj_mul',Complex.ofReal_pow]
        ring
    rw [←source,← integral_rnDeriv_smul ac]
    unfold coeff
    simp only [neg_neg]
    exact integral_congr_ae (ae_of_all _ fun q => by change (D q:ℂ)*χ q=χ q*(D q:ℂ); ring)

end ThermalCrystals.SharedWard
