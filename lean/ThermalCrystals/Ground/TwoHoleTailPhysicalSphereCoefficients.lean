import ThermalCrystals.Ground.TwoHoleTailPhysicalSphereSlice
import ThermalCrystals.Ground.TwoHoleTailAssemblySecondLimit

/-! Fubini for a Bochner coefficient in L² of the second tag.
Only smooth integral pairings act on the second-tag space. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

open private SmoothYTest smoothYPair smoothYPair_apply from ThermalCrystals.Ground.TwoHoleTailAssemblySecondLimit

local notation "μ" => (volume : Measure Phys)
local notation "Ω" => sphere (0 : Phys) 1
local notation "σ" => sphMeasure
local notation "ν" => (volume.restrict (Ioi (0 : ℝ)))

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]

private theorem sphere_integral_read (v : Ω → Lp K 2 μ) (g : Ω × Phys → K)
    (hv : Integrable v σ) (hg : Integrable g (Measure.prod σ μ))
    (read : ∀ᵐ «ω» ∂σ, ⇑(v «ω») =ᵐ[μ] fun y => g («ω»,y)) :
    ⇑(∫ «ω», v «ω» ∂σ) =ᵐ[μ] fun y => ∫ «ω», g («ω»,y) ∂σ := by
  have sec : Integrable (fun y => ∫ «ω», g («ω»,y) ∂σ) μ := hg.integral_prod_right
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (∫ «ω», v «ω» ∂σ)).locallyIntegrable (by norm_num)) sec.locallyIntegrable
  intro φ sm cp
  let a : SmoothYTest := ⟨φ, sm, cp⟩
  let T : Lp K 2 μ →L[ℂ] K := smoothYPair a
  have act (w : Lp K 2 μ) : T w = ∫ y, φ y • w y := smoothYPair_apply a w
  obtain ⟨C, hC⟩ := cp.exists_bound_of_continuous sm.continuous
  let G := fun z : Ω × Phys => φ z.2 • g z
  have hi : Integrable G (Measure.prod σ μ) :=
    Integrable.bdd_smul (𝕜 := ℝ) (φ := fun z : Ω × Phys => φ z.2) hg C
      (sm.continuous.comp continuous_snd).aestronglyMeasurable (.of_forall fun z => hC z.2)
  calc
    _ = T (∫ «ω», v «ω» ∂σ) := (act _).symm
    _ = ∫ «ω», T (v «ω») ∂σ := (T.integral_comp_comm hv).symm
    _ = ∫ «ω», ∫ y, G («ω»,y) ∂μ ∂σ := by
      apply integral_congr_ae
      filter_upwards [read] with «ω» hω
      rw [act]
      apply integral_congr_ae
      filter_upwards [hω] with y hy
      exact congrArg (fun t => φ y • t) hy
    _ = ∫ y, ∫ «ω», G («ω»,y) ∂σ ∂μ := (integral_prod G hi).symm.trans (integral_prod_symm G hi)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [G, integral_smul]

private theorem sphere_mode_read (e : SphIdx) (v : Ω → Lp K 2 μ) (g : Ω × Phys → K)
    (hv : MemLp v 2 σ) (hg : Integrable g (Measure.prod σ μ))
    (read : ∀ᵐ «ω» ∂σ, ⇑(v «ω») =ᵐ[μ] fun y => g («ω»,y)) :
    ⇑(∫ «ω» : Ω, Yk e «ω» • v «ω» ∂σ) =ᵐ[μ] fun y => ∫ «ω» : Ω, Yk e «ω» • g («ω»,y) ∂σ := by
  let w := fun z : Ω × Phys => Yk e z.1 • g z
  obtain ⟨C, hC⟩ := exists_bound_Yk e
  have hi : Integrable w (Measure.prod σ μ) :=
    Integrable.bdd_smul (𝕜 := ℝ) (φ := fun z : Ω × Phys => Yk e z.1) hg C
      (((continuous_Yk e).comp continuous_subtype_val).comp continuous_fst).aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC z.1)
  refine sphere_integral_read _ w (integrable_Yk_smul e (integrable_of_memLp_sphere hv)) hi ?_
  filter_upwards [read] with «ω» hω
  filter_upwards [Lp.coeFn_smul (Yk e «ω») (v «ω»), hω] with y hy hh
  exact hy.trans (congrArg (fun t => Yk e «ω» • t) hh)

/-- The exceptional set of radii is common to all modes. -/
theorem physical_sphere_coefficients (u : Lp (Lp K 2 μ) 2 μ) (f : Phys × Phys → K)
    (mf : MemLp f 2 (Measure.prod μ μ)) (B : ℝ) (out : ∀ x y, B < ‖y‖ → f (x,y) = 0)
    (read : ∀ᵐ x ∂μ, ⇑(u x) =ᵐ[μ] fun y => f (x,y)) :
    ∀ᵐ r ∂ν, ∀ e : SphIdx, ⇑(angCoeff e u r) =ᵐ[μ] fun y =>
      angCoeff e (fun x => f (x,y)) r := by
  filter_upwards [physical_sphere_slice u f mf B out read] with r hr e
  exact sphere_mode_read e (fun «ω» : Ω => u (r • («ω» : Phys)))
    (fun z : Ω × Phys => f (r • (z.1 : Phys), z.2)) hr.1 hr.2.1 hr.2.2

end ThermalCrystals.Ground.ColumnEngine
