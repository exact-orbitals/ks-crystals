module

public import ThermalCrystals.Ground.ConormalLinearModes
public import ThermalCrystals.Ground.LiftRealModeMass

/-! # Physical spherical coefficients of a first Taylor interaction in Cartesian coordinates -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
local notation "Sphere" => sphere (0:Phys) 1

omit [CompleteSpace H] in
private theorem mode_integrable (k : SphIdx) {v : Sphere → H} (hv : Integrable v sphMeasure) :
    Integrable (fun w : Sphere => Yk k w • v w) sphMeasure := by
  obtain ⟨C,hC⟩ := exists_bound_Yk k
  exact Integrable.bdd_smul (𝕜:=ℝ) (φ:=fun w : Sphere => Yk k w) hv C
    ((continuous_Yk k).comp continuous_subtype_val).aestronglyMeasurable
    (.of_forall fun w => by simpa [Real.norm_eq_abs] using hC w)

omit [CompleteSpace H] in
private theorem weight_integrable (d : ℕ) (c : Fin (2*d+1) → ℝ) {u : Phys → H} {r : ℝ}
    (hu : Integrable (fun w : Sphere => u (r • (w:Phys))) sphMeasure) :
    Integrable (fun w : Sphere => (∑ j, c j*Yk ⟨d,j⟩ w) • u (r • (w:Phys))) sphMeasure := by
  simp only [Finset.sum_smul,mul_smul]
  exact integrable_finsetSum _ fun j _ => (mode_integrable ⟨d,j⟩ hu).smul (c j)

omit [CompleteSpace H] in
private theorem weight_integral (d : ℕ) (c : Fin (2*d+1) → ℝ) {u : Phys → H} {r : ℝ}
    (hu : Integrable (fun w : Sphere => u (r • (w:Phys))) sphMeasure) :
    (∫ w : Sphere, (∑ j, c j*Yk ⟨d,j⟩ w) • u (r • (w:Phys)) ∂sphMeasure) =
      ∑ j, c j • realModeCoefficient ⟨d,j⟩ u r := by
  have hi (j : Fin (2*d+1)) : Integrable (fun w : Sphere => c j • (Yk ⟨d,j⟩ w • u (r • (w:Phys)))) sphMeasure :=
    (mode_integrable ⟨d,j⟩ hu).smul (c j)
  calc _ = ∫ w : Sphere, ∑ j, c j • (Yk ⟨d,j⟩ w • u (r • (w:Phys))) ∂sphMeasure := by
         simp only [Finset.sum_smul,mul_smul]
       _ = _ := by simp only [integral_finsetSum _ (fun j _ => hi j),integral_smul,realModeCoefficient]

omit [CompleteSpace H] in
private theorem coordinate_integral (k : SphIdx) (i : Fin 3) (u : Phys → H) (r : ℝ) :
    realModeCoefficient k (fun x => x i • u x) r =
      r • ∫ w : Sphere, ((w:Phys) i * Yk k w) • u (r • (w:Phys)) ∂sphMeasure := by
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  change Yk k w • ((r*(w:Phys) i) • u (r • (w:Phys)))=r • (((w:Phys) i*Yk k w) • u (r • (w:Phys)))
  simp only [smul_smul]
  congr 1
  ring

omit [CompleteSpace H] in
/-- For any real normed-space-valued field the coefficient of a Cartesian
linear Taylor term is the radius times a fixed combination of the neighbouring
mode coefficients. A fixed operator may be absorbed into the input field. -/
theorem realModeCoefficient_linear_term (d : ℕ) (Y : Fin (2*(d+1)+1)) (i : Fin 3) :
    ∃ lo : Fin (2*d+1) → ℝ, ∃ hi : Fin (2*(d+2)+1) → ℝ, ∀ (u : Phys → H) (r : ℝ),
      Integrable (fun w : Sphere => u (r • (w:Phys))) sphMeasure →
      realModeCoefficient ⟨d+1,Y⟩ (fun x => x i • u x) r =
        r • ((∑ j, lo j • realModeCoefficient ⟨d,j⟩ u r)+(∑ j, hi j • realModeCoefficient ⟨d+2,j⟩ u r)) := by
  obtain ⟨lo,hi,split⟩ := coordinate_mode_expansion d Y i
  refine ⟨lo,hi,?_⟩
  intro u r hu
  rw [coordinate_integral,←weight_integral d lo hu,←weight_integral (d+2) hi hu,
    ←integral_add (weight_integrable d lo hu) (weight_integrable (d+2) hi hu)]
  exact congrArg (r • ·) (integral_congr_ae (split.mono fun w h => (congrArg (· • u (r • (w:Phys))) h).trans (add_smul ..)))

end ThermalCrystals.Ground.LiftRegularity
