import ThermalCrystals.Ground.LiftRealModeMass

/-! # Put a physical fixed-harmonic lift into the mixed energy graph -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity

variable {F V H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- Bounded real maps, including spectator cutoffs and the physical inclusion,
commute with fixed-harmonic projection on the original form column. -/
theorem realModeCoefficient_map (I : F →L[ℝ] V) (k : SphIdx) (u : Column 3 F) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      realModeCoefficient k (I.compLpL 2 volume u) r=I (realModeCoefficient k u r) := by
  have h := ae_sphere_of_ae (I.coeFn_compLpL u)
  have m := ae_memLp_sphereSlice (Lp.stronglyMeasurable u)
    ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))
  obtain ⟨C,bound⟩ := exists_bound_Yk k
  filter_upwards [h,m] with r hr hm
  have integ : Integrable (fun ω : sphere (0:Phys) 1 => Yk k ω • u (r • (ω:Phys))) sphMeasure :=
    Integrable.bdd_smul (𝕜:=ℝ) (φ:=fun ω : sphere (0:Phys) 1 => Yk k ω) (integrable_of_memLp_sphere hm) C
      ((continuous_Yk k).comp continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using bound ω)
  rw [realModeCoefficient,realModeCoefficient,← I.integral_comp_comm integ]
  apply integral_congr_ae
  filter_upwards [hr] with ω eq
  change Yk k ω • I.compLpL 2 volume u (r • (ω:Phys))=I (Yk k ω • u (r • (ω:Phys)))
  rw [eq,map_smul]

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

open private rowsOf gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

/-- The transverse row is the angular coefficient in the real physical form
norm. Only its ambient image needs three-dimensional weak derivatives.
The resulting lifted row has every genuine Cartesian derivative through the origin. -/
theorem exists_physical_mode_energy (I : F →L[ℝ] H) (d : ℕ) (Y : Fin (2*d+1))
    (u : Column 3 F) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun j => g j)) :
    let f := I.compLpL 2 volume u
    ∃ w : energyGraph (2*d+3) I,
      (⇑(energyTransverse I w) =ᵐ[volume] fun z => ‖z‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ u ‖z‖) ∧
      (⇑(energyValue I w) =ᵐ[volume] fun z => ‖z‖⁻¹^d • angCoeff ⟨d,Y⟩ f ‖z‖) ∧
      ∀ i, ⇑(energyGradient I i w) =ᵐ[volume] partialWaveLiftGradient d Y f (fun j => g j) i := by
  intro f
  let k : SphIdx := ⟨d,Y⟩
  let t := fun z : PartialWaveSpace d => ‖z‖⁻¹^d • realModeCoefficient k u ‖z‖
  have mt : MemLp t 2 volume := (realMode_form_mass d Y u).1
  let T := mt.toLp t
  have ct : ⇑T =ᵐ[volume] t := mt.coeFn_toLp
  have cf : ⇑(I.compLpL 2 volume T) =ᵐ[volume] fun z => ‖z‖⁻¹^d • angCoeff k f ‖z‖ := by
    filter_upwards [ct,I.coeFn_compLpL T,ae_lifted_radius d (realModeCoefficient_map I k u)] with x ht hx hc
    rw [hx,ht]
    change I (‖x‖⁻¹^d • realModeCoefficient k u ‖x‖) = ‖x‖⁻¹^d • realModeCoefficient k f ‖x‖
    rw [map_smul,hc]
  have wphys : HasHilbertWeakGradient f (fun j => g j) := hasHilbertWeakGradientN_three_iff.mp weak
  have ms := partialWave_lifted_memLp d Y (Lp.stronglyMeasurable f) (fun j => Lp.stronglyMeasurable (g j))
    (Lp.memLp f) (fun j => Lp.memLp (g j)) wphys
  let G := partialWaveLiftGradient d Y f (fun j => g j)
  have mg (i : Fin (2*d+3)) : MemLp (G i) 2 volume := partialWave_radialGradient_memLp ms.2 i
  have wg := partialWave_hasHilbertWeakGradient (V:=fun r => r⁻¹^d • angCoeff k f r)
    (B:=partialWaveDerivative d (angCoeff k f) (angCoeff k (radialGradientField (fun j => ⇑(g j)))))
    d ms.1 ms.2 (fun ψ hs hc supp =>
    partialWave_radial_weak_derivative d Y (Lp.memLp f) (fun j => Lp.memLp (g j)) wphys hs hc supp)
  let dg := fun i => (mg i).toLp (G i)
  have eg (i : Fin (2*d+3)) : ⇑(dg i)=ᵐ[volume] G i := (mg i).coeFn_toLp
  have weak' := weakGradient_congr_ae wg cf.symm (fun i => (eg i).symm)
  refine ⟨energyOf I T dg weak',ct,cf,fun i => ?_⟩
  change ⇑(gradientRow i (rowsOf T dg)) =ᵐ[volume] G i
  rw [gradient_rowsOf]
  exact eg i

end ThermalCrystals.Ground.LiftRegularity
