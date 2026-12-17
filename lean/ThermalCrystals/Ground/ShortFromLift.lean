import ThermalCrystals.Ground.ShortLiftScale
import ThermalCrystals.Ground.TwoHoleFirstLiftStatements

/-! Retain the weighted kinetic jet of the first lift on the original product chart. -/
noncomputable section
set_option autoImplicit false
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)

/-- For each degree the same threshold and cap work for every harmonic and weight. -/
theorem degree_from_first_lift (first : twoHole_firstLiftLevel_statement) :
    T.degreeSupply := by
  intro d R Z ζ
  obtain ⟨δ₀,hδ₀,scale⟩ :=
    first M c T.p T.r T.r T.pair d (1/4) (by norm_num) (by norm_num)
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ cut
  obtain ⟨x,hx,xr,y,hy,yr,ρ₀,hρ₀,o,ho,smear⟩ := scale δ hδ cut
  refine ⟨x,hx,xr,y,hy,yr,ρ₀,hρ₀,o,ho,?_⟩
  intro μ ρ hμ hρ
  obtain ⟨N,C,hC,cells⟩ := smear μ hμ hρ
  refine ⟨N,C,hC,?_⟩
  intro l late hl E hn i wt
  obtain ⟨J,jet,cap,radial,base⟩ := cells l late hl E hn d le_rfl i wt
  exact ⟨J,jet,cap,radial,base⟩

end ThermalCrystals.Ground.CFinalGDRetained
