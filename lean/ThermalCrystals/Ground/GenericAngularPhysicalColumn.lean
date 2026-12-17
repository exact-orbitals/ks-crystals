import ThermalCrystals.Ground.GenericAngularSpectatorMultiplier
import ThermalCrystals.Ground.GenericTwoTagExteriorTest

/-! # The localized ordered column in the physical exterior form space -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "n" => M.q*l^3-2
local notation "K" => ColumnSpace' S n
local notation "P" => ProductChartSpace 6

/-- The wide two-hole mask puts the actual padded ground column in any complete
realization of the physical exterior form. The output carries its six ordinary
weak tag derivatives and vanishes outside the prescribed transverse patch. -/
theorem twoColumn_localized_form_graph (Γ : GroundCell M l hl) (hN : 2≤M.q*l^3)
    (c R : Cell) {δ : ℝ} (hδ : 0<δ)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) (range : ∀ v, TwoHoleFormDomain c R δ v ↔ ∃ q, E q=v)
    (b b' : Fin 3 → ℝ) {χ η : Phys → ℝ} (sχ : ContDiff ℝ ∞ χ) (sη : ContDiff ℝ ∞ η)
    (cχ : HasCompactSupport χ) (cη : HasCompactSupport η) (iχ : tsupport χ ⊆ hardyChartRegion S b)
    (iη : tsupport η ⊆ hardyChartRegion S b') {Y : Set Phys} (inside : tsupport η ⊆ Y) :
    ∃ q : Lp Q 2 (volume : Measure P), ∃ d : Fin 6 → Lp K 2 (volume : Measure P),
      ((fun z => E (q z)) =ᵐ[volume] fun z => twoHoleSmoothMask S n c R δ
        (twoTagChartLift S χ η (Γ.twoColumn hN) (jointTagCoords z))) ∧
      (∀ᵐ z ∂(volume : Measure P), (jointTagCoords z).2∉Y → q z=0) ∧
      HasHilbertWeakGradientN (fun z => E (q z)) (fun j => d j) := by
  let E₀ := twoHoleExteriorEmbed S n c R δ
  obtain ⟨A,hA⟩ := TransverseDomain.lift_range_operator E inj E₀ fun u =>
    (range _).mp (twoHoleExteriorEmbed_domain u)
  obtain ⟨u,hu⟩ := Γ.exists_twoColumnExteriorChart hN c R hδ b b' sχ.continuous sη.continuous cχ cη iχ iη
  let q := A.compLp u
  let T := twoHoleSmoothMask S n c R δ
  have val : (fun z => E (q z)) =ᵐ[volume] fun z => T (twoTagChartLift S χ η (Γ.twoColumn hN) (jointTagCoords z)) := by
    filter_upwards [A.coeFn_compLp u,hu] with z hz h
    change E (A.compLp u z)=_
    rw [hz,hA]; exact h
  obtain ⟨f,m,weak⟩ := Γ.twoColumn_jointChart_H1 hN b b' sχ sη cχ cη iχ iη
  let d j := (T.comp_memLp' (m j)).toLp _
  refine ⟨q,d,val,?_,chartWeakGradient_congr_ae (chartWeak_map T f m weak) val.symm
    (fun j => (T.comp_memLp' (m j)).coeFn_toLp.symm)⟩
  filter_upwards [val] with z eqn out
  have hz : η (jointTagCoords z).2 = 0 := by
    by_contra ne
    exact out (inside (subset_tsupport η ne))
  apply inj
  rw [eqn,map_zero]
  simp only [twoTagChartLift,hz,mul_zero,zero_smul,map_zero]

end GroundCell
end ThermalCrystals.Ground
