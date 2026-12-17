import ThermalCrystals.Ground.GenericMultiplierGroundChartJet
import ThermalCrystals.Ground.GenericMultiplierTagKineticJet
import ThermalCrystals.Ground.GenericMultiplierGroundWeakAction

/-! # The native weak jets of both physical tag kinetic columns -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "X" => ProductChartSpace 6
local notation "μ" => (volume : Measure X)
local notation "V" => Lp K 2 μ
local notation "Family" => ℕ → SpaceSpinL2 S N

/-- The actual bounded spectator operator on a scalar chart localization of the
ground-weighted family, as an L² class in the six physical tag coordinates. -/
def fieldChartValue (Γ : GroundCell M l hl) (hN : 2 ≤ N)
    (c : FieldTagCutoffs S) (J : K →L[ℂ] K) (u : Family) : V :=
  (J.comp_memLp' (c.mem_factor (Γ.twoLevelColumn_memLp hN u))).toLp _

/-- The coordinate derivative of the tag cutoff acting on the same unlocalized family. -/
def fieldChartMaskD (Γ : GroundCell M l hl) (hN : 2 ≤ N)
    (c : FieldTagCutoffs S) (J : K →L[ℂ] K) (j : Fin 6) (u : Family) : V :=
  (J.comp_memLp' (c.mem_delta (Γ.twoLevelColumn_memLp hN u) j)).toLp _

theorem fieldChartValue_ae (Γ : GroundCell M l hl) (hN : 2 ≤ N) (c : FieldTagCutoffs S) (J : K →L[ℂ] K) (u : Family) : ⇑(Γ.fieldChartValue hN c J u) =ᵐ[μ]
    fun z => J ((jointTagCutoff c.χ c.η z) • Γ.twoLevelColumn hN u (FieldTagCutoffs.pair S z)) := MemLp.coeFn_toLp _

theorem fieldChartMaskD_ae (Γ : GroundCell M l hl) (hN : 2 ≤ N) (c : FieldTagCutoffs S) (J : K →L[ℂ] K) (j : Fin 6) (u : Family) : ⇑(Γ.fieldChartMaskD hN c J j u) =ᵐ[μ]
    fun z => J (c.delta j z • Γ.twoLevelColumn hN u (FieldTagCutoffs.pair S z)) := MemLp.coeFn_toLp _

/-- Both product-rule terms of every first weak derivative, in their actual L² classes. -/
def fieldChartJet (Γ : GroundCell M l hl) (hN : 2 ≤ N)
    (c : FieldTagCutoffs S) (J : K →L[ℂ] K) (u : Family) : ProductChartGraph 6 K K :=
  ⟨Γ.fieldChartValue hN c J u,fun j => Γ.fieldChartMaskD hN c J j u + Γ.fieldChartValue hN c J (tagFamilyD hN j u)⟩

theorem fieldChartJet_weak (Γ : GroundCell M l hl) (hN : 2 ≤ N) (c : FieldTagCutoffs S) (J : K →L[ℂ] K) (u : Family) (hu : ∀ k, sectorMemH1 S (u k)) :
    HasHilbertWeakGradientN (⇑(Γ.fieldChartJet hN c J u).1) (fun j => (Γ.fieldChartJet hN c J u).2 j) := by
  have weak := (Γ.twoFamily_operator_jet hN c J u hu).2.2
  apply chartWeakGradient_congr_ae weak (Γ.fieldChartValue_ae hN c J u).symm
  intro j
  filter_upwards [Lp.coeFn_add (Γ.fieldChartMaskD hN c J j u) (Γ.fieldChartValue hN c J (tagFamilyD hN j u)),
    Γ.fieldChartMaskD_ae hN c J j u, Γ.fieldChartValue_ae hN c J (tagFamilyD hN j u)] with z h m v
  change J (_+_) = (Γ.fieldChartMaskD hN c J j u + Γ.fieldChartValue hN c J (tagFamilyD hN j u)) z
  rw [h,Pi.add_apply,m,v,map_add]

/-- The six second derivatives of the ground column, with the same common cutoff and
spectator operator, give the sum of the two original kinetic columns. -/
theorem fieldChart_second_trace (Γ : GroundCell M l hl) (hN : 2 ≤ N) (c : FieldTagCutoffs S) (J : K →L[ℂ] K) :
    (∑ j, Γ.fieldChartValue hN c J (tagFamilyD hN j (tagFamilyD hN j Γ.cell.ψ))) =
    (-2:ℂ) • (Γ.fieldChartValue hN c J (fun k => tagKinOp S (tagSlotFirst (n:=N-2) (by omega)) (Γ.cell.ψ k))+
      Γ.fieldChartValue hN c J (fun k => tagKinOp S (tagSlotSecond (n:=N-2) (by omega)) (Γ.cell.ψ k))) := by
  let i := tagSlotFirst (n:=N-2) (show N = (N-2)+2 by omega)
  let a := tagSlotSecond (n:=N-2) (show N = (N-2)+2 by omega)
  let L (a : Fin N) := fun k => tagKinOp S a (Γ.cell.ψ k)
  let F := Γ.fieldChartValue hN c J
  have ea (a : Fin N) := jointTagCoords_preserving.quasiMeasurePreserving.ae
    (ae_twoHoleChart S 0 0 (Γ.twoLevelColumn_tag_trace hN a))
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => F (tagFamilyD hN j (tagFamilyD hN j Γ.cell.ψ))),
      Lp.coeFn_smul (-2:ℂ) (F (L i)+F (L a)), Lp.coeFn_add (F (L i)) (F (L a)),
      ae_all_iff.mpr (fun j => Γ.fieldChartValue_ae hN c J (tagFamilyD hN j (tagFamilyD hN j Γ.cell.ψ))),
      Γ.fieldChartValue_ae hN c J (L i),Γ.fieldChartValue_ae hN c J (L a),ea i,ea a]
    with z sum smul add vals e₁ e₂ h₁ h₂
  change (∑ j, F (tagFamilyD hN j (tagFamilyD hN j Γ.cell.ψ))) z = ((-2:ℂ) • (F (L i)+F (L a))) z
  rw [sum,smul,Pi.smul_apply,add,Pi.add_apply,e₁,e₂]
  change ∀ j, F (tagFamilyD hN j (tagFamilyD hN j Γ.cell.ψ)) z = J ((jointTagCutoff c.χ c.η z) • Γ.twoLevelColumn hN (tagFamilyD hN j (tagFamilyD hN j Γ.cell.ψ)) (FieldTagCutoffs.pair S z)) at vals
  simp only [vals,←map_sum,←Finset.smul_sum]
  have point (o : Fin N) (ho : ∑ j, Γ.twoLevelColumn hN (fun k => hardySectorGradient S (hardySectorGradient S
        (Γ.cell.ψ k) o j) o j) (0+greenProjection S (jointTagCoords z).1,0+greenProjection S (jointTagCoords z).2) =
      (-2:ℂ) • Γ.twoLevelColumn hN (L o) (0+greenProjection S (jointTagCoords z).1,0+greenProjection S (jointTagCoords z).2)) :
      ∑ j, Γ.twoLevelColumn hN (fun k => hardySectorGradient S (hardySectorGradient S (Γ.cell.ψ k) o j) o j) (FieldTagCutoffs.pair S z) =
      (-2:ℂ) • Γ.twoLevelColumn hN (L o) (FieldTagCutoffs.pair S z) := by simpa only [zero_add,FieldTagCutoffs.pair] using ho
  rw [Fin.sum_univ_add (a:=3) (b:=3)]
  simp only [tagFamilyD,Fin.addCases_left,Fin.addCases_right]
  rw [point i h₁,point a h₂]
  simp only [smul_add,map_add,ContinuousLinearMap.map_smul_of_tower]
  module

end GroundCell
end ThermalCrystals.Ground
