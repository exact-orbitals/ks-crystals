import ThermalCrystals.Ground.GenericMultiplierGroundKineticJet

/-! # The same joint kinetic energy controls both physical tag poles -/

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
local notation "Family" => ℕ → SpaceSpinL2 S N

private theorem chart_norm_sq (v : Lp K 2 μ) : ‖v‖^2 = ∫ z, ‖v z‖^2 ∂μ := by
  rw [←@inner_self_eq_norm_sq ℂ _ _ _ _ v,L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)]
  exact integral_congr_ae (.of_forall fun z => @inner_self_eq_norm_sq ℂ _ _ _ _ (v z))

private theorem fieldChartJet_mode (Γ : GroundCell M l hl) (hn : 2 ≤ N) (c : FieldTagCutoffs S)
    (J : K →L[ℂ] K) (u : Family) (j : Fin 6) :
    let F := fun z => Γ.twoLevelColumn hn u (FieldTagCutoffs.pair S z)
    let g := fun z => Γ.twoLevelColumn hn (tagFamilyD hn j u) (FieldTagCutoffs.pair S z)
    ⇑((Γ.fieldChartJet hn c J u).2 j) =ᵐ[μ] fun z => J (c.delta j z • F z+jointTagCutoff c.χ c.η z • g z) := by
  filter_upwards [Lp.coeFn_add (Γ.fieldChartMaskD hn c J j u) (Γ.fieldChartValue hn c J (tagFamilyD hn j u)),
    Γ.fieldChartMaskD_ae hn c J j u,Γ.fieldChartValue_ae hn c J (tagFamilyD hn j u)] with z h m v
  dsimp only [fieldChartJet]
  rw [h,Pi.add_apply,m,v,map_add]

private theorem jet_norm_sum (Γ : GroundCell M l hl) (hn : 2 ≤ N) (c : FieldTagCutoffs S)
    (J : K →L[ℂ] K) (u : Family) (a : Fin 3 → Fin 6) :
    let p := Γ.fieldChartJet hn c J u
    let F := fun z => Γ.twoLevelColumn hn u (FieldTagCutoffs.pair S z)
    let g := fun j z => Γ.twoLevelColumn hn (tagFamilyD hn (a j) u) (FieldTagCutoffs.pair S z)
    (∑ j, ‖p.2 (a j)‖^2) = ∫ z : X, ∑ j, ‖J (c.delta (a j) z • F z+jointTagCutoff c.χ c.η z • g j z)‖^2 := by
  intro p F g
  have hi (j) := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (p.2 (a j)))).mp (Lp.memLp _)
  simp_rw [chart_norm_sq]
  rw [←integral_finsetSum Finset.univ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun j => Γ.fieldChartJet_mode hn c J u (a j))] with z eq
  exact Finset.sum_congr rfl fun j _ => congrArg (fun v : K => ‖v‖^2) (eq j)

/-- The localized joint chart mass is the squared norm of the original physical column
under the actual two tag cutoffs and the spectator operator. -/
theorem fieldChart_mass_eq (Γ : GroundCell M l hl) (hn : 2 ≤ N) (cut : FieldTagCutoffs S)
    (J : K →L[ℂ] K) :
    ‖Γ.fieldChartValue hn cut J Γ.cell.ψ‖^2 =
      ∫ z : Phys × Phys, ‖J (twoTagChartLift S cut.χ cut.η (Γ.twoColumn hn) z)‖^2 := by
  rw [chart_norm_sq,←jointTagCoords_preserving.integral_comp jointTagCoords.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae ((Γ.fieldChartValue_ae hn cut J Γ.cell.ψ).mono fun z ez =>
    congrArg (fun v : K => ‖v‖^2) ez)

/-- Both original bare Coulomb terms measured on exactly the same L² mass and
six gradient classes that enter the tested tagged kinetic identity. -/
theorem twoColumn_chart_pole_energy (Γ : GroundCell M l hl) (hn : 2 ≤ N) (cut : FieldTagCutoffs S)
    (J : K →L[ℂ] K) (c R : Phys) (Z ζ : ℝ) (hZ : 0 ≤ Z) (hζ : 0 ≤ ζ) :
    let p := Γ.fieldChartJet hn cut J Γ.cell.ψ
    let f := fun z => J (twoTagChartLift S cut.χ cut.η (Γ.twoColumn hn) z)
    (∫ z : Phys × Phys, Z*(‖f z‖^2/‖z.1-c‖)+ζ*(‖f z‖^2/‖z.2-R‖)) ≤
      2*(Z+ζ)*Real.sqrt (∑ j, ‖p.2 j‖^2)*Real.sqrt (‖p.1‖^2) := by
  intro p f
  have measure (h : Phys × Phys → ℝ) := jointTagCoords_preserving.integral_comp
    jointTagCoords.toHomeomorph.measurableEmbedding h
  let dx := fun j z => J (twoTagChartLift S (fun x => gradient cut.χ x j) cut.η (Γ.twoColumn hn) z+
    twoTagChartLift S cut.χ cut.η (Γ.twoColumnGradFirst hn j) z)
  let dy := fun j z => J (twoTagChartLift S cut.χ (fun y => gradient cut.η y j) (Γ.twoColumn hn) z+
    twoTagChartLift S cut.χ cut.η (Γ.twoColumnGradSecond hn j) z)
  have kx : (∑ j : Fin 3, ‖p.2 (Fin.castAdd 3 j)‖^2) = ∫ z : Phys × Phys, ∑ j, ‖dx j z‖^2 := by
    refine (Γ.jet_norm_sum hn cut J Γ.cell.ψ (Fin.castAdd 3)).trans ?_
    rw [←measure]
    apply integral_congr_ae (.of_forall fun z => ?_)
    simp only [dx,tagFamilyD,FieldTagCutoffs.delta,Fin.addCases_left,FieldTagCutoffs.pair,jointTagCutoff,
      twoTagChartLift,greenProjection,twoColumnGradFirst,twoColumn_eq_twoLevelColumn]
  have ky : (∑ j : Fin 3, ‖p.2 (Fin.natAdd 3 j)‖^2) = ∫ z : Phys × Phys, ∑ j, ‖dy j z‖^2 := by
    refine (Γ.jet_norm_sum hn cut J Γ.cell.ψ (Fin.natAdd 3)).trans ?_
    rw [←measure]
    apply integral_congr_ae (.of_forall fun z => ?_)
    simp only [dy,tagFamilyD,FieldTagCutoffs.delta,Fin.addCases_right,FieldTagCutoffs.pair,jointTagCutoff,
      twoTagChartLift,greenProjection,twoColumnGradSecond,twoColumn_eq_twoLevelColumn]
  have mass : ‖p.1‖^2 = ∫ z : Phys × Phys, ‖f z‖^2 := Γ.fieldChart_mass_eq hn cut J
  rw [Fin.sum_univ_add (a:=3) (b:=3),kx,ky,mass]
  exact (Γ.twoColumn_masked_tag_poles hn J c R Z ζ hZ hζ cut.b cut.d cut.sx cut.sy cut.cx cut.cy cut.ix cut.iy).2

end GroundCell
end ThermalCrystals.Ground
