import ThermalCrystals.Ground.OneHoleJetLiftTagGaugedRow
import ThermalCrystals.Ground.OneHoleJetLiftPrincipal

/-! # The residual gauge after multiplying the physical column

The increment acts on the full column. Only the scalar exponential
commutes through the angular integral. The two cut sources below
are equal as L² columns, so their weak rows and tested differences
agree with no derivative of a translated projection.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open PhysicalBoundary Transport GateKinetic ColumnEngine
open private gauged_proj_read from ThermalCrystals.Ground.OneHoleJetLiftPrincipal
attribute [local instance] InnerProductSpace.complexToReal

private theorem local_exponential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (d : ℕ) (a : Fin (2*d+1)) (u q : Column 3 H) (Z R : ℝ)
    (eq : ∀ᵐ x ∂volume, x ∈ ball 0 R → q x = cuspGauge Z x • u x) :
    ∀ᵐ X ∂volume, X ∈ ball (0 : PartialWaveSpace d) R →
      normalizedRealMode d a q X = cuspGauge Z X • normalizedRealMode d a u X := by
  have coeff : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r < R →
      realModeCoefficient ⟨d,a⟩ q r = Real.exp (Z*r) • realModeCoefficient ⟨d,a⟩ u r := by
    filter_upwards [ae_sphere_of_ae eq,ae_restrict_mem measurableSet_Ioi] with r h hr low
    rw [realModeCoefficient,realModeCoefficient,← integral_smul]
    apply integral_congr_ae
    filter_upwards [h] with v hv
    have rad : ‖r • (v : Phys)‖ = r := by
      rw [norm_smul,norm_eq_of_mem_sphere v,mul_one,Real.norm_eq_abs,abs_of_pos (show 0 < r from hr)]
    rw [hv (mem_ball_zero_iff.mpr (rad.trans_lt low)),cuspGauge,rad,smul_comm]
  filter_upwards [ae_lifted_radius d coeff] with X h hx
  simp only [normalizedRealMode,h (mem_ball_zero_iff.mp hx),cuspGauge,
    smul_comm (‖X‖⁻¹ ^ d) (Real.exp (Z*‖X‖))]

/-- The change in the radial rate is exact on any interior cutoff.
No regularity at zero is assumed for the ratio of the two gauges. -/
theorem oneHole_tag_regauge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (d : ℕ) (a : Fin (2*d+1)) (u q : Column 3 H) (κ Z R : ℝ)
    (eq : ∀ᵐ x ∂volume, x ∈ ball 0 R → q x = cuspGauge Z x • u x)
    (χ φ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (inside : tsupport (⇑φ) ⊆ ball 0 R) :
    cutColumn φ (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a u))) =
      cutColumn φ (cuspSourceColumn (κ-Z) χ (jetColumn (normalizedRealMode d a q))) := by
  let f := cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a u))
  let g := cuspSourceColumn (κ-Z) χ (jetColumn (normalizedRealMode d a q))
  apply Lp.ext
  filter_upwards [cutColumn_ae φ f,cutColumn_ae φ g,gauged_proj_read d a κ χ plateau u,
    gauged_proj_read d a (κ-Z) χ plateau q,local_exponential d a u q Z R eq] with X s t b c h
  change cutColumn φ f X = cutColumn φ g X
  rw [s,t]
  by_cases hx : X ∈ ball (0 : PartialWaveSpace d) R
  · have rate : cuspGauge (κ-Z) X * cuspGauge Z X = cuspGauge κ X := by
      unfold cuspGauge
      rw [← Real.exp_add,sub_mul,sub_add_cancel]
    unfold f g
    rw [b hx,c hx,h hx,smul_smul (cuspGauge (κ-Z) X) (cuspGauge Z X),rate]
  · rw [image_eq_zero_of_notMem_tsupport (fun j => hx (inside j)),zero_smul,zero_smul]

open private gauged_plateau from ThermalCrystals.Ground.OneHoleJetLiftTagGaugedRow

private theorem regauge_gate_scale {S : Lattice} {n : ℕ}
    (K : ColumnSpace S n →L[ℝ] ColumnSpace S n) (β : Rep n) (r : ℝ) (v : ColumnSpace S n) :
    -K (columnMult S β (r • v)) = r • (-K (columnMult S β v)) := by
  rw [← gateCLM_apply, ← gateCLM_apply, ContinuousLinearMap.map_smul_of_tower,
    map_smul, smul_neg]

-- Extend the inverse scalar gauge by a compact cutoff equal to one
-- on the entire original ball. K stays outside the increment product.
private theorem regauge_local_column {S : Lattice} {n : ℕ} (Z R : ℝ) (hR : 0 < R)
    (K : ColumnSpace S n →L[ℝ] ColumnSpace S n) (q : Column 3 (ColumnSpace S n))
    (β : Phys → Rep n) (v : Phys → ColumnSpace S n)
    (rep : ∀ᵐ x ∂volume, x ∈ ball 0 R → q x = -K (columnMult S (β x) (cuspGauge Z x • v x))) :
    ∃ u : Column 3 (ColumnSpace S n),
      (∀ᵐ x ∂volume, x ∈ ball 0 R → u x = -K (columnMult S (β x) (v x))) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 R → q x = cuspGauge Z x • u x) := by
  refine Exists.elim (gauged_plateau R hR) (fun ψ plateau => ?_)
  let u := cuspSourceColumn (-Z) ψ q
  have read : ∀ᵐ x ∂volume, x ∈ ball 0 R → u x = cuspGauge (-Z) x • q x :=
    cuspSourceColumn_plateau (-Z) ψ q (ball 0 R) plateau
  have inv (x : Phys) : cuspGauge (-Z) x * cuspGauge Z x = 1 := by
    unfold cuspGauge
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [read,rep] with x e h hx
    have eq := (h hx).trans (regauge_gate_scale K (β x) (cuspGauge Z x) (v x))
    rw [e hx, eq, smul_smul, inv x, one_smul]
  · filter_upwards [read] with x e hx
    rw [e hx, smul_smul, mul_comm (cuspGauge Z x), inv x, one_smul]

/-- Exact input to the next signed test. The chosen K can include
every original field, count and spectator mask power. The physical
column q may be cut outside the plateau. -/
theorem oneHole_gauged_increment_projection {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {c : Phys} {δ Z R shift : ℝ} {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile}
    {Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
      (δ / 4 / (l : ℝ)) shift} {d : ℕ} {a : Fin (2*d+1)} {χ : Cutoff (2*d+3)}
    {w : energyGraph (2*d+3) (Q.evaluation.restrictScalars ℝ)}
    {F : Column (2*d+3) (ColumnSpace (Λ.supercell l hl) (spectators M l))}
    (mode : OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F) (hR : 0 < R)
    (K : ColumnSpace (Λ.supercell l hl) (spectators M l) →L[ℝ]
      ColumnSpace (Λ.supercell l hl) (spectators M l))
    (q : Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l))) :
    let S := Λ.supercell l hl
    let z := cellPoint S c
    let b := oneHoleSmoothMask S (spectators M l) z (δ / 4 / (l : ℝ))
    let t := shift + oneHoleNuclearPart M l hl g z 0
    let I := Q.evaluation.restrictScalars ℝ
    (∀ᵐ x ∂volume, x ∈ ball 0 R → q x = -K (columnMult S (E.oneHoleIncrementRep η hη c x)
      (cuspGauge Z x • b (E.chartColumn c x)))) →
    ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R →
      tagMaskedColumn φ K (F - t • energyValue I w) =
        cutColumn φ (cuspSourceColumn (oneHoleCuspRate Z d - Z) χ
          (jetColumn (normalizedRealMode d a q))) := by
  intro S z b t I rep φ inside
  refine Exists.elim (regauge_local_column Z R hR K q (E.oneHoleIncrementRep η hη c)
    (fun x => b (E.chartColumn c x)) rep) (fun u localRow => ?_)
  have proj := oneHole_increment_projection mode hR K u localRow.1 φ inside
  exact proj.trans (oneHole_tag_regauge d a u q (oneHoleCuspRate Z d) Z R
    localRow.2 χ φ mode.plateau inside)

end ThermalCrystals.Ground.LiftRegularity
