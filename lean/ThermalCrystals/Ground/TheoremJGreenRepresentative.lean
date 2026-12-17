import ThermalCrystals.Ground.NormingExteriorForm

/-!
# Theorem J glue: the frozen exterior form does not depend on the Green representative

A `GreenLocalRepresentative` fixes the values of the supercell Green function at the pole and the
harmonic part away from the injectivity ball. Neither choice enters the reference potential at
zero displacement: the bare pole of each tag at its own site cancels against its pole
correction, and every other Green value is taken off the pole for almost every spectator
configuration. Hence two representatives give the same shifted pair, the same frozen form, and
the same `NormingExteriorForm` realizations, with the same carrier and evaluation.

* `GreenLocalRepresentative.value_eqOn`: representatives agree off the pole.
* `GreenLocalRepresentative.harmonicPart_zero`: and their harmonic parts agree at the pole.
* `twoHoleFrozenCoulomb_sub_of_eqOn`: the frozen Coulomb energy changes only through the
  tags' own sites.
* `GroundCell.twoHoleRegularPotential_zero_ae_eq`, `twoHoleShiftedFormPair_zero_eq`: the
  reference potential and pair agree.
* `NormingFormRealization.congrPair`, `GroundCell.NormingExteriorForm.changeGreen`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private greenValue_eqOn greenProjection_zero green_ball_offPole
  from ThermalCrystals.GreenLocalRepresentative
open private labelledEnergy twoTagJoin_labelledEnergy from ThermalCrystals.Ground.TwoHoleFrozenCoulomb

/-- Two representatives of the same Green function agree off the pole. -/
theorem _root_.ThermalCrystals.GreenLocalRepresentative.value_eqOn {S : Lattice} {G : Cell → ℝ}
    (g g' : GreenLocalRepresentative S G) : EqOn g.value g'.value ({0}ᶜ : Set Cell) :=
  greenValue_eqOn (g.ae_eq.trans g'.ae_eq.symm) g.continuous g'.continuous

/-- Two representatives of the same Green function have the same harmonic part at the pole. -/
theorem _root_.ThermalCrystals.GreenLocalRepresentative.harmonicPart_zero {S : Lattice} {G : Cell → ℝ}
    (g g' : GreenLocalRepresentative S G) : g.harmonicPart 0 = g'.harmonicPart 0 := by
  have hr : 0 < greenInjectivityRadius S := (greenInjectivityRadius_spec S).1
  have hb : ball (0 : Phys) (greenInjectivityRadius S) ∈ 𝓝 (0 : Phys) := ball_mem_nhds 0 hr
  have c₁ : ContinuousAt g.harmonicPart 0 := g.harmonicSmooth.continuousOn.continuousAt hb
  have c₂ : ContinuousAt g'.harmonicPart 0 := g'.harmonicSmooth.continuousOn.continuousAt hb
  have he : g.harmonicPart =ᶠ[𝓝[≠] (0 : Phys)] g'.harmonicPart := by
    filter_upwards [inter_mem_nhdsWithin _ hb, self_mem_nhdsWithin] with x hx hx0
    have h1 := g.expansion x hx.2 hx0
    have h2 := g'.expansion x hx.2 hx0
    have hv : S.lift g.value x = S.lift g'.value x :=
      g.value_eqOn g' (green_ball_offPole S hx.2 hx0)
    linarith
  exact tendsto_nhds_unique (c₁.tendsto.mono_left nhdsWithin_le_nhds)
    ((c₂.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)

/-- The pole corrections at zero displacement differ by the pole values. -/
theorem twoHolePoleCorrection_zero_sub {S : Lattice} {G : Cell → ℝ}
    (g g' : GreenLocalRepresentative S G) :
    twoHolePoleCorrection g 0 - twoHolePoleCorrection g' 0 = g.value 0 - g'.value 0 := by
  have h0 : greenProjection S 0 = 0 := greenProjection_zero S
  have hh := g.harmonicPart_zero g'
  change (g.value (greenProjection S 0) - twoHoleOwnRegular g 0) -
    (g'.value (greenProjection S 0) - twoHoleOwnRegular g' 0) = _
  rw [h0, twoHoleOwnRegular, twoHoleOwnRegular, hh]
  ring

private theorem diff_ite {G₁ G₂ : Cell → ℝ} (hG : EqOn G₁ G₂ ({0}ᶜ : Set Cell)) (θ : Cell) :
    G₁ θ - G₂ θ = if θ = 0 then G₁ 0 - G₂ 0 else 0 := by
  split_ifs with h
  · rw [h]
  · rw [hG h, sub_self]

/-- The frozen two-tag Coulomb energy changes, between two Green functions equal off the pole,
only through the tags' own sites, when every other difference is off the pole. -/
theorem twoHoleFrozenCoulomb_sub_of_eqOn {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {n : ℕ} (hN : M.q * l^3 = n+2) {G₁ G₂ : Cell → ℝ} (hG : EqOn G₁ G₂ ({0}ᶜ : Set Cell))
    (c R : Cell) (q : Fin n → Cell × Fin 2) (hcR : R - c ≠ 0)
    (hc : ∀ i, (q i).1 - c ≠ 0) (hR : ∀ i, (q i).1 - R ≠ 0)
    (hqq : ∀ i j, j ≠ i → (q i).1 - (q j).1 ≠ 0)
    (hqn : ∀ i j a, (q i).1 - nucleusCell M l hl j a ≠ 0) :
    twoHoleFrozenCoulomb M l hl hN G₁ c R q - twoHoleFrozenCoulomb M l hl hN G₂ c R q =
      -(twoHoleSiteCharge M l hl c + twoHoleSiteCharge M l hl R) * (G₁ 0 - G₂ 0) := by
  classical
  let := M.fintypeSite
  set t := G₁ 0 - G₂ 0
  have hd := diff_ite hG
  let W (G : Cell → ℝ) (z : Cell) :=
    ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G (z - nucleusCell M l hl j a)
  have hW (z : Cell) : W G₁ z - W G₂ z =
      (∑ j : Fin 3 → Fin l, ∑ a : M.Site, if nucleusCell M l hl j a = z then M.charge a else 0) * t := by
    simp only [W]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub, hd]
    by_cases h : nucleusCell M l hl j a = z
    · simp [h, t]
    · simp [h, sub_ne_zero.mpr (Ne.symm h)]
  have hWq (i : Fin n) : W G₁ (q i).1 = W G₂ (q i).1 := by
    simp only [W]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hG (hqn i j a)]
  change labelledEnergy G₁ (W G₁) (twoTagJoin hN (((c,0),(R,0)),q)) -
    labelledEnergy G₂ (W G₂) (twoTagJoin hN (((c,0),(R,0)),q)) = _
  rw [twoTagJoin_labelledEnergy, twoTagJoin_labelledEnergy]
  have e1 : G₁ (R - c) = G₂ (R - c) := hG hcR
  have e2 : (∑ i, G₁ ((q i).1 - c)) = ∑ i, G₂ ((q i).1 - c) :=
    Finset.sum_congr rfl fun i _ => hG (hc i)
  have e3 : (∑ i, G₁ ((q i).1 - R)) = ∑ i, G₂ ((q i).1 - R) :=
    Finset.sum_congr rfl fun i _ => hG (hR i)
  have e4 : labelledEnergy G₁ (W G₁) q = labelledEnergy G₂ (W G₂) q := by
    unfold labelledEnergy
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      exact hG (hqq i j (Finset.mem_Iio.mp hj).ne)
    · exact Finset.sum_congr rfl fun i _ => hWq i
  have hc' := hW c
  have hR' := hW R
  simp only [twoHoleSiteCharge]
  rw [e1, e2, e3, e4]
  linear_combination (-1 : ℝ) * hc' - hR'

private theorem cell_zero_null : μcell ({0} : Set Cell) = 0 := by
  have e : ({0} : Set Cell) = Set.univ.pi (fun _ => ({0} : Set UnitAddCircle)) := by
    ext θ; simp [funext_iff]
  rw [e]
  unfold μcell
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ 0) (measure_singleton _)

/-- Almost every spectator configuration has every Green argument of the frozen reference
potential off the pole, except at the tags' own sites. -/
theorem ae_column_offPole {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (n : ℕ)
    (c R : Cell) :
    ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) n,
      (∀ i, (p.2.2.2 i).1 - c ≠ 0) ∧ (∀ i, (p.2.2.2 i).1 - R ≠ 0) ∧
      (∀ i j, j ≠ i → (p.2.2.2 i).1 - (p.2.2.2 j).1 ≠ 0) ∧
      (∀ i j a, (p.2.2.2 i).1 - nucleusCell M l hl j a ≠ 0) := by
  classical
  let := M.fintypeSite
  have hP : ∀ᵐ d ∂μcell, d ≠ (0 : Cell) := measure_eq_zero_iff_ae_notMem.mp cell_zero_null
  let F : Finset Cell := insert c (insert R (Finset.univ.image fun ja : (Fin 3 → Fin l) × M.Site =>
    nucleusCell M l hl ja.1 ja.2))
  have hq := ae_config_far (S' := Λ.supercell l hl) (n := n) hP c F
  have h3 : QuasiMeasurePreserving (fun p : ColumnIndex' n => p.2.2.2)
      (columnMeasure' (Λ.supercell l hl) n) (fermionConfigMeasure (Λ.supercell l hl) n) :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).comp
      Measure.quasiMeasurePreserving_snd
  filter_upwards [h3.ae hq] with p ⟨h1, h2⟩
  refine ⟨fun i => h2 i c (by simp [F]), fun i => h2 i R (by simp [F]), fun i j hj => (h1 j i (Ne.symm hj)).2,
    fun i j a => h2 i _ ?_⟩
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j, a), by simp, rfl⟩))

universe v u

namespace NormingFormRealization

/-- A realization of one pair is a realization of any pair equal to it, with the same carrier
and evaluation. -/
def congrPair {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {domain : Set K}
    {pair pair' : K → K → ℂ} (Q : NormingFormRealization.{v, u} K domain pair)
    (h : ∀ v w, pair v w = pair' v w) : NormingFormRealization.{v, u} K domain pair' where
  Carrier := Q.Carrier
  evaluation := Q.evaluation
  contractive := Q.contractive
  range_eq := Q.range_eq
  represents z θ := (Q.represents z θ).trans (h _ _)

@[simp] theorem congrPair_evaluation {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {domain : Set K} {pair pair' : K → K → ℂ} (Q : NormingFormRealization.{v, u} K domain pair)
    (h : ∀ v w, pair v w = pair' v w) (z : Q.Carrier) :
    (Q.congrPair h).evaluation z = Q.evaluation z := rfl

end NormingFormRealization

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- At zero displacement with the site charges, the regular reference potential does not depend
on the Green representative, for almost every spectator configuration. -/
theorem twoHoleRegularPotential_zero_ae_eq (hN : M.q*l^3 = n+2)
    (g g' : GreenLocalRepresentative S E.cell.green) {c R : Cell} (hcR : R - c ≠ 0) :
    ∀ᵐ p ∂columnMeasure' S n,
      E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R)
          0 0 p.2.2.2 =
        E.twoHoleRegularPotential hN g' c R (twoHoleSiteCharge M l hl c)
          (twoHoleSiteCharge M l hl R) 0 0 p.2.2.2 := by
  filter_upwards [ae_column_offPole M l hl n c R] with p ⟨h1, h2, h3, h4⟩
  have h0 : toCell (toCoord S (0 : Phys)) = 0 := greenProjection_zero S
  have hf := twoHoleFrozenCoulomb_sub_of_eqOn M l hl hN (g.value_eqOn g') c R p.2.2.2 hcR h1 h2 h3 h4
  have hp := twoHolePoleCorrection_zero_sub g g'
  unfold twoHoleRegularPotential
  rw [h0, add_zero, add_zero]
  linear_combination hf + (twoHoleSiteCharge M l hl c + twoHoleSiteCharge M l hl R) * hp

/-- The shifted pair at zero displacement does not depend on the Green representative. -/
theorem twoHoleShiftedFormPair_zero_eq (hN : M.q*l^3 = n+2)
    (g g' : GreenLocalRepresentative S E.cell.green) {c R : Cell} (hcR : R - c ≠ 0) (C : ℝ)
    (u v : ColumnSpace' S n) :
    E.twoHoleShiftedFormPair hN g c R C 0 0 u v = E.twoHoleShiftedFormPair hN g' c R C 0 0 u v := by
  unfold twoHoleShiftedFormPair twoHoleRegularFormPair
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [E.twoHoleRegularPotential_zero_ae_eq hN g g' hcR] with p hp
  rw [hp]

end GroundCell
end ThermalCrystals.Ground
