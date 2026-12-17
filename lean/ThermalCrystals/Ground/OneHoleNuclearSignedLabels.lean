import ThermalCrystals.Ground.OneHoleNuclearSignedBank
import ThermalCrystals.Ground.ColumnSignedAntisymm
import ThermalCrystals.Ground.TwoHoleFieldMoment

/-! # Exchange the selected label before using a field moment

The field price sees two capped counts. The integrated new-position
pole sees one capped count and one ordinary local mass. This avoids
both a higher field moment and a fourth shell power.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic Transport
open private gated_density from ThermalCrystals.Ground.OneHoleNuclearSignedBank
open private fieldEnergy_measurable from ThermalCrystals.Ground.TwoHoleFieldMoment

private theorem label_scalar {t m g K : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (hs : t ≤ m) (hg : g^2 ≤ 1) (cap : g ≠ 0 → 1 + m ≤ K)
    (D T : ℝ≥0∞) :
    ENNReal.ofReal t * (ENNReal.ofReal (1+m) * (D + T) * ENNReal.ofReal (g^2)) ≤
      ENNReal.ofReal (K^2) * D + ENNReal.ofReal (K*m) * T := by
  by_cases h : g = 0
  · simp [h]
  have hk := cap h
  have hK : 0 ≤ K := by linarith
  have h1 : t * (1+m) * g^2 ≤ K*m := by
    refine (mul_le_of_le_one_right (mul_nonneg ht (by linarith : 0 ≤ 1+m)) hg).trans ?_
    rw [mul_comm K]
    exact mul_le_mul hs hk (by linarith) hm
  have h2 : t * (1+m) * g^2 ≤ K^2 :=
    h1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hK)
  calc
    _ = ENNReal.ofReal (t*(1+m)*g^2) * (D+T) := by
      rw [ENNReal.ofReal_mul (mul_nonneg ht (by linarith : 0 ≤ 1+m)), ENNReal.ofReal_mul ht]
      ac_rfl
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) le_rfl)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl)

/-- Apply to the first integral in oneHoleNuclear_signed_bank. D is
the smeared field with its uniform self correction. T incorporates
the integrated anchor price. Both numerical factors are retained. -/
theorem oneHoleNuclear_signed_labels {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c y : Phys) (σ : Fin 2)
    (hN : 1 ≤ spectators M l) {a r₀ : ℝ} (ha : 0 < a)
    (hw : WindowFit (Λ.supercell l hl) a) (hr₀ : 0 < r₀)
    (fit : ChartFits (Λ.supercell l hl) (2*r₀)) (wide : 2*r₀ ≤ a/2)
    (η : NeutralSmear) (A : ℝ) (j : ℕ) (T : ℝ≥0∞)
    (u : FermionSpace (Λ.supercell l hl) (spectators M l)) :
    let L := Λ.supercell l hl
    let m := spectators M l
    let U := countWindow L y (a/2)
    let μ := spaceSpinMeasure L (Prod.fst ⁻¹' U)
    let θ := (oneHoleNuclear_original_profile L hr₀ y fit).val
    let χ := (physicalCountProfile L y (mul_pos two_pos ha)).val
    let K := weightedShellCap j
    let X := fun q => tagJoin (particles_succ M hl) ((cellPoint L c,σ),q)
    let F := fun q => WardShell.fieldEnergy (closedBall (y-c) (2*a))
      (smearChart L E.cell.green η (chargeList M hl (X q)) (toCoord L c))
    let D := fun q => μ * ENNReal.ofReal (8*a^2*WardShell.smearMass η.profile * F q + 32*A^2*a^4)
    let v := physicalShell L m χ j u
    (m : ℝ≥0∞) * (∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q) * (θ (q ⟨0,hN⟩).1)^2) *
        (2 * D q + 2 * (2 * T)) * ‖v.val q‖ₑ^2 ∂fermionConfigMeasure L m) ≤
      ∫⁻ q, (ENNReal.ofReal (K^2) * (2 * D q) +
        ENNReal.ofReal (K * taggedCount U q) * (2 * (2 * T))) *
        ‖u.val q‖ₑ^2 ∂fermionConfigMeasure L m := by
  intro L m U μ θ χ K X F D v
  let G (q : SectorConfig m) := shellGate j (∑ i, χ (q i).1)
  let W (q : SectorConfig m) := ENNReal.ofReal (1 + taggedCount U q) *
    (2 * D q + 2 * (2 * T)) * ENNReal.ofReal (G q^2)
  let b (x : Cell) := ENNReal.ofReal (θ x ^ 2)
  have mx : Measurable X := (tagJoin (particles_succ M hl)).measurable.comp
    (measurable_const.prodMk measurable_id)
  have mf : Measurable F := (fieldEnergy_measurable E η (isCompact_closedBall (y-c) (2*a))
    (toCoord L c)).comp mx
  have md : Measurable D := (((mf.const_mul _).add_const _).ennreal_ofReal).const_mul _
  have mg : Measurable G := (shellGate_smooth j).continuous.measurable.comp
    (Finset.measurable_sum _ fun t _ => χ.continuous.measurable.comp
      (measurable_fst.comp (measurable_pi_apply t)))
  have mc : Measurable (taggedCount (N := m) U) :=
    measurable_taggedCount (measurableSet_radialCoreBall _ _ _)
  have mw : Measurable W := (((mc.const_add 1).ennreal_ofReal).mul
    ((md.const_mul 2).add_const _)).mul (mg.pow_const 2).ennreal_ofReal
  have perm (q : SectorConfig m) (π : Equiv.Perm (Fin m)) : W (q ∘ π) = W q := by
    have eq : F (q ∘ π) = F q := by
      change WardShell.fieldEnergy _ (fullSmearChart E.cell η (X (q ∘ π)) _) =
        WardShell.fieldEnergy _ (fullSmearChart E.cell η (X q) _)
      unfold X
      rw [tagJoin_comp_spectatorLiftPerm, fullSmearChart_perm]
    have eg : G (q ∘ π) = G q := congrArg (shellGate j) (Equiv.sum_comp π fun i => χ (q i).1)
    simp only [W, D, PhysicalBoundary.taggedCount_perm, eq, eg]
  have symm := lintegral_tag_symmetrize L hN b (θ.continuous.measurable.pow_const 2).ennreal_ofReal
    W mw perm u.val u.property
  refine le_trans (le_of_eq (Eq.trans ?_ symm)) ?_
  · apply congrArg (fun r : ℝ≥0∞ => (m : ℝ≥0∞) * r)
    apply lintegral_congr_ae
    filter_upwards [gated_density χ j u] with q hq
    change ‖v.val q‖ₑ^2 = ENNReal.ofReal (G q^2) * ‖u.val q‖ₑ^2 at hq
    rw [hq, ENNReal.ofReal_mul (add_nonneg zero_le_one (taggedCount_le U q).1)]
    unfold W b
    ac_rfl
  refine lintegral_mono fun q => mul_le_mul' ?_ le_rfl
  have ht (i : Fin m) : (θ (q i).1)^2 ≤ U.indicator (fun _ => (1:ℝ)) (q i).1 := by
    by_cases h : (q i).1 ∈ U
    · rw [indicator_of_mem h]
      exact (sq_le_one_iff₀ (s3aNuclearCutoff_nonneg L hr₀ y _)).mpr
        (s3aNuclearCutoff_le_one L hr₀ y _)
    · have hoff : (q i).1 ∉ radialCoreBall L y (2*r₀) :=
        fun hit => h (image_mono (closedBall_subset_closedBall (by linarith : 2*r₀ ≤ 2*(a/2))) hit)
      have he : θ (q i).1 = 0 := s3aNuclearCutoff_eq_zero_of_notMem L hr₀ y hoff
      simp [he, h]
  have hsum : (∑ i, (θ (q i).1)^2) ≤ taggedCount U q := by
    rw [PhysicalBoundary.taggedCount_eq_sum]
    exact Finset.sum_le_sum fun i _ => ht i
  have cap (hg : G q ≠ 0) : 1 + taggedCount U q ≤ K :=
    (oneHoleNuclear_promoted_cap (M := M) (hl := hl) hN (cellPoint L c,σ) q y ha
      (by linarith [hw.fit]) j hg).1
  have hg : G q ∈ Icc (0:ℝ) 1 := shellProfile_range _
  unfold b
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact label_scalar (Finset.sum_nonneg fun _ _ => sq_nonneg _) (taggedCount_le U q).1
    hsum (pow_le_one₀ hg.1 hg.2) cap _ _

end ThermalCrystals.Ground
