import ThermalCrystals.Ground.TagDipole
import ThermalCrystals.Ground.TwoHoleAmplitudeEwald

/-! # First directional derivative of the signed receiver pairing

The raw Green kernel is only locally integrable. Translate the physical
integral and differentiate the compact smooth weight by the convolution
derivative theorem. The normalized physical convolution is then identified
with the field of the spectators and the clamped nuclei. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Convolution

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private greenProjection_add greenProjection_zero from ThermalCrystals.GreenLocalRepresentative
open private integral_smear_add from ThermalCrystals.Ground.TagSmear
open private tagDipole_locallyIntegrable from ThermalCrystals.Ground.TagDipole
open private singleton_smearPotential from ThermalCrystals.Ground.TwoHoleAmplitudeEwald

private theorem receiver_even_fderiv {η : Phys → ℝ} (hd : Differentiable ℝ η)
    (he : Function.Even η) (t u : Phys) :
    fderiv ℝ η (-t) u = -fderiv ℝ η t u := by
  have h := (hd (-t)).hasFDerivAt.comp t
    ((hasFDerivAt_id t).fun_neg)
  have hfun : (η ∘ Neg.neg) = η := funext he
  rw [hfun] at h
  have heq := congrArg (fun D : Phys →L[ℝ] ℝ => D u) h.fderiv
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at heq
  linarith

private theorem receiver_smear_fderiv {η f : Phys → ℝ} {b : ℝ}
    (hη : GreenSmear b η) (hf : LocallyIntegrable f volume) (u : Phys) :
    fderiv ℝ (fun v : Phys => ∫ t, η t * f (v + t)) 0 u =
      -(∫ t, fderiv ℝ η t u * f t) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hcs := hη.hasCompactSupport'
  have hc1 : ContDiff ℝ 1 η := hη.smooth.of_le (by simp)
  have he (t : Phys) : η (-t) = η t := hη.radial (-t) t (norm_neg t)
  have hconv : (fun v : Phys => ∫ t, η t * f (v + t)) = convolution f η L volume := by
    funext v
    change _ = convolution f η (ContinuousLinearMap.mul ℝ ℝ) volume v
    rw [convolution_mul]
    rw [← integral_add_left_eq_self (μ := (volume : Measure Phys))
      (fun t => f t * η (v - t)) v]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [sub_add_cancel_left, he, mul_comm]
  rw [hconv, (hcs.hasFDerivAt_convolution_right L hf hc1 0).fderiv,
    convolution_precompR_apply L hf (hcs.fderiv ℝ) (hc1.continuous_fderiv one_ne_zero) 0 u]
  change convolution f (fun t => fderiv ℝ η t u) (ContinuousLinearMap.mul ℝ ℝ) volume 0 = _
  rw [convolution_mul, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun t => by
    simp only [zero_sub, receiver_even_fderiv (hη.smooth.differentiable (by simp)) he, mul_neg]
    ring)

private theorem receiver_smear_tagPotential_eq {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (η : NeutralSmear) {b : ℝ} (hη : GreenSmear b η.profile) (s : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    let S := Λ.supercell l hl;
    tagPotential M l hl (smearPotential S G η.profile) s q =
      -smearedPotential S G η (clampedCharges M l hl ++ List.ofFn fun i => ((-1 : ℝ), (q i).1)) s := by
  classical
  let _ := M.fintypeSite
  intro S
  let X := clampedCharges M l hl ++ List.ofFn fun i => ((-1 : ℝ), (q i).1)
  let P := smearPotential S G η.profile
  change tagPotential M l hl P s q = -smearedPotential S G η X s
  have heven (w : Cell) : P (-w) = P w := by
    simp only [P, ← smearPotential_congr_ae S (evenGreen_ae hG)]
    exact smearPotential_even S (evenGreen_neg hG)
      (fun x => hη.radial _ _ (norm_neg x)) w
  rw [smearedPotential_sources S hG]
  simp only [X, List.map_append, List.sum_append, singleton_smearPotential,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, neg_one_mul, Finset.sum_neg_distrib]
  have hcl : ((clampedCharges M l hl).map fun p => p.1 * P (s-p.2)).sum =
      ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * P (s - nucleusCell M l hl j a) := by
    simp only [clampedCharges, List.map_map, Finset.sum_map_toList,
      Function.comp_apply, Fintype.sum_prod_type]
    rfl
  have hel : ∑ i, P (s - (q i).1) = ∑ i, P ((q i).1 - s) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show s - (q i).1 = -((q i).1 - s) by abel, heven]
  change tagPotential M l hl P s q = -(((clampedCharges M l hl).map
    fun p => p.1 * P (s-p.2)).sum + -(∑ i, P (s-(q i).1)))
  rw [hcl, hel]
  unfold tagPotential
  ring

private theorem receiver_chart_fderiv (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (X : List (ℝ × Cell)) (z u : Phys) :
    fderiv ℝ (fun v : Phys => -smearedPotential S G η X
      (toCell (toCoord S z + toCoord S v))) 0 u =
      ⟪neutralField S G η X (greenProjection S z), u⟫_ℝ := by
  have hgrad := smeared_chart_gradient S hG η X (toCoord S z) (0 : Phys)
  have hzero : toCell (toCoord S z + toCoord S 0) = greenProjection S z := by
    change greenProjection S z + greenProjection S 0 = _
    rw [greenProjection_zero, add_zero]
  rw [hzero] at hgrad
  have hd := congrArg (fun x : Phys => ⟪x, u⟫_ℝ) hgrad
  rw [inner_gradient_left, inner_neg_left] at hd
  change fderiv ℝ (-(fun v : Phys => smearedPotential S G η X
    (toCell (toCoord S z + toCoord S v)))) 0 u = _
  rw [fderiv_neg, neg_apply, hd, neg_neg]

/-- The physical derivative packet pairs with the electric field generated
by the spectators and the replicated nuclei, excluding only the selected
particle. The minus sign is outside the raw Coulomb pairing. -/
theorem receiver_derivative_tagPairing_eq_field {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (η : NeutralSmear) {b : ℝ} (hη : GreenSmear b η.profile) (z u : Phys)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    let S := Λ.supercell l hl;
    -(∫ t, fderiv ℝ η.profile t u * tagPotential M l hl G (greenProjection S (z + t)) q) =
      ⟪neutralField S G η (clampedCharges M l hl ++ List.ofFn fun i => ((-1 : ℝ), (q i).1))
        (greenProjection S z), u⟫_ℝ := by
  classical
  let _ := M.fintypeSite
  intro S
  let X := clampedCharges M l hl ++ List.ofFn fun i => ((-1 : ℝ), (q i).1)
  let θ := greenProjection S z
  let F (t : Phys) := tagPotential M l hl G (θ + greenProjection S t) q
  have hF : LocallyIntegrable F volume := tagDipole_locallyIntegrable M hl hG.1 θ q
  have hsm :
      (fun v : Phys => ∫ t, η.profile t * F (v + t)) =
        fun v => -smearedPotential S G η X (toCell (toCoord S z + toCoord S v)) := by
    funext v
    simp only [F, greenProjection_add, ← add_assoc]
    rw [(integral_smear_tagPotential M hl hG.1 hη (θ + greenProjection S v) q).2,
      receiver_smear_tagPotential_eq M hl hG η hη]
    rw [← greenProjection_add]
    change -smearedPotential S G η X (greenProjection S (z + v)) = _
    rw [greenProjection_add]
    rfl
  have hconv := receiver_smear_fderiv hη hF u
  rw [hsm, receiver_chart_fderiv S hG η X z u] at hconv
  change -(∫ t, fderiv ℝ η.profile t u *
    tagPotential M l hl G (greenProjection S (z + t)) q) =
      ⟪neutralField S G η X θ, u⟫_ℝ
  simp_rw [greenProjection_add]
  exact hconv.symm

/-- The singleton electron field is the gradient of the positive unit
potential, so its component is the negative raw Green derivative pairing. -/
theorem receiver_derivative_greenPairing_eq_electron (S : Lattice)
    {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear) {b : ℝ}
    (hη : GreenSmear b η.profile) (z y u : Phys) :
    -(∫ t, fderiv ℝ η.profile t u * S.lift G (z - y + t)) =
      ⟪neutralField S G η [((-1 : ℝ), greenProjection S y)] (greenProjection S z), u⟫_ℝ := by
  let θ := greenProjection S (z - y)
  let F (t : Phys) := G (θ + greenProjection S t)
  let X := [((-1 : ℝ), greenProjection S y)]
  have hf : LocallyIntegrable F volume :=
    locallyIntegrable_lift_of_cell S ((hG.1.comp_add_left θ).smul_measure ENNReal.ofReal_ne_top)
  have heq :
      (fun v : Phys => ∫ t, η.profile t * F (v + t)) =
        fun v => -smearedPotential S G η X (toCell (toCoord S z + toCoord S v)) := by
    funext v
    simp only [F, greenProjection_add, ← add_assoc]
    rw [(integral_smear_add hG.1 hη (θ + greenProjection S v)).2,
      smearedPotential_sources S hG]
    simp only [X, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      neg_one_mul, singleton_smearPotential, neg_neg]
    congr 1
    change θ + greenProjection S v = greenProjection S z + greenProjection S v - greenProjection S y
    rw [show θ = greenProjection S z - greenProjection S y from PhysicalBoundary.greenProjection_sub S z y]
    abel
  have h := receiver_smear_fderiv hη hf u
  rw [heq, receiver_chart_fderiv S hG η X z u] at h
  change -(∫ t, fderiv ℝ η.profile t u * G (greenProjection S (z - y + t))) =
      ⟪neutralField S G η X (greenProjection S z), u⟫_ℝ
  simp_rw [greenProjection_add]
  exact h.symm

end ThermalCrystals.Ground
