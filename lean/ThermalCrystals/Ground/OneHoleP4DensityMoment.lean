import Mathlib.Algebra.Order.Chebyshev
import ThermalCrystals.Ground.OneHoleP4Cutoff

/-! # The physical density-weighted quartic estimate at each centre -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary SpectatorSymbol Transport FieldWeightedJets
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

/-- The vector electronic field evaluated at the independent physical
observation centre, with every electronic coordinate mobile. -/
def p4ElectronField (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) {N : ℕ}
    (z : Phys) (q : SectorConfig N) : Phys :=
  neutralField S G η (electronCharges q) (greenProjection S z)

private theorem evenMoment_component_le (pwr : ℕ) {v : Phys} (d : Fin 3) :
    v d ^ (2*pwr+4) ≤ ‖v‖^(2*pwr+4) := by
  have hEven : Even (2*pwr+4) := ⟨pwr+2, by omega⟩
  rw [← abs_of_nonneg (hEven.pow_nonneg (v d)), abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v d) _

private theorem evenMoment_vector_le (pwr : ℕ) (v : Phys) :
    ‖v‖^(2*pwr+4) ≤ (3:ℝ)^(pwr+1) * ∑ d : Fin 3, v d^(2*pwr+4) := by
  have h := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3)))
    (f := fun d => v d ^ 2) (fun d _ => sq_nonneg (v d)) (pwr+1)
  have he : 2*(pwr+1+1) = 2*pwr+4 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ← pow_mul, he] at h
  rw [← he, pow_mul, EuclideanSpace.real_norm_sq_eq, he]
  exact h

/-- The actual electronic density-weighted even moment has an
arbitrarily small pure-power coefficient at every independent
observation centre. Both the level mixture and the vector components
are summed. No spatial Gauss absorption or chart transfer is used. -/
theorem oneHole_even_ground_density_young (pwr : ℕ) {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ b : ℝ} (hη : GreenSmear b η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hbδ : 2 * b ≤ δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ H ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (z : Phys),
        let S := Λ.supercell l hl;
        let n := p4ElectronDensity S η z;
        let Y := p4ElectronField S E.cell.green η z;
        (∫ q, (n q)^2 * ‖Y q‖^(2*pwr+4) ∂E.configurationLaw) ≤
          ε * (∫ q, ‖Y q‖^(2*pwr+4) ∂E.configurationLaw) + H := by
  have hb := hη.radius_pos
  obtain ⟨P, hP, hdens⟩ := oneHole_p4_density_le_occupation η hη
  obtain ⟨R, hR, hmix⟩ := oneHole_even_ground_component_young pwr M η hη hδ hsep hbδ (2*b) (by positivity)
  obtain ⟨B, hB, hcut⟩ := oneHole_p4_patch_cutoff hb
  let W : ℝ := 3^(pwr+1)
  let U := W*(P^2+1)
  let e := ε/(3*U)
  have hU : 0 < U := by dsimp [U]; positivity
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨H, hH, L, hL⟩ := hmix B hB e he
  obtain ⟨Lfit, hfit⟩ := chartFits_supercell Λ (2*b)
  refine ⟨3*U*H, by positivity, max L Lfit, ?_⟩
  intro l hl hsize E z S n Y
  have hf := hfit l hl ((le_max_right L Lfit).trans hsize)
  obtain ⟨χ, hχ⟩ := hcut S z hR hf
  let μ := E.configurationLaw
  let A := fun q : SectorConfig (M.q*l^3) => ∑ i, χ.cutoff (q i).1 ^ 2
  let F := fun d q => Y q d
  let Z := fun q => ‖Y q‖^(2*pwr+4)
  let J := fun d q => A q * (1+A q) * (F d q)^(2*pwr+4)
  have hA0 (q) : 0 ≤ A q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAc : Continuous A := by
    have hχc : Continuous χ.cutoff :=
      (greenProjection_openQuotient S).isQuotientMap.continuous_iff.mpr χ.smooth.continuous
    exact continuous_finsetSum _ fun i _ =>
      (hχc.comp (continuous_fst.comp (continuous_apply i))).pow 2
  have hFc (d) : Continuous (F d) := by
    exact (rep S _ (p4_electronic_component_smooth S E.cell.green_eq η z d _)).continuous
  have hZeq (q) : Z q = (∑ d : Fin 3, (F d q)^2)^(pwr+2) := by
    have he : 2*(pwr+2) = 2*pwr+4 := by omega
    dsimp only [Z]
    rw [← he, pow_mul, EuclideanSpace.real_norm_sq_eq]
  have hZc : Continuous Z := by
    rw [show Z = (fun q => (∑ d : Fin 3, (F d q)^2)^(pwr+2)) from funext hZeq]
    exact (continuous_finsetSum _ fun d _ => (hFc d).pow 2).pow (pwr+2)
  have hni : Continuous n := by
    unfold n p4ElectronDensity
    have hc := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
    refine continuous_finsetSum _ fun i _ => hc.comp ?_
    have hcoord : Continuous (fun q : SectorConfig (M.q*l^3) => (q i).1) :=
      continuous_fst.comp (continuous_apply i)
    exact continuous_const.sub hcoord
  have hIZ : Integrable Z μ := hZc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIF (d) : Integrable (fun q => (F d q)^(2*pwr+4)) μ :=
    ((hFc d).pow (2*pwr+4)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIJ (d) : Integrable (J d) μ :=
    ((hAc.mul (continuous_const.add hAc)).mul ((hFc d).pow (2*pwr+4))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hLeft : Integrable (fun q => (n q)^2 * Z q) μ :=
    ((hni.pow 2).mul hZc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hden (q) : n q ^ 2 ≤ P^2 * (A q * (1+A q)) := by
    have hn := hdens S z hf q
    simp only [← hχ] at hn
    change 0 ≤ n q ∧ n q ≤ P * A q at hn
    have h := pow_le_pow_left₀ hn.1 hn.2 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hA0 q]) (sq_nonneg _))
  have hp (q) : n q ^ 2 * Z q ≤ U * ∑ d : Fin 3, J d q := by
    have hz := evenMoment_vector_le pwr (Y q)
    change Z q ≤ W * ∑ d, (F d q)^(2*pwr+4) at hz
    have hJ0 : 0 ≤ ∑ d : Fin 3, J d q := Finset.sum_nonneg fun d _ =>
      mul_nonneg (mul_nonneg (hA0 q) (add_nonneg zero_le_one (hA0 q))) ((show Even (2*pwr+4) from ⟨pwr+2, by omega⟩).pow_nonneg _)
    calc
      _ ≤ (P^2 * (A q * (1+A q))) * (W * ∑ d : Fin 3, (F d q)^(2*pwr+4)) :=
        mul_le_mul (hden q) hz (by dsimp only [Z]; positivity)
          (mul_nonneg (sq_nonneg _) (mul_nonneg (hA0 q) (add_nonneg zero_le_one (hA0 q))))
      _ = (W*P^2) * ∑ d : Fin 3, J d q := by simp only [J, ← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [U]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity : 0 ≤ W)) hJ0
  have hmoment := integral_mono hLeft ((integrable_finsetSum _ fun d _ => hIJ d).const_mul U) hp
  rw [integral_const_mul, integral_finsetSum _ (fun d _ => hIJ d)] at hmoment
  have hOne (d : Fin 3) : (∫ q, J d q ∂μ) ≤ e * (∫ q, Z q ∂μ) + H := by
    have hJ := hL l hl ((le_max_left L Lfit).trans hsize) E z χ d
    have hF := integral_mono (hIF d) hIZ (fun q => evenMoment_component_le pwr d)
    exact hJ.trans (add_le_add (mul_le_mul_of_nonneg_left hF he.le) le_rfl)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun d _ => hOne d)
  have hlast : U * (3 * (e * (∫ q, Z q ∂μ) + H)) =
      ε * (∫ q, Z q ∂μ) + 3*U*H := by
    have ht : 3*U*e = ε := by dsimp only [e]; field_simp
    linear_combination (∫ q, Z q ∂μ) * ht
  refine hmoment.trans ?_
  simpa only [hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hsum hU.le

end ThermalCrystals.Ground
