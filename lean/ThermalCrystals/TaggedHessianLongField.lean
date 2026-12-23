module

public import ThermalCrystals.OrientedWardIncrement

/-! # The change of the smeared Coulomb energy in short moves

The change of the smeared Coulomb energy when an electron moves over a distance `h` is bounded by
`h` times the norm of the electric field near it. Summed over the small cubes, the field energy
enters only once. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal Convolution
namespace ThermalCrystals.Interacting
open CubePartition

/-- The squared change of the smeared Coulomb energy, averaged over the new position in each small
cube and summed over the cubes and the electrons, times the count `K`, is at most `C h₀²` times
the field energy in the region `O` plus `C h₀⁴`, for `h = h₀ / K`. -/
theorem tagged_long_anchor_square (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0:ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (x : SectorConfig (M.q*l^3)) (p : Fin 3 → ℝ) (R h₀ K : ℝ) {O : Set Phys},
      let S := Λ.supercell l hl
      let b := toCell p
      let h := h₀/K
      let labels' := labels R h
      let φ := fullSmearChart B η x p
      let w := fun c (i : Fin (M.q*l^3)) => theta S b h c (x i).1
      let I := fun (i : Fin (M.q*l^3)) (z : Phys) =>
        let y := inputPoint S b (x i).1
        let H := S.lift (fun q => coulomb M l hl B.green (moveTag x i q))
        let V := η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] H
        ∫ t, V (fromCoord S p+t) * (η.profile (t-z) - η.profile (t-y))
      0 < h₀ → 1 ≤ K → IsCompact O → electronCount (patch S b R h₀) x ≤ K →
      (∀ c ∈ labels', ∀ v ∈ Metric.closedBall (center h c) (4*h), ∀ t ∈ tsupport η.profile, v-t ∈ O) →
      ∀ (P : FourierMode → Measure Phys), (∀ c, IsProbabilityMeasure (P c)) →
      (∀ c ∈ labels', ∀ᵐ z ∂P c, z ∈ Metric.closedBall (center h c) (4*h)) →
      ENNReal.ofReal K * (∑ c ∈ labels', ∑ i, ENNReal.ofReal ((w c i)^2) *
        ∫⁻ z, ENNReal.ofReal ((I i z)^2) ∂P c) ≤
      ENNReal.ofReal (125*(128*h₀^2*smearMass η.profile*fieldEnergy O φ + C*h₀^4)) := by
  obtain ⟨C,hC,work⟩ := uniform_restored_force_square Λ η
  refine ⟨C,hC,?_⟩
  intro M l hl β B x p R h₀ K O S b h F φ w I hh₀ hK hc cap collar P prob anchor
  have pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hh : 0 < h := div_pos hh₀ pos
  have small : h ≤ h₀ := div_le_self hh₀.le hK
  let T := 128*h^2*smearMass η.profile*fieldEnergy O φ + C*h^4
  have m : 0 ≤ smearMass η.profile := integral_nonneg (fun _ => sq_nonneg _)
  have e : 0 ≤ fieldEnergy O φ := integral_nonneg (fun _ => sq_nonneg _)
  have t : 0 ≤ T := by dsimp only [T]; positivity
  have one (c) (hc' : c ∈ F) (i) : ENNReal.ofReal ((w c i)^2) * (∫⁻ z, ENNReal.ofReal ((I i z)^2) ∂P c) ≤
      ENNReal.ofReal ((w c i)^2*T) := by
    by_cases hz : w c i = 0
    · simp [hz]
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    apply mul_le_mul_right
    let := prob c
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal T ∂P c := by
        apply lintegral_mono_ae
        filter_upwards [anchor c hc'] with z hzy
        apply ENNReal.ofReal_le_ofReal
        exact (show I i z = _ from (shell_input_restoredMove_eq_smeared_coulomb_increment B η x i p z).symm) ▸
          work M l hl β B x p hc hh c (input_in_ball hh hz) hzy (collar c hc')
      _ = _ := by simp
  have added : ∑ c ∈ F, ∑ i, ENNReal.ofReal ((w c i)^2*T) = ENNReal.ofReal ((∑ c ∈ F, tagWeight S b h c x)*T) := by
    simp only [tagWeight,Finset.sum_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) t))]
    apply Finset.sum_congr rfl
    intro c _
    exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) t)).symm
  apply (mul_le_mul_right (Finset.sum_le_sum (fun c hc' => Finset.sum_le_sum (fun i _ => one c hc' i))) (ENNReal.ofReal K)).trans
  rw [added, ← ENNReal.ofReal_mul pos.le]
  apply ENNReal.ofReal_le_ofReal
  have tiles := (tags_overlap S b R h h₀ hh small x).trans (mul_le_mul_of_nonneg_left cap (by norm_num : 0 ≤ (125:ℝ)))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tiles t) pos.le).trans
  change K * (125*K*T) ≤ _
  have kh : K*h = h₀ := by dsimp [h]; field_simp
  have kh2 : K^2*h^2 = h₀^2 := by rw [←mul_pow,kh]
  have sh2 := pow_le_pow_left₀ hh.le small 2
  calc
    _ = 125*(128*(K^2*h^2)*smearMass η.profile*fieldEnergy O φ + C*(K^2*h^2)*h^2) := by dsimp [T]; ring
    _ ≤ 125*(128*h₀^2*smearMass η.profile*fieldEnergy O φ + C*h₀^2*h₀^2) := by
      rw [kh2]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left sh2 (mul_nonneg hC (sq_nonneg h₀))) _) (by norm_num)
    _ = _ := by ring

end ThermalCrystals.Interacting
