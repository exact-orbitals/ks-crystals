import ThermalCrystals.Ground.OneHoleResidualAnnularExteriorSource

/-! # The literal one-hole mask as the auxiliary spectator collar -/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary PhysicalSpectator GateKinetic Transport FieldWeightedJets
open private oneHoleFactorDeriv oneHoleFactorSecondDeriv oneHoleFactorDeriv_proj
  oneHoleFactorAlong from ThermalCrystals.Ground.OneHoleFrozenForm
open private oneHoleFactorSecondDeriv_eq_axis from ThermalCrystals.Ground.OneHoleResidualMaskBounds
open private greenProjection_openQuotient greenProjection_zero
  from ThermalCrystals.GreenLocalRepresentative
open private exists_mem_of_taggedCount_ne_zero from ThermalCrystals.Ground.FieldWeightedJetMaskAndEval

private theorem inside_factor (S : Lattice) (z θ : Cell) {d : ℝ} (hd : 0 < d)
    (inside : dist z θ < 2*d) (j : Fin 3) :
    oneHoleFactorDeriv S z d j θ = 0 ∧ oneHoleFactorSecondDeriv S z d j θ = 0 := by
  obtain ⟨x, rfl⟩ := (greenProjection_openQuotient S).surjective θ
  let e : Phys := EuclideanSpace.single j (1:ℝ)
  let g : ℝ → Cell := fun t => greenProjection S (t • e) + greenProjection S x
  have cont : Continuous g :=
    ((greenProjection_openQuotient S).continuous.comp (continuous_id.smul continuous_const)).add_const _
  have near : ∀ᶠ t in 𝓝 (0:ℝ), dist z (g t) < 2*d := by
    apply (isOpen_lt (continuous_const.dist cont) continuous_const).mem_nhds
    simpa only [mem_ofPred_eq, g, zero_smul, greenProjection_zero, zero_add] using inside
  have eq : holeFactor z d ∘ g =ᶠ[𝓝 (0:ℝ)] fun _ => 0 :=
    near.mono fun _ h => holeFactor_eq_zero hd h
  constructor
  · have h : deriv (fun t => holeFactor z d (g t)) 0 = 0 := by
      change deriv (holeFactor z d ∘ g) 0 = 0
      rw [eq.deriv_eq, deriv_const]
    rw [oneHoleFactorDeriv_proj]
    have first := (oneHoleFactorAlong S z d j x 0).deriv
    exact (by simpa only [zero_smul, zero_add] using first.symm :
      fderiv ℝ (oneHoleFactorPhys S z d) x e = deriv (fun t => holeFactor z d (g t)) 0).trans h
  · rw [oneHoleFactorSecondDeriv_eq_axis]
    simpa only [Function.comp_def, g, e, deriv_const', deriv_const] using eq.deriv.deriv_eq

private theorem inside_product (S : Lattice) (z : Cell) {d : ℝ} (hd : 0 < d)
    {n : ℕ} (q : SectorConfig n) (m : Fin n) (inside : dist z (q m).1 < 2*d) :
    let D := oneHoleSmoothDerivatives S n z d
    oneHoleSmoothRep z d n q = 0 ∧ ∀ i j, D.d i j q = 0 ∧ D.dd i j q = 0 := by
  intro D
  have zero := holeFactor_eq_zero hd inside
  refine ⟨oneHoleSmoothSymbol_eq_zero (p := (0,0,q)) hd (fun hp => inside.not_ge (hp m)), ?_⟩
  intro i j
  let p := ∏ u ∈ Finset.univ.erase i, holeFactor z d (q u).1
  change p * oneHoleFactorDeriv S z d j (q i).1 = 0 ∧
    p * oneHoleFactorSecondDeriv S z d j (q i).1 = 0
  by_cases hi : m = i
  · subst m
    obtain ⟨h₁, h₂⟩ := inside_factor S z (q i).1 hd inside j
    simp only [h₁, h₂, mul_zero, and_self]
  · have hp : p = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) zero
    simp only [hp, zero_mul, and_self]

/-- These are the value and derivative fields of the collar at the actual
reduced width. The derivative caps are chosen before the cell and sector. -/
theorem literal_collar (Λ : Lattice) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
    ∀ (l : ℕ) (hl : 1 ≤ l) (c : Phys) (n : ℕ),
      let S := Λ.supercell l hl
      let z := cellPoint S c
      let d := δ/(l:ℝ)
      let D := oneHoleSmoothDerivatives S n z d
      let A := radialCoreBall S c (oneHolePhysRadius Λ δ)
      let B := radialCoreBall S c (s3aBoxConst Λ * (2*δ))
      (∀ q : SectorConfig n, taggedCount A q ≠ 0 →
        oneHoleSmoothRep z d n q = 0 ∧ ∀ i j, D.d i j q = 0 ∧ D.dd i j q = 0) ∧
      ∀ i j (q : SectorConfig n),
        |D.d i j q| ≤ M₁ * B.indicator (fun _ => (1:ℝ)) (q i).1 ∧
        |D.dd i j q| ≤ M₂ * B.indicator (fun _ => (1:ℝ)) (q i).1 := by
  obtain ⟨P, hP, first⟩ := oneHoleSmoothFirstDerivatives_grad_sq_le
  obtain ⟨R, hR, second⟩ := oneHole_residual_mask_second_bound
  refine ⟨Real.sqrt (P * ‖toCoordCLM Λ‖^2 / δ^2), R * (‖toCoordCLM Λ‖ / δ)^2,
    Real.sqrt_nonneg _, by positivity, ?_⟩
  intro l hl c n S z d D A B
  constructor
  · intro q hit
    obtain ⟨m, hm⟩ := exists_mem_of_taggedCount_ne_zero hit
    have near := radialCoreBall_subset_oneHoleBall hl (c := c)
      (mul_oneHolePhysRadius_lt_two_mul Λ hδ) hm
    exact inside_product S z (div_pos hδ (Nat.cast_pos.mpr hl)) q m
      (by rw [dist_comm]; exact mem_ball.mp near)
  · intro i j q
    by_cases hi : (q i).1 ∈ B
    · rw [indicator_of_mem hi, mul_one, mul_one]
      refine ⟨Real.le_sqrt_of_sq_le ?_, (second Λ l hl n c hδ i j q).1⟩
      rw [sq_abs]
      calc
        (D.d i j q)^2 ≤ ∑ v, (D.d i v q)^2 :=
          Finset.single_le_sum (f := fun v => (D.d i v q)^2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ u, ∑ v, (D.d u v q)^2 :=
          Finset.single_le_sum (f := fun u => ∑ v, (D.d u v q)^2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ ≤ _ := first Λ l hl z δ hδ n q
    · have hz : D.d i j q = 0 ∧ D.dd i j q = 0 := outside_derivatives hl c hδ i j q hi
      simp [hi, hz.1, hz.2]

end ThermalCrystals.Ground.AnnularResidual
