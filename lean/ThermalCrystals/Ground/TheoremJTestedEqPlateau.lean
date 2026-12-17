import ThermalCrystals.Ground.GenericTwoTagExteriorMask

/-! # The frozen two-tag form does not see the smooth mask on its plateau

If a test `Θ` is fixed by the smooth exterior mask `J`, then `J` can be inserted in the
second argument of the frozen two-tag form at no cost. The multiplier has values in
`[0, 1]`, so its derivatives vanish where it equals `1`. A fixed vector lives where the
multiplier is `1`, and so does its gradient. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.GateKinetic
open PhysicalBoundary
open private kin_by_first from ThermalCrystals.Ground.TwoHoleMultiplierIMS
open private shift from ThermalCrystals.WardAbsorptionPilot
open private toCell_toCoord_zero from ThermalCrystals.Ground.GenericTwoTagExteriorMask

variable {N : ℕ} {S : Lattice} {g : Rep N}

/-- A first derivative of a multiplier bounded by `1` vanishes where the multiplier is `1`. -/
theorem FirstDerivatives.d_eq_zero_of_eq_one (G : FirstDerivatives S g) (hle : ∀ q, g q ≤ 1)
    {q : SectorConfig N} (hq : g q = 1) (i : Fin N) (j : Fin 3) : G.d i j q = 0 := by
  have h0 : shift S i j 0 q = q := by
    funext k
    refine Prod.ext ?_ rfl
    simp [shift, sectorDisplace, sectorAxis, toCell_toCoord_zero]
  have hd := G.first i j q 0
  rw [h0] at hd
  refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun r => ?_) hd
  change g (shift S i j r q) ≤ g (shift S i j 0 q)
  rw [h0, hq]
  exact hle _

/-- A vector fixed by a multiplier bounded by `1` is annihilated by its derivatives. -/
theorem FirstDerivatives.mult_d_of_fixed (G : FirstDerivatives S g) (hle : ∀ q, g q ≤ 1)
    {u : SpaceSpinL2 S N} (hu : mult S g u = u) (i : Fin N) (j : Fin 3) :
    mult S (G.d i j) u = 0 := by
  have hfix := mult_ae S g u
  rw [hu] at hfix
  apply Lp.ext
  filter_upwards [mult_ae S (G.d i j) u, Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N), hfix]
    with x h hz hx
  rw [h, hz]
  by_cases hux : u x = 0
  · simp [hux]
  · have hg : g x = 1 := by
      have : ((g x : ℂ) - 1) * u x = 0 := by rw [sub_mul, ← hx]; ring
      have h1 := (mul_eq_zero.mp this).resolve_right hux
      exact_mod_cast sub_eq_zero.mp h1
    simp [G.d_eq_zero_of_eq_one hle hg i j]

/-- The kinetic pairing of a fixed `H¹` vector does not see the multiplier on the other side. -/
theorem FirstDerivatives.sectorKin_mult_of_fixed (G : FirstDerivatives S g) (hle : ∀ q, g q ≤ 1)
    {f h : SpaceSpinL2 S N} (hf : sectorMemH1 S f) (hfix : mult S g f = f) (hh : sectorMemH1 S h) :
    sectorKin S f (mult S g h) = sectorKin S f h := by
  obtain ⟨hgh, first⟩ := G.mult_H1 h hh
  obtain ⟨_, firstf⟩ := G.mult_H1 f hf
  have row (i : Fin N) (j : Fin 3) :
      inner ℂ (hardySectorGradient S f i j) (hardySectorGradient S (mult S g h) i j) =
        inner ℂ (hardySectorGradient S f i j) (hardySectorGradient S h i j) := by
    have hdf : mult S (G.d i j) f = 0 := G.mult_d_of_fixed hle hfix i j
    have hgrad : mult S g (hardySectorGradient S f i j) = hardySectorGradient S f i j := by
      have e := firstf i j
      rw [hfix, hdf, zero_add] at e
      exact e.symm
    have hdgrad : mult S (G.d i j) (hardySectorGradient S f i j) = 0 :=
      G.mult_d_of_fixed hle hgrad i j
    have e1 : inner ℂ (hardySectorGradient S f i j) (mult S (G.d i j) h) = 0 := by
      rw [← mult_symm, hdgrad, inner_zero_left]
    have e2 : inner ℂ (hardySectorGradient S f i j) (mult S g (hardySectorGradient S h i j)) =
        inner ℂ (hardySectorGradient S f i j) (hardySectorGradient S h i j) := by
      rw [← mult_symm, hgrad]
    rw [first i j, inner_add_right, e1, e2, zero_add]
  rw [kin_by_first hf hgh, kin_by_first hf hh]
  simp only [row]

end ThermalCrystals.GateKinetic

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic

variable {S : Lattice} {n : ℕ}

/-- The spectator kinetic pairing of a mask-fixed `H¹` column does not see the mask on
the other side. -/
theorem twoHoleKineticPair_smoothMask_of_fixed {c R : Cell} {δ : ℝ} {Θ v : ColumnSpace' S n}
    (hΘ : ∀ k σ τ, sectorMemH1 S (twoHoleSlice Θ k σ τ))
    (hfix : twoHoleSmoothMask S n c R δ Θ = Θ)
    (hv : ∀ k σ τ, sectorMemH1 S (twoHoleSlice v k σ τ)) :
    twoHoleKineticPair Θ (twoHoleSmoothMask S n c R δ v) = twoHoleKineticPair Θ v := by
  let G := twoHoleSmoothFirstDerivatives S n c R δ
  have hle := twoHoleSmoothRep_le_one n c R δ
  unfold twoHoleKineticPair
  refine tsum_congr fun k => Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hsl : twoHoleSlice (twoHoleSmoothMask S n c R δ v) k σ τ =
      mult S (twoHoleSmoothRep n c R δ) (twoHoleSlice v k σ τ) := by
    rw [← twoHoleColumnMult_smoothRep, twoHoleSlice_mult]
  have hsΘ : mult S (twoHoleSmoothRep n c R δ) (twoHoleSlice Θ k σ τ) = twoHoleSlice Θ k σ τ := by
    rw [← twoHoleSlice_mult, twoHoleColumnMult_smoothRep, hfix]
  rw [hsl]
  exact G.sectorKin_mult_of_fixed hle (hΘ k σ τ) hsΘ (hv k σ τ)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- The frozen two-tag form of a mask-fixed `H¹` test does not see the mask on the
other side: both the kinetic pairing and the potential pairing are unchanged. -/
theorem twoHoleRegularFormPair_smoothMask_of_fixed {n : ℕ} (hN : M.q * l^3 = n+2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Cell) (Z ζ : ℝ)
    (x y : Phys) {δ : ℝ} {Θ v : ColumnSpace' (Λ.supercell l hl) n}
    (hΘ : ∀ k σ τ, sectorMemH1 (Λ.supercell l hl) (twoHoleSlice Θ k σ τ))
    (hfix : twoHoleSmoothMask (Λ.supercell l hl) n c R δ Θ = Θ)
    (hv : ∀ k σ τ, sectorMemH1 (Λ.supercell l hl) (twoHoleSlice v k σ τ)) :
    E.twoHoleRegularFormPair hN g c R Z ζ x y Θ (twoHoleSmoothMask (Λ.supercell l hl) n c R δ v) =
      E.twoHoleRegularFormPair hN g c R Z ζ x y Θ v := by
  unfold twoHoleRegularFormPair
  rw [twoHoleKineticPair_smoothMask_of_fixed hΘ hfix hv]
  congr 1
  apply integral_congr_ae
  have hΘae := twoHoleSmoothMask_coe (Λ.supercell l hl) n c R δ Θ
  rw [hfix] at hΘae
  filter_upwards [twoHoleSmoothMask_coe (Λ.supercell l hl) n c R δ v, hΘae] with p hp hq
  rw [hp]
  by_cases h0 : Θ p = 0
  · simp [h0]
  · have hm : (twoHoleSmooth c R δ n p : ℂ) = 1 := by
      have : ((twoHoleSmooth c R δ n p : ℂ) - 1) * Θ p = 0 := by rw [sub_mul, ← hq]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
    rw [hm, one_mul]

end GroundCell
end ThermalCrystals.Ground
