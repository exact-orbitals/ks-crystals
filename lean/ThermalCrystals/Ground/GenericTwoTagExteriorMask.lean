import ThermalCrystals.Ground.GenericTwoTagExteriorOperator

/-! # The actual smooth two-hole mask on the physical exterior Hilbert graph -/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private greenProjection_openQuotient greenProjection_add greenProjection_zero from ThermalCrystals.GreenLocalRepresentative
open private mask_fixed_iff from ThermalCrystals.Ground.GenericTwoTagExteriorOperator

private theorem toCell_toCoord_zero (S : Lattice) : toCell (toCoord S (0 : Phys)) = 0 :=
  greenProjection_zero S

private def factorDerivative (S : Lattice) (c R : Cell) (δ : ℝ) (j : Fin 3) (θ : Cell) : ℝ :=
  deriv (fun t : ℝ => twoHoleFactor c R δ (greenProjection S (t • EuclideanSpace.single j 1) + θ)) 0

private theorem factorAlong (S : Lattice) (c R : Cell) (δ : ℝ) (j : Fin 3) (x : Phys) (t : ℝ) :
    let e : Phys := EuclideanSpace.single j 1
    HasDerivAt (fun s : ℝ => twoHoleFactor c R δ (greenProjection S (s • e) + greenProjection S x))
      (fderiv ℝ (twoHoleFactorPhys S c R δ) (t • e + x) e) t := by
  intro e
  have a : HasDerivAt (fun s : ℝ => s • e + x) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).add_const x
  have b := (twoHoleFactorPhys_contDiff S c R δ).differentiable (by simp) (t • e + x)
  simp_rw [←greenProjection_add]
  exact b.hasFDerivAt.comp_hasDerivAt t a

private theorem factorDerivative_proj (S : Lattice) (c R : Cell) (δ : ℝ) (j : Fin 3) (x : Phys) :
    factorDerivative S c R δ j (greenProjection S x) =
      fderiv ℝ (twoHoleFactorPhys S c R δ) x (EuclideanSpace.single j 1) := by
  simpa [factorDerivative] using (factorAlong S c R δ j x 0).deriv

private theorem factorDerivative_cont (S : Lattice) (c R : Cell) (δ : ℝ) (j : Fin 3) :
    Continuous (factorDerivative S c R δ j) := by
  apply (greenProjection_openQuotient S).isQuotientMap.continuous_iff.mpr
  change Continuous (fun x => factorDerivative S c R δ j (greenProjection S x))
  simp_rw [factorDerivative_proj]
  exact ((twoHoleFactorPhys_contDiff S c R δ).continuous_fderiv (by simp)).clm_apply continuous_const

/-- The two-hole cutoff as a real continuous symbol on the spectator configuration torus. -/
def twoHoleSmoothRep (n : ℕ) (c R : Cell) (δ : ℝ) : Rep n :=
  ⟨fun q => ∏ i, twoHoleFactor c R δ (q i).1,
    continuous_finsetProd _ fun i _ => (continuous_twoHoleFactor c R δ).comp
      (continuous_fst.comp (continuous_apply i))⟩

theorem twoHoleSmoothRep_le_one (n : ℕ) (c R : Cell) (δ : ℝ) (q : SectorConfig n) :
    twoHoleSmoothRep n c R δ q ≤ 1 :=
  show ∏ i, twoHoleFactor c R δ (q i).1 ≤ 1 from
    Finset.prod_le_one₀ (fun _ _ => (twoHoleFactor_mem c R δ _).1) (fun _ _ => (twoHoleFactor_mem c R δ _).2)

private def derivativeRep (S : Lattice) {n : ℕ} (c R : Cell) (δ : ℝ) (i : Fin n) (j : Fin 3) : Rep n :=
  ⟨fun q => (∏ k ∈ Finset.univ.erase i, twoHoleFactor c R δ (q k).1) * factorDerivative S c R δ j (q i).1,
    (continuous_finsetProd _ fun k _ => (continuous_twoHoleFactor c R δ).comp
      (continuous_fst.comp (continuous_apply k))).mul
      ((factorDerivative_cont S c R δ j).comp (continuous_fst.comp (continuous_apply i)))⟩

/-- Classical first physical derivatives of the smooth exterior multiplier across periodic
seams, differentiating the chosen spectator while all other factors stay fixed. -/
def twoHoleSmoothFirstDerivatives (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) :
    FirstDerivatives S (twoHoleSmoothRep n c R δ) where
  d := derivativeRep S c R δ
  first i j q t := by
    let e : Phys := EuclideanSpace.single j 1
    let q' (s : ℝ) := sectorDisplace S (sectorAxis i j s) q
    obtain ⟨x,hx⟩ := (greenProjection_openQuotient S).surjective (q i).1
    have same (s : ℝ) (k : Fin n) (hk : k ∈ Finset.univ.erase i) : (q' s k).1 = (q k).1 := by
      have hki := (Finset.mem_erase.mp hk).1
      simp [q',sectorDisplace,sectorAxis,Pi.single_eq_of_ne hki,toCell_toCoord_zero]
    have axis (s : ℝ) : (q' s i).1 = greenProjection S (s • e) + greenProjection S x := by
      simp only [q',sectorDisplace,sectorAxis,Pi.single_eq_same,hx]
      rfl
    let P := ∏ k ∈ Finset.univ.erase i, twoHoleFactor c R δ (q k).1
    have static (s : ℝ) : (∏ k ∈ Finset.univ.erase i, twoHoleFactor c R δ (q' s k).1) = P :=
      Finset.prod_congr rfl fun k hk => congrArg (twoHoleFactor c R δ) (same s k hk)
    have prod (s : ℝ) : twoHoleSmoothRep n c R δ (q' s) =
        P * twoHoleFactor c R δ (greenProjection S (s • e) + greenProjection S x) := by
      change (∏ k, twoHoleFactor c R δ (q' s k).1) = _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),static,axis]
    change HasDerivAt (fun s => twoHoleSmoothRep n c R δ (q' s))
      ((∏ k ∈ Finset.univ.erase i, twoHoleFactor c R δ (q' t k).1) * factorDerivative S c R δ j (q' t i).1) t
    simp_rw [prod]
    rw [static,axis,←greenProjection_add,factorDerivative_proj]
    exact (factorAlong S c R δ j x t).const_mul P

theorem twoHoleSmoothRep_perm (n : ℕ) (c R : Cell) (δ : ℝ) (π : Equiv.Perm (Fin n)) (q : SectorConfig n) :
    twoHoleSmoothRep n c R δ (q ∘ π) = twoHoleSmoothRep n c R δ q :=
  twoHoleSmooth_perm c R δ π (0,0,0,q)

theorem twoHoleColumnMult_smoothRep (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ)
    (v : ColumnSpace' S n) :
    twoHoleColumnMult S (twoHoleSmoothRep n c R δ) v = twoHoleSmoothMask S n c R δ v := by
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae (twoHoleSmoothRep n c R δ) v,twoHoleSmoothMask_coe S n c R δ v]
    with p a b
  exact a.trans b.symm

/-- The smooth spectator cutoff inserts an unmasked physical H¹ column into the
exterior graph at its own radius. Its physical gradient is part of the output jet. -/
def twoHoleExteriorCut (S : Lattice) (n : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0<δ) :
    twoHoleExteriorGraph S n c R 0 →L[ℂ] twoHoleExteriorGraph S n c R δ :=
  let Q := twoHoleExteriorGraph S n c R 0
  let B := twoHoleExteriorMult (c := c) (R := R) (δ := 0) (twoHoleSmoothRep n c R δ)
    (twoHoleSmoothFirstDerivatives S n c R δ) (twoHoleSmoothRep_perm n c R δ)
  (Q.subtypeL.comp B).codRestrict _ fun w => by
    let z := B w
    apply (mem_twoHoleExteriorGraph_iff ..).mpr
    refine ⟨((mem_twoHoleExteriorGraph_iff ..).mp z.property).1,(mask_fixed_iff _).mpr ?_⟩
    change ∀ᵐ p ∂columnMeasure' S n, p ∉ twoHoleSupport c R δ n →
      twoHoleColumnMult S (twoHoleSmoothRep n c R δ) (twoHoleExteriorEmbed S n c R 0 w) p = 0
    rw [twoHoleColumnMult_smoothRep]
    exact twoHoleSmoothMask_exterior S n c R hδ _

@[simp] theorem twoHoleExteriorEmbed_cut (S : Lattice) (n : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0<δ)
    (w : twoHoleExteriorGraph S n c R 0) :
    twoHoleExteriorEmbed S n c R δ (twoHoleExteriorCut S n c R hδ w) =
      twoHoleSmoothMask S n c R δ (twoHoleExteriorEmbed S n c R 0 w) :=
  twoHoleColumnMult_smoothRep S n c R δ _

end ThermalCrystals.Ground
