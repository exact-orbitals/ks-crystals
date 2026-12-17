import ThermalCrystals.Ground.GenericTwoTagExteriorMask
import ThermalCrystals.Ground.GenericTwoTagExteriorColumn

/-! # Uniform spectator localization cost for the actual frozen Coulomb form -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private derivativeRep factorDerivative factorDerivative_proj from ThermalCrystals.Ground.GenericTwoTagExteriorMask
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

private theorem maskDerivative_eq (S : Lattice) {n : ℕ} (c R : Cell) (δ : ℝ) (q : SectorConfig n)
    (Y : Fin n → Phys) (hy : ∀ i, greenProjection S (Y i) = (q i).1) (i : Fin n) (j : Fin 3) :
    (twoHoleSmoothFirstDerivatives S n c R δ).d i j q =
      fderiv ℝ (fun y => ∏ k, twoHoleFactorPhys S c R δ (Function.update Y i y k)) (Y i)
        (EuclideanSpace.single j 1) := by
  let f := twoHoleFactorPhys S c R δ
  let P := ∏ k ∈ Finset.univ.erase i, f (Y k)
  have split : (fun y => ∏ k, f (Function.update Y i y k)) = fun y => f y * P := by
    funext y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),Function.update_self]
    apply congrArg (f y * ·)
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hf := (twoHoleFactorPhys_contDiff S c R δ).differentiable (by simp) (Y i)
  change (∏ k ∈ Finset.univ.erase i, twoHoleFactor c R δ (q k).1) * factorDerivative S c R δ j (q i).1 =
    fderiv ℝ (fun y => ∏ k, f (Function.update Y i y k)) (Y i) _
  simp_rw [←hy]
  rw [factorDerivative_proj,split,(hf.hasFDerivAt.mul_const P).fderiv]
  rfl

/-- The native Cartesian multiplier derivatives obey a configuration-wise squared bound
uniform in the number of spectators and in the supercell size at fixed physical radius. -/
theorem twoHoleSmoothFirstDerivatives_bound :
    ∃ K ≥ (0:ℝ), ∀ (Λ : Lattice) (l : ℕ) (hl : 1≤l) (n : ℕ) (c R : Cell) (δ : ℝ), 0<δ →
      ∀ q : SectorConfig n, ∑ i, ∑ j, ((twoHoleSmoothFirstDerivatives (Λ.supercell l hl) n c R δ).d i j q)^2 ≤
        K * ‖toCoordCLM Λ‖^2 / ((l:ℝ)*δ)^2 := by
  obtain ⟨K,hK,bound⟩ := twoHoleSmooth_configGradient_supercell
  refine ⟨3*K,by positivity,?_⟩
  intro Λ l hl n c R δ hδ q
  let S := Λ.supercell l hl
  choose Y hy using fun i => (greenProjection_openQuotient S).surjective (q i).1
  let D (i : Fin n) := fderiv ℝ (fun y => ∏ k, twoHoleFactorPhys S c R δ (Function.update Y i y k)) (Y i)
  have each (i : Fin n) (j : Fin 3) :
      ((twoHoleSmoothFirstDerivatives S n c R δ).d i j q)^2 ≤ ‖D i‖^2 := by
    rw [maskDerivative_eq S c R δ q Y hy]
    have h := (D i).le_opNorm (EuclideanSpace.single j (1:ℝ))
    simpa [Real.norm_eq_abs,abs_le] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (by simpa using h : ‖D i (EuclideanSpace.single j 1)‖ ≤ ‖D i‖)
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ => each i j
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum] at sum
  have b := bound Λ l hl c R δ hδ n Y
  change ∑ i, ‖D i‖^2 ≤ _ at b
  exact (sum.trans (mul_le_mul_of_nonneg_left b (by norm_num))).trans_eq (by ring)

private theorem columnDerivativeCost {S : Lattice} {n : ℕ} {g : Rep n} (G : FirstDerivatives S g) {A : ℝ}
    (bound : ∀ q, ∑ i, ∑ j, (G.d i j q)^2 ≤ A) (v : ColumnSpace' S n) :
    ∑ i,∑ j, ‖twoHoleColumnMult S (G.d i j) v‖^2 ≤ A*‖v‖^2 := by
  let W (i : Fin n) (j : Fin 3) := twoHoleColumnMult S (G.d i j) v
  let μ := columnMeasure' S n
  have normid (w : ColumnSpace' S n) : ‖w‖^2 = ∫ p, ‖w p‖^2 ∂μ := by
    simpa only [Lp.toLp_coeFn] using norm_sq_toLp (Lp.memLp w)
  have intg (w : ColumnSpace' S n) := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have all : ∀ᵐ p ∂μ, ∀ i j, W i j p = (G.d i j p.2.2.2 : ℂ)*v p :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => twoHoleColumnMult_ae (G.d i j) v
  change ∑ i,∑ j, ‖W i j‖^2 ≤ _
  simp_rw [normid]
  rw [←integral_const_mul]
  have swap : (∫ p, ∑ i, ∑ j, ‖W i j p‖^2 ∂μ) = ∑ i, ∑ j, ∫ p, ‖W i j p‖^2 ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => intg (W i j)))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => intg (W i j))
  rw [←swap]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => intg (W i j))
    ((intg v).const_mul A)
  filter_upwards [all] with p hp
  simp only [hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (bound _) (sq_nonneg _)

/-- A uniform IMS loss for the actual spectator cutoff on every physical vector. -/
theorem twoHoleSmoothColumnCost :
    ∃ K ≥ (0:ℝ), ∀ (Λ : Lattice) (l : ℕ) (hl : 1≤l) (n : ℕ) (c R : Cell) (δ : ℝ), 0<δ →
      ∀ v : ColumnSpace' (Λ.supercell l hl) n,
        ∑ i,∑ j, ‖twoHoleColumnMult (Λ.supercell l hl)
          ((twoHoleSmoothFirstDerivatives (Λ.supercell l hl) n c R δ).d i j) v‖^2 ≤
        (K * ‖toCoordCLM Λ‖^2 / ((l:ℝ)*δ)^2)*‖v‖^2 := by
  obtain ⟨K,hK,h⟩ := twoHoleSmoothFirstDerivatives_bound
  exact ⟨K,hK,fun Λ l hl n c R δ hδ => columnDerivativeCost _ (h Λ l hl n c R δ hδ)⟩

/-- A nonnegative differentiable exterior cutoff has zero derivative wherever it vanishes.
The wider mask consequently fixes the true gradient multiplier at every configuration. -/
theorem twoHoleSmoothDerivative_padded (S : Lattice) (n : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0<δ)
    (i : Fin n) (j : Fin 3) (p : ColumnIndex' n) :
    let G := twoHoleSmoothFirstDerivatives S n c R (2*δ)
    G.d i j p.2.2.2 * twoHoleSmooth c R δ n p = G.d i j p.2.2.2 := by
  intro G
  by_cases mem : p ∈ twoHoleSupport c R (2*δ) n
  · rw [twoHoleSmooth_eq_one hδ (p := p) (by simp [twoHoleSymbol,mem]),mul_one]
  · let q := p.2.2.2
    let step (t : ℝ) := sectorDisplace S (sectorAxis i j t) q
    let J := twoHoleSmoothRep n c R (2*δ)
    have base : step 0 = q := sectorDisplace_axis_zero S i j q
    have zero : J q = 0 := twoHoleSmooth_eq_zero (by positivity : 0<2*δ) (p := p)
      (by simp [twoHoleSymbol,mem])
    have min : IsLocalMin (fun t => J (step t)) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change J (step 0) ≤ J (step t)
      rw [base,zero]
      exact twoHoleSmooth_nonneg c R (2*δ) n (0,0,0,step t)
    have first : HasDerivAt (fun t => J (step t)) (G.d i j (step 0)) 0 := G.first i j q 0
    have dz := min.hasDerivAt_eq_zero first
    rw [base] at dz
    change G.d i j q * _ = G.d i j q
    rw [dz,zero_mul]

private theorem derivativeMask_padded (S : Lattice) (n : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0<δ)
    (i : Fin n) (j : Fin 3) (v : ColumnSpace' S n) :
    let d := (twoHoleSmoothFirstDerivatives S n c R (2*δ)).d i j
    twoHoleColumnMult S d (twoHoleSmoothMask S n c R δ v) = twoHoleColumnMult S d v := by
  intro d
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae d (twoHoleSmoothMask S n c R δ v),
    twoHoleSmoothMask_coe S n c R δ v,twoHoleColumnMult_ae d v] with p h e a
  rw [h,e,a,←mul_assoc,←Complex.ofReal_mul,twoHoleSmoothDerivative_padded S n c R hδ i j p]

namespace GroundCell

end GroundCell
end ThermalCrystals.Ground
