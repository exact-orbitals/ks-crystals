module

public import ThermalCrystals.Ground.TwoTagExteriorMask
public import ThermalCrystals.Ground.TwoTagExteriorColumn

/-! # A uniform bound for the cost of localizing the spectators in the held form -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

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

/-- The Cartesian multiplier derivatives obey a configuration-wise squared bound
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

/-- A nonnegative differentiable exterior cutoff has zero derivative wherever it vanishes.
The wider mask consequently fixes the gradient multiplier at every configuration. -/
theorem twoHoleSmoothDerivative_padded (S : Lattice) (n : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0<δ)
    (i : Fin n) (j : Fin 3) (p : TwoColumnIndex n) :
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

end ThermalCrystals.Ground
