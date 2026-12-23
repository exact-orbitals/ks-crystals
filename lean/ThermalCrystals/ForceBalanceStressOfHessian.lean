module

public import ThermalCrystals.ForceBalanceFoldedStressMode
public import ThermalCrystals.ForceBalanceFoldedProduct
public import ThermalCrystals.ForceBalanceTagSquareCubic
public import ThermalCrystals.ForceBalanceFirstEnergy
public import ThermalCrystals.TaggedHessianCost
public import ThermalCrystals.GibbsPrimitiveDensity
public import ThermalCrystals.Rellich
public import ThermalCrystals.FourierCoefficients
public import ThermalCrystals.ForceBalanceMultiplierLp

/-! # The `L^{3/2}` bound of the divergence of the stress

The derivative of the stress density of one electron is a sum of products of a second and a first
derivative. By Sobolev's inequality the density of the first derivative is in `L³`, so each
product is in `L^{3/2}`. The sum over the electrons, the directions and the eigenstates bounds
the divergence of the stress by the number of electrons and the tagged Hessian per unit cell. -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

namespace ThermalCrystals.ForceBalance

theorem threeHalves_eq : ENNReal.ofReal (3/2:ℝ) = 3/2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

theorem one_le_threeHalves : (1:ℝ≥0∞) ≤ ENNReal.ofReal (3/2:ℝ) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The product of a mixed second derivative and a first derivative of the same electron is
bounded in `L^{3/2}` by the squared norm of `u` and its pure second derivatives in this electron.
-/
private theorem folded_mixed_product (L : Lattice) {C₀ : ℝ} (C₀pos : 0 < C₀)
    (cubic : ∀ {N l : ℕ} (hl : 1≤l) (i : Fin N) (u : SpaceSpinL2 (L.supercell l hl) N),
      sectorMemH1 (L.supercell l hl) u →
      let S := L.supercell l hl
      let D := tagSquareDensity L hl i u
      let E := fun p : SectorSpin N × SectorFreq N => (1+S.kin 0 (p.2 i))*‖sectorCoeff S u p.1 p.2‖^2
      MemLp D 3 μcell ∧ lpNorm D 3 μcell ≤ C₀*∑' p, E p)
    {N l : ℕ} (hl : 1 ≤ l) (i : Fin N) (a c e : Fin 3)
    (u : SpaceSpinL2 (L.supercell l hl) N) (hu : sectorMemH2 (L.supercell l hl) u) :
    let S := L.supercell l hl
    let w := WeightedDerivatives.first S (WeightedDerivatives.first S u i c) i a
    let v := WeightedDerivatives.first S u i e
    MemLp (tagRealProduct L hl i w v) (3/2) μcell ∧
      lpNorm (tagRealProduct L hl i w v) (3/2) μcell ≤
        Real.sqrt (6*C₀) * (‖u‖^2 + ∑ b, ‖WeightedDerivatives.second S u i b‖^2) := by
  intro S w v
  let h := ∑ b, ‖WeightedDerivatives.second S u i b‖^2
  let Y := ‖u‖^2 + h
  have hh : 0 ≤ h := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := by positivity
  have sec (b : Fin 3) : ‖WeightedDerivatives.second S u i b‖^2 ≤ h :=
    Finset.single_le_sum (f := fun b => ‖WeightedDerivatives.second S u i b‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b)
  have wsq : ‖w‖^2 ≤ Y := by
    have m := mixed_graph_bound S u hu i i a c
    have := sec a
    have := sec c
    dsimp only [Y]
    nlinarith [sq_nonneg ‖u‖]
  have wle : ‖w‖ ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le wsq
  obtain ⟨es,eb⟩ := first_tag_energy S u hu i i e
  obtain ⟨mv,lv⟩ := cubic hl i v (first_memH1 S u hu i e)
  have energy : (∑' p : SectorSpin N × SectorFreq N,
      (1+S.kin 0 (p.2 i))*‖sectorCoeff S v p.1 p.2‖^2) ≤ 6*Y := by
    refine eb.trans ?_
    have := sec e
    dsimp only [Y, h] at *
    nlinarith [sq_nonneg ‖u‖]
  have lv' : lpNorm (tagSquareDensity L hl i v) 3 μcell ≤ 6*C₀*Y := by
    refine lv.trans ?_
    have := mul_le_mul_of_nonneg_left energy C₀pos.le
    linarith
  obtain ⟨mp,lp⟩ := folded_product_three_halves L hl i w v mv
  refine ⟨mp, lp.trans ?_⟩
  calc ‖w‖ * Real.sqrt (lpNorm (tagSquareDensity L hl i v) 3 μcell)
      ≤ Real.sqrt Y * Real.sqrt (6*C₀*Y) :=
        mul_le_mul wle (Real.sqrt_le_sqrt lv') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (6*C₀) * Y := by
        rw [← Real.sqrt_mul hY, show Y*(6*C₀*Y) = (6*C₀)*(Y*Y) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul_self hY]

/-- The derivative of the stress density of one electron is bounded in `L^{3/2}` by the squared
norm of `u` and its pure second derivatives in this electron. -/
theorem tag_stress_partial_bound (L : Lattice) :
    ∃ C ≥ (0:ℝ), ∀ {N l : ℕ} (hl : 1 ≤ l) (i : Fin N) (a j : Fin 3)
      (u : SpaceSpinL2 (L.supercell l hl) N), sectorMemH2 (L.supercell l hl) u →
      MemLp (tagStressPartial L hl i a j u) p₀ μcell ∧
      lpNorm (tagStressPartial L hl i a j u) p₀ μcell ≤
        C * (‖u‖^2 + ∑ b, ‖WeightedDerivatives.second (L.supercell l hl) u i b‖^2) := by
  obtain ⟨C₀,C₀pos,cubic⟩ := tag_square_cubic L
  refine ⟨2*Real.sqrt (6*C₀), by positivity, ?_⟩
  intro N l hl i a j u hu
  obtain ⟨m₁,b₁⟩ := folded_mixed_product L C₀pos cubic hl i a a j u hu
  obtain ⟨m₂,b₂⟩ := folded_mixed_product L C₀pos cubic hl i a j a u hu
  rw [threeHalves_eq]
  have split : tagStressPartial L hl i a j u =
      tagRealProduct L hl i (WeightedDerivatives.first (L.supercell l hl) (WeightedDerivatives.first (L.supercell l hl) u i a) i a)
        (WeightedDerivatives.first (L.supercell l hl) u i j) +
      tagRealProduct L hl i (WeightedDerivatives.first (L.supercell l hl) (WeightedDerivatives.first (L.supercell l hl) u i j) i a)
        (WeightedDerivatives.first (L.supercell l hl) u i a) := rfl
  rw [split]
  refine ⟨m₁.add m₂, (lpNorm_add_le m₁ (by rw [← threeHalves_eq]; exact one_le_threeHalves)).trans ?_⟩
  linarith

/-- The Fourier coefficient as a continuous linear functional on `L^{3/2}`. -/
def coeffCLM (m : Fin 3 → ℤ) : Lp ℂ p₀ μcell →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => coeff f m
      map_add' := fun f g =>
        (coeff_congr_ae (Lp.coeFn_add f g) m).trans
          (coeff_add_of_integrable ((Lp.memLp f).integrable one_le_threeHalves)
            ((Lp.memLp g).integrable one_le_threeHalves) m)
      map_smul' := fun c f => by
        rw [coeff_congr_ae (Lp.coeFn_smul c f) m]
        simp only [coeff, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [← integral_const_mul]
        congr 1
        funext x
        ring }
    1 (fun f => by
      change ‖coeff f m‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def]
      have mf := (Lp.memLp f)
      have i1 : ‖coeff f m‖ ≤ ∫ x, ‖f x‖ ∂μcell := by
        unfold coeff
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1
        funext x
        rw [norm_mul, norm_mFourier_apply, one_mul]
      refine i1.trans ?_
      rw [← lpNorm_one_eq_integral_norm mf.aestronglyMeasurable, lpNorm]
      exact ENNReal.toReal_mono mf.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_threeHalves))

theorem coeffCLM_apply (m : Fin 3 → ℤ) (f : Lp ℂ p₀ μcell) : coeffCLM m f = coeff f m := rfl

end ThermalCrystals.ForceBalance

namespace ThermalCrystals.Interacting
open ForceBalance
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Let the functions `v t i` and their second derivatives in electron `i` have norms at most
those of the eigenfunctions. Then the divergence of their stress has a density in `L^{3/2}`,
bounded by the number of electrons and the tagged Hessian per unit cell. -/
theorem StateMixture.stress_divergence_of_dominated_columns (B : StateMixture M β l hl)
    (hc : Summable B.tagHessianCost)
    (v : ℕ → Fin (M.q*l^3) → SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))
    (hv : ∀ t i, sectorMemH2 (Λ.supercell l hl) (v t i)) (nv : ∀ t i, ‖v t i‖ ≤ 1)
    (sv : ∀ t i b, ‖WeightedDerivatives.second (Λ.supercell l hl) (v t i) i b‖ ≤
      ‖WeightedDerivatives.second (Λ.supercell l hl) (B.ψ t) i b‖)
    {C : ℝ} (hC : 0 ≤ C)
    (col : ∀ (i : Fin (M.q*l^3)) (a j : Fin 3) (u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)),
      sectorMemH2 (Λ.supercell l hl) u →
      MemLp (tagStressPartial Λ hl i a j u) p₀ μcell ∧
      lpNorm (tagStressPartial Λ hl i a j u) p₀ μcell ≤
        C * (‖u‖^2 + ∑ b, ‖WeightedDerivatives.second (Λ.supercell l hl) u i b‖^2))
    (j : Fin 3) :
    ∃ stress : Cell → ℂ, MemLp stress p₀ μcell ∧
      lpNorm stress p₀ μcell ≤ Λ.vol⁻¹ * (3*C*((M.q:ℝ) + ∑' t, B.tagHessianCost t)) ∧
      ∀ m : Fin 3 → ℤ, (∑ a : Fin 3, -(I*(Λ.momentum 0 (-m) a:ℂ)) *
        ((((l:ℝ)^3)⁻¹:ℝ) * ∑' t, (B.weight t:ℂ) *
          ∑ i, tagStress (Λ.supercell l hl) i (l • (-m)) (v t i) j a)) =
            (Λ.vol:ℂ) * coeff stress m := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let fold : ℝ := ((l:ℝ)^3)⁻¹
  let w (t : ℕ) := B.weight t
  let h (t : ℕ) (i : Fin N) := ∑ b, ‖WeightedDerivatives.second S (B.ψ t) i b‖^2
  let P (t : ℕ) (i : Fin N) (a : Fin 3) : Cell → ℂ :=
    fun x => (tagStressPartial Λ hl i a j (v t i) x : ℂ)
  have mP (t i a) : MemLp (P t i a) p₀ μcell := (col i a j (v t i) (hv t i)).1.ofReal
  let G (a : Fin 3) (t : ℕ) : Lp ℂ p₀ μcell :=
    ((fold * w t : ℝ) : ℂ) • ∑ i, (mP t i a).toLp (P t i a)
  have wn (t) : 0 ≤ fold * w t := mul_nonneg (by positivity) (B.weight_nonneg _)
  have nP (t i a) : ‖(mP t i a).toLp (P t i a)‖ ≤ C * (1 + h t i) := by
    rw [Lp.norm_toLp]
    have e : eLpNorm (P t i a) p₀ μcell = eLpNorm (tagStressPartial Λ hl i a j (v t i)) p₀ μcell :=
      eLpNorm_congr_norm_ae (mP t i a).aestronglyMeasurable
        (col i a j (v t i) (hv t i)).1.aestronglyMeasurable
        (ae_of_all _ fun x => Complex.norm_real _)
    rw [e, toReal_eLpNorm]
    refine (col i a j (v t i) (hv t i)).2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)
    · exact pow_le_one₀ (norm_nonneg _) (nv t i)
    · exact Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (sv t i b) 2
  let bound (t : ℕ) := C*((N:ℝ)*(fold*w t) + B.tagHessianCost t)
  have nG (a t) : ‖G a t‖ ≤ bound t := by
    calc ‖G a t‖ ≤ (fold*w t) * ∑ i, ‖(mP t i a).toLp (P t i a)‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (wn t)]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (wn t)
      _ ≤ (fold*w t) * ∑ i : Fin N, C * (1 + h t i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => nP t i a) (wn t)
      _ = bound t := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          change _ = C*((N:ℝ)*(fold*w t) + fold * w t * ∑ i, h t i)
          ring
  have mass : HasSum (fun t => (N:ℝ)*(fold*w t)) (M.q:ℝ) := by
    have hh := B.weight_sum.mul_left (M.q:ℝ)
    rw [mul_one] at hh
    apply hh.congr_fun
    intro t
    dsimp only [N, fold, w]
    push_cast
    field_simp [show (l:ℝ) ≠ 0 by exact_mod_cast (show l ≠ 0 by omega)]
  have hb : HasSum bound (C*((M.q:ℝ) + ∑' t, B.tagHessianCost t)) :=
    (mass.add hc.hasSum).mul_left C
  have sG (a) : Summable (G a) := Summable.of_norm_bounded hb.summable (nG a)
  let F := ∑ a, ∑' t, G a t
  have nF : ‖F‖ ≤ 3*C*((M.q:ℝ) + ∑' t, B.tagHessianCost t) := by
    have one (a) : ‖∑' t, G a t‖ ≤ C*((M.q:ℝ) + ∑' t, B.tagHessianCost t) :=
      tsum_of_norm_bounded hb (nG a)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => one a).trans_eq ?_)
    simp
    ring
  refine ⟨((Λ.vol:ℂ)⁻¹) • (F : Cell → ℂ), (Lp.memLp F).const_smul _, ?_, ?_⟩
  · rw [lpNorm_const_smul]
    have hF : lpNorm (F : Cell → ℂ) p₀ μcell = ‖F‖ := (Lp.norm_def F).symm
    rw [hF]
    have hv : ((‖((Λ.vol:ℂ)⁻¹)‖₊ : NNReal) : ℝ) = Λ.vol⁻¹ := by
      rw [coe_nnNorm, norm_inv, Complex.norm_real, Real.norm_of_nonneg (vol_pos Λ).le]
    rw [hv]
    exact mul_le_mul_of_nonneg_left nF (inv_nonneg.mpr (vol_pos Λ).le)
  · intro m
    have scale : coeff (((Λ.vol:ℂ)⁻¹) • (F : Cell → ℂ)) m = (Λ.vol:ℂ)⁻¹ * coeff F m := by
      unfold coeff
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    rw [scale, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (vol_pos Λ).ne'), one_mul,
      ← coeffCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(coeffCLM m).map_tsum (sG a), ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    have cP (i : Fin N) : coeff ((mP t i a).toLp (P t i a)) m =
        -(I*(Λ.momentum 0 (-m) a:ℂ)) * tagStress S i (l • (-m)) (v t i) j a := by
      rw [coeff_congr_ae (MemLp.coeFn_toLp (mP t i a)) m]
      have e := tag_stress_partial_mode Λ hl i a j (v t i) (hv t i) (-m)
      rw [neg_neg] at e
      exact e
    dsimp only [G, fold, w, S]
    rw [map_smul, map_sum]
    simp only [coeffCLM_apply, cP, smul_eq_mul, ← Finset.mul_sum, S]
    push_cast
    ring

end ThermalCrystals.Interacting
