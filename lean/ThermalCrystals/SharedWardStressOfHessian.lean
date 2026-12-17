import ThermalCrystals.SharedWardFoldedStressMode
import ThermalCrystals.SharedWardFoldedProduct
import ThermalCrystals.SharedWardTagSquareCubic
import ThermalCrystals.SharedWardFirstEnergy
import ThermalCrystals.SharedWardPhysicalPassage
import ThermalCrystals.Rellich

/-! # The folded stress divergence from the intensive tagged Hessian

Each tagged stress partial is a sum of two folded real products of a second
and a first tagged derivative. The folded product is in `L^(3/2)` with the
cubic folded Sobolev bound on the first derivative. Summing over tags, Cartesian
directions and the canonical levels in `L^(3/2)` gives the physical stress
divergence of the actual Gibbs state with a bound by the motif charge and the
intensive Hessian trace only. -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

namespace ThermalCrystals.SharedWard

theorem threeHalves_eq : ENNReal.ofReal (3/2:ℝ) = 3/2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

theorem one_le_threeHalves : (1:ℝ≥0∞) ≤ ENNReal.ofReal (3/2:ℝ) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- One folded product of a mixed second derivative with a first derivative of
the same tag costs the mass and the diagonal Hessian of that tag. -/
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
    let w := WardPilot.first S (WardPilot.first S u i c) i a
    let v := WardPilot.first S u i e
    MemLp (tagRealProduct L hl i w v) (3/2) μcell ∧
      lpNorm (tagRealProduct L hl i w v) (3/2) μcell ≤
        Real.sqrt (6*C₀) * (‖u‖^2 + ∑ b, ‖WardPilot.second S u i b‖^2) := by
  intro S w v
  let h := ∑ b, ‖WardPilot.second S u i b‖^2
  let Y := ‖u‖^2 + h
  have hh : 0 ≤ h := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := by positivity
  have sec (b : Fin 3) : ‖WardPilot.second S u i b‖^2 ≤ h :=
    Finset.single_le_sum (f := fun b => ‖WardPilot.second S u i b‖^2) (fun _ _ => sq_nonneg _)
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

/-- A single tagged stress partial of one physical `H²` column. -/
theorem tag_stress_partial_bound (L : Lattice) :
    ∃ C ≥ (0:ℝ), ∀ {N l : ℕ} (hl : 1 ≤ l) (i : Fin N) (a j : Fin 3)
      (u : SpaceSpinL2 (L.supercell l hl) N), sectorMemH2 (L.supercell l hl) u →
      MemLp (tagStressPartial L hl i a j u) p₀ μcell ∧
      lpNorm (tagStressPartial L hl i a j u) p₀ μcell ≤
        C * (‖u‖^2 + ∑ b, ‖WardPilot.second (L.supercell l hl) u i b‖^2) := by
  obtain ⟨C₀,C₀pos,cubic⟩ := tag_square_cubic L
  refine ⟨2*Real.sqrt (6*C₀), by positivity, ?_⟩
  intro N l hl i a j u hu
  obtain ⟨m₁,b₁⟩ := folded_mixed_product L C₀pos cubic hl i a a j u hu
  obtain ⟨m₂,b₂⟩ := folded_mixed_product L C₀pos cubic hl i a j a u hu
  rw [threeHalves_eq]
  have split : tagStressPartial L hl i a j u =
      tagRealProduct L hl i (WardPilot.first (L.supercell l hl) (WardPilot.first (L.supercell l hl) u i a) i a)
        (WardPilot.first (L.supercell l hl) u i j) +
      tagRealProduct L hl i (WardPilot.first (L.supercell l hl) (WardPilot.first (L.supercell l hl) u i j) i a)
        (WardPilot.first (L.supercell l hl) u i a) := rfl
  rw [split]
  refine ⟨m₁.add m₂, (lpNorm_add_le m₁ (by rw [← threeHalves_eq]; exact one_le_threeHalves)).trans ?_⟩
  linarith

instance fact_one_le_threeHalves : Fact (1 ≤ ENNReal.ofReal (3/2:ℝ)) := ⟨one_le_threeHalves⟩

/-- Fourier coefficients are continuous on `L^(3/2)` of the primitive cell. -/
def coeffCLM (m : Fin 3 → ℤ) : Lp ℂ p₀ μcell →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => coeff f m
      map_add' := fun f g =>
        (coeff_congr_ae (Lp.coeFn_add f g) m).trans
          (Quotient.coeff_add_integrable ((Lp.memLp f).integrable one_le_threeHalves)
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

end ThermalCrystals.SharedWard

namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The physical stress divergence of the actual Gibbs state is the Fourier
transform of an `L^(3/2)` function bounded by the motif charge and the
intensive Hessian trace. -/
theorem GibbsCell.stress_divergence_of_hessian (B : GibbsCell M β l hl)
    (hc : Summable B.tagHessianCost) {C : ℝ} (_hC : 0 ≤ C)
    (col : ∀ (i : Fin (M.q*l^3)) (a j : Fin 3) (u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)),
      sectorMemH2 (Λ.supercell l hl) u →
      MemLp (tagStressPartial Λ hl i a j u) p₀ μcell ∧
      lpNorm (tagStressPartial Λ hl i a j u) p₀ μcell ≤
        C * (‖u‖^2 + ∑ b, ‖WardPilot.second (Λ.supercell l hl) u i b‖^2))
    (j : Fin 3) :
    ∃ stress : Cell → ℂ, MemLp stress p₀ μcell ∧
      lpNorm stress p₀ μcell ≤ Λ.vol⁻¹ * (3*C*((M.q:ℝ) + ∑' t, B.tagHessianCost t)) ∧
      ∀ m : Fin 3 → ℤ, B.wardStressDivergence m j = (Λ.vol:ℂ) * coeff stress m := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let fold : ℝ := ((l:ℝ)^3)⁻¹
  let w (t : ℕ) := canonicalGibbs B.levels t
  let h (t : ℕ) (i : Fin N) := ∑ b, ‖WardPilot.second S (B.ψ t) i b‖^2
  let P (t : ℕ) (i : Fin N) (a : Fin 3) : Cell → ℂ :=
    fun x => (tagStressPartial Λ hl i a j (B.ψ t) x : ℂ)
  have mP (t i a) : MemLp (P t i a) p₀ μcell := (col i a j (B.ψ t) (B.graph t)).1.ofReal
  let G (t : ℕ) : Lp ℂ p₀ μcell := ((fold * w t : ℝ) : ℂ) • ∑ i, ∑ a, (mP t i a).toLp (P t i a)
  have wn (t) : 0 ≤ fold * w t := mul_nonneg (by positivity) (canonicalGibbs_pos _ _).le
  have nP (t i a) : ‖(mP t i a).toLp (P t i a)‖ ≤ C * (1 + h t i) := by
    rw [Lp.norm_toLp]
    have e : eLpNorm (P t i a) p₀ μcell = eLpNorm (tagStressPartial Λ hl i a j (B.ψ t)) p₀ μcell :=
      eLpNorm_congr_norm_ae (mP t i a).aestronglyMeasurable
        (col i a j (B.ψ t) (B.graph t)).1.aestronglyMeasurable
        (ae_of_all _ fun x => Complex.norm_real _)
    rw [e, toReal_eLpNorm]
    have := (col i a j (B.ψ t) (B.graph t)).2
    rwa [B.ortho.norm_eq_one t, one_pow] at this
  have inner (t : ℕ) : ∑ i : Fin N, ∑ _a : Fin 3, C * (1 + h t i) =
      3*C*((N:ℝ) + ∑ i, h t i) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_one]
    push_cast
    ring
  have cost (t : ℕ) : B.tagHessianCost t = fold * w t * ∑ i, h t i := rfl
  let bound (t : ℕ) := 3*C*((N:ℝ)*(fold*w t) + B.tagHessianCost t)
  have nG (t) : ‖G t‖ ≤ bound t := by
    calc ‖G t‖ ≤ (fold*w t) * ∑ i, ∑ a, ‖(mP t i a).toLp (P t i a)‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (wn t)]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ => norm_sum_le _ _)) (wn t)
      _ ≤ (fold*w t) * ∑ i : Fin N, ∑ _a : Fin 3, C * (1 + h t i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun a _ => nP t i a) (wn t)
      _ = bound t := by rw [inner]; dsimp only [bound]; rw [cost]; ring
  have mass : HasSum (fun t => (N:ℝ)*(fold*w t)) (M.q:ℝ) := by
    have hh := (canonicalGibbs_summable B.levels).hasSum.mul_left (M.q:ℝ)
    rw [canonicalGibbs_sum_one, mul_one] at hh
    apply hh.congr_fun
    intro t
    dsimp only [N, fold, w]
    push_cast
    field_simp [show (l:ℝ) ≠ 0 by exact_mod_cast (show l ≠ 0 by omega)]
  have hb : HasSum bound (3*C*((M.q:ℝ) + ∑' t, B.tagHessianCost t)) :=
    (mass.add hc.hasSum).mul_left (3*C)
  have sG : Summable G := Summable.of_norm_bounded hb.summable nG
  let F := ∑' t, G t
  have nF : ‖F‖ ≤ 3*C*((M.q:ℝ) + ∑' t, B.tagHessianCost t) := by
    have sn : Summable (fun t => ‖G t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) nG hb.summable
    exact (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum nG hb.summable).trans_eq hb.tsum_eq)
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
    rw [scale, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (vol_pos Λ).ne'), one_mul]
    let q := Λ.momentum 0 (-m)
    let c (a : Fin 3) : ℂ := -(I*(q a:ℂ))
    let x (a : Fin 3) (t : ℕ) : ℂ := (w t : ℂ) * ∑ i, tagStress S i (l • (-m)) (B.ψ t) j a
    have ek := B.kinetic_summable_of_hessian hc
    have st (a : Fin 3) : Summable (x a) := B.canonical_stress_summable (l • (-m)) j a ek
    have h₂ : HasSum (fun t => ∑ a, c a * ((fold:ℂ) * x a t))
        (∑ a, c a * ((fold:ℂ) * ∑' t, x a t)) :=
      hasSum_sum fun a _ => (((st a).hasSum.mul_left (fold:ℂ)).mul_left (c a))
    have h₁ : HasSum (fun t => coeffCLM m (G t)) (coeffCLM m F) := (coeffCLM m).hasSum sG.hasSum
    have term (t : ℕ) : coeffCLM m (G t) = ∑ a, c a * ((fold:ℂ) * x a t) := by
      dsimp only [G]
      rw [map_smul, map_sum]
      simp only [map_sum, coeffCLM_apply]
      have cP (i : Fin N) (a : Fin 3) : coeff ((mP t i a).toLp (P t i a)) m =
          c a * tagStress S i (l • (-m)) (B.ψ t) j a := by
        rw [coeff_congr_ae (MemLp.coeFn_toLp (mP t i a)) m]
        have e := tag_stress_partial_mode Λ hl i a j (B.ψ t) (B.graph t) (-m)
        rw [neg_neg] at e
        exact e
      simp only [cP, x, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    have eq := h₁.unique (h₂.congr_fun term)
    rw [coeffCLM_apply] at eq
    rw [eq]
    rfl

/-- **Stress from the Hessian.** The uniform intensive tagged Hessian gives
the uniform folded stress divergence for the same physical Gibbs family. -/
theorem uniformStressDivergence_of_hessian (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ)
    (hessian : UniformTaggedHessian Λ M β) : UniformStressDivergence Λ M β := by
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨C,hC,col⟩ := tag_stress_partial_bound Λ
  refine ⟨3*(Λ.vol⁻¹ * (3*C*((M.q:ℝ) + H))), hH.mono fun l h hl B => ?_⟩
  obtain ⟨hc,hb⟩ := h hl B
  have each (j : Fin 3) := B.stress_divergence_of_hessian hc hC
    (fun i a j u hu => col hl i a j u hu) j
  choose stress hs hn ht using each
  refine ⟨stress, hs, ?_, fun m _ j => ht j m⟩
  have one (j : Fin 3) : lpNorm (stress j) p₀ μcell ≤ Λ.vol⁻¹ * (3*C*((M.q:ℝ) + H)) :=
    (hn j).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)) (inv_nonneg.mpr (vol_pos Λ).le))
  calc (∑ j, lpNorm (stress j) p₀ μcell) ≤ ∑ _j : Fin 3, Λ.vol⁻¹ * (3*C*((M.q:ℝ) + H)) :=
        Finset.sum_le_sum fun j _ => one j
    _ = _ := by simp

/-- **Physical Gibbs–Ward passage, stress discharged.** The remaining finite
cell inputs are the spectator readouts (positive floor), the localized
tagged Hessian absorption (item (a)) and the folded electronic force
(items (b), (c)). -/
theorem gibbsWardPassage_of_absorption_and_force {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (floor : EventualSpectatorReadouts Λ M β)
    (absorb : TaggedHessianLocalAbsorption Λ M β)
    (force : ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      UniformElectronicForce Λ M β (nuclear Λ M G)) :
    GibbsWardPassage Λ M β := by
  have hessian := uniformTaggedHessian_of_local_absorption absorb
  exact gibbsWardPassage_of_hessian_and_forces hβ floor hessian
    (uniformStressDivergence_of_hessian Λ M β hessian) force

end ThermalCrystals.PhysicalBoundary
