import ThermalCrystals.Ground.GroundWardForceObservable

/-!
# The folded stress divergence of a ground ensemble from its tagged Hessian

Ground twin of the warm files `SharedWardMeasuredMode` (definitions), `SharedWardGibbsStressSum`,
`SharedWardCanonicalBalance` and `SharedWardStressOfHessian`. The canonical weights
`canonicalGibbs B.levels` are replaced by the ground weights `E.weight` and the columns `B.ψ`
by `E.cell.ψ`. There is no temperature and no heat term. The per-column statements
(`weak_ward_stress`, `tagStress_bound` and the column bound and mode of the tagged stress
derivative) are state-agnostic and are applied to `E.cell` unchanged.

* `GroundCell.wardLevelRow`, `GroundCell.wardStressDivergence`: the Ward row of a tagged
  multiplier on one weighted column and the folded stress divergence of the ensemble.
* `GroundCell.kinetic_summable`: the weighted kinetic series is a finite sum, because the
  ground weights have finite support (`GroundCell.weight_support_finite`).
* `GroundCell.ward_balance`: the signed Ward balance of the ground ensemble at one mode.
* `GroundUniformStressDivergence`: ground twin of `UniformStressDivergence`.
* `groundUniformStressDivergence_of_hessian`: it follows from `GroundUniformTaggedHessian`.
-/

noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate

namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "Mode" => Fin 3 → ℤ
local notation "N" => M.q*l^3
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)


/-! ## The Ward row and the stress divergence of the ground ensemble -/

/-- The Ward row of the tagged multiplier family `V` on the column `t`, with the ensemble
weight per primitive cell (ground twin of `GibbsCell.wardLevelRow`). -/
def GroundCell.wardLevelRow (E : GroundCell M l hl) (m : Mode) (j : Fin 3) (t : ℕ)
    (V : Fin N → SectorConfig N → ℝ) : ℂ :=
  let k := l • (-m)
  let a := I*(Λ.momentum 0 (-m) j:ℂ)
  let D i := WardPilot.first (Λ.supercell l hl) (E.cell.ψ t) i j
  (((l:ℝ)^3)⁻¹ * E.weight t:ℝ) * ∑ i : Fin N, ∫ x,
    (V i x:ℂ)*tagMode i k x*
      (a*(conj (E.cell.ψ t x)*E.cell.ψ t x) + conj (D i x)*E.cell.ψ t x + conj (E.cell.ψ t x)*D i x)
      ∂fermionConfigMeasure (Λ.supercell l hl) N

/-- The folded kinetic stress divergence of the ground ensemble at the primitive mode `m`
(ground twin of `GibbsCell.wardStressDivergence`). -/
def GroundCell.wardStressDivergence (E : GroundCell M l hl) (m : Mode) (j : Fin 3) : ℂ :=
  ∑ a : Fin 3, -(I*(Λ.momentum 0 (-m) a:ℂ)) *
    ((((l:ℝ)^3)⁻¹:ℝ) * ∑' t, (E.weight t:ℂ) *
      ∑ i, tagStress (Λ.supercell l hl) i (l • (-m)) (E.cell.ψ t) j a)

/-- The Ward row of a level without weight vanishes. -/
theorem GroundCell.wardLevelRow_of_weight_eq_zero (E : GroundCell M l hl) (m : Mode) (j : Fin 3)
    {t : ℕ} (ht : E.weight t = 0) (V : Fin N → SectorConfig N → ℝ) :
    E.wardLevelRow m j t V = 0 := by
  simp [GroundCell.wardLevelRow, ht]

/-- A weighted level sum over the ground ensemble is a finite sum: any sequence that vanishes
off the weight support is summable. -/
theorem GroundCell.summable_of_weight_support (E : GroundCell M l hl) {X : Type*}
    [AddCommMonoid X] [TopologicalSpace X] {f : ℕ → X}
    (hf : ∀ t, E.weight t = 0 → f t = 0) : Summable f := by
  classical
  apply summable_of_ne_finset_zero (s := E.weight_support_finite.toFinset)
  intro t ht
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at ht
  exact hf t ht

/-- The weighted kinetic series of a ground ensemble is summable. In the warm chain this is
`GibbsCell.kinetic_summable_of_hessian`; here the weights have finite support. -/
theorem GroundCell.kinetic_summable (E : GroundCell M l hl) :
    Summable (fun t => E.weight t *
      (sectorKin (Λ.supercell l hl) (E.cell.ψ t) (E.cell.ψ t)).re) :=
  E.summable_of_weight_support fun t ht => by simp [ht]

/-- The weighted signed stress components of the ground columns are summable (ground twin of
`GibbsCell.canonical_stress_summable`). -/
theorem GroundCell.stress_summable (E : GroundCell M l hl) (k : Fin 3 → ℤ) (j a : Fin 3) :
    Summable (fun n => (E.weight n : ℂ) *
      ∑ i, tagStress (Λ.supercell l hl) i k (E.cell.ψ n) j a) :=
  E.summable_of_weight_support fun t ht => by simp [ht]

/-! ## The signed Ward balance of the ground ensemble -/

/-- The weighted sum over the ground columns of the signed Ward force of the full Coulomb
energy is the stress divergence minus the measured density term (ground twin of
`GibbsCell.canonical_ward_balance`; the kinetic summability premise of the warm statement
holds for every ground ensemble and is dropped). -/
theorem GroundCell.ward_balance (E : GroundCell M l hl) (m : Mode) (j : Fin 3) :
    let S := Λ.supercell l hl
    let k := l • (-m)
    let q := Λ.momentum 0 (-m)
    let w := fun t => (E.weight t : ℂ)
    let fold : ℂ := (((l:ℝ)^3)⁻¹:ℝ)
    let stress := fun a : Fin 3 => ∑' t, w t * ∑ i, tagStress S i k (E.cell.ψ t) j a
    HasSum (fun t => fold * (w t * ∑ i : Fin (M.q*l^3), ∫ x,
      (coulomb M l hl E.cell.green x : ℂ) * tagMode i k x *
        (I*(q j:ℂ)*(conj (E.cell.ψ t x)*E.cell.ψ t x) +
          conj (WardPilot.first S (E.cell.ψ t) i j x) * E.cell.ψ t x +
          conj (E.cell.ψ t x) * WardPilot.first S (E.cell.ψ t) i j x) ∂fermionConfigMeasure S _))
      ((∑ a, -(I * (q a:ℂ)) * (fold * stress a)) -
        (I*(q j:ℂ)*(Λ.kin 0 (-m):ℂ)/2) *
          ((Λ.vol:ℂ) * coeff (fun x => (E.primitiveDensity x:ℂ)) m)) := by
  intro S k q w fold stress
  have moment : S.momentum 0 k = q := folded_tag_momentum Λ l hl (-m)
  have kinetic : S.kin 0 k = Λ.kin 0 (-m) := by simp only [Lattice.kin,moment,q]
  have dist := E.density_mode m
  simp only at dist
  let c a := -(I * (q a:ℂ))
  let b := I * (q j:ℂ) * (Λ.kin 0 (-m):ℂ)/2
  have one (a : Fin 3) := (((E.stress_summable k j a).hasSum).mul_left fold).mul_left (c a)
  have all := (hasSum_sum (fun a (_ : a ∈ (Finset.univ:Finset (Fin 3))) => one a)).sub (dist.mul_left b)
  apply all.congr_fun
  intro t
  have eq (i : Fin (M.q*l^3)) : (∫ x, (coulomb M l hl E.cell.green x : ℂ) * tagMode i k x *
      (I*(q j:ℂ)*(conj (E.cell.ψ t x)*E.cell.ψ t x) +
        conj (WardPilot.first S (E.cell.ψ t) i j x)*E.cell.ψ t x +
        conj (E.cell.ψ t x)*WardPilot.first S (E.cell.ψ t) i j x) ∂fermionConfigMeasure S _) =
        (∑ a : Fin 3, -(I*(q a:ℂ))*tagStress S i k (E.cell.ψ t) j a) -
          (I*(q j:ℂ)*(Λ.kin 0 (-m):ℂ)/2)*tagCross S i k (E.cell.ψ t) (E.cell.ψ t) := by
    rw [← moment,← kinetic]
    exact E.cell.weak_ward_stress t i j k
  simp_rw [eq]
  simp only [Finset.sum_sub_distrib,mul_sub,Finset.mul_sum, c,b,w,S,k,fold]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin (M.q*l^3))) (t:=Finset.univ (α:=Fin 3))]
  apply congrArg₂ (·-·)
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

/-! ## The stress divergence from the tagged Hessian -/

/-- The stress divergence of a ground ensemble is the Fourier transform of an `L^(3/2)`
function bounded by the motif charge and the intensive Hessian trace (ground twin of
`GibbsCell.stress_divergence_of_hessian`). -/
theorem GroundCell.stress_divergence_of_hessian (E : GroundCell M l hl)
    (hc : Summable E.tagHessianCost) {C : ℝ} (_hC : 0 ≤ C)
    (col : ∀ (i : Fin (M.q*l^3)) (a j : Fin 3) (u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)),
      sectorMemH2 (Λ.supercell l hl) u →
      MemLp (tagStressPartial Λ hl i a j u) p₀ μcell ∧
      lpNorm (tagStressPartial Λ hl i a j u) p₀ μcell ≤
        C * (‖u‖^2 + ∑ b, ‖WardPilot.second (Λ.supercell l hl) u i b‖^2))
    (j : Fin 3) :
    ∃ stress : Cell → ℂ, MemLp stress p₀ μcell ∧
      lpNorm stress p₀ μcell ≤ Λ.vol⁻¹ * (3*C*((M.q:ℝ) + ∑' t, E.tagHessianCost t)) ∧
      ∀ m : Fin 3 → ℤ, E.wardStressDivergence m j = (Λ.vol:ℂ) * coeff stress m := by
  let S := Λ.supercell l hl
  let fold : ℝ := ((l:ℝ)^3)⁻¹
  let w (t : ℕ) := E.weight t
  let h (t : ℕ) (i : Fin N) := ∑ b, ‖WardPilot.second S (E.cell.ψ t) i b‖^2
  let P (t : ℕ) (i : Fin N) (a : Fin 3) : Cell → ℂ :=
    fun x => (tagStressPartial Λ hl i a j (E.cell.ψ t) x : ℂ)
  have mP (t i a) : MemLp (P t i a) p₀ μcell := (col i a j (E.cell.ψ t) (E.cell.graph t)).1.ofReal
  let G (t : ℕ) : Lp ℂ p₀ μcell := ((fold * w t : ℝ) : ℂ) • ∑ i, ∑ a, (mP t i a).toLp (P t i a)
  have wn (t) : 0 ≤ fold * w t := mul_nonneg (by positivity) (E.weight_nonneg _)
  have nP (t i a) : ‖(mP t i a).toLp (P t i a)‖ ≤ C * (1 + h t i) := by
    rw [Lp.norm_toLp]
    have e : eLpNorm (P t i a) p₀ μcell = eLpNorm (tagStressPartial Λ hl i a j (E.cell.ψ t)) p₀ μcell :=
      eLpNorm_congr_norm_ae (mP t i a).aestronglyMeasurable
        (col i a j (E.cell.ψ t) (E.cell.graph t)).1.aestronglyMeasurable
        (ae_of_all _ fun x => Complex.norm_real _)
    rw [e, toReal_eLpNorm]
    have := (col i a j (E.cell.ψ t) (E.cell.graph t)).2
    rwa [E.cell.ortho.norm_eq_one t, one_pow] at this
  have inner (t : ℕ) : ∑ i : Fin N, ∑ _a : Fin 3, C * (1 + h t i) =
      3*C*((N:ℝ) + ∑ i, h t i) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_one]
    push_cast
    ring
  have cost (t : ℕ) : E.tagHessianCost t = fold * w t * ∑ i, h t i := rfl
  let bound (t : ℕ) := 3*C*((N:ℝ)*(fold*w t) + E.tagHessianCost t)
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
    have hh := E.weight_sum.mul_left (M.q:ℝ)
    rw [mul_one] at hh
    apply hh.congr_fun
    intro t
    dsimp only [fold, w]
    field_simp [show (l:ℝ) ≠ 0 by exact_mod_cast (show l ≠ 0 by omega)]
  have hb : HasSum bound (3*C*((M.q:ℝ) + ∑' t, E.tagHessianCost t)) :=
    (mass.add hc.hasSum).mul_left (3*C)
  have sG : Summable G := Summable.of_norm_bounded hb.summable nG
  let F := ∑' t, G t
  have nF : ‖F‖ ≤ 3*C*((M.q:ℝ) + ∑' t, E.tagHessianCost t) := by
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
    let x (a : Fin 3) (t : ℕ) : ℂ := (w t : ℂ) * ∑ i, tagStress S i (l • (-m)) (E.cell.ψ t) j a
    have st (a : Fin 3) : Summable (x a) := E.stress_summable (l • (-m)) j a
    have h₂ : HasSum (fun t => ∑ a, c a * ((fold:ℂ) * x a t))
        (∑ a, c a * ((fold:ℂ) * ∑' t, x a t)) :=
      hasSum_sum fun a _ => (((st a).hasSum.mul_left (fold:ℂ)).mul_left (c a))
    have h₁ : HasSum (fun t => coeffCLM m (G t)) (coeffCLM m F) := (coeffCLM m).hasSum sG.hasSum
    have term (t : ℕ) : coeffCLM m (G t) = ∑ a, c a * ((fold:ℂ) * x a t) := by
      dsimp only [G]
      rw [map_smul, map_sum]
      simp only [map_sum, coeffCLM_apply]
      have cP (i : Fin N) (a : Fin 3) : coeff ((mP t i a).toLp (P t i a)) m =
          c a * tagStress S i (l • (-m)) (E.cell.ψ t) j a := by
        rw [coeff_congr_ae (MemLp.coeFn_toLp (mP t i a)) m]
        have e := tag_stress_partial_mode Λ hl i a j (E.cell.ψ t) (E.cell.graph t) (-m)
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

/-- **Ground uniform stress divergence.** The folded kinetic stress divergence of every
ground ensemble is a function in strong `L^(3/2)` with a size-independent bound. Ground twin
of `UniformStressDivergence`, with `E.weight` and `E.cell.ψ` in place of the canonical
weights and columns; no temperature enters. -/
def GroundUniformStressDivergence (M : NeutralMotif Λ) : Prop :=
  ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
    ∃ stress : Fin 3 → Cell → ℂ, (∀ j, MemLp (stress j) p₀ μcell) ∧
      (∑ j, lpNorm (stress j) p₀ μcell) ≤ K ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j,
        E.wardStressDivergence m j = (Λ.vol:ℂ) * coeff (stress j) m

/-- **Ground stress from the Hessian.** The uniform ground tagged Hessian gives the uniform
ground stress divergence (ground twin of `uniformStressDivergence_of_hessian`). -/
theorem groundUniformStressDivergence_of_hessian (M : NeutralMotif Λ)
    (hessian : GroundUniformTaggedHessian M) : GroundUniformStressDivergence M := by
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨C,hC,col⟩ := tag_stress_partial_bound Λ
  refine ⟨3*(Λ.vol⁻¹ * (3*C*((M.q:ℝ) + H))), hH.mono fun l h hl E => ?_⟩
  obtain ⟨hc,hb⟩ := h hl E
  have each (j : Fin 3) := E.stress_divergence_of_hessian hc hC
    (fun i a j u hu => col hl i a j u hu) j
  choose stress hs hn ht using each
  refine ⟨stress, hs, ?_, fun m _ j => ht j m⟩
  have one (j : Fin 3) : lpNorm (stress j) p₀ μcell ≤ Λ.vol⁻¹ * (3*C*((M.q:ℝ) + H)) :=
    (hn j).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)) (inv_nonneg.mpr (vol_pos Λ).le))
  calc (∑ j, lpNorm (stress j) p₀ μcell) ≤ ∑ _j : Fin 3, Λ.vol⁻¹ * (3*C*((M.q:ℝ) + H)) :=
        Finset.sum_le_sum fun j _ => one j
    _ = _ := by simp

end ThermalCrystals.Ground
