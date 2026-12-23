module

public import ThermalCrystals.Ground.GroundFilling

/-!
# The fibre energy as a Fourier matrix pairing

For a density matrix `γ` in the fibre `κ` with `∑ₐ (1 + Tₐ(κ))² ⟨eₐ, γ eₐ⟩ < ∞`, where `Tₐ(κ)` is
the kinetic symbol, the Fourier series of the density converges absolutely. Hence the energy
`Tr (-½ D² γ) + ∫ u n_γ` of an integrable potential `u` is the absolutely convergent sum of the
Fourier matrix of `γ` against the matrix of `-½ D² + u`.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

local notation "Z" => Fin 3 → ℤ

/-- The symbol of `1 - ½ D²` in the fibre `κ`. -/
def symbol (L : Lattice) (κ : Fin 3 → ℝ) (a : Z) : ℝ := 1 + L.kin κ a

theorem one_le_symbol (L : Lattice) (κ : Fin 3 → ℝ) (a : Z) : 1 ≤ symbol L κ a :=
  le_add_of_nonneg_right (kin_nonneg L κ a)

theorem symbol_pos (L : Lattice) (κ : Fin 3 → ℝ) (a : Z) : 0 < symbol L κ a :=
  one_pos.trans_le (one_le_symbol L κ a)

theorem symbol_inv_sq_le (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (a : Z) :
    (symbol L κ a)⁻¹ ^ 2 ≤ powKinMajorant L 2 a := by
  have h := rpow_kin_le_powKinMajorant L (s := 2) (by norm_num) hκ a
  change symbol L κ a ^ (-2 : ℝ) ≤ _ at h
  rwa [Real.rpow_neg (symbol_pos L κ a).le, Real.rpow_two, ← inv_pow] at h

theorem symbol_inv_sq_summable (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    Summable fun a => (symbol L κ a)⁻¹ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (symbol_inv_sq_le L hκ)
    (powKinMajorant_summable L (by norm_num))

/-- The Fourier matrix of a potential. -/
def potentialEntry (u : Cell → ℝ) (a b : Z) : ℂ :=
  ∫ x, (u x : ℂ) * (UnitAddTorus.mFourier a x * conj (UnitAddTorus.mFourier b x)) ∂μcell

/-- The Fourier matrix of `-½ D² + u` in the fibre `κ`. -/
def energyEntry (L : Lattice) (u : Cell → ℝ) (κ : Fin 3 → ℝ) (a b : Z) : ℂ :=
  (if a = b then (L.kin κ a : ℂ) else 0) + potentialEntry u a b

theorem norm_potentialEntry_le (u : Cell → ℝ) (a b : Z) :
    ‖potentialEntry u a b‖ ≤ ∫ x, |u x| ∂μcell := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x => ?_))
  simp [norm_mFourier_apply]

private theorem hasSum_mul_conj {ι : Type*} {c : ι → ℂ} {z : ℂ} (h : HasSum c z)
    (hn : Summable fun i => ‖c i‖) :
    HasSum (fun q : ι × ι => c q.1 * conj (c q.2)) ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hc : HasSum (fun i => conj (c i)) (conj z) := h.map (starRingEnd ℂ) Complex.continuous_conj
  have hs : Summable fun q : ι × ι => c q.1 * conj (c q.2) :=
    .of_norm (by simpa using hn.mul_of_nonneg hn (fun _ => norm_nonneg _) fun _ => norm_nonneg _)
  have h2 := h.mul hc hs
  rwa [Complex.mul_conj', ← Complex.ofReal_pow] at h2

/-- The potential energy of an orbital with absolutely summable Fourier coefficients. -/
theorem hasSum_potential_orbital {u : Cell → ℝ} (hu : Integrable u μcell) {f : Cell → ℂ}
    (hf : MemLp f 2 μcell) (hs : Summable fun a => ‖coeff f a‖) :
    HasSum (fun q : Z × Z => potentialEntry u q.1 q.2 * (coeff f q.1 * conj (coeff f q.2)))
      ((∫ x, u x * ‖f x‖ ^ 2 ∂μcell : ℝ) : ℂ) := by
  let T (n : Z) : C(Cell, ℂ) := coeff f n • UnitAddTorus.mFourier n
  have hT : Summable fun n => ‖T n‖ := by
    simpa [T, norm_smul, UnitAddTorus.mFourier_norm] using hs
  have hF : ((∑' n, T n : C(Cell, ℂ)) : Cell → ℂ) =ᵐ[μcell] f := by
    have eq : ContinuousMap.toLp 2 μcell ℂ (∑' n, T n) = cellToLp hf := by
      apply (hT.of_norm.hasSum.mapL (ContinuousMap.toLp 2 μcell ℂ)).unique
      refine ((UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr (cellToLp hf)).congr_fun
        fun n => ?_
      dsimp only [T]
      rw [map_smul, ← coeff_eq_repr hf n, UnitAddTorus.coe_mFourierBasis]
      rfl
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μcell _).symm.trans (eq ▸ hf.coeFn_toLp)
  let g (q : Z × Z) (x : Cell) : ℂ := (u x : ℂ) * (T q.1 x * conj (T q.2 x))
  have hg (q : Z × Z) (x : Cell) : ‖g q x‖ = |u x| * (‖coeff f q.1‖ * ‖coeff f q.2‖) := by
    simp [g, T, norm_mFourier_apply]
  have hsum := hs.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h := hasSum_integral_of_summable_integral_norm (μ := μcell) (F := g) (fun q => by
      refine Integrable.mono' (hu.abs.mul_const (‖coeff f q.1‖ * ‖coeff f q.2‖)) ?_
        (.of_forall fun x => (hg q x).le)
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
        ((T q.1).continuous.mul
          (Complex.continuous_conj.comp (T q.2).continuous)).aestronglyMeasurable)
    (by simpa only [hg, integral_mul_const] using hsum.mul_left (∫ x, |u x| ∂μcell))
  convert h using 1
  · funext q
    rw [potentialEntry, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [g, T, ContinuousMap.smul_apply, smul_eq_mul, map_mul]
    ring
  · rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    have hx' : HasSum (fun n => T n x) (f x) := by
      rw [← hx]
      exact hT.of_norm.hasSum.map (ContinuousMap.evalCLM ℂ x) (ContinuousMap.evalCLM ℂ x).continuous
    have hn : Summable fun n => ‖T n x‖ := by simpa [T, norm_mFourier_apply] using hs
    rw [((hasSum_mul_conj hx' hn).mul_left (u x : ℂ)).tsum_eq]
    push_cast
    ring

theorem hasSum_fourierEntry (γ : DensityMatrix) (a b : Z) :
    HasSum (fun i => (γ.n i : ℂ) * (coeff (γ.φ i) a * conj (coeff (γ.φ i) b)))
      (fourierEntry γ a b) := by
  have h := ((γ.operator_summable.hasSum.mapL
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) (fourierVector b))).mapL
    (innerSL ℂ (fourierVector a)))
  refine h.congr_fun fun i => ?_
  rw [γ.coeff_eq_inner_vector, γ.coeff_eq_inner_vector]
  change _ = inner ℂ (fourierVector a)
    ((γ.n i : ℂ) • (inner ℂ (γ.vector i) (fourierVector b) • γ.vector i))
  rw [inner_smul_right, inner_smul_right, ← inner_conj_symm (γ.vector i) (fourierVector b)]
  exact congrArg _ (mul_comm _ _)

/-- Weighted square summability of the coefficients makes the products summable. -/
private theorem pair_summable {α β : Type*} {n : α → ℝ} {c : α → β → ℂ} {s : β → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hs : ∀ a, 0 < s a) (hw : Summable fun a => (s a)⁻¹ ^ 2)
    (hm : Summable fun p : α × β => n p.1 * (s p.2 ^ 2 * ‖c p.1 p.2‖ ^ 2)) :
    Summable fun p : α × (β × β) => n p.1 * (‖c p.1 p.2.1‖ * ‖c p.1 p.2.2‖) := by
  have h1 := hm.mul_of_nonneg hw
    (fun p => mul_nonneg (hn _) (by positivity)) (fun _ => sq_nonneg _)
  have h2 := (Equiv.prodAssoc α β β).symm.summable_iff.mpr h1
  have h3 := ((Equiv.refl α).prodCongr (Equiv.prodComm β β)).summable_iff.mpr h2
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (hn _) (by positivity)) (fun p => ?_)
    (h2.add h3)
  have hx := hs p.2.1
  have hy := hs p.2.2
  have e : ‖c p.1 p.2.1‖ * ‖c p.1 p.2.2‖ = (s p.2.1 * ‖c p.1 p.2.1‖ * (s p.2.2)⁻¹) *
      (s p.2.2 * ‖c p.1 p.2.2‖ * (s p.2.1)⁻¹) := by field_simp
  have h : ‖c p.1 p.2.1‖ * ‖c p.1 p.2.2‖ ≤ (s p.2.1 * ‖c p.1 p.2.1‖ * (s p.2.2)⁻¹) ^ 2 +
      (s p.2.2 * ‖c p.1 p.2.2‖ * (s p.2.1)⁻¹) ^ 2 := by
    rw [e]
    nlinarith [sq_nonneg (s p.2.1 * ‖c p.1 p.2.1‖ * (s p.2.2)⁻¹ -
      s p.2.2 * ‖c p.1 p.2.2‖ * (s p.2.1)⁻¹), sq_nonneg (s p.2.1 * ‖c p.1 p.2.1‖ * (s p.2.2)⁻¹),
      sq_nonneg (s p.2.2 * ‖c p.1 p.2.2‖ * (s p.2.1)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (hn p.1)).trans_eq ?_
  simp only [Function.comp, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map, id, Equiv.prodComm_apply, Prod.swap]
  ring

section moment

variable {L : Lattice} {κ : Fin 3 → ℝ} (γ : DensityMatrix)
  (hM : Summable fun a => symbol L κ a ^ 2 * γ.modeOccupation a)

include hM

theorem hasSum_kinetic :
    HasSum (fun a => L.kin κ a * γ.modeOccupation a) (γ.kineticENN L κ).toReal := by
  have h0 (a : Z) : 0 ≤ L.kin κ a * γ.modeOccupation a :=
    mul_nonneg (kin_nonneg L κ a) (γ.modeOccupation_nonneg a)
  have hs : Summable fun a => L.kin κ a * γ.modeOccupation a := by
    refine Summable.of_nonneg_of_le h0 (fun a => ?_) hM
    have := one_le_symbol L κ a
    exact mul_le_mul_of_nonneg_right
      (by rw [show L.kin κ a = symbol L κ a - 1 by simp [symbol]]; nlinarith)
      (γ.modeOccupation_nonneg a)
  rw [γ.kineticENN_eq_modes, ← ENNReal.ofReal_tsum_of_nonneg h0 hs,
    ENNReal.toReal_ofReal (tsum_nonneg h0)]
  exact hs.hasSum

theorem finiteKinetic_of_moment : γ.FiniteKinetic L κ := by
  have h0 (a : Z) : 0 ≤ L.kin κ a * γ.modeOccupation a :=
    mul_nonneg (kin_nonneg L κ a) (γ.modeOccupation_nonneg a)
  change γ.kineticENN L κ < ⊤
  rw [γ.kineticENN_eq_modes, ← ENNReal.ofReal_tsum_of_nonneg h0 (hasSum_kinetic γ hM).summable]
  exact ENNReal.ofReal_lt_top

private theorem moment_family_summable : Summable fun p : ℕ × Z =>
    γ.n p.1 * (symbol L κ p.2 ^ 2 * ‖coeff (γ.φ p.1) p.2‖ ^ 2) := by
  have h (a : Z) : HasSum (fun i => γ.n i * (symbol L κ a ^ 2 * ‖coeff (γ.φ i) a‖ ^ 2))
      (symbol L κ a ^ 2 * γ.modeOccupation a) := by
    rw [γ.modeOccupation_eq]
    exact ((γ.mode_summable a).hasSum.mul_left (symbol L κ a ^ 2)).congr_fun fun i => by ring
  have hs : Summable fun p : Z × ℕ =>
      γ.n p.2 * (symbol L κ p.1 ^ 2 * ‖coeff (γ.φ p.2) p.1‖ ^ 2) := by
    rw [summable_prod_of_nonneg fun p => mul_nonneg (γ.occ_nonneg _) (by positivity)]
    exact ⟨fun a => (h a).summable, hM.congr fun a => (h a).tsum_eq.symm⟩
  exact hs.prod_symm

/-- The Fourier matrix pairing of the potential energy. -/
theorem hasSum_potential (hκ : κ ∈ BZ) {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
    HasSum (fun q : Z × Z => potentialEntry u q.1 q.2 * fourierEntry γ q.1 q.2)
      ((∫ x, u x * γ.density x ∂μcell : ℝ) : ℂ) := by
  have hB := zoneFormBound_of_memLp_two L hu
  have hu1 := hu.integrable one_le_two
  set U := ∫ x, |u x| ∂μcell
  have hU : 0 ≤ U := integral_nonneg fun _ => abs_nonneg _
  let c (i : ℕ) (a : Z) : ℂ := coeff (γ.φ i) a
  let G : ℕ × (Z × Z) → ℂ := fun p =>
    (γ.n p.1 : ℂ) * (potentialEntry u p.2.1 p.2.2 * (c p.1 p.2.1 * conj (c p.1 p.2.2)))
  have hm := moment_family_summable γ hM
  have hw := symbol_inv_sq_summable L hκ
  have hG : Summable G := by
    refine Summable.of_norm_bounded ((pair_summable (c := c) γ.occ_nonneg (symbol_pos L κ) hw
      hm).mul_left U) fun p => ?_
    have hN : ‖G p‖ = γ.n p.1 * (‖potentialEntry u p.2.1 p.2.2‖ *
        (‖c p.1 p.2.1‖ * ‖c p.1 p.2.2‖)) := by
      simp [G, abs_of_nonneg (γ.occ_nonneg p.1)]
    rw [hN, mul_left_comm U]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_potentialEntry_le u _ _)
      (by positivity)) (γ.occ_nonneg p.1)
  have hrow (i : ℕ) : HasSum (fun q => G (i, q))
      ((γ.n i * ∫ x, u x * ‖γ.φ i x‖ ^ 2 ∂μcell : ℝ) : ℂ) := by
    by_cases h0 : γ.n i = 0
    · simp [G, h0]
    · have hc : Summable fun a => ‖c i a‖ := by
        have h1 : Summable fun a => symbol L κ a ^ 2 * ‖c i a‖ ^ 2 :=
          (summable_mul_left_iff h0).mp (hm.prod_factor i)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) (h1.add hw)
        have hx : 0 < symbol L κ a := symbol_pos L κ a
        have e : ‖c i a‖ = symbol L κ a * ‖c i a‖ * (symbol L κ a)⁻¹ := by field_simp
        nlinarith [sq_nonneg (symbol L κ a * ‖c i a‖ - (symbol L κ a)⁻¹),
          sq_nonneg (symbol L κ a * ‖c i a‖), sq_nonneg (symbol L κ a)⁻¹]
      have h := (hasSum_potential_orbital hu1 (γ.memL2 i) hc).mul_left (γ.n i : ℂ)
      push_cast at h ⊢
      exact h
  have hpot := (Complex.hasSum_ofReal.mpr (γ.potential_hasSum hB.1
    (γ.weight_density_integrable hB hκ (finiteKinetic_of_moment γ hM))))
  have hall : HasSum G ((∫ x, u x * γ.density x ∂μcell : ℝ) : ℂ) := by
    rw [hpot.unique (hG.hasSum.prod_fiberwise hrow)]
    exact hG.hasSum
  refine ((Equiv.prodComm _ _).hasSum_iff.mpr hall).prod_fiberwise fun q => ?_
  refine ((hasSum_fourierEntry γ q.1 q.2).mul_left (potentialEntry u q.1 q.2)).congr_fun
    fun i => ?_
  simp only [G, c, Function.comp, Equiv.prodComm_apply, Prod.swap]
  ring

/-- The fibre energy is the pairing of the Fourier matrices of `-½ D² + u` and `γ`. -/
theorem hasSum_energy (hκ : κ ∈ BZ) {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
    HasSum (fun q : Z × Z => energyEntry L u κ q.1 q.2 * fourierEntry γ q.1 q.2)
      (γ.grandEnergy L u κ 0 : ℂ) := by
  have hd (a : Z) : fourierEntry γ a a = γ.modeOccupation a :=
    Complex.ext (fourierEntry_diag γ a) (γ.operator_quadratic_im_zero _)
  have hinj : Function.Injective fun a : Z => (a, a) := fun a b h => congrArg Prod.fst h
  have hk : HasSum (fun q : Z × Z => (if q.1 = q.2 then (L.kin κ q.1 : ℂ) else 0) *
      fourierEntry γ q.1 q.2) ((γ.kineticENN L κ).toReal : ℂ) := by
    refine (hinj.hasSum_iff fun q hq => ?_).mp ?_
    · rw [ite_eq_right fun h => hq ⟨q.1, Prod.ext rfl h⟩, zero_mul]
    · refine (Complex.hasSum_ofReal.mpr (hasSum_kinetic γ hM)).congr_fun fun a => ?_
      simp [hd]
  convert hk.add (hasSum_potential γ hM hκ hu) using 1
  · funext q
    rw [energyEntry, add_mul]
  · simp [DensityMatrix.grandEnergy]

end moment

end ThermalCrystals.Ground
