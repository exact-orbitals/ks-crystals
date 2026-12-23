module

public import ThermalCrystals.Ground.FourierFieldOperator
public import ThermalCrystals.Ground.GroundEnergy
public import ThermalCrystals.DensityMatrixBasic
public import ThermalCrystals.Uniqueness.SpectralEnergy
public import ThermalCrystals.FDSpectralTail
public import ThermalCrystals.MeasurableEigen

/-!
# The filling of the levels as an energy minimum

For a potential `u` and a chemical potential `μ`, the energy `Tr (-½ D² γ) + ∫ (u - μ) n_γ` of a
density matrix `γ` in one fibre is smallest when the levels of `u` below `μ` are filled twice and
those above are empty. The excess of any other `γ` is at least `∑ᵢ (εᵢ - μ) (⟨φᵢ, γ φᵢ⟩ - gᵢ)`, a
sum of nonnegative terms, and if it vanishes, then `γ φᵢ = 2 φᵢ` below `μ` and `γ φᵢ = 0` above.

Two zero-temperature occupations of two potentials with the same density therefore obey each
other's filling rule, because the two excesses add up to a multiple of the difference of the
densities.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

open Uniqueness

/-- The zero-temperature filling rule at level `μ`. -/
def GroundRule {ι : Type*} (ε : ι → ℝ) (μ : ℝ) (n : ι → ℝ) : Prop :=
  ∀ i, (ε i < μ → n i = 2) ∧ (μ < ε i → n i = 0)

/-- Eigenvalues of a form that is bounded below by `-C` are at least `-C`. -/
theorem eigen_lower {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} (E : Eigenbasis L v κ)
    {C : ℝ} (hb : ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re) (i : ℕ) :
    -C ≤ E.ε i := by
  have h := hb _ (E.eigen i).1
  rw [(E.eigen i).2 _ (E.eigen i).1, E.orthonormal i i, ite_eq_left rfl, mul_one] at h
  simpa using h

end ThermalCrystals.Ground

namespace ThermalCrystals.DensityMatrix

open Uniqueness Ground

variable {L : Lattice} {u : Cell → ℝ} {κ : Fin 3 → ℝ}

/-- The energy `Tr (-½ D² γ) + ∫ (u - μ) n_γ` of a density matrix in one fibre. -/
def grandEnergy (γ : DensityMatrix) (L : Lattice) (u : Cell → ℝ) (κ : Fin 3 → ℝ) (μ : ℝ) : ℝ :=
  (γ.kineticENN L κ).toReal + (∫ x, u x * γ.density x ∂μcell) - μ * γ.trace

/-- The energies of the orbitals add up to the kinetic and potential energy. -/
theorem hasSum_form (γ : DensityMatrix) (hu : ZoneFormBound L u) (hκ : κ ∈ BZ)
    (hK : γ.FiniteKinetic L κ) :
    HasSum (fun j => γ.n j * (form L u κ (γ.φ j) (γ.φ j)).re)
      ((γ.kineticENN L κ).toReal + ∫ x, u x * γ.density x ∂μcell) := by
  have hφ := fun i => γ.memH1_of_finiteKinetic hκ hK (i := i)
  have hkin : HasSum (fun j => γ.n j * (kinForm L κ (γ.φ j) (γ.φ j)).re)
      (γ.kineticENN L κ).toReal := by
    have hE := γ.kineticENN_eq L κ hφ
    have h0 (j : ℕ) : 0 ≤ γ.n j * (kinForm L κ (γ.φ j) (γ.φ j)).re := by
      by_cases hj : γ.n j = 0
      · simp [hj]
      · exact mul_nonneg (γ.occ_nonneg j) ((FDSpectralTail.kinetic_fourier_hasSum L κ (hφ j hj)).nonneg
          fun m => mul_nonneg (kin_nonneg L κ m) (sq_nonneg _))
    have hne : (∑' j, ENNReal.ofReal (γ.n j * (kinForm L κ (γ.φ j) (γ.φ j)).re)) ≠ ⊤ := by
      rw [← hE]; exact hK.ne
    rw [hE, ENNReal.tsum_toReal_eq fun j => ENNReal.ofReal_ne_top]
    simpa only [ENNReal.toReal_ofReal (h0 _)] using ENNReal.hasSum_toReal hne
  have hpot := γ.potential_hasSum hu.1 (γ.weight_density_integrable hu hκ hK)
  convert hkin.add hpot using 2 with j
  by_cases hj : γ.n j = 0
  · simp [hj]
  · rw [(form_self_re L u κ hu.1 (hu.formDom (hφ j hj))).2, mul_add]

/-- Interchange of the sums over the orbitals and over the levels in the energy of the diagonal.
-/
private theorem diagonal_energy_le {n ε b : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {C : ℝ} (μ : ℝ)
    (hn : ∀ j, 0 ≤ n j) (hP : ∀ j i, 0 ≤ P j i) (hε : ∀ i, 0 ≤ ε i + C)
    (hcol : ∀ j, HasSum (P j) 1)
    (hup : ∀ j, n j ≠ 0 → Summable (fun i => (ε i + C) * P j i) ∧
      (∑' i, (ε i + C) * P j i) ≤ b j + C)
    (ht : Summable n) (hb : Summable fun j => n j * b j) :
    Summable (fun i => (ε i - μ) * ∑' j, n j * P j i) ∧
      (∑' i, (ε i - μ) * ∑' j, n j * P j i) ≤ (∑' j, n j * b j) - μ * ∑' j, n j := by
  have h1 (j : ℕ) : Summable (fun i => n j * ((ε i + C) * P j i)) ∧
      (∑' i, n j * ((ε i + C) * P j i)) ≤ n j * b j + C * n j := by
    by_cases hj : n j = 0
    · simp [hj]
    · refine ⟨(hup j hj).1.mul_left _, ?_⟩
      rw [tsum_mul_left]
      nlinarith [mul_le_mul_of_nonneg_left (hup j hj).2 (hn j)]
  have h2 (j : ℕ) : HasSum (fun i => n j * P j i) (n j) := by
    simpa only [mul_one] using (hcol j).mul_left (n j)
  have n1 (p : ℕ × ℕ) : 0 ≤ n p.1 * ((ε p.2 + C) * P p.1 p.2) :=
    mul_nonneg (hn _) (mul_nonneg (hε _) (hP _ _))
  have s1 : Summable fun p : ℕ × ℕ => n p.1 * ((ε p.2 + C) * P p.1 p.2) := by
    rw [summable_prod_of_nonneg n1]
    exact ⟨fun j => (h1 j).1, Summable.of_nonneg_of_le (fun j => tsum_nonneg fun i => n1 (j, i))
      (fun j => (h1 j).2) (hb.add (ht.mul_left C))⟩
  have s2 : Summable fun p : ℕ × ℕ => n p.1 * P p.1 p.2 := by
    rw [summable_prod_of_nonneg fun p => mul_nonneg (hn _) (hP _ _)]
    exact ⟨fun j => (h2 j).summable, ht.congr fun j => ((h2 j).tsum_eq).symm⟩
  have s : Summable fun p : ℕ × ℕ => n p.1 * ((ε p.2 - μ) * P p.1 p.2) :=
    (s1.sub (s2.mul_left (C + μ))).congr fun p => by ring
  have hrow (i : ℕ) : (∑' j, n j * ((ε i - μ) * P j i)) = (ε i - μ) * ∑' j, n j * P j i := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by ring
  have hle (j : ℕ) : (∑' i, n j * ((ε i - μ) * P j i)) ≤ n j * b j - μ * n j := by
    have h : HasSum (fun i => n j * ((ε i - μ) * P j i))
        ((∑' i, n j * ((ε i + C) * P j i)) - (C + μ) * n j) := by
      refine ((h1 j).1.hasSum.sub ((h2 j).mul_left (C + μ))).congr_fun ?_
      intro i; ring
    rw [h.tsum_eq]
    linarith [(h1 j).2]
  refine ⟨s.prod_symm.prod.congr hrow, ?_⟩
  calc _ = ∑' i, ∑' j, n j * ((ε i - μ) * P j i) := (tsum_congr hrow).symm
    _ = ∑' j, ∑' i, n j * ((ε i - μ) * P j i) := s.tsum_comm
    _ ≤ ∑' j, (n j * b j - μ * n j) := s.prod.tsum_le_tsum hle (hb.sub (ht.mul_left μ))
    _ = _ := by rw [hb.tsum_sub (ht.mul_left μ), tsum_mul_left]

/-- The energy of the diagonal of `γ` in an eigenbasis is at most the energy of `γ`. -/
theorem spectral_diagonal_le (γ : DensityMatrix) (hu : ZoneFormBound L u) (hκ : κ ∈ BZ)
    (hK : γ.FiniteKinetic L κ) (F : Eigenbasis L u κ) (μ : ℝ) :
    (Summable fun i => (F.ε i - μ) *
      (inner ℂ (hilbertBasis F i) (γ.operator (hilbertBasis F i))).re) ∧
    (∑' i, (F.ε i - μ) * (inner ℂ (hilbertBasis F i) (γ.operator (hilbertBasis F i))).re) ≤
      γ.grandEnergy L u κ μ := by
  obtain ⟨C, hlow⟩ := hu.lower
  have hb := hlow κ hκ
  have hdiag (i : ℕ) : (inner ℂ (hilbertBasis F i) (γ.operator (hilbertBasis F i))).re =
      ∑' j, γ.n j * ‖inner2 (F.φ i) (γ.φ j)‖ ^ 2 := by
    rw [γ.operator_quadratic]
    refine tsum_congr fun j => ?_
    rw [norm_inner_symm, hilbertBasis_apply]
    exact congrArg (fun z : ℂ => γ.n j * ‖z‖ ^ 2) (MeasurableEigen.inner_toLp_eq_inner2 (F.memL2 i) (γ.memL2 j))
  have hone (j : ℕ) : (inner2 (γ.φ j) (γ.φ j)).re = 1 := by
    rw [γ.orthonormal j j, ite_eq_left rfl, Complex.one_re]
  have hE := γ.hasSum_form hu hκ hK
  have h := diagonal_energy_le (n := γ.n) (ε := F.ε)
    (b := fun j => (form L u κ (γ.φ j) (γ.φ j)).re)
    (P := fun j i => ‖inner2 (F.φ i) (γ.φ j)‖ ^ 2) (C := C) μ γ.occ_nonneg
    (fun _ _ => sq_nonneg _) (fun i => by linarith [eigen_lower F hb i])
    (fun j => hone j ▸ canonical_parseval F (γ.memL2 j))
    (fun j hj => by
      simpa only [hone, mul_one] using canonical_semibounded_spectral_le hu.1 F C hb
        (hu.formDom (γ.memH1_of_finiteKinetic hκ hK hj)))
    γ.trace_summable hE.summable
  rw [hE.tsum_eq] at h
  simp only [hdiag]
  exact h

/-- A density matrix maps every vector on which its quadratic form vanishes to zero. -/
theorem operator_eq_zero_of_diagonal (γ : DensityMatrix) {f : Lp ℂ 2 μcell}
    (h : (inner ℂ f (γ.operator f)).re = 0) : γ.operator f = 0 := by
  have hs : Summable fun i => γ.n i * ‖inner ℂ (γ.vector i) f‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_right (γ.occ_le_two i) (sq_nonneg _))
      ((γ.orthonormal_vector.inner_products_summable f).mul_left 2)
  rw [γ.operator_quadratic] at h
  have hz := (hasSum_zero_iff_of_nonneg fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)).mp
    (h ▸ hs.hasSum)
  rw [γ.operator_apply]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rcases mul_eq_zero.mp (congrFun hz i) with h0 | h0
  · simp [h0]
  · simp [norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)]

/-- A density matrix acts as multiplication by two on every unit vector on which its quadratic
form is two. -/
theorem operator_eq_two_smul_of_diagonal (γ : DensityMatrix) {f : Lp ℂ 2 μcell} (hf : ‖f‖ = 1)
    (h : (inner ℂ f (γ.operator f)).re = 2) : γ.operator f = (2 : ℂ) • f := by
  have hop := γ.operator.le_of_opNorm_le (norm_le_two_of_occupation_bound _ fun x =>
    ⟨γ.operator_quadratic_im_zero x, γ.operator_pauli x⟩) f
  have hsq := norm_sub_sq (𝕜 := ℂ) (γ.operator f) ((2 : ℂ) • f)
  rw [inner_smul_right, ← inner_conj_symm, norm_smul, hf] at hsq
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.conj_re, h, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, Complex.norm_ofNat, mul_one] at hsq
  rw [hf] at hop
  have h0 : ‖γ.operator f - (2 : ℂ) • f‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg (γ.operator f)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm h0 (sq_nonneg _))))

theorem inner_vector_operator (γ : DensityMatrix) (i : ℕ) (f : Lp ℂ 2 μcell) :
    inner ℂ (γ.vector i) (γ.operator f) = (γ.n i : ℂ) * inner ℂ (γ.vector i) f := by
  have h : inner ℂ (γ.operator (γ.vector i)) f = inner ℂ (γ.vector i) (γ.operator f) :=
    isSymmetric_of_occupation_bound γ.operator (fun x =>
      ⟨γ.operator_quadratic_im_zero x, γ.operator_pauli x⟩) (γ.vector i) f
  rw [← h, γ.operator_vector, inner_smul_left, Complex.conj_ofReal]

/-- **The filling of the levels as an energy minimum.** If the levels of `u` below `μ` are filled
twice and those above are empty, the energy is minimal, and every other minimizer acts as `2` on
the levels below `μ` and as `0` on those above. -/
theorem ground_filling {μ : ℝ} (hu : ZoneFormBound L u) (hκ : κ ∈ BZ) (F : Eigenbasis L u κ)
    {σ γ : DensityMatrix} (hσ : σ.φ = F.φ) (rule : GroundRule F.ε μ σ.n)
    (hKσ : σ.FiniteKinetic L κ) (hKγ : γ.FiniteKinetic L κ) :
    σ.grandEnergy L u κ μ ≤ γ.grandEnergy L u κ μ ∧
      (γ.grandEnergy L u κ μ ≤ σ.grandEnergy L u κ μ → ∀ i,
        (F.ε i < μ → γ.operator (hilbertBasis F i) = (2 : ℂ) • hilbertBasis F i) ∧
        (μ < F.ε i → γ.operator (hilbertBasis F i) = 0)) := by
  let t : ℕ → ℝ := fun i => (inner ℂ (hilbertBasis F i) (γ.operator (hilbertBasis F i))).re
  have hnorm (i : ℕ) : ‖hilbertBasis F i‖ = 1 := (hilbertBasis F).orthonormal.norm_eq_one i
  have ht (i : ℕ) : 0 ≤ t i ∧ t i ≤ 2 := by
    simpa only [hnorm, one_pow, mul_one] using γ.operator_pauli (hilbertBasis F i)
  obtain ⟨hs, hle⟩ := γ.spectral_diagonal_le hu hκ hKγ F μ
  have hE : HasSum (fun i => (F.ε i - μ) * σ.n i) (σ.grandEnergy L u κ μ) := by
    convert (σ.hasSum_form hu hκ hKσ).sub (σ.trace_summable.hasSum.mul_left μ) using 1
    funext i
    rw [hσ, (F.eigen i).2 _ (F.eigen i).1, F.orthonormal i i, ite_eq_left rfl, mul_one,
      Complex.ofReal_re]
    ring
    rfl
  have h0 (i : ℕ) : 0 ≤ (F.ε i - μ) * t i - (F.ε i - μ) * σ.n i := by
    rcases lt_trichotomy (F.ε i) μ with h | h | h
    · rw [(rule i).1 h]; nlinarith [ht i]
    · rw [h]; simp
    · rw [(rule i).2 h]; nlinarith [ht i]
  have hx := hs.hasSum.sub hE
  refine ⟨by linarith [hx.nonneg h0], fun hge i => ?_⟩
  have hz : HasSum (fun i => (F.ε i - μ) * t i - (F.ε i - μ) * σ.n i) 0 := by
    convert hx using 1
    linarith [hx.nonneg h0]
  have hi : (F.ε i - μ) * (t i - σ.n i) = 0 := by
    rw [mul_sub]; exact congrFun ((hasSum_zero_iff_of_nonneg h0).mp hz) i
  refine ⟨fun h => γ.operator_eq_two_smul_of_diagonal (hnorm i) ?_,
    fun h => γ.operator_eq_zero_of_diagonal ?_⟩
  · have := (mul_eq_zero.mp hi).resolve_left (by linarith)
    rw [(rule i).1 h] at this
    exact sub_eq_zero.mp this
  · have := (mul_eq_zero.mp hi).resolve_left (by linarith)
    rw [(rule i).2 h] at this
    exact sub_eq_zero.mp this

end ThermalCrystals.DensityMatrix

namespace ThermalCrystals.Ground.GroundOccupation

open Uniqueness

variable {L : Lattice} {v : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)

/-- The energy of a zero-temperature occupation for another potential and chemical potential,
integrated over the Brillouin zone. -/
theorem integral_grandEnergy (mv : AEStronglyMeasurable v μcell) (bv : StrictZoneFormBound L v)
    {u : Cell → ℝ} (hu : ZoneFormBound L u) (ν : ℝ) :
    Integrable (fun κ => (G.matrix κ).grandEnergy L u κ ν) zoneMeasure ∧
      (∫ κ, (G.matrix κ).grandEnergy L u κ ν ∂zoneMeasure) =
        (∫ κ, ((G.matrix κ).kineticENN L κ).toReal ∂zoneMeasure) +
          L.vol * (∫ x, u x * G.density x ∂μcell) - ν * q := by
  have hp := (G.weight_integrable mv bv hu).integral_prod_left
  have hk := G.integrable_kinetic mv bv
  have hkp := hk.add hp
  have ht := G.integrable_trace.const_mul ν
  refine ⟨hkp.sub ht, (integral_sub hkp ht).trans ?_⟩
  rw [integral_const_mul, G.filling]
  exact congrArg (· - ν * q) ((integral_add hk hp).trans
    (congrArg _ (G.weight_integral mv bv hu)))

/-- If two zero-temperature occupations have the same number of electrons and the same density,
then in almost every fibre the first obeys the filling rule of the second. -/
theorem common_filling {w : Cell → ℝ} {μ' : ℝ} (W : GroundOccupation L w μ' q)
    (bv : StrictZoneFormBound L v) (bw : StrictZoneFormBound L w)
    (hv : ZoneFormBound L v) (hw : ZoneFormBound L w)
    (hdens : W.density =ᵐ[μcell] G.density) :
    ∀ᵐ κ ∂zoneMeasure, ∃ F : Eigenbasis L w κ, ∀ i,
      (F.ε i < μ' → (G.matrix κ).operator (hilbertBasis F i) = (2 : ℂ) • hilbertBasis F i) ∧
      (μ' < F.ε i → (G.matrix κ).operator (hilbertBasis F i) = 0) := by
  obtain ⟨iGw, eGw⟩ := G.integral_grandEnergy hv.1 bv hw μ'
  obtain ⟨iWw, eWw⟩ := W.integral_grandEnergy hw.1 bw hw μ'
  obtain ⟨iWv, eWv⟩ := W.integral_grandEnergy hw.1 bw hv μ
  obtain ⟨iGv, eGv⟩ := G.integral_grandEnergy hv.1 bv hv μ
  have hpair (u : Cell → ℝ) : (∫ x, u x * W.density x ∂μcell) = ∫ x, u x * G.density x ∂μcell :=
    integral_congr_ae (hdens.mono fun x hx => by simp only [hx])
  have hfib : ∀ᵐ κ ∂zoneMeasure,
      (W.matrix κ).grandEnergy L w κ μ' ≤ (G.matrix κ).grandEnergy L w κ μ' ∧
      (G.matrix κ).grandEnergy L v κ μ ≤ (W.matrix κ).grandEnergy L v κ μ ∧
      ((G.matrix κ).grandEnergy L w κ μ' ≤ (W.matrix κ).grandEnergy L w κ μ' →
        ∃ F : Eigenbasis L w κ, ∀ i,
          (F.ε i < μ' → (G.matrix κ).operator (hilbertBasis F i) = (2 : ℂ) • hilbertBasis F i) ∧
          (μ' < F.ε i → (G.matrix κ).operator (hilbertBasis F i) = 0)) := by
    filter_upwards [zone_ae_mem_BZ, G.spectral, W.spectral, G.finite_kinetic hv.1 bv,
      W.finite_kinetic hw.1 bw] with κ hκ ⟨E, hE, hG⟩ ⟨F, hF, hW⟩ kG kW
    have h1 := DensityMatrix.ground_filling hw hκ F hF hW kW kG
    exact ⟨h1.1, (DensityMatrix.ground_filling hv hκ E hE hG kG kW).1, fun h => ⟨F, h1.2 h⟩⟩
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (f := fun κ => ((G.matrix κ).grandEnergy L w κ μ' - (W.matrix κ).grandEnergy L w κ μ') +
      ((W.matrix κ).grandEnergy L v κ μ - (G.matrix κ).grandEnergy L v κ μ))
    (hfib.mono fun κ h => add_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2.1))
    ((iGw.sub iWw).add (iWv.sub iGv))).mp (by
      refine (integral_add (iGw.sub iWw) (iWv.sub iGv)).trans ?_
      refine (congrArg₂ (· + ·) (integral_sub iGw iWw) (integral_sub iWv iGv)).trans ?_
      simp only [eGw, eWw, eWv, eGv, hpair]
      ring)
  filter_upwards [hfib, hz] with κ h hκ
  exact h.2.2 (by linarith [h.2.1, show _ + _ = (0 : ℝ) from hκ])

end ThermalCrystals.Ground.GroundOccupation
