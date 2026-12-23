module

public import ThermalCrystals.FDSpectralTail
public import ThermalCrystals.SpectralLimitDensity
public import ThermalCrystals.SpectralLimitShift
public import ThermalCrystals.DensityMatrixFree
public import ThermalCrystals.InverseCompactProducts

/-! A bound for the kinetic energy at `κ = 0` of the Fermi–Dirac density matrices of all Bloch
fibres. -/

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.FDSpectralTail

theorem fd_kinetic_per_mode {β a b μ x K : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hb : 0 ≤ b) (hK : 0 ≤ K) (hx : a*K ≤ x+b) :
    fd β μ x * K ≤ ((2 * Real.exp (β*(μ+b))) * (2/β) / a) * Real.exp (-(β/2) * x) := by
  let A := 2 * Real.exp (β*(μ+b))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hfd : fd β μ x = fd β (μ+b) (x+b) := by unfold fd; ring_nf
  have h1 := fd_le_two_exp β (μ+b) (x+b)
  rw [← hfd] at h1
  have h2 := OneModeDensityMatrix.mul_exp_halved hβ (x+b)
  have h3 : Real.exp (-(β/2*(x+b))) ≤ Real.exp (-(β/2)*x) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hβ.le hb]
  have h4 : a * (fd β μ x * K) ≤ A * (2/β) * Real.exp (-(β/2)*x) := calc
    a * (fd β μ x * K) = fd β μ x * (a*K) := by ring
    _ ≤ fd β μ x * (x+b) := mul_le_mul_of_nonneg_left hx (fd_pos _ _ _).le
    _ ≤ (A * Real.exp (-(β*(x+b)))) * (x+b) :=
      mul_le_mul_of_nonneg_right h1 ((mul_nonneg ha.le hK).trans hx)
    _ = A * ((x+b) * Real.exp (-(β*(x+b)))) := by ring
    _ ≤ A * ((2/β) * Real.exp (-(β/2*(x+b)))) := mul_le_mul_of_nonneg_left h2 hA
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  calc
    _ ≤ (A * (2/β) * Real.exp (-(β/2)*x)) / a :=
      (le_div_iff₀ ha).2 (by simpa [mul_comm a] using h4)
    _ = _ := by dsimp [A]; ring

/-- The kinetic energy at the momentum `q` of the Fermi–Dirac density matrix is the sum of the
kinetic forms of its eigenfunctions, weighted with the occupations. -/
theorem fdMatrix_kinetic_series {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} (q : Fin 3 → ℝ)
    (E : Eigenbasis L v κ) {β μ : ℝ} (hs : Summable fun i => fd β μ (E.ε i))
    {T : ℝ} (hT : HasSum (fun i => fd β μ (E.ε i) * (kinForm L q (E.φ i) (E.φ i)).re) T) :
    ∃ hfin : (SpectralLimit.fdMatrix β μ E hs).FiniteKinetic L q,
      (SpectralLimit.fdMatrix β μ E hs).kineticEnergy L q hfin = T := by
  have hrow (i : ℕ) := (kinetic_fourier_hasSum L q (E.eigen i).1.1).mul_left (fd β μ (E.ε i))
  have hnn (i : ℕ) (m : Fin 3 → ℤ) : 0 ≤ fd β μ (E.ε i) * (L.kin q m * ‖coeff (E.φ i) m‖^2) :=
    mul_nonneg (fd_pos _ _ _).le (mul_nonneg (kin_nonneg _ _ _) (sq_nonneg _))
  have hT0 : 0 ≤ T := by
    rw [← hT.tsum_eq]
    exact tsum_nonneg (fun i => mul_nonneg (fd_pos _ _ _).le
      (kinForm_self_nonneg L q (E.eigen i).1.1))
  have he : (SpectralLimit.fdMatrix β μ E hs).kineticENN L q = ENNReal.ofReal T := by
    unfold DensityMatrix.kineticENN
    change (∑' p : ℕ × (Fin 3 → ℤ), ENNReal.ofReal (fd β μ (E.ε p.1) * L.kin q p.2 * ‖coeff (E.φ p.1) p.2‖^2)) = _
    rw [tsum_prod', ← hT.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ hT.summable]
    · apply tsum_congr
      intro i
      simp_rw [mul_assoc]
      rw [← ENNReal.ofReal_tsum_of_nonneg (hnn i) (hrow i).summable, (hrow i).tsum_eq]
    · intro i
      exact mul_nonneg (fd_pos _ _ _).le (kinForm_self_nonneg L q (E.eigen i).1.1)
  have hfin : (SpectralLimit.fdMatrix β μ E hs).FiniteKinetic L q := by
    rw [DensityMatrix.FiniteKinetic, he]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  rw [DensityMatrix.kineticEnergy, he, ENNReal.toReal_ofReal hT0]

/-- If one shift makes the Bloch forms coercive on `H¹`, the kinetic energies at `κ = 0` of their
Fermi–Dirac matrices have a common bound. -/
theorem fdMatrix_uniform_kinetic_of_shift (L : Lattice) {β S : ℝ} (hβ : 0 < β)
    (hS : 0 ≤ S) (μ : ℝ) :
    ∃ K : ℝ, ∀ {v : Cell → ℝ} {κ : Fin 3 → ℝ}, κ ∈ BZ → ∀ E : Eigenbasis L v κ,
      (∀ f : Cell → ℂ, MemH1 f →
        kinCoercConst L / 2 * SpectralLimit.fourierEnergy f + (inner2 f f).re ≤
          (form L v κ f f).re + S * (inner2 f f).re) →
        ∃ hs : Summable (fun i => fd β μ (E.ε i)),
          ∃ hfin : (SpectralLimit.fdMatrix β μ E hs).FiniteKinetic L 0,
            (SpectralLimit.fdMatrix β μ E hs).kineticEnergy L 0 hfin ≤ K := by
  obtain ⟨C,hC⟩ := kinForm_self_le L
  let D := |C|+1
  let c := kinCoercConst L / 2
  let a := c / D
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : 0 < c := half_pos (kinCoercConst_pos L)
  have ha : 0 < a := div_pos hc hD
  obtain ⟨M,hM⟩ := heat_trace_uniform L (half_pos hβ) ha S
  obtain ⟨_,hN⟩ := heat_trace_uniform L hβ ha S
  let A := 2 * Real.exp (β*(μ+S)) * (2/β) / a
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A*M, ?_⟩
  intro v κ hκ E hshift
  have h0κ : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ, Set.mem_pi]
  have hb (q : Fin 3 → ℝ) (hq : q ∈ BZ) (i : ℕ) :
      a * (kinForm L q (E.φ i) (E.φ i)).re ≤ E.ε i + S := by
    let f := E.φ i
    have hf := (E.eigen i).1.1
    have hs := hshift f hf
    have he := (E.eigen i).2 f (E.eigen i).1
    change form L v κ f f = (E.ε i : ℂ) * inner2 f f at he
    have hone : inner2 f f = 1 := by simp [f, E.orthonormal]
    simp only [he, hone, mul_one, Complex.ofReal_re, Complex.one_re] at hs
    have hvv : 0 ≤ SpectralLimit.fourierEnergy f := tsum_nonneg fun _ => by positivity
    have hk : (kinForm L q f f).re ≤ C * SpectralLimit.fourierEnergy f := hC q hq f hf
    have hCD : C ≤ D := by dsimp [D]; linarith [le_abs_self C]
    calc
      _ ≤ a * (D * SpectralLimit.fourierEnergy f) := mul_le_mul_of_nonneg_left
        (hk.trans (mul_le_mul_of_nonneg_right hCD hvv)) ha.le
      _ = c * SpectralLimit.fourierEnergy f := by rw [← mul_assoc, div_mul_cancel₀ c hD.ne']
      _ ≤ _ := by change c * SpectralLimit.fourierEnergy f + 1 ≤ E.ε i + S at hs; linarith
  have hheat := hM hκ E (hb κ hκ)
  have htrace : Summable (fun i => fd β μ (E.ε i)) :=
    Summable.of_nonneg_of_le (fun i => (fd_pos _ _ _).le)
      (fun i => (fd_le_two_exp _ _ _).trans_eq (by rw [neg_mul]))
      ((hN hκ E (hb κ hκ)).1.mul_left (2 * Real.exp (β*μ)))
  let p (i : ℕ) := fd β μ (E.ε i) * (kinForm L 0 (E.φ i) (E.φ i)).re
  have hp0 (i) : 0 ≤ p i := mul_nonneg (fd_pos _ _ _).le (kinForm_self_nonneg L 0 (E.eigen i).1.1)
  have hp (i) : p i ≤ A * Real.exp (-(β/2) * E.ε i) :=
    fd_kinetic_per_mode hβ ha hS (kinForm_self_nonneg L 0 (E.eigen i).1.1) (hb 0 h0κ i)
  have hsum := Summable.of_nonneg_of_le hp0 hp (hheat.1.mul_left A)
  obtain ⟨hfin,hval⟩ := fdMatrix_kinetic_series 0 E htrace hsum.hasSum
  refine ⟨htrace,hfin,hval.le.trans ?_⟩
  calc
    _ ≤ _ := hsum.tsum_le_tsum hp (hheat.1.mul_left A)
    _ = _ := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hheat.2 hA

end ThermalCrystals.FDSpectralTail
