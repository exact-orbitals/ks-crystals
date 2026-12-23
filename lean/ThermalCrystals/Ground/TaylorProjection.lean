module

public import ThermalCrystals.Ground.AngularProjection
public import ThermalCrystals.Ground.AngularPolynomial
public import ThermalCrystals.Ground.SphereAntipode

/-!
# The Taylor projection

* `taylorProjection_selection`: the sphere coupling `∫ Y_d P Y_e` of a homogeneous polynomial `P`
  of degree `j` vanishes when `j + e < d`, when `j + d < e` or when `j + d + e` is odd;
* `taylorProjection_product`: the angular coefficient of `P • F` is `r^j` times a finite
  combination of the angular coefficients of `F` of degree `≤ j + k.1`.

The finite expansion of `Y_k P` uses that its restriction to the sphere lies in
`harmUpTo (j + k.1)`, so all coordinates in the Hilbert basis `sphHarmBasis` of degree `> j + k.1`
vanish.
-/

@[expose] public noncomputable section

open MeasureTheory Metric

namespace ThermalCrystals.Ground

namespace TaylorProjection

/-- Finite harmonic expansion of `Y_k P` on the sphere, with coupling coefficients. -/
theorem expansion {j : ℕ} {P : Poly3} (hP : P.IsHomogeneous j) (k : SphIdx) :
    ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, Yk k ω * peval P ω =
      ∑ e ∈ Finset.range (j + k.1 + 1), ∑ i : Fin (2 * e + 1),
        (∫ ω', Yk k ω' * peval P ω' * Yk ⟨e, i⟩ ω' ∂sphMeasure) * Yk ⟨e, i⟩ ω := by
  set D := j + k.1 with hD
  set q : Poly3 := P * sphHarmPoly k.1 k.2 with hq
  have hqdeg : q.totalDegree ≤ D :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP.totalDegree_le
      (isHomogeneous_sphHarmPoly k.1 k.2).totalDegree_le)
  have hf : sphL2 q ∈ harmUpTo D := ColumnRegularity.sphL2_mem_harmUpTo hqdeg
  -- coordinates
  set c : SphIdx → ℝ := fun κ => ∫ ω', Yk k ω' * peval P ω' * Yk κ ω' ∂sphMeasure with hc
  have hcoord : ∀ κ : SphIdx, sphHarmBasis.repr (sphL2 q) κ = c κ := by
    intro κ
    rw [HilbertBasis.repr_apply_apply, coe_sphHarmBasis]
    have : sphHarmFamily κ = sphL2 (sphHarmPoly κ.1 κ.2) := (sphL2_sphHarmPoly κ.1 κ.2).symm
    rw [this, inner_sphL2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hq, peval_mul, Yk, sphHarm]
    ring
  have hzero : ∀ κ : SphIdx, D < κ.1 → c κ = 0 := by
    intro κ hκ
    rw [← hcoord, HilbertBasis.repr_apply_apply, coe_sphHarmBasis, real_inner_comm]
    exact (Submodule.isOrtho_iff_inner_eq.mp (harmUpTo_isOrtho D κ.1 hκ)) _ hf _
      (sphHarmLp_mem κ.1 κ.2)
  -- the finite index set
  set s : Finset SphIdx := (Finset.range (D + 1)).sigma fun e => (Finset.univ : Finset (Fin (2 * e + 1)))
    with hs
  have hsum : HasSum (fun κ => c κ • sphHarmFamily κ) (∑ κ ∈ s, c κ • sphHarmFamily κ) := by
    refine hasSum_sum_of_ne_finset_zero fun κ hκ => ?_
    have : D < κ.1 := by
      by_contra hle
      exact hκ (by simp [hs, Finset.mem_sigma]; omega)
    simp [hzero κ this]
  have hrepr := sphHarmBasis.hasSum_repr (sphL2 q)
  have hrepr' : HasSum (fun κ => c κ • sphHarmFamily κ) (sphL2 q) := by
    convert hrepr using 2 with κ
    rw [hcoord, coe_sphHarmBasis]
  have hLp : sphL2 q = ∑ κ ∈ s, c κ • sphHarmFamily κ := hrepr'.unique hsum
  -- pull back to polynomials
  set Q : Poly3 := ∑ κ ∈ s, MvPolynomial.C (c κ) * sphHarmPoly κ.1 κ.2 with hQ
  have hLQ : sphL2 Q = ∑ κ ∈ s, c κ • sphHarmFamily κ := by
    rw [hQ, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [show (MvPolynomial.C (c κ) * sphHarmPoly κ.1 κ.2 : Poly3) = c κ • sphHarmPoly κ.1 κ.2 by
      rw [MvPolynomial.smul_eq_C_mul], map_smul, sphL2_sphHarmPoly]
    rfl
  have heq : sphL2 q = sphL2 Q := hLp.trans hLQ.symm
  have hae : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, peval q ω = peval Q ω := by
    have h1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (μ := sphMeasure) (sphRestrict q)
    have h2 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (μ := sphMeasure) (sphRestrict Q)
    rw [← sphL2_apply] at h1 h2
    filter_upwards [h1, h2] with ω h1 h2
    have : (sphL2 q : sphere (0 : Phys) 1 → ℝ) ω = (sphL2 Q : sphere (0 : Phys) 1 → ℝ) ω := by
      rw [heq]
    rw [h1, h2, sphRestrict_apply, sphRestrict_apply] at this
    exact this
  filter_upwards [hae] with ω hω
  have hL : Yk k ω * peval P ω = peval q ω := by
    simp only [hq, peval_mul, Yk, sphHarm]
    ring
  rw [hL, hω, hQ, peval_sum]
  rw [← Finset.sum_sigma (Finset.range (D + 1)) (fun _ => (Finset.univ : Finset (Fin (2 * _ + 1))))
    (fun κ => c κ * Yk κ ω)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp [Yk, sphHarm]

end TaylorProjection

/-- **Taylor projection, selection rule.** The sphere coupling of a homogeneous degree-`j`
polynomial between degrees `d` and `e` vanishes unless `|d - e| ≤ j` and `j + d + e` is even. -/
theorem taylorProjection_selection :
  ∀ (j : ℕ) (P : Poly3), P.IsHomogeneous j →
      ∀ (d : ℕ) (i : Fin (2 * d + 1)) (e : ℕ) (i' : Fin (2 * e + 1)),
        (j + e < d ∨ j + d < e ∨ Odd (j + d + e)) →
        ∫ ω, Yk ⟨d, i⟩ ω * peval P ω * Yk ⟨e, i'⟩ ω ∂sphMeasure = 0 := by
  intro j P hP d i e i' h
  rcases h with h | h | h
  · exact ColumnRegularity.integral_Yk_polynomial_Yk P hP.totalDegree_le ⟨d, i⟩ i' h
  · have := ColumnRegularity.integral_Yk_polynomial_Yk P hP.totalDegree_le ⟨e, i'⟩ i h
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).trans this
    ring
  · set f : sphere (0 : Phys) 1 → ℝ := fun ω => Yk ⟨d, i⟩ ω * peval P ω * Yk ⟨e, i'⟩ ω with hf
    have key : ∀ ω, f (sphereNeg ω) = - f ω := by
      intro ω
      have hneg : ((sphereNeg ω : sphere (0 : Phys) 1) : Phys) = (-1 : ℝ) • (ω : Phys) := by
        simp
      have h1 : Yk ⟨d, i⟩ ((-1 : ℝ) • (ω : Phys)) = (-1) ^ d * Yk ⟨d, i⟩ ω :=
        sphHarm_smul d i (-1) ω
      have h2 : Yk ⟨e, i'⟩ ((-1 : ℝ) • (ω : Phys)) = (-1) ^ e * Yk ⟨e, i'⟩ ω :=
        sphHarm_smul e i' (-1) ω
      have h3 : peval P ((-1 : ℝ) • (ω : Phys)) = (-1) ^ j * peval P ω := peval_smul hP (-1) ω
      simp only [hf, hneg, h1, h2, h3]
      have hodd : ((-1 : ℝ)) ^ (j + d + e) = -1 := Odd.neg_one_pow h
      have : ((-1 : ℝ)) ^ d * (-1) ^ j * (-1) ^ e = -1 := by
        have h' : ((-1 : ℝ)) ^ d * (-1) ^ j * (-1) ^ e = (-1) ^ (j + d + e) := by
          simp only [pow_add]; ring
        exact h'.trans hodd
      calc (-1 : ℝ) ^ d * Yk ⟨d, i⟩ ω * ((-1) ^ j * peval P ω) * ((-1) ^ e * Yk ⟨e, i'⟩ ω)
          = ((-1 : ℝ) ^ d * (-1) ^ j * (-1) ^ e) *
              (Yk ⟨d, i⟩ ω * peval P ω * Yk ⟨e, i'⟩ ω) := by ring
        _ = _ := by rw [this]; ring
    have h1 : ∫ ω, f (sphereNeg ω) ∂sphMeasure = ∫ ω, f ω ∂sphMeasure := integral_sphere_neg f
    simp_rw [key] at h1
    rw [integral_neg] at h1
    show ∫ ω, f ω ∂sphMeasure = 0
    linarith

/-- **Taylor projection, product formula.** The degree-`k` angular coefficient of a homogeneous
degree-`j` polynomial times `F` is `r^j` times a finite combination of the angular coefficients of
`F` of degree `e ≤ j + k.1`, with the sphere couplings `∫ Y_k P Y_{e,i}` as coefficients. -/
theorem taylorProjection_product :
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (j : ℕ) (P : Poly3), P.IsHomogeneous j →
      ∀ (F : Phys → H) (k : SphIdx) (r : ℝ), 0 < r →
        Integrable (fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys))) sphMeasure →
        angCoeff k (fun x => peval P x • F x) r =
          r ^ j • ∑ e ∈ Finset.range (j + k.1 + 1), ∑ i : Fin (2 * e + 1),
            (∫ ω, Yk k ω * peval P ω * Yk ⟨e, i⟩ ω ∂sphMeasure) • angCoeff ⟨e, i⟩ F r := by
  intro H _ _ _ j P hP F k r hr hF
  have hexp := TaylorProjection.expansion hP k
  have hint : ∀ κ : SphIdx, Integrable
      (fun ω : sphere (0 : Phys) 1 => Yk κ ω • F (r • (ω : Phys))) sphMeasure :=
    fun κ => integrable_Yk_smul κ hF
  unfold angCoeff
  have h1 : ∀ ω : sphere (0 : Phys) 1,
      Yk k ω • (peval P (r • (ω : Phys)) • F (r • (ω : Phys))) =
        r ^ j • ((Yk k ω * peval P ω) • F (r • (ω : Phys))) := by
    intro ω
    rw [peval_smul hP r, smul_smul, smul_smul]
    congr 1
    ring
  simp_rw [h1]
  rw [integral_smul]
  congr 1
  have h2 : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, (Yk k ω * peval P ω) • F (r • (ω : Phys)) =
      ∑ e ∈ Finset.range (j + k.1 + 1), ∑ i : Fin (2 * e + 1),
        (∫ ω', Yk k ω' * peval P ω' * Yk ⟨e, i⟩ ω' ∂sphMeasure) •
          (Yk ⟨e, i⟩ ω • F (r • (ω : Phys))) := by
    filter_upwards [hexp] with ω hω
    rw [hω, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul]
  set c : (e : ℕ) → Fin (2 * e + 1) → ℝ :=
    fun e i => ∫ ω', Yk k ω' * peval P ω' * Yk ⟨e, i⟩ ω' ∂sphMeasure with hc
  have hI : ∀ (e : ℕ) (i : Fin (2 * e + 1)), Integrable
      (fun ω : sphere (0 : Phys) 1 => c e i • (Yk ⟨e, i⟩ ω • F (r • (ω : Phys)))) sphMeasure :=
    fun e i => (hint ⟨e, i⟩).smul (c e i)
  have hE : ∀ e : ℕ, Integrable (fun ω : sphere (0 : Phys) 1 =>
      ∑ i : Fin (2 * e + 1), c e i • (Yk ⟨e, i⟩ ω • F (r • (ω : Phys)))) sphMeasure :=
    fun e => integrable_finsetSum _ fun i _ => hI e i
  rw [integral_congr_ae h2, integral_finsetSum _ fun e _ => hE e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum _ fun i _ => hI e i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul]

end ThermalCrystals.Ground
