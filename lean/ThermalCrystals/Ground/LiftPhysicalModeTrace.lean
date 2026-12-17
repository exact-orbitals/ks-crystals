import ThermalCrystals.Ground.LiftPhysicalModeEquation

/-! # Recover the original solid test from the true physical second derivatives -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- The trace term has its physical negative half-Laplacian sign after testing
the three original weak first derivatives. -/
theorem modeKinetic_trace (g : Fin 3 → Column 3 H) (dg : Fin 3 → Fin 3 → Column 3 H)
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => dg i j))
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    modeKinetic φ (fun i => g i) = -(∫ x, φ x • ∑ i, dg i i x) := by
  let e := fun j : Fin 3 => EuclideanSpace.single j (1:ℝ)
  have ibp (i : Fin 3) : (∫ x, fderiv ℝ φ x (e i) • g i x) = -(∫ x, φ x • dg i i x) := by
    have h := grad i φ hs hc (e i)
    simpa [e,EuclideanSpace.single,PiLp.single_apply,ite_smul,Finset.sum_ite_eq'] using h
  have left (i : Fin 3) : Integrable (fun x => fderiv ℝ φ x (e i) • g i x) :=
    ((Lp.memLp (g i)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((hs.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (e i))
  have right (i : Fin 3) : Integrable (fun x => φ x • dg i i x) :=
    ((Lp.memLp (dg i i)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hs.continuous hc
  change (∫ x, ∑ i, fderiv ℝ φ x (e i) • g i x) = _
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => left i),integral_finsetSum _ (fun i _ => right i)]
  simp_rw [ibp,Finset.sum_neg_distrib]

private theorem test_pair {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (φ : Phys → ℝ) (hp : Continuous φ) (hc : HasCompactSupport φ) (f : Phys → K) (mf : MemLp f 2 volume) (b : K) :
    Integrable (fun x => φ x*inner ℝ (f x) b) ∧
    inner ℝ (∫ x, φ x • f x) b = ∫ x, φ x*inner ℝ (f x) b := by
  have m := (mf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hp hc
  have e (x : Phys) : inner ℝ b (φ x • f x)=φ x*inner ℝ (f x) b := by rw [real_inner_smul_right,real_inner_comm]
  refine ⟨by simpa only [←e] using (m.const_inner (𝕜:=ℝ) b),?_⟩
  rw [real_inner_comm,←integral_inner m b]
  simp only [e]

/-- A pointwise physical row equation with ambient Laplacian and a form dual
yields the variational equation for compact tests from the original chart.
Its hypotheses give each integral its own absolute-integrability proof. -/
theorem physical_solid_test_of_trace (I : F →L[ℝ] H) (u S : Column 3 F) (G : Column 3 H)
    (g : Fin 3 → Column 3 H) (dg : Fin 3 → Fin 3 → Column 3 H)
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => dg i j))
    (U : Set Phys)
    (eq : ∀ b : F, ∀ᵐ x ∂volume, x∈U →
      inner ℝ (u x) b -(1/2:ℝ)*inner ℝ (∑ i, dg i i x) (I b)=inner ℝ (G x) (I b)+inner ℝ (S x) b)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (inside : tsupport φ⊆U) (b : F) :
    inner ℝ (∫ x, φ x • u x) b + (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => g i)) (I b) =
      inner ℝ (∫ x, φ x • G x) (I b) + inner ℝ (∫ x, φ x • S x) b := by
  let tr := fun x => ∑ i, dg i i x
  have m : MemLp tr 2 volume := memLp_finsetSum _ (fun i _ => Lp.memLp (dg i i))
  have a := test_pair φ hs.continuous hc _ (Lp.memLp u) b
  have t := test_pair φ hs.continuous hc tr m (I b)
  have f := test_pair φ hs.continuous hc _ (Lp.memLp G) (I b)
  have s := test_pair φ hs.continuous hc _ (Lp.memLp S) b
  have p : ∀ᵐ x ∂volume, φ x*inner ℝ (u x) b - (1/2:ℝ)*(φ x*inner ℝ (tr x) (I b)) =
      φ x*inner ℝ (G x) (I b) + φ x*inner ℝ (S x) b := by
    filter_upwards [eq b] with x hx
    by_cases h : x∈tsupport φ
    · linear_combination φ x*(hx (inside h))
    · simp [image_eq_zero_of_notMem_tsupport h]
  have q := integral_congr_ae p
  rw [integral_sub a.1 (t.1.const_mul _),integral_const_mul, integral_add f.1 s.1] at q
  rw [modeKinetic_trace g dg grad φ hs hc,inner_neg_left,a.2,t.2,f.2,s.2]
  linarith only [q]

end ThermalCrystals.Ground.LiftRegularity
