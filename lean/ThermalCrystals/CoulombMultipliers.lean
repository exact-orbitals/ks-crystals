import ThermalCrystals.LocalElliptic

/-!
# Finite bare Coulomb multipliers for the scalar adjoint bootstrap

All coefficients are arbitrary fixed real numbers and all centres are fixed
physical points. Values at poles use real division's value zero; every
multiplier and distributional statement is in an a.e. class.
-/

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.AdjointCoulomb
open RealAnalysis.C2WeakGradient

/-- A finite sum of bare Coulomb poles with real coefficients. -/
def finiteCoulomb {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys) (x : Phys) : ℝ :=
  ∑ j, a j / ‖x - R j‖

/-- A single pole is an L² multiplier on the existing genuine weak H¹ space. -/
theorem pole_h1_multiplier (R : Phys) {f : Phys → ℝ} {g : Phys → Phys}
    (h : RealAnalysis.H1.IsH1Gradient f g) :
    ∃ hp : MemLp (fun x => f x / ‖x - R‖) 2 volume,
      ‖hp.toLp (fun x => f x / ‖x - R‖)‖ ≤ 2 * ‖h.2.1.toLp g‖ := by
  have hf : MemLp f 2 (volume : Measure Phys) := h.1
  have hk : Measurable (fun x : Phys => ‖x - R‖) :=
    (continuous_id.sub continuous_const).norm.measurable
  have hm : AEStronglyMeasurable (fun x => f x / ‖x - R‖) volume :=
    hf.aestronglyMeasurable.div₀ hk.aestronglyMeasurable
  have hb := hardy_inverseSquare_h1 R h
  have hp : MemLp (fun x => f x / ‖x - R‖) 2 volume :=
    (memLp_two_iff_integrable_sq hm).mpr (by simpa only [div_pow] using hb.1)
  refine ⟨hp, ?_⟩
  have he1 : (∫ x, f x ^ 2 / ‖x - R‖ ^ 2) = ‖hp.toLp (fun x => f x / ‖x - R‖)‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, div_pow] using
      CoulombSystems.ProbeFree.integral_norm_sq_eq_norm_toLp hp
  have hh := hb.2
  rw [he1, CoulombSystems.ProbeFree.integral_norm_sq_eq_norm_toLp h.2.1] at hh
  nlinarith [norm_nonneg (hp.toLp (fun x => f x / ‖x - R‖)), norm_nonneg (h.2.1.toLp g)]

/-- Finite sums of actual L² functions satisfy the norm triangle inequality. -/
theorem finite_l2_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : ι → Phys → E)
    (hf : ∀ i, MemLp (f i) 2 volume) :
    ∃ hs : MemLp (fun x => ∑ i, f i x) 2 volume,
      ‖hs.toLp (fun x => ∑ i, f i x)‖ ≤ ∑ i, ‖(hf i).toLp (f i)‖ := by
  classical
  let z : Lp E 2 (volume : Measure Phys) := ∑ i, (hf i).toLp (f i)
  have ha : z =ᵐ[volume] (fun x => ∑ i, f i x) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => (hf i).toLp (f i)),
      ae_all_iff.mpr (fun i => (hf i).coeFn_toLp)] with x hx hi
    exact hx.trans (Finset.sum_congr rfl (fun i _ => hi i))
  have hs := MemLp.ae_eq ha (Lp.memLp z)
  refine ⟨hs, ?_⟩
  have he : hs.toLp (fun x => ∑ i, f i x) = z := by
    apply Lp.ext
    exact hs.coeFn_toLp.trans ha.symm
  rw [he]
  exact norm_sum_le _ _

/-- A finite signed Coulomb sum multiplies H¹ into L². -/
theorem finiteCoulomb_h1_multiplier {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    {f : Phys → ℝ} {g : Phys → Phys} (h : RealAnalysis.H1.IsH1Gradient f g) :
    ∃ hp : MemLp (fun x => finiteCoulomb a R x * f x) 2 volume,
      ‖hp.toLp (fun x => finiteCoulomb a R x * f x)‖ ≤
        2 * (∑ j, |a j|) * ‖h.2.1.toLp g‖ := by
  have hh := fun j => pole_h1_multiplier (R j) h
  choose hp hpb using hh
  have ht : ∀ j, MemLp (fun x => a j * (f x / ‖x - R j‖)) 2 volume :=
    fun j => (hp j).const_smul (a j)
  have htn (j : Fin m) : ‖(ht j).toLp (fun x => a j * (f x / ‖x - R j‖))‖ ≤
      |a j| * (2 * ‖h.2.1.toLp g‖) := by
    change ‖((hp j).const_smul (a j)).toLp ((a j) • (fun x => f x / ‖x - R j‖))‖ ≤ _
    rw [MemLp.toLp_const_smul (a j) (hp j), norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hpb j) (abs_nonneg _)
  have he : (fun x => finiteCoulomb a R x * f x) =
      (fun x => ∑ j, a j * (f x / ‖x - R j‖)) := by
    funext x
    rw [finiteCoulomb, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [he]
  obtain ⟨hs, hsb⟩ := finite_l2_sum (fun j x => a j * (f x / ‖x - R j‖)) ht
  refine ⟨hs, hsb.trans ?_⟩
  calc
    _ ≤ ∑ j, |a j| * (2 * ‖h.2.1.toLp g‖) := Finset.sum_le_sum (fun j _ => htn j)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The finite Coulomb potential sends an L² function to an honest H⁻¹ test functional. -/
theorem finiteCoulomb_test_duality {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    {f φ : Phys → ℝ} (hf : MemLp f 2 volume) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun x => finiteCoulomb a R x * f x * φ x) volume ∧
      |(∫ x, finiteCoulomb a R x * f x * φ x)| ≤
        2 * (∑ j, |a j|) * ‖hf.toLp f‖ *
          ‖(gradient_test_memLp hφ hc).toLp (gradient φ)‖ := by
  have hh := fun j => pole_test_duality (R j) hf hφ hc
  have he : (fun x => finiteCoulomb a R x * f x * φ x) =
      (fun x => ∑ j, a j * (f x * (φ x / ‖x - R j‖))) := by
    funext x
    rw [finiteCoulomb, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hi (j : Fin m) := (hh j).1.const_mul (a j)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ ≤ ∑ j, |(∫ x, a j * (f x * (φ x / ‖x - R j‖)))| :=
      by simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun j => ∫ x, a j * (f x * (φ x / ‖x - R j‖))))
    _ ≤ ∑ j, |a j| * (2 * ‖hf.toLp f‖ *
        ‖(gradient_test_memLp hφ hc).toLp (gradient φ)‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [integral_const_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hh j).2 (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

end ThermalCrystals.AdjointCoulomb
