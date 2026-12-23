module

public import ThermalCrystals.Ground.CoordinateHardy
public import ThermalCrystals.Ground.PuncturedDerivative
public import ThermalCrystals.Ground.RegionNorm
public import ThermalCrystals.Ground.TagCoordinates

/-!
# Hardy's inequality for local derivatives

If `g` has weak derivatives in `U` in the three coordinates of one electron, then `g` divided by
the distance of that electron from the origin is locally square integrable.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem le_two_mul_sum {x : ℝ} {a : Fin 3 → ℝ} (ha : ∀ k, 0 ≤ a k)
    (h : x ^ 2 ≤ 4 * ∑ k, a k ^ 2) : x ≤ 2 * ∑ k, a k := by
  have pos : 0 ≤ ∑ k, a k := Finset.sum_nonneg fun k _ => ha k
  refine abs_le_of_sq_le_sq' (h.trans ?_) (by linarith) |>.2
  simp only [Fin.sum_univ_three]
  nlinarith [mul_nonneg (ha 0) (ha 1), mul_nonneg (ha 0) (ha 2), mul_nonneg (ha 1) (ha 2)]

/-- **Hardy's inequality in three of the coordinates**, on an open set and with a cutoff. -/
theorem local_hardy (ι : Fin 3 ↪ Fin n) {U : Set (Euclid n)} {g : Euclid n → H}
    {d : Fin 3 → Euclid n → H} (hg : LocallyL2 U g) (hd : ∀ k, LocallyL2 U (d k))
    (weak : ∀ k, HasWeakDerivative U {ι k} g (d k)) :
    LocallyL2 U (fun z => (Real.sqrt (∑ k, z (ι k) ^ 2))⁻¹ • g z) ∧
      ∀ ψ : Cutoff n, tsupport (⇑ψ) ⊆ U →
        ‖cutFunction ψ fun z => (Real.sqrt (∑ k, z (ι k) ^ 2))⁻¹ • g z‖ ≤
          2 * ∑ k, (‖cutFunction (cutDeriv (ι k) ψ) g‖ + ‖cutFunction ψ (d k)‖) := by
  have same {ψ : Cutoff n} (hψ : tsupport (⇑ψ) ⊆ U) :
      (fun z => (Real.sqrt (∑ k, z (ι k) ^ 2))⁻¹ • cutFunction ψ g z) =ᵐ[volume]
        fun z => ψ z • (Real.sqrt (∑ k, z (ι k) ^ 2))⁻¹ • g z := by
    filter_upwards [cutFunction_ae hg hψ] with z hz
    rw [hz, smul_comm]
  have global {ψ : Cutoff n} (hψ : tsupport (⇑ψ) ⊆ U) :=
    coordinate_hardy ι fun k => (weak k).cut hg (hd k) hψ
  have loc : LocallyL2 U fun z => (Real.sqrt (∑ k, z (ι k) ^ 2))⁻¹ • g z :=
    fun ψ hψ => (global hψ).1.ae_eq (same hψ)
  refine ⟨loc, fun ψ hψ => le_two_mul_sum (fun k => by positivity) ?_⟩
  have eq : cutFunction ψ (fun z => (Real.sqrt (∑ k, z (ι k) ^ 2))⁻¹ • g z) =
      jetColumn fun z => (Real.sqrt (∑ k, z (ι k) ^ 2))⁻¹ • cutFunction ψ g z := by
    apply Lp.ext
    exact (cutFunction_ae loc hψ).trans ((same hψ).symm.trans (jetColumn_ae (global hψ).1).symm)
  rw [eq]
  refine (global hψ).2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
    (by norm_num))
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

theorem norm_tagX (z : Euclid 6) :
    ‖tagX z‖ = Real.sqrt (∑ k, z ((Fin.castAddEmb 3 : Fin 3 ↪ Fin (3 + 3)) k) ^ 2) := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rfl

theorem norm_tagY (z : Euclid 6) :
    ‖tagY z‖ = Real.sqrt (∑ k, z ((Fin.natAddEmb 3 : Fin 3 ↪ Fin (3 + 3)) k) ^ 2) := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rfl

section Tags

variable {U : Set (Euclid 6)} {g : Euclid 6 → H} {d : Fin 3 → Euclid 6 → H}

/-- Hardy's inequality in the position of the first electron. -/
theorem hardy_tagX (hg : LocallyL2 U g) (hd : ∀ k, LocallyL2 U (d k))
    (weak : ∀ k, HasWeakDerivative U {letterX k} g (d k)) :
    LocallyL2 U (fun z => ‖tagX z‖⁻¹ • g z) ∧ ∀ ψ : Cutoff 6, tsupport (⇑ψ) ⊆ U →
      ‖cutFunction ψ fun z => ‖tagX z‖⁻¹ • g z‖ ≤
        2 * ∑ k, (‖cutFunction (cutDeriv (letterX k) ψ) g‖ + ‖cutFunction ψ (d k)‖) := by
  simp only [norm_tagX]
  exact local_hardy (Fin.castAddEmb 3 : Fin 3 ↪ Fin (3 + 3)) hg hd weak

/-- Hardy's inequality in the position of the second electron. -/
theorem hardy_tagY (hg : LocallyL2 U g) (hd : ∀ k, LocallyL2 U (d k))
    (weak : ∀ k, HasWeakDerivative U {letterY k} g (d k)) :
    LocallyL2 U (fun z => ‖tagY z‖⁻¹ • g z) ∧ ∀ ψ : Cutoff 6, tsupport (⇑ψ) ⊆ U →
      ‖cutFunction ψ fun z => ‖tagY z‖⁻¹ • g z‖ ≤
        2 * ∑ k, (‖cutFunction (cutDeriv (letterY k) ψ) g‖ + ‖cutFunction ψ (d k)‖) := by
  simp only [norm_tagY]
  exact local_hardy (Fin.natAddEmb 3 : Fin 3 ↪ Fin (3 + 3)) hg hd weak

end Tags

/-! ## The inverse distances to the axes -/

private theorem cutoff_weak {n : ℕ} (φ : Cutoff n) (i : Fin n) :
    HasWeakDerivative univ {i} (⇑φ) (⇑(cutDeriv i φ)) := by
  refine hasWeakDerivative_single.mpr fun ψ _ => ?_
  exact integral_cutDeriv_mul_eq i φ ψ

private theorem cutoff_locallyL2 {n : ℕ} (φ : Cutoff n) : LocallyL2 univ (⇑φ) := fun ψ _ =>
  (ψ.continuous.mul φ.continuous).memLp_of_hasCompactSupport ψ.hasCompactSupport.mul_right

private theorem of_locallyL2 {n : ℕ} {φ : Cutoff n} {w : Euclid n → ℝ}
    (h : LocallyL2 univ fun z => w z • φ z) : MemLp (fun z => w z • φ z) 2 volume := by
  obtain ⟨θ, -, -, W, -, sub, one⟩ := Cutoff.exists_plateau φ.hasCompactSupport isOpen_univ
    (subset_univ _)
  refine (h θ (subset_univ _)).ae_eq (.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport (⇑φ)
  · simp only [one z (sub hz), one_smul]
  · simp only [image_eq_zero_of_notMem_tsupport hz, smul_zero]

/-- The inverse distance of the first electron from the origin is locally square integrable. -/
theorem inv_tagX_memLp (φ : Cutoff 6) : MemLp (fun z => ‖tagX z‖⁻¹ • φ z) 2 volume :=
  of_locallyL2 (hardy_tagX (cutoff_locallyL2 φ) (fun _ => cutoff_locallyL2 _)
    fun k => cutoff_weak φ (letterX k)).1

/-- The inverse distance of the second electron from the origin is locally square integrable. -/
theorem inv_tagY_memLp (φ : Cutoff 6) : MemLp (fun z => ‖tagY z‖⁻¹ • φ z) 2 volume :=
  of_locallyL2 (hardy_tagY (cutoff_locallyL2 φ) (fun _ => cutoff_locallyL2 _)
    fun k => cutoff_weak φ (letterY k)).1

end ThermalCrystals.Ground.LiftRegularity
