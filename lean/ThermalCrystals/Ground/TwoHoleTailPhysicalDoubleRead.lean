import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftSplit
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleDirection

/-! Read the iterated drift at the original test by taking adjoints. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The adjoint changes the sign of the commutator. -/
theorem physical_drift_adjoint (i : Fin 3) (η : Phys → ℝ) (h : Phys)
    (m : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (n : MemLp (fun y => (η (y-h) : ℂ)) ⊤ μ) (a v : Lp K 2 μ) :
    ⟪driftComm _ n (-h) i a, v⟫_ℂ = -⟪a, driftComm _ m h i v⟫_ℂ := by
  change ⟪cutShift _ n (-h) (radialObs i a) - radialObs i (cutShift _ n (-h) a), v⟫_ℂ =
    -⟪a, cutShift _ m h (radialObs i v) - radialObs i (cutShift _ m h v)⟫_ℂ
  rw [inner_sub_left, inner_sub_right,
    ← inner_cutShift η h m n (radialObs i a) v,
    inner_radialObs i a (cutShift _ m h v),
    inner_radialObs i (cutShift _ n (-h) a) v,
    ← inner_cutShift η h m n a (radialObs i v)]
  abel

local notation "H" => Lp K 2 μ

private theorem forward_drift_ae (i : Fin 3) (η : Phys → ℝ) (h : Phys)
    (m : MemLp (fun y => (η y : ℂ)) ⊤ μ) (v : H) :
    ⇑(driftComm _ m h i v) =ᵐ[μ] fun y =>
      (η y * (physicalUnit (y+h) i - physicalUnit y i)) • v (y+h) := by
  have tr := (measurePreserving_add_right μ h).quasiMeasurePreserving.tendsto_ae
  have e (y : Phys) : radialComponent 0 i y = physicalUnit y i := by
    simp [physicalUnit, radialComponent, div_eq_inv_mul]
  change ⇑(cutShift _ m h (radialObs i v) - radialObs i (cutShift _ m h v)) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (cutShift _ m h (radialObs i v)) (radialObs i (cutShift _ m h v)),
    cutShift_ae _ m h (radialObs i v), radialObs_ae i (cutShift _ m h v),
    cutShift_ae _ m h v, tr.eventually (radialObs_ae i v)] with y h₁ h₂ h₃ h₄ h₅
  change radialObs i v (y+h) = radialComponent 0 i (y+h) • v (y+h) at h₅
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, e, e, Complex.coe_smul, Complex.coe_smul,
    smul_smul, smul_smul, ← sub_smul, mul_sub, mul_comm (physicalUnit y i)]

def physicalMixedDirection (y h k : Phys) : Phys :=
  (physicalUnit y - physicalUnit (y+h)) - (physicalUnit (y+k) - physicalUnit (y+h+k))

private theorem drift_observation (i : Fin 3) (η : Phys → ℝ) (h k : Phys)
    (m : MemLp (fun y => (η y : ℂ)) ⊤ μ) (a u v : H)
    (flat : ∀ᵐ y ∂μ, a y ≠ 0 → η y = 1 ∧ η (y+k) = 1 ∧ v (y+h) = u (y+h+k)) :
    let w := cutShift _ m k (driftComm _ m h i u) - driftComm _ m h i v
    ∀ᵐ y ∂μ, ⟪a y, w y⟫_ℂ = physicalMixedDirection y h k i • ⟪a y, u (y+h+k)⟫_ℂ := by
  intro w
  have tr := (measurePreserving_add_right μ k).quasiMeasurePreserving.tendsto_ae
  filter_upwards [flat, Lp.coeFn_sub (cutShift _ m k (driftComm _ m h i u)) (driftComm _ m h i v),
    cutShift_ae _ m k (driftComm _ m h i u), tr.eventually (forward_drift_ae i η h m u),
    forward_drift_ae i η h m v] with y hy h₁ h₂ h₃ h₄
  by_cases hn : a y = 0
  · simp only [hn, inner_zero_left, smul_zero]
  obtain ⟨one, two, read⟩ := hy hn
  change driftComm _ m h i u (y+k) =
    (η (y+k) * (physicalUnit (y+k+h) i - physicalUnit (y+k) i)) • u (y+k+h) at h₃
  have key : w y = physicalMixedDirection y h k i • u (y+h+k) := by
    unfold w
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, one, two, read,
      show y+k+h = y+h+k by abel, Complex.ofReal_one, one_smul, one_mul, one_mul, ← sub_smul]
    simp only [physicalMixedDirection, PiLp.sub_apply]
    congr 1
    ring
  rw [key, ← Complex.coe_smul, inner_smul_right, ← Complex.coe_smul, smul_eq_mul]

/-- The first commutator is evaluated on the second shifted derivative
v. The second reverse shift acts on the test a before the first reverse
commutator. The adjoint signs give the positive four-corner difference. -/
theorem physical_double_drift_read (η : Phys → ℝ) (h k : Phys)
    (m : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (n : MemLp (fun y => (η (y-h) : ℂ)) ⊤ μ)
    (o : MemLp (fun y => (η (y-k) : ℂ)) ⊤ μ)
    (a : H) (u v : Fin 3 → H)
    (flat : ∀ i, ∀ᵐ y ∂μ, a y ≠ 0 → η y = 1 ∧ η (y+k) = 1 ∧ v i (y+h) = u i (y+h+k)) :
    (∑ i, ⟪driftComm _ n (-h) i a, v i⟫_ℂ) -
      (∑ i, ⟪driftComm _ n (-h) i (cutShift _ o (-k) a), u i⟫_ℂ) =
        ∫ y, ∑ i, physicalMixedDirection y h k i • ⟪a y, u i (y+h+k)⟫_ℂ := by
  let w := fun i => cutShift _ m k (driftComm _ m h i (u i)) - driftComm _ m h i (v i)
  have eq (i : Fin 3) : ⟪driftComm _ n (-h) i a, v i⟫_ℂ -
      ⟪driftComm _ n (-h) i (cutShift _ o (-k) a), u i⟫_ℂ = ⟪a, w i⟫_ℂ := by
    unfold w
    rw [physical_drift_adjoint i η h m n, physical_drift_adjoint i η h m n,
      inner_sub_right, inner_cutShift η k m o]
    abel
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, ∫ y, ⟪a y, w i y⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [eq i, L2.inner_def]
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => L2.integrable_inner (𝕜 := ℂ) a (w i))]
      apply integral_congr_ae
      have reads : ∀ᵐ y ∂μ, ∀ i, ⟪a y, w i y⟫_ℂ =
          physicalMixedDirection y h k i • ⟪a y, u i (y+h+k)⟫_ℂ :=
        ae_all_iff.mpr fun i => drift_observation i η h k m a (u i) (v i) (flat i)
      filter_upwards [reads] with y hy
      exact Finset.sum_congr rfl fun i _ => hy i

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
