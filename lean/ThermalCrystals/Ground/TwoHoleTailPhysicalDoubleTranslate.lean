import ThermalCrystals.Ground.TwoHoleTailYShift

/-! At a surviving test the translated second carrier and the
composed carrier coincide. Off that support the pairing is zero.
No equality of the two global cut shifts is needed. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- A change of variables at fixed h,k. Both the original and
the translated test support must survive the restriction to V. -/
theorem physical_double_translate {V : Set Phys} (mV : MeasurableSet V)
    (η : Phys → ℝ) (h k : Phys)
    (m : MemLp (fun y => (η y : ℂ)) ⊤ μ) (o : MemLp (fun y => (η (y-k) : ℂ)) ⊤ μ)
    (u v : Lp B 2 μ) (P : Phys → B → B → ℂ) (zero : ∀ y w, P y 0 w = 0)
    (survive : ∀ᵐ y ∂μ, u y ≠ 0 → y ∈ V ∧ y+k ∈ V ∧
      η y = 1 ∧ η (y+h) = 1 ∧ η (y+k) = 1) :
    (∫ y in V, P y (cutShift _ o (-k) u y) (cutShift _ m h v y)) =
      ∫ y in V, P (y+k) (u y) (cutShift _ m h (cutShift _ m k v) y) := by
  let g := fun y => P y (cutShift _ o (-k) u y) (cutShift _ m h v y)
  let f := fun y => P (y+k) (u y) (cutShift _ m h (cutShift _ m k v) y)
  change (∫ y in V, g y) = ∫ y in V, f y
  rw [← integral_indicator mV, ← integral_indicator mV,
    ← integral_add_right_eq_self (V.indicator g) k]
  have th := (measurePreserving_add_right μ h).quasiMeasurePreserving.tendsto_ae
  have tk := (measurePreserving_add_right μ k).quasiMeasurePreserving.tendsto_ae
  apply integral_congr_ae
  filter_upwards [survive, tk.eventually (cutShift_ae _ o (-k) u),
    tk.eventually (cutShift_ae _ m h v), cutShift_ae _ m h (cutShift _ m k v),
    th.eventually (cutShift_ae _ m k v)] with y hy h₁ h₂ h₃ h₄
  change cutShift _ o (-k) u (y+k) = (η (y+k-k) : ℂ) • u (y+k + -k) at h₁
  change cutShift _ m h v (y+k) = (η (y+k) : ℂ) • v (y+k+h) at h₂
  change cutShift _ m k v (y+h) = (η (y+h) : ℂ) • v (y+h+k) at h₄
  rw [add_sub_cancel_right, add_neg_cancel_right] at h₁
  change V.indicator g (y+k) = V.indicator f y
  by_cases hn : u y = 0
  · have hg : g (y+k) = 0 := by
      unfold g
      rw [h₁, hn, smul_zero, zero]
    have hf : f y = 0 := by unfold f; rw [hn, zero]
    simp only [Set.indicator, hg, hf, ite_self]
  obtain ⟨mem, nextMem, one, oneH, oneK⟩ := hy hn
  rw [Set.indicator_of_mem nextMem, Set.indicator_of_mem mem]
  unfold g f
  rw [h₁, h₂, h₃, h₄, one, oneH, oneK, show y+k+h = y+h+k by abel]
  simp only [Complex.ofReal_one, one_smul]

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
