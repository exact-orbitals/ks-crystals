import ThermalCrystals.Ground.TwoHoleTailAssemblyConsumer
import ThermalCrystals.Ground.TwoHoleTailYQuotientLimit

/-!
# T1 and T2 bounds from the projected plateau payment

The inputs are fixed joint kinetic and statement-form representatives.
The regularized payment is already on those two fields. No full jet
column or physical identification is reconstructed here.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "volX" => (volume : Measure Phys)
local notation "volXY" => (volume : Measure (Phys × Phys))

private theorem plateau_prod_measure (A B : Set Phys) :
    (volXY).restrict (A ×ˢ B) = ((volX).restrict A).prod ((volX).restrict B) := by
  rw [Measure.volume_eq_prod Phys Phys, Measure.prod_restrict]

/-- Remove the angular regularizer for one projected slot and read its
strict shell bound. `pay` uses the same two plateau representatives
for every regularizer. In particular the form norm is already in the
statement-scale carrier. -/
theorem projected_slot_T12_of_regularized {K Q : Type}
    [NormedAddCommGroup K] [NormedAddCommGroup Q]
    (r s : ℝ) (k : ℕ) (ε : ℝ) (ha : 0 ≤ angularExponent k ε)
    (u : Phys × Phys → K) (v : Phys × Phys → Q)
    (hu : AEMeasurable (fun z => ‖u z‖ ^ (2 : ℕ)) volXY)
    (hv : AEMeasurable (fun z => ‖v z‖ ^ (2 : ℕ)) volXY)
    {E : ℝ≥0∞}
    (pay : ∀ n : ℕ,
      (∫⁻ z in ball (0 : Phys) r ×ˢ ball (0 : Phys) s,
        ENNReal.ofReal ((angularWeight (angularExponent k ε) (1 / ((n : ℝ) + 1)) ‖z.1‖)^2 *
          (‖u z‖ ^ 2 / ‖z.1‖ ^ 2 + ‖v z‖ ^ 2))) ≤ E) :
    (∫⁻ x in ball (0 : Phys) r, ∫⁻ y in ball (0 : Phys) s,
      ENNReal.ofReal (tailT1PlateauDensity (angularExponent k ε) u v (x, y))) ≤ E ∧
    ∀ t : ℝ, 0 < t → t ≤ r / 2 →
      (∫⁻ x in {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}, ∫⁻ y in ball (0 : Phys) s,
        ENNReal.ofReal (tailT2PlateauDensity t u v (x, y))) ≤
        ENNReal.ofReal (4 * 2^(2 * angularExponent k ε) * t^(2 * (k : ℝ) - 2 * ε)) * E := by
  let X := ball (0 : Phys) r
  let Y := ball (0 : Phys) s
  let M : Measure (Phys × Phys) := (volXY).restrict (X ×ˢ Y)
  let a := angularExponent k ε
  let b : Phys × Phys → ℝ := fun z => ‖z.1‖
  let P : Phys × Phys → ℝ := fun z => ‖u z‖ ^ 2
  let S : Phys × Phys → ℝ := fun z => ‖v z‖ ^ 2
  let f : Phys × Phys → ℝ := fun z => P z / (b z)^2 + S z
  have hb : Measurable b := measurable_norm.comp measurable_fst
  have hf : AEMeasurable f volXY := (hu.div (hb.pow_const (2 : ℕ)).aemeasurable).add hv
  have hposx : ∀ᵐ x ∂((volX).restrict X), 0 < ‖x‖ := ae_restrict_of_ae
    (((volX).ae_ne (0 : Phys)).mono fun _ hx => norm_pos_iff.mpr hx)
  have hpos : ∀ᵐ z ∂M, 0 < b z := by
    rw [show M = ((volX).restrict X).prod ((volX).restrict Y) from plateau_prod_measure X Y]
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hb)).2
      (hposx.mono fun _ hx => .of_forall fun _ => hx)
  have hweight (n : ℕ) :
      AEMeasurable (fun z => ENNReal.ofReal
        ((angularWeight a (1 / ((n : ℝ) + 1)) (b z))^2 * f z)) M := by
    have reg : Measurable (fun z => (angularWeight a (1 / ((n : ℝ) + 1)) (b z)) ^ (2 : ℕ)) :=
      ((measurable_angularWeight a (1 / ((n : ℝ) + 1))).comp hb).pow_const (2 : ℕ)
    exact ((reg.aemeasurable.mul hf).ennreal_ofReal).mono_measure Measure.restrict_le_self
  have bound : (∫⁻ z, ENNReal.ofReal ((b z)^(-2*a) * f z) ∂M) ≤ E :=
    angularTail_unregularize M b a f (fun _ => f) hpos
      (.of_forall fun _ => .of_forall fun _ => rfl) hweight pay
  constructor
  · let G : Phys × Phys → ℝ≥0∞ := fun z => ENNReal.ofReal (tailT1PlateauDensity a u v z)
    have hG : AEMeasurable G volXY :=
      (((hb.pow_const (-2*a-2)).aemeasurable.mul hu).add
        ((hb.pow_const (-2*a)).aemeasurable.mul hv)).ennreal_ofReal
    have hGM : AEMeasurable G (((volX).restrict X).prod ((volX).restrict Y)) := by
      rw [← plateau_prod_measure X Y]
      exact hG.mono_measure Measure.restrict_le_self
    have same : G =ᵐ[M] fun z => ENNReal.ofReal ((b z)^(-2*a) * f z) := by
      filter_upwards [hpos] with z hz
      change ENNReal.ofReal ((b z)^(-2*a-2) * P z + (b z)^(-2*a) * S z) = _
      rw [Real.rpow_sub hz (-2*a) 2,
        show (b z) ^ (2 : ℝ) = (b z) ^ (2 : ℕ) from Real.rpow_natCast _ 2]
      congr 1
      unfold f
      ring
    change (∫⁻ x in X, ∫⁻ y in Y, G (x,y)) ≤ E
    rw [← lintegral_prod G hGM, ← plateau_prod_measure X Y]
    change (∫⁻ z, G z ∂M) ≤ E
    exact (lintegral_congr_ae same).le.trans bound
  · intro t ht htr
    let A : Set Phys := {x | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
    let B : Set (Phys × Phys) := {z | t / 2 ≤ b z ∧ b z ≤ 2 * t}
    let G : Phys × Phys → ℝ≥0∞ := fun z => ENNReal.ofReal (tailT2PlateauDensity t u v z)
    have hB : MeasurableSet B :=
      (measurableSet_le measurable_const hb).inter (measurableSet_le hb measurable_const)
    have below : (volXY).restrict (A ×ˢ Y) ≤ M.restrict B := by
      change (volXY).restrict (A ×ˢ Y) ≤ ((volXY).restrict (X ×ˢ Y)).restrict B
      rw [Measure.restrict_restrict hB]
      apply Measure.restrict_mono_set
      intro z hz
      exact ⟨⟨hz.1.1.le, hz.1.2.le⟩,
        ⟨mem_ball_zero_iff.mpr (hz.1.2.trans_le (by linarith)), hz.2⟩⟩
    have hG : AEMeasurable G volXY :=
      (aemeasurable_const.mul (hu.add (aemeasurable_const.mul hv))).ennreal_ofReal
    have hGA : AEMeasurable G (((volX).restrict A).prod ((volX).restrict Y)) := by
      rw [← plateau_prod_measure A Y]
      exact hG.mono_measure Measure.restrict_le_self
    have eq (z : Phys × Phys) :
        G z = ENNReal.ofReal ((P z + t^2*S z)/t^3) := by
      change ENNReal.ofReal (t ^ (-(3 : ℝ)) * (P z + t^2*S z)) = _
      rw [Real.rpow_neg ht.le,
        show t ^ (3 : ℝ) = t ^ (3 : ℕ) from Real.rpow_natCast _ 3]
      rw [div_eq_mul_inv, mul_comm]
    have hShell := angularTail_normalized_shell M b P S hb
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) k ε ha ht bound
    change (∫⁻ x in A, ∫⁻ y in Y, G (x,y)) ≤ _
    rw [← lintegral_prod G hGA, ← plateau_prod_measure A Y]
    calc
      (∫⁻ z in A ×ˢ Y, G z) ≤ (∫⁻ z in B, G z ∂M) := lintegral_mono' below (le_refl G)
      _ ≤ _ := by simpa only [eq] using hShell

end ThermalCrystals.Ground.ColumnEngine
