import ThermalCrystals.Ground.TwoHoleTailAssemblyT3MemLp
import ThermalCrystals.Ground.GenericConormalWeak

/-! Transfer the local jet to the full-fibre representatives of the
projected rows. Only the thirteen slots through order two are read.
The statement-carrier partner and all regularizer bounds stay fixed. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open private sliceJet_congr_ae from ThermalCrystals.Ground.TwoHoleTailAssemblyT3MemLp

local notation "μ" => (volume : Measure Phys)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def PhysicalJointJet
    (c : List ConormalGenerator → List (Fin 3) → Lp (Lp K 2 μ) 2 μ)
    (j₀ : ℕ) (r s : ℝ) : Prop :=
  ∀ u : List ConormalGenerator → List (Fin 3) → Phys × Phys → K,
    (∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 →
      ∀ᵐ x ∂μ, (fun y => c σ w x y) =ᵐ[μ] fun y => u σ w (x, y)) →
    ∀ σ : List ConormalGenerator, σ.length ≤ j₀ →
      ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
        IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun w y => u σ w (x, y))

theorem physical_joint_jet_of_rows
    (c : List ConormalGenerator → List (Fin 3) → Lp (Lp K 2 μ) 2 μ)
    (j₀ : ℕ) (r s : ℝ)
    (canonical : ∀ σ : List ConormalGenerator, σ.length ≤ j₀ →
      ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
        IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun w y => c σ w x y)) :
    PhysicalJointJet c j₀ r s := by
  intro u read σ hσ
  have same (w : List (Fin 3)) :
      ∀ᵐ x ∂μ, w.length ≤ 2 → (fun y => c σ w x y) =ᵐ[μ] fun y => u σ w (x, y) := by
    by_cases hw : w.length ≤ 2
    · exact (read σ w hσ hw).mono fun _ hx _ => hx
    · exact .of_forall fun _ hx => (hw hx).elim
  filter_upwards [canonical σ hσ, ae_restrict_of_ae (ae_all_iff.2 same)] with x hx he
  exact sliceJet_congr_ae hx he

end ThermalCrystals.Ground.ColumnEngine
