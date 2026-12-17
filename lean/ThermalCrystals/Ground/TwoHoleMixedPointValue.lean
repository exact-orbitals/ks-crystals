import ThermalCrystals.Ground.TwoHoleMixedPointValueStatements
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Local compatibility of mixed point values -/

noncomputable section

open MeasureTheory Set Filter

universe u v

namespace ThermalCrystals.Ground

/-- A local almost-everywhere base equality is preserved at all points where
both mixed jets have continuous point values. -/
theorem mixedPointValue_map_on : mixedPointValue_map_on_statement.{u, v} := by
  intro n m a b a' b' ha hb ha' hb' K _ _ _ _ _ H _ _ _ _ _ A J J' hJ hJ' U hU hbase
  obtain ⟨_, _, hD⟩ := mixed_pointValue.{u} n m a b ha hb
  obtain ⟨_, _, hD'⟩ := mixed_pointValue.{v} n m a' b' ha' hb'
  obtain ⟨hc, hae, -⟩ := hD K J hJ
  obtain ⟨hc', hae', -⟩ := hD' H J' hJ'
  refine Measure.eqOn_open_of_ae_eq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))))
    ?_ hU (A.continuous.comp hc).continuousOn hc'.continuousOn
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_ae hae', hbase] with z hz hz' h
  exact (congrArg A hz).trans (h.trans hz'.symm)

end ThermalCrystals.Ground
