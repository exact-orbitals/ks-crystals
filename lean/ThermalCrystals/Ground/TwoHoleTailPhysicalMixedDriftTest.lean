import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleAgreement
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoublePayment
import ThermalCrystals.Ground.TwoHoleTailPhysicalPaidDrift

/-! The angular tail in the mixed drift. Orthogonality puts the
same angular projection on the root column as on the three first-y
limits. No lower Taylor budget is needed for this constant form. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem constant_tail_pair (A : F →L⋆[ℂ] F →L[ℂ] ℂ) (t w : Lp F 2 μ)
    (k : ℕ) (fixed : angularTail k t = t) :
    (∫ x : Phys, A (t x) (w x)) = ∫ x : Phys, A (t x) (angularTail k w x) := by
  have pair (v : Lp F 2 μ) :
      (∫ x : Phys, A (t x) (v x)) = inner ℂ t ((chartFormOperator A).compLp v) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(chartFormOperator A).coeFn_compLp v] with x hx
    rw [hx, chartFormOperator_pair]
  rw [pair, pair]
  calc
    _ = inner ℂ (angularTail k t) ((chartFormOperator A).compLp w) := by rw [fixed]
    _ = _ := by rw [inner_angularTail_left, angularTail_compLp_between]

/-- Use the drift read of PhysicalSourceRead with the tested first
component t. The pointwise hypothesis is physical_double_supported_bound
at x. The row contains the negative of the displayed integral. -/
theorem physical_mixed_drift_test
    (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (T R J : F →L[ℂ] F) (c d : ℝ)
    {ζ ζmax : ℝ} (pos : 0 ≤ ζ) (cap : ζ ≤ ζmax)
    (u w t : Lp F 2 μ) (k : ℕ) (a : ℝ → ℝ) (ma : MemLp (fun x : Phys => a ‖x‖) ⊤ μ)
    (test : ⇑t =ᵐ[μ] fun x => (a ‖x‖)^2 • J (J (angularTail k u x)))
    (U : Fin 3 → Lp F 2 μ) (E₁ : Fin 3 → ℝ) (wide : ∀ i, ‖U i‖^2 ≤ E₁ i)
    (point : ∀ᵐ x ∂μ,
      let f := angularTail k u x
      let v := angularTail k w x
      let p := (a ‖x‖)^2 • J (J f)
      ‖(c*d) • (B p (T v) - B (R p) v)‖ ≤
        32 * ‖(a ‖x‖) • J f‖ * Real.sqrt (∑ i, ‖U i x‖^2)) :
    ‖∫ x : Phys, physicalMixedForm B c d ζ T R (t x) (w x)‖ ≤
      32 * ζmax * Real.sqrt (∫ x : Phys, ‖(a ‖x‖) • J (angularTail k u x)‖^2) *
        Real.sqrt (∑ i, E₁ i) := by
  have fixed : angularTail k t = t :=
    angularTail_fixed_of_radial k u t (J.comp J) (fun r => (a r)^2) test
  have mem : MemLp (fun x : Phys => a ‖x‖ • J (angularTail k u x)) 2 μ :=
    ma.smul (r := 2) (J.comp_memLp (angularTail k u))
  let A := mem.toLp _
  have read : ⇑A =ᵐ[μ] fun x => a ‖x‖ • J (angularTail k u x) := mem.coeFn_toLp
  let φ := fun x => (c*d) • (B (t x) (T (angularTail k w x)) - B (R (t x)) (angularTail k w x))
  have bound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 32 * ‖A x‖ * Real.sqrt (∑ i, ‖U i x‖^2) := by
    filter_upwards [test, read, point] with x ht hr hp
    unfold φ
    rw [ht, hr]
    exact hp
  have paid := physical_double_drift_mass A U E₁ wide pos cap φ bound
  have mass : Real.sqrt (∫ x : Phys, ‖(a ‖x‖) • J (angularTail k u x)‖^2) = ‖A‖ := by
    have eq : (∫ x : Phys, ‖(a ‖x‖) • J (angularTail k u x)‖^2) = ∫ x, ‖A x‖^2 := by
      apply integral_congr_ae
      filter_upwards [read] with x hx
      rw [hx]
    rw [eq, DifferenceQuotientLimit.integral_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have eq : (∫ x : Phys, physicalMixedForm B c d ζ T R (t x) (angularTail k w x)) =
      ζ • ∫ x, φ x := by
    rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun x => physicalMixedForm_apply B c d ζ T R _ _)
  rw [constant_tail_pair _ t w k fixed, eq, mass]
  simpa only [neg_smul, norm_neg] using paid

/-- The actual kinetic read from physical_weighted_first_graph
at v = (G.dy i).compLp w gives the required slice for the same w. -/
theorem physical_wider_tail_slices {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (E : F →L[ℂ] Lp K 2 μ) (dy : Fin 3 → F →L[ℂ] Lp K 2 μ)
    (gate : Lp K 2 μ →L[ℂ] Lp K 2 μ) (W : K →L[ℂ] K) (σ : Phys → ℝ)
    (read : ∀ v, ∀ᵐ z ∂μ, gate v z = σ z • W (v z))
    (w : Lp F 2 μ) (k : ℕ) (b : ℝ → ℝ) (U : Fin 3 → Lp F 2 μ)
    (wide : ∀ i, ∀ᵐ x ∂μ, (E.compLp (U i)) x =
      b ‖x‖ • gate (angularTail k ((dy i).compLp w) x)) :
    ∀ᵐ x ∂μ, ∀ i, ∀ᵐ z ∂μ, E (U i x) z = b ‖x‖ • (σ z • W (dy i (angularTail k w x) z)) := by
  apply ae_all_iff.mpr
  intro i
  have hi := wide i
  rw [angularTail_compLp_between] at hi
  filter_upwards [hi, E.coeFn_compLp (U i), (dy i).coeFn_compLp (angularTail k w)] with x hx he hd
  rw [he, hd] at hx
  let v := dy i (angularTail k w x)
  rw [hx]
  filter_upwards [Lp.coeFn_smul (b ‖x‖) (gate v), read v] with z hz hv
  rw [hz, Pi.smul_apply, hv]

end ThermalCrystals.Ground.ColumnEngine
