import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftMass
import ThermalCrystals.Ground.TwoHoleTailPhysicalWiderRoot
import ThermalCrystals.Ground.TwoHoleTailYQuotientLimit

/-! The root quotient is paid by a wider masked graph column. The
constant does not contain the norm of the weighted gate. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3)

private theorem wider_base_graph_mass (W : G.Mask) (ψ : ℝ → ℝ) (u : Lp F 2 μ)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ j, ‖G.dy j f‖ ^ 2)
    (hψ : MemLp (fun x : Phys => ψ ‖x‖) ⊤ μ)
    {δ E : ℝ} (hδ : 0 < δ) (wide : PhysicalRootSection G W ψ u 0 0 δ E) :
    ∃ z : Lp F 2 μ, ‖z‖ ^ 2 ≤ E ∧
      ∀ᵐ x ∂μ, (G.kinetic.compLp z) x = ψ ‖x‖ • W.value (G.kinetic (u x)) := by
  obtain ⟨D, hu, hW, hc, hf, en⟩ := wide
  have mass := physical_fullMass_le_wider_section G W norming W.full u ψ ψ hψ
    (B := 1) zero_le_one (fun r f => by rw [one_mul]) (a := 0) le_rfl hδ D hu hW hc
    (by rw [hc]; exact hf)
  have tail : angularTail 0 u = u := by simp [angularTail]
  simp only [tail, angularWeight_zero, one_mul] at mass
  have hz : MemLp (fun x : Phys => ψ ‖x‖ • W.full (u x)) 2 μ :=
    hψ.smul (r := 2) (W.full.comp_memLp u)
  let z := hz.toLp _
  have read : ⇑z =ᵐ[μ] fun x => ψ ‖x‖ • W.full (u x) := hz.coeFn_toLp
  refine ⟨z, ?_, ?_⟩
  · calc
      ‖z‖ ^ 2 = ∫ x, ‖z x‖ ^ 2 := (DifferenceQuotientLimit.integral_norm_sq z).symm
      _ = ∫ x, ‖ψ ‖x‖ • W.full (u x)‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [read] with x hx
        rw [hx]
      _ ≤ E := mass.trans en
  · filter_upwards [G.kinetic.coeFn_compLp z, read] with x hx hy
    rw [hx, hy, G.kinetic.map_smul_of_tower, W.kinetic]

private theorem quotient_weighted_le (J W : Lp K 2 μ →L[ℂ] Lp K 2 μ)
    (i : Fin 3) (t : ℝ) (gate : ∀ v, ‖J (yQuot i t v)‖ ≤ ‖yQuot i t (W v)‖)
    (v : Lp K 2 μ) (a b : ℝ) (nest : |a| ≤ b) :
    a ^ 2 * ‖J (yQuot i t v)‖ ^ 2 ≤ ‖yQuot i t (b • W v)‖ ^ 2 := by
  have hb := (abs_nonneg _).trans nest
  rw [(yQuot i t).map_smul_of_tower, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  have h := mul_le_mul nest (gate v) (norm_nonneg _) hb
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h 2

/-- Keep the integral comparison in a single abstract fibre. In
particular the right-hand integrand is a genuine L² representative. -/
private theorem quotient_pays_of_bound {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (J D : H →L[ℂ] H) (χ : ℝ → ℝ) (q z : Lp H 2 μ) {δ E : ℝ}
    (mass : ∫ x, ‖D (z x)‖ ^ 2 ≤ E)
    (dom : ∀ᵐ x ∂μ, χ ‖x‖ ^ 2 * ‖J (q x)‖ ^ 2 ≤ ‖D (z x)‖ ^ 2) :
    Pays (fun r => χ r * angularWeight 0 δ r) J (angularTail 0 q) E := by
  have mem : MemLp (fun x => D (z x)) 2 μ := D.comp_memLp z
  have integ : Integrable (fun x => ‖D (z x)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).mp mem
  have tail : angularTail 0 q = q := by simp [angularTail]
  rw [tail]
  intro f B hB f0 _ bound
  calc
    ∫ x, f x ≤ ∫ x, B * ‖D (z x)‖ ^ 2 := by
      apply integral_mono_of_nonneg (.of_forall f0) (integ.const_mul B)
      filter_upwards [bound, dom] with x hx hdom
      rw [angularWeight_zero, mul_one] at hx
      exact hx.trans (mul_le_mul_of_nonneg_left hdom hB)
    _ ≤ B * E := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left mass hB

/-- Only the full graph mass at the next gate is used. In particular
a derivative of the cutoff is not added to the paid drift term here. -/
theorem physical_quotient_cap (J W : G.Mask) (χ ψ : ℝ → ℝ) (u : Lp F 2 μ)
    (i : Fin 3) (t : ℝ) (q : Lp (Lp K 2 μ) 2 μ)
    (hplain : q = (yQuot i t).compLp (G.kinetic.compLp u))
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ j, ‖G.dy j f‖ ^ 2)
    (plain : ∀ z : Lp F 2 μ, ∫ x, ‖yQuot i t ((G.kinetic.compLp z) x)‖ ^ 2 ≤ ‖z‖ ^ 2)
    (gate : ∀ v, ‖J.value (yQuot i t v)‖ ≤ ‖yQuot i t (W.value v)‖)
    (hψ : MemLp (fun x : Phys => ψ ‖x‖) ⊤ μ) (nest : ∀ r, |χ r| ≤ ψ r)
    {δ E : ℝ} (hδ : 0 < δ) (wide : PhysicalRootSection G W ψ u 0 0 δ E) :
    Pays (fun r => χ r * angularWeight 0 δ r) J.value (angularTail 0 q) E := by
  obtain ⟨z, hz, read⟩ := wider_base_graph_mass G W ψ u norming hψ hδ wide
  refine quotient_pays_of_bound J.value (yQuot i t) χ q (G.kinetic.compLp z)
    ((plain z).trans hz) ?_
  rw [hplain]
  filter_upwards [(yQuot i t).coeFn_compLp (G.kinetic.compLp u),
    G.kinetic.coeFn_compLp u, read] with x hx hy hw
  rw [hx, hy, hw]
  exact quotient_weighted_le J.value W.value i t gate (G.kinetic (u x)) _ _ (nest ‖x‖)

/-- The caller enlarges the wider root depth once. At the last
index j = 2N+2 we still have the required section at j+2. -/
theorem physical_wider_quotient_caps (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (col : List ConormalGenerator → Lp F 2 μ) {j₀ m₀ N : ℕ} {ε δ E : ℝ}
    (i : Fin 3) (t : ℝ) (q : Lp (Lp K 2 μ) 2 μ)
    (hplain : q = (yQuot i t).compLp (G.kinetic.compLp (col [])))
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ j, ‖G.dy j f‖ ^ 2)
    (plain : ∀ z : Lp F 2 μ, ∫ x, ‖yQuot i t ((G.kinetic.compLp z) x)‖ ^ 2 ≤ ‖z‖ ^ 2)
    (gate : ∀ j v, ‖(J j).value (yQuot i t v)‖ ≤ ‖yQuot i t ((J (j+1)).value v)‖)
    (hχ : ∀ j, MemLp (fun x : Phys => χ j ‖x‖) ⊤ μ) (nest : ∀ j r, |χ j r| ≤ χ (j+1) r)
    (hδ : 0 < δ) (root : PhysicalWiderRoot G J χ col j₀ m₀ (N+1) ε δ E) :
    ∀ j ≤ 2*N+2, Pays (fun r => χ (j+1) r * angularWeight 0 δ r)
      (J (j+1)).value (angularTail 0 q) E := by
  intro j hj
  exact physical_quotient_cap G (J (j+1)) (J (j+1+1)) (χ (j+1)) (χ (j+1+1))
    (col []) i t q hplain norming plain (gate (j+1)) (hχ _) (nest _) hδ
    (root (j+1) (by omega) [] .base (by simp) (by simp [ConormalStage.slot]))

end ThermalCrystals.Ground.ColumnEngine
