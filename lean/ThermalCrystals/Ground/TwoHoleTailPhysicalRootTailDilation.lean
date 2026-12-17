import ThermalCrystals.Ground.TwoHoleTailPhysicalSuccessorWeak
import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedTransport
import ThermalCrystals.Ground.GenericAngularGradientProjection
import ThermalCrystals.Ground.GenericConormalTraceSphere

/-! Project the dilation at the original chart, where the Cartesian
gradient is available. Later transverse limits use only compact tests.
The two bounded radial multipliers below express an equality in L². -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open private bounded_radial_memLp radialMul from ThermalCrystals.Ground.GenericAngularWeightedProjection
open private radial_tail_comm from ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedTransport

local notation "μ" => (volume : Measure Phys)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem projected_radial_equality (k : ℕ) (v g : Lp H 2 μ)
    (a b : ℝ → ℝ) (ma : Measurable a) (mb : Measurable b)
    (ua : ∀ r, |a r| ≤ 1) (ub : ∀ r, |b r| ≤ 1)
    (same : ∀ᵐ x ∂μ, a ‖x‖ • v x = b ‖x‖ • g x) :
    ∀ᵐ x ∂μ, a ‖x‖ • angularTail k v x = b ‖x‖ • angularTail k g x := by
  let A := fun r => (a r : ℂ)
  let B := fun r => (b r : ℂ)
  have mA : Measurable A := Complex.measurable_ofReal.comp ma
  have mB : Measurable B := Complex.measurable_ofReal.comp mb
  have uA : ∀ r, ‖A r‖ ≤ 1 := fun r => by simpa only [A, Complex.norm_real, Real.norm_eq_abs] using ua r
  have uB : ∀ r, ‖B r‖ ≤ 1 := fun r => by simpa only [B, Complex.norm_real, Real.norm_eq_abs] using ub r
  let L := radialMul (H := H) A mA 1 uA
  let R := radialMul (H := H) B mB 1 uB
  have left (u : Lp H 2 μ) : ⇑(L u) =ᵐ[μ] fun x => a ‖x‖ • u x := by
    filter_upwards [(bounded_radial_memLp mA uA u).coeFn_toLp] with x hx
    exact hx.trans (Complex.coe_smul _ _)
  have right (u : Lp H 2 μ) : ⇑(R u) =ᵐ[μ] fun x => b ‖x‖ • u x := by
    filter_upwards [(bounded_radial_memLp mB uB u).coeFn_toLp] with x hx
    exact hx.trans (Complex.coe_smul _ _)
  have eq : L v = R g := by
    apply Lp.ext
    filter_upwards [left v, same, right g] with x hl hx hr
    exact hl.trans (hx.trans hr.symm)
  have proj : L (angularTail k v) = R (angularTail k g) := by
    exact (radial_tail_comm A mA uA k v).trans
      ((congrArg (angularTail k) eq).trans (radial_tail_comm B mB uB k g).symm)
  have hr := left (angularTail k v)
  rw [proj] at hr
  exact hr.symm.trans (right (angularTail k g))

private theorem projected_radius (k : ℕ) (v g : Lp H 2 μ)
    (same : ∀ᵐ x ∂μ, v x = ‖x‖ • g x) :
    ∀ᵐ x ∂μ, angularTail k v x = ‖x‖ • angularTail k g x := by
  let a := fun r : ℝ => 1 / (1+|r|)
  let b := fun r : ℝ => |r| / (1+|r|)
  have ma : Measurable a := by unfold a; fun_prop
  have mb : Measurable b := by unfold b; fun_prop
  have pa (r : ℝ) : 0 < a r := by unfold a; positivity
  have ua (r : ℝ) : |a r| ≤ 1 := by
    rw [abs_of_pos (pa r)]
    exact (div_le_one (by positivity : 0 < 1+|r|)).mpr (le_add_of_nonneg_right (abs_nonneg r))
  have ub (r : ℝ) : |b r| ≤ 1 := by
    rw [abs_of_nonneg (by unfold b; positivity : 0 ≤ b r)]
    exact (div_le_one (by positivity : 0 < 1+|r|)).mpr (le_add_of_nonneg_left zero_le_one)
  have mul (x : Phys) : a ‖x‖ * ‖x‖ = b ‖x‖ := by
    simp only [a, b, abs_norm, div_mul_eq_mul_div, one_mul]
  have read : ∀ᵐ x ∂μ, a ‖x‖ • v x = b ‖x‖ • g x := by
    filter_upwards [same] with x hx
    rw [hx, smul_smul, mul]
  filter_upwards [projected_radial_equality k v g a b ma mb ua ub read] with x hx
  have scale : a ‖x‖ • (‖x‖ • angularTail k g x) = b ‖x‖ • angularTail k g x := by
    rw [smul_smul, mul]
  exact smul_right_injective H (pa ‖x‖).ne' (hx.trans scale.symm)

variable [TopologicalSpace.SeparableSpace H]

private theorem root_tail_dilation (k : ℕ) (u v : Lp H 2 μ) (g : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient u (fun i => g i))
    (step : ⇑v =ᵐ[μ] ConormalGenerator.dilation.ofGradient (fun i => g i)) (Ω : Set Phys) :
    ConormalGenerator.dilation.WeakDerivativeOn Ω (angularTail k u) (angularTail k v) := by
  have mem : u ∈ physicalH1 H := ⟨g, weak⟩
  obtain ⟨h, dh⟩ := angularTail_mem_physicalH1 k mem
  have radial := (gradient_angularTail k u g h weak dh).1
  have rg (f : Fin 3 → Lp H 2 μ) :
      ⇑(radialGradLp f) =ᵐ[μ] radialGradientField (fun i => f i) :=
    (radialGradientField_memLp (fun j => Lp.memLp (f j))).coeFn_toLp
  have read : ∀ᵐ x ∂μ, v x = ‖x‖ • radialGradLp g x := by
    filter_upwards [step, rg g] with x hx hy
    rw [hx, ConormalGenerator.dilation_eq_radial, hy]
  have target := projected_radius k v (radialGradLp g) read
  rw [← radial] at target
  intro φ sm cp inside
  refine (ConormalGenerator.dilation.weakDerivative_ofGradient Ω (Lp.memLp (angularTail k u))
    (fun j => Lp.memLp (h j)) dh φ sm cp inside).trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [target, rg h] with x hx hy
  rw [ConormalGenerator.dilation_eq_radial, hx, hy]

/-- The original, unshifted family supplies the dilation of its high
tail. This is the input for both ordered kinetic weak limits. -/
theorem physical_root_tail_dilation {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {E : F →L[ℂ] H} {Ncol : ℕ} (Cr : ConormalChartColumns E Ncol)
    (pos : 0 < Ncol) (k : ℕ) (Ω : Set Phys) :
    ConormalGenerator.dilation.WeakDerivativeOn Ω
      (angularTail k (E.compLp (Cr.column []))) (angularTail k (E.compLp (Cr.column [.dilation]))) := by
  have weak : HasHilbertWeakGradient ⇑(E.compLp (Cr.column [])) (fun i => ⇑(Cr.dx [] i)) :=
    chartWeakGradient_congr_ae (Cr.weak [] pos) (Filter.EventuallyEq.symm (E.coeFn_compLp _))
      (fun _ => .rfl)
  have step : ⇑(E.compLp (Cr.column [.dilation])) =ᵐ[μ]
      ConormalGenerator.dilation.ofGradient (fun i => ⇑(Cr.dx [] i)) := by
    have read : ⇑(E.compLp (Cr.column [.dilation])) =ᵐ[μ] fun x => E (Cr.column [.dilation] x) :=
      E.coeFn_compLp (Cr.column [.dilation])
    exact Filter.EventuallyEq.trans read (Cr.successor .dilation [] pos)
  exact root_tail_dilation k _ _ (Cr.dx []) weak step Ω

end ThermalCrystals.Ground.ColumnEngine
