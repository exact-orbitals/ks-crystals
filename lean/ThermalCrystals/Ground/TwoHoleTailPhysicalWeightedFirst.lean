import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientCap
import ThermalCrystals.Ground.GenericAngularWeightedProjection
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootGraph

/-! The wider first derivative at a fixed regularized angular slot.
The entire gate precedes graph compactness. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

private theorem weighted_first_mass (G : AngularChartDomain F Q H 3)
    (W : G.Mask) (ψ : ℝ → ℝ) (u : Lp F 2 μ)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ j, ‖G.dy j f‖ ^ 2)
    (hψ : MemLp (fun x : Phys => ψ ‖x‖) ⊤ μ)
    {k : ℕ} {a δ E : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (wide : PhysicalRootSection G W ψ u k a δ E) :
    ∃ z : Lp F 2 μ, ‖z‖ ^ 2 ≤ E ∧ ∀ᵐ x ∂μ,
      (G.kinetic.compLp z) x = (angularWeight a δ ‖x‖ * ψ ‖x‖) •
        W.value (G.kinetic (angularTail k u x)) := by
  obtain ⟨D, hu, hW, hc, hf, en⟩ := wide
  have mass := physical_fullMass_le_wider_section G W norming W.full u ψ ψ hψ
    (B := 1) zero_le_one (fun r f => by rw [one_mul]) ha hδ D hu hW hc
    (by rw [hc]; exact hf)
  rw [one_mul] at mass
  let ω := fun x : Phys => angularWeight a δ ‖x‖ * ψ ‖x‖
  have hm : MemLp ω ⊤ μ := (memLp_top_physicalAngularWeight ha hδ).mul hψ
  have hz : MemLp (fun x : Phys => ω x • W.full (angularTail k u x)) 2 μ :=
    hm.smul (r := 2) (W.full.comp_memLp (angularTail k u))
  let z := hz.toLp _
  have read : ⇑z =ᵐ[μ] fun x => ω x • W.full (angularTail k u x) := hz.coeFn_toLp
  refine ⟨z, ?_, ?_⟩
  · calc
      ‖z‖ ^ 2 = ∫ x, ‖z x‖ ^ 2 := (DifferenceQuotientLimit.integral_norm_sq z).symm
      _ = ∫ x, ‖ω x • W.full (angularTail k u x)‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [read] with x hx
        rw [hx]
      _ ≤ E := mass.trans en
  · filter_upwards [G.kinetic.coeFn_compLp z, read] with x hx hy
    rw [hx, hy, G.kinetic.map_smul_of_tower, W.kinetic]

private theorem first_gate_tail (G : AngularChartDomain F Q H 3) (W : G.Mask)
    (u : Lp F 2 μ) (v : Lp H 2 μ) (k : ℕ)
    (read : ∀ᵐ x ∂μ, W.value (G.kinetic (u x)) = W.value (v x)) :
    ∀ᵐ x ∂μ, W.value (G.kinetic (angularTail k u x)) = W.value (angularTail k v x) := by
  let T := W.value.comp G.kinetic
  have eq : T.compLp u = W.value.compLp v := by
    apply Lp.ext
    filter_upwards [T.coeFn_compLp u, W.value.coeFn_compLp v, read] with x ht hv he
    rw [ht, hv]
    exact he
  have tail := congrArg (angularTail k) eq
  rw [angularTail_compLp_between, angularTail_compLp] at tail
  have ht := T.coeFn_compLp (angularTail k u)
  rw [tail] at ht
  filter_upwards [ht, W.value.coeFn_compLp (angularTail k v)] with x h₁ h₂
  exact h₁.symm.trans h₂

private theorem first_localized_read {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (J : V →L[ℂ] V)
    (k : ℕ) (ω : ℝ → ℝ) (p : Lp V 2 μ) :
    localizedTail k p J ω =ᵐ[μ] fun x => ω ‖x‖ • J (angularTail k p x) := by
  filter_upwards [J.coeFn_compLp (angularTail k p)] with x hx
  change (ω ‖x‖ : ℂ) • J.compLp (angularTail k p) x = ω ‖x‖ • J (angularTail k p x)
  rw [hx, Complex.coe_smul]

private theorem first_weighted_limit {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace F]
    (L : F →L[ℂ] V) (J : V →L[ℂ] V) (k : ℕ) (ω : ℝ → ℝ)
    (hw : Measurable ω) {C E : ℝ} (hω : ∀ r, |ω r| ≤ C)
    (z : ℕ → Lp F 2 μ) (bound : ∀ m, ‖z m‖ ^ 2 ≤ E)
    (plain : ℕ → Lp V 2 μ) (v : Lp V 2 μ) (lim : WeakTo plain v)
    (read : ∀ m, ∀ᵐ x ∂μ, (L.compLp (z m)) x = ω ‖x‖ • J (angularTail k (plain m) x)) :
    ∃ Z : Lp F 2 μ, ‖Z‖ ^ 2 ≤ E ∧
      ∀ᵐ x ∂μ, (L.compLp Z) x = ω ‖x‖ • J (angularTail k v x) := by
  have ms (m : ℕ) := memLp_localizedTail k (plain m) J ω hw hω
  have mv := memLp_localizedTail k v J ω hw hω
  have weak := weakTo_localizedTail lim k J ω hw hω ms mv
  have eq (m : ℕ) : L.compLp (z m) = (ms m).toLp _ := by
    apply Lp.ext
    filter_upwards [read m, (ms m).coeFn_toLp, first_localized_read J k ω (plain m)]
      with x hr hs ht
    exact hr.trans (hs.trans ht).symm
  obtain ⟨Z, kin, bd, _⟩ := physical_root_graph_limit L z bound
    (fun m => (ms m).toLp _) eq (mv.toLp _) ⟨id, strictMono_id, weak⟩
  refine ⟨Z, ?_, ?_⟩
  · have hE : 0 ≤ E := (sq_nonneg _).trans (bound 0)
    exact (pow_le_pow_left₀ (norm_nonneg _) bd 2).trans_eq (Real.sq_sqrt hE)
  · rw [kin]
    exact Filter.EventuallyEq.trans mv.coeFn_toLp (first_localized_read J k ω v)

/-- Apply separately in each of the three directions to the actual
first quotient family and its plain kinetic weak limit. The bound is
the identical first-section cap, also for nonzero angular slots. -/
theorem physical_weighted_first_graph [TopologicalSpace.SeparableSpace F]
    (G : AngularChartDomain F Q H 3) (W : G.Mask) (ψ : ℝ → ℝ)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ j, ‖G.dy j f‖ ^ 2)
    (hψ : MemLp (fun x : Phys => ψ ‖x‖) ⊤ μ) (meas : Measurable ψ)
    (unit : ∀ r, |ψ r| ≤ 1) {k : ℕ} {a δ E : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (q : ℕ → Lp F 2 μ) (wide : ∀ m, PhysicalRootSection G W ψ (q m) k a δ E)
    (plain : ℕ → Lp H 2 μ) (v : Lp H 2 μ) (lim : WeakTo plain v)
    (flat : ∀ m, ∀ᵐ x ∂μ, W.value (G.kinetic (q m x)) = W.value (plain m x)) :
    ∃ Z : Lp F 2 μ, ‖Z‖ ^ 2 ≤ E ∧
      ∀ᵐ x ∂μ, (G.kinetic.compLp Z) x =
        (angularWeight a δ ‖x‖ * ψ ‖x‖) • W.value (angularTail k v x) := by
  choose z bound read using fun m =>
    weighted_first_mass G W ψ (q m) norming hψ ha hδ (wide m)
  let ω := fun r => angularWeight a δ r * ψ r
  have hw : Measurable ω := (measurable_angularWeight a δ).mul meas
  have hω : ∀ r, |ω r| ≤ (δ^2)^(-a/2 : ℝ) * 1 := fun r => by
    unfold ω
    rw [abs_mul]
    exact mul_le_mul (abs_angularWeight_le a ha hδ r) (unit r) (abs_nonneg _) (by positivity)
  refine first_weighted_limit G.kinetic W.value k ω hw hω z bound plain v lim ?_
  intro m
  filter_upwards [read m, first_gate_tail G W (q m) (plain m) k (flat m)] with x hr hf
  exact hr.trans (congrArg (fun p : H => ω ‖x‖ • p) hf)

end ThermalCrystals.Ground.ColumnEngine
