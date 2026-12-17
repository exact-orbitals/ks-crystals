import ThermalCrystals.MotifNuclearPole

/-! # Sharp per-cell cubic endpoints of the actual primitive nuclear potential -/
noncomputable section
open MeasureTheory Set Filter Metric
namespace ThermalCrystals.PhysicalBoundary

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance

private theorem weak_add {Λ : Lattice} {f g : Cell → ℝ} (hf : WeakCellL3 Λ f)
    (hg : WeakCellL3 Λ g) : WeakCellL3 Λ (fun θ => f θ + g θ) := by
  have neg : WeakCellL3 Λ (fun θ => -g θ) := by
    obtain ⟨hm,C,hC⟩ := hg
    exact ⟨hm.neg,C,fun t ht => by simpa only [abs_neg] using hC t ht⟩
  simpa only [sub_neg_eq_add] using hf.sub neg

private theorem weak_translated_charge {Λ : Lattice} {f : Cell → ℝ} (hf : WeakCellL3 Λ f)
    (b : Cell) {Z : ℝ} (hZ : 0 < Z) : WeakCellL3 Λ (fun θ => Z*f (θ-b)) := by
  obtain ⟨hm,C,tail⟩ := hf
  let dx := cellMeasure Λ
  have mp : MeasurePreserving (fun θ : Cell => θ-b) dx dx :=
    (measurePreserving_sub_right μcell b).smul_measure _
  refine ⟨aestronglyMeasurable_const.mul (hm.comp_quasiMeasurePreserving mp.quasiMeasurePreserving),Z^3*C,fun t ht => ?_⟩
  let T := {θ | t/Z < |f θ|}
  have eqn : {θ | t < |Z*f (θ-b)|} = (fun θ : Cell => θ-b) ⁻¹' T := by
    ext θ
    change t < |Z*f (θ-b)| ↔ t/Z < |f (θ-b)|
    rw [abs_mul,abs_of_pos hZ,div_lt_iff₀ hZ,mul_comm]
  have mass : dx.real ((fun θ : Cell => θ-b) ⁻¹' T) = dx.real T :=
    congrArg ENNReal.toReal (mp.measure_preimage (nullMeasurableSet_lt aemeasurable_const hm.aemeasurable.abs))
  change t^3 * dx.real _ ≤ Z^3*C
  rw [eqn,mass]
  have h := mul_le_mul_of_nonneg_left (tail (t/Z) (div_pos ht hZ)) (pow_pos hZ 3).le
  calc
    t^3 * dx.real T = Z^3*((t/Z)^3*dx.real T) := by field_simp
    _ ≤ _ := h

/-- The physical cell volume of the chart Coulomb tail is bounded by the
Euclidean ball tail. The a.e. representative differs by a bounded term. -/
theorem primitive_green_weak_cubic {Λ : Lattice} {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) (reg : GreenEuclideanRegularity) : WeakCellL3 Λ G := by
  obtain ⟨g⟩ := green_local_regular reg hG
  obtain ⟨p,hm,hpush,C,hC⟩ := g.coulomb_chart
  let P (θ : Cell) := ‖p θ‖⁻¹
  have hmP : Measurable P := hm.norm.inv
  have weak : WeakCellL3 Λ P := by
    refine ⟨hmP.aestronglyMeasurable,Real.pi*4/3,fun t ht => ?_⟩
    let T := {x : Phys | t < |(1:ℝ)/‖x‖|}
    have meas : MeasurableSet T := measurableSet_lt measurable_const (measurable_const.div measurable_norm).abs
    have sub : T ⊆ ball 0 (1/t) := by
      intro x hx
      change t < |1/‖x‖| at hx
      rw [abs_of_nonneg (div_nonneg zero_le_one (norm_nonneg _))] at hx
      by_cases hx₀ : x = 0
      · simp [hx₀] at hx; linarith
      · rw [mem_ball_zero_iff,lt_div_iff₀ ht]
        linarith [(lt_div_iff₀ (norm_pos_iff.mpr hx₀)).mp hx]
    have fin : volume T ≠ ⊤ := ((measure_mono sub).trans_lt measure_ball_lt_top).ne
    have mass := ENNReal.toReal_mono fin (Measure.le_iff.mp hpush T meas)
    rw [Measure.map_apply hm meas] at mass
    have ident : {θ | t < |P θ|} = p ⁻¹' T := by ext θ; simp [P,T,one_div]
    rw [ident]
    refine (mul_le_mul_of_nonneg_left mass (pow_pos ht 3).le).trans ?_
    change t^3 * volume.real T ≤ Real.pi*4/3
    simpa only [T,one_pow,mul_one] using (coulomb_weak_tail (Z:=1) one_pos ht)
  have rem : MemLp (fun θ => G θ-P θ) 3 μcell := by
    apply MemLp.of_bound (hG.1.aestronglyMeasurable.sub hmP.aestronglyMeasurable) C
    filter_upwards [g.ae_eq] with θ he
    change |G θ - ‖p θ‖⁻¹| ≤ C
    rw [← he]
    exact hC θ
  simpa only [sub_add_cancel] using weak_add (weakCellL3_of_memLp Λ rem) weak

/-- Every positive finite motif has both the weak cubic tail and the
strong cubic obstruction for its full primitive conducting-Ewald potential. -/
theorem primitive_motif_nuclear_bounds {Λ : Lattice} (M : NeutralMotif Λ)
    (reg : GreenEuclideanRegularity) : PrimitiveNuclearBounds Λ M := by
  classical
  letI := M.fintypeSite
  intro G hG _
  refine ⟨?_,motif_nuclear_not_cubic M hG reg⟩
  let f (i : M.Site) (x : Cell) := M.charge i * G (x-toCell (toCoord Λ (M.site i)))
  have term (i : M.Site) : WeakCellL3 Λ (f i) :=
    weak_translated_charge (primitive_green_weak_cubic hG reg) _ (M.charge_pos i)
  have finite (s : Finset M.Site) : WeakCellL3 Λ (fun x => ∑ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using weakCellL3_of_memLp Λ (memLp_const (p:=3) (μ:=μcell) (0:ℝ))
    | insert i s hi ih => simpa [Finset.sum_insert hi] using weak_add (term i) ih
  exact finite Finset.univ

end ThermalCrystals.PhysicalBoundary
