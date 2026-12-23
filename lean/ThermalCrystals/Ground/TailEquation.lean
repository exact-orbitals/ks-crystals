module

public import ThermalCrystals.Ground.TailHardy
public import ThermalCrystals.Ground.TwoTagGain

/-! # The column equation of an angular tail

The tail of degree `d` in the first tag commutes with the drift of the second tag and with the
energy form. So the tail of a solution of the column equation solves the same
equation with the tail of the source (`ColumnEquation.tail`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {κ ζ ρ σ : ℝ} {g : Euclid 6 → H} {w : energyGraph 6 I}
  {d : ℕ}

section

attribute [local instance] GraphTransport.graphInner

/-- The tail of a column of finite energy, as a column of finite energy. -/
def tailEnergy (I : F →L[ℝ] H) (d : ℕ) : energyGraph 6 I → energyGraph 6 I :=
  (exists_twoTagTail_energy I d).choose

theorem tailEnergy_value (I : F →L[ℝ] H) (d : ℕ) (u : energyGraph 6 I) :
    energyValue I (tailEnergy I d u) = twoTagTail d (energyValue I u) :=
  (exists_twoTagTail_energy I d).choose_spec.1 u

theorem inner_tailEnergy (I : F →L[ℝ] H) (d : ℕ) (u v : energyGraph 6 I) :
    inner ℝ (tailEnergy I d u) v = inner ℝ u (tailEnergy I d v) :=
  (exists_twoTagTail_energy I d).choose_spec.2 u v

end

theorem tailEnergy_gradient (k : Fin 3) (u : energyGraph 6 I) :
    energyGradient I (letterY k) (tailEnergy I d u) =
      twoTagTail d (energyGradient I (letterY k) u) := by
  have one := HasCoordinateDerivative.of_weakGradient
    (energyValue_gradient I (tailEnergy I d u)) (letterY k)
  have two := (HasCoordinateDerivative.of_weakGradient
    (energyValue_gradient I u) (letterY k)).twoTagTail d
  rw [← tailEnergy_value] at two
  exact one.unique two

/-- The tail of an interior test is an interior test. -/
theorem InteriorEnergyTest.tail {θ : energyGraph 6 I} (h : InteriorEnergyTest I (tagBall ρ σ) θ) :
    InteriorEnergyTest I (tagBall ρ σ) (tailEnergy I d θ) := by
  obtain ⟨C, compact, sub, zero⟩ := h
  obtain ⟨Ω, K, hΩ, CΩ, ΩK, compactK, KU⟩ := tagExhausted_tagBall ρ σ C compact sub
  refine ⟨K, compactK, KU, ?_⟩
  have bound := Lp.squareBound (U := Ω) (energyValue I θ)
  have same : columnOn Ω (energyValue I θ) = energyValue I θ := by
    refine Lp.ext ?_
    filter_upwards [columnOn_ae bound hΩ.measurableSet, zero] with z h₁ h₂
    rw [h₁]
    by_cases hz : z ∈ Ω
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, h₂ fun h => hz (CΩ h)]
  have eq := columnOn_regionTail (d := d) hΩ bound
  rw [same, ← tailEnergy_value] at eq
  rw [← eq]
  filter_upwards [columnOn_ae (Lp.squareBound (U :=
      Ω) (twoTagTail d (columnOn Ω (energyValue I θ))))
    hΩ.measurableSet] with z h hz
  exact h.trans (indicator_of_notMem (fun h => hz (ΩK h)) _)

theorem ae_coeFn_tail_combination (a b : Column 6 H) (e : Fin 3 → Column 6 H) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), (a + κ • b - ζ • ∑ k, e k : Column 6 H) z =
      a z + κ • b z - ζ • ∑ k, e k z := by
  filter_upwards [Lp.coeFn_sub (a + κ • b) (ζ • ∑ k, e k), Lp.coeFn_add a (κ • b),
    Lp.coeFn_smul κ b, Lp.coeFn_smul ζ (∑ k, e k), Lp.coeFn_add (e 0 + e 1) (e 2),
    Lp.coeFn_add (e 0) (e 1)] with z h₁ h₃ h₄ h₅ h₆ h₇
  rw [h₁, Pi.sub_apply, h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, Pi.smul_apply,
    Fin.sum_univ_three, h₆, Pi.add_apply, h₇, Pi.add_apply, Fin.sum_univ_three]

/-- The direction of the second tag is a bounded function of it. -/
theorem twoTagTail_direction_bounded (k : Fin 3) (u : Column 6 H) :
    ∃ v : Column 6 H,
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), v z = (tagY z k / ‖tagY z‖) • u z) ∧
      ∀ᵐ z ∂(volume : Measure (Euclid 6)),
        twoTagTail d v z = (tagY z k / ‖tagY z‖) • twoTagTail d u z := by
  let A : Phys → H →L[ℝ] H := fun y => (y k / ‖y‖) • ContinuousLinearMap.id ℝ H
  have meas : Measurable fun y : Phys => y k / ‖y‖ := by fun_prop
  have hA : StronglyMeasurable A := meas.stronglyMeasurable.smul_const _
  have hAb (y) : ‖A y‖ ≤ 1 := by
    have : ‖y k / ‖y‖‖ ≤ 1 := by
      rw [norm_div, norm_norm]
      exact div_le_one_of_le₀ (PiLp.norm_apply_le y k) (norm_nonneg _)
    rw [norm_smul]
    exact (mul_le_mul this ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have eq := fieldColumn_ae (m := fun z : Euclid 6 => A (tagY z))
    (hA.comp_measurable tagY.continuous.measurable).aestronglyMeasurable (fun z => hAb _) u
  exact ⟨_, eq, twoTagTail_field d hA.aestronglyMeasurable hAb eq⟩

/-- The tail of the right-hand side of the equation. -/
private theorem tail_source {B : ℝ} (hg : SquareBound (punctured ρ σ) B g)
    {G v : Column 6 H} {u : Fin 3 → Column 6 H}
    (source : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ σ →
      G z = g z + κ • v z - ζ • ∑ k, (tagY z k / ‖tagY z‖) • u k z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ σ → twoTagTail d G z =
      regionTail (punctured ρ σ) d g z + κ • twoTagTail d v z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • twoTagTail d (u k) z := by
  have mU := (isOpen_punctured ρ σ).measurableSet
  have hU := tagProduct_punctured ρ σ
  choose e he hTe using fun k : Fin 3 => twoTagTail_direction_bounded (d := d) k (u k)
  have same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ σ → G z =
      (columnOn (punctured ρ σ) g + κ • v - ζ • ∑ k, e k : Column 6 H) z := by
    filter_upwards [source, ae_coeFn_tail_combination (κ := κ) (ζ := ζ) (columnOn (punctured ρ σ) g) v e,
      columnOn_eq hg mU, ae_all_iff.mpr he] with z h₁ h₂ h₃ h₅ hz
    rw [h₁ hz, h₂, h₃ hz]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ => (h₅ k).symm))
  have tail := twoTagTail_local (d := d) hU same
  simp only [map_add, map_sub, map_smul, map_sum] at tail
  filter_upwards [tail, ae_coeFn_tail_combination (κ := κ) (ζ := ζ)
    (twoTagTail d (columnOn (punctured ρ σ) g)) (twoTagTail d v) fun k => twoTagTail d (e k),
    ae_all_iff.mpr hTe] with z h₁ h₂ h₄ hz
  rw [h₁ hz, h₂]
  exact congrArg₂ _ rfl (congrArg _ (Finset.sum_congr rfl fun k _ => h₄ k))

/-- **The equation of a tail.** -/
theorem ColumnEquation.tail {B : ℝ} (hg : SquareBound (punctured ρ σ) B g)
    (eq : ColumnEquation I N (tagBall ρ σ) κ ζ g w) :
    ColumnEquation I N (tagBall ρ σ) κ ζ (regionTail (punctured ρ σ) d g) (tailEnergy I d w) := by
  obtain ⟨G, source, law⟩ := eq.source
  refine ⟨twoTagTail d G, ?_, fun θ inside fixed => ?_⟩
  · have key := tail_source (d := d) (κ := κ) (ζ := ζ) hg (G := G)
      (v := energyValue I w) (u := fun k => energyGradient I (letterY k) w)
      (source.mono fun z h hz => h hz.1)
    filter_upwards [key, ae_ne_zero tagX_ne_zero] with z h off hz
    rw [h ⟨hz, off⟩, tailEnergy_value]
    simp only [tailEnergy_gradient]
  · have fixedTail : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
        N (energyValue I (tailEnergy I d θ) z) = energyValue I (tailEnergy I d θ) z := by
      have same : N.compLpL 2 volume (energyValue I θ) = energyValue I θ := by
        refine Lp.ext ?_
        filter_upwards [N.coeFn_compLpL (energyValue I θ), fixed] with z h₁ h₂
        rw [h₁, h₂]
      have := twoTagTail_fibre (d := d) N (energyValue I θ)
      rw [same] at this
      rw [tailEnergy_value]
      exact this.mono fun z h => h.symm
    have := law (tailEnergy I d θ) inside.tail fixedTail
    rw [tailEnergy_value, ← inner_twoTagTail] at this
    rw [← this]
    exact inner_tailEnergy I d w θ

end ThermalCrystals.Ground.LiftRegularity
