import ThermalCrystals.Ground.G1RungTwoPaidSliced
import ThermalCrystals.Ground.G2TopLogProjection

/-! # Pay for the receiver cutoff on the same measured shells -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open private splits splits_length term from ThermalCrystals.Ground.HilbertSobolevCutoff

private theorem g1_list_get_sum {I K : Type} [AddCommMonoid K] (l : List I) (f : I → K) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  calc
    _ = ((List.ofFn l.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]

/-- Zero extension of each input row from the receiver chart preserves
the shell integral, even when the shell meets the outer radial edge. -/
private theorem g1_extend_receiver_row {k : ℕ} {K : Type} [NormedAddCommGroup K]
    (D : Set (PartialWaveSpace k)) {Y : Set Phys} (hY : MeasurableSet Y)
    (F : PartialWaveSpace k × Phys → K) (hF : MemLp F 2 (volume.restrict (D ×ˢ Y))) :
    let μ := (volume : Measure (PartialWaveSpace k × Phys)).restrict (D ×ˢ univ)
    let V := fun z : PartialWaveSpace k × Phys => Y.indicator (fun y => F (z.1,y)) z.2
    MemLp V 2 μ ∧ (∫ z, ‖V z‖^2 ∂μ) = ∫ z in D ×ˢ Y, ‖F z‖^2 := by
  intro μ V
  let W : Set (PartialWaveSpace k × Phys) := Prod.snd ⁻¹' Y
  have hW : MeasurableSet W := measurable_snd hY
  have hμ : μ.restrict W = volume.restrict (D ×ˢ Y) := by
    unfold μ
    rw [Measure.restrict_restrict hW]
    have he : W ∩ (D ×ˢ univ) = D ×ˢ Y := by
      ext z
      simp [W,and_comm]
    rw [he]
  have he : V = W.indicator F := by
    funext z
    change Y.indicator (fun y => F (z.1,y)) z.2 = W.indicator F z
    by_cases hz : z.2 ∈ Y
    · rw [indicator_of_mem hz,indicator_of_mem (show z ∈ W from hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ W from hz)]
  rw [he]
  constructor
  · rw [memLp_indicator_iff_restrict hW.nullMeasurableSet,hμ]
    exact hF
  · have hi : (fun z => ‖W.indicator F z‖^2) = W.indicator (fun z => ‖F z‖^2) := by
      funext z
      by_cases hz : z ∈ W <;> simp [hz]
    rw [hi,integral_indicator hW,hμ]

/-- Each ordered Leibniz split appears with its multiplicity. The cost
depends only on the fixed smooth receiver cutoff and the requested word. -/
theorem g1_receiver_cut_window {χ : Phys → ℝ} (hd : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∃ D : List (Fin 3) → ℝ, (∀ w, 0 ≤ D w) ∧
    ∀ {k : ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
      {Y : Set Phys}, MeasurableSet Y → ∀ (t ε₀ A : ℝ), 0 < t →
    ∀ (V : List (Fin 3) → ℝ → Phys → K) (w : List (Fin 3)), w.length ≤ 2 →
    let S := (g1ClosedShell t : Set (PartialWaveSpace k))
    let a := t ^ (-(2*(k:ℝ)+3))
    (∀ v : List (Fin 3), v.length ≤ 2 →
      let F := fun z : PartialWaveSpace k × Phys => V v (Real.log ‖z.1‖) z.2
      MemLp F 2 (volume.restrict (S ×ˢ Y)) ∧
        a * (∫ z in S ×ˢ Y, ‖F z‖^2) ≤ (A*t^(-ε₀))^2) →
    let G := fun z : PartialWaveSpace k × Phys => chartCutoffJet χ
      (fun v => Y.indicator (V v (Real.log ‖z.1‖))) w z.2
    MemLp G 2 (volume.restrict (S ×ˢ univ)) ∧
      a * (∫ z in S ×ˢ univ, ‖G z‖^2) ≤ (D w * A * t^(-ε₀))^2 := by
  classical
  choose M hM using fun u : List (Fin 3) =>
    (hardyCartesianDerivative_compact hc u).exists_bound_of_continuous
      (hardyCartesianDerivative_smooth hd u).continuous
  let B (w : List (Fin 3)) (i : Fin (splits w).length) := M ((splits w).get i).1
  let D (w : List (Fin 3)) :=
    Real.sqrt ((Finset.univ : Finset (Fin (splits w).length)).card * ∑ i, (B w i)^2)
  refine ⟨D,fun _ => Real.sqrt_nonneg _,?_⟩
  intro k K _ _ Y hY t ε₀ A ht V w hw S a rows G
  let μ := (volume : Measure (PartialWaveSpace k × Phys)).restrict (S ×ˢ univ)
  let T (i : Fin (splits w).length) (z : PartialWaveSpace k × Phys) :=
    term χ (fun v => Y.indicator (V v (Real.log ‖z.1‖))) ((splits w).get i) z.2
  have ha : 0 ≤ a := Real.rpow_nonneg ht.le _
  have piece (i : Fin (splits w).length) : MemLp (T i) 2 μ ∧
      a * (∫ z, ‖T i z‖^2 ∂μ) ≤ (B w i * (A*t^(-ε₀)))^2 := by
    let p := (splits w).get i
    have hp : p.1.length + p.2.length = w.length := splits_length (w := w) (t := p) (List.get_mem (splits w) i)
    let F := fun z : PartialWaveSpace k × Phys => V p.2 (Real.log ‖z.1‖) z.2
    obtain ⟨hf,hb⟩ := rows p.2 (by omega)
    obtain ⟨hm,he⟩ := g1_extend_receiver_row S hY F hf
    change a * (∫ z in S ×ˢ Y, ‖F z‖^2) ≤ (A*t^(-ε₀))^2 at hb
    rw [← he] at hb
    refine g2_top_map_cost ha hm hb ?_ ?_
    · exact ((hardyCartesianDerivative_smooth hd p.1).continuous.comp
        continuous_snd).aestronglyMeasurable.smul hm.aestronglyMeasurable
    · refine .of_forall fun z => ?_
      change ‖hardyCartesianDerivative χ p.1 z.2 • Y.indicator (V p.2 (Real.log ‖z.1‖)) z.2‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM p.1 z.2) (norm_nonneg _)
  have hG : G = fun z => ∑ i, T i z := by
    funext z
    exact g1_list_get_sum (splits w) (fun p =>
      term χ (fun v => Y.indicator (V v (Real.log ‖z.1‖))) p z.2)
  rw [hG,mul_assoc (D w)]
  exact g2_top_sum_cost (μ := μ) Finset.univ T (B w) ha (fun i _ => (piece i).1)
    (fun i _ => (piece i).2)

end ThermalCrystals.Ground
