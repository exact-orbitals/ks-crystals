import ThermalCrystals.Ground.OneHoleResidualAnnularOperator
import ThermalCrystals.Ground.OneHoleFormTrace

/-! # Integrable lifts of actual angular slices to the exterior graph -/

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary PhysicalSpectator Transport GateKinetic
open private oneHole_ext_slices from ThermalCrystals.Ground.OneHoleFrozenForm
open private secondCountable_of_injective_hilbert_map from ThermalCrystals.Ground.OneHoleFormTrace

local notation "Ω" => sphere (0 : Phys) 1

theorem sphere_mem {S : Lattice} {n : ℕ} {c : Phys} {R : ℝ} {bc : Fin 3 → ℝ}
    (chart : ball c R ⊆ hardyChartRegion S bc)
    {F : Cell → ColumnSpace S n} (h : MemLp F 2 (cellMeasure S)) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r < R →
      Integrable (fun ω : Ω => F (cellPoint S (c + r • (ω : Phys)))) sphMeasure := by
  have hc : MemLp (S.lift F) 2 (volume.restrict (hardyChartRegion S bc)) := by
    change MemLp (fun y => F (S.lift id y)) 2 (volume.restrict (hardyChartRegion S bc))
    exact h.comp_measurePreserving (SharedWard.project_chart_preserving S bc)
  let f := (ball c R).indicator (S.lift F)
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2
      (hc.mono_measure (Measure.restrict_mono chart le_rfl))
  have hg : MemLp (fun x => f (c+x)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_left (volume : Measure Phys) c)
  let g := hg.toLp (fun x => f (c+x))
  have hs := ae_memLp_sphereSlice (Lp.stronglyMeasurable g)
    ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable g)).1 (Lp.memLp g))
  filter_upwards [hs, ae_sphere_of_ae hg.coeFn_toLp, ae_restrict_mem measurableSet_Ioi]
    with r hr he (pos : 0 < r) hR
  apply (integrable_of_memLp_sphere hr).congr
  filter_upwards [he] with ω hω
  have inside : c + r • (ω : Phys) ∈ ball c R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg pos.le,
      norm_eq_of_mem_sphere ω, mul_one]
    exact hR
  exact hω.trans (indicator_of_mem inside (S.lift F))

variable {S : Lattice} {n : ℕ} {z : Cell} {w : ℝ}
local notation "H" => ColumnSpace S n
local notation "Q" => (oneHoleExteriorGraph S n z w)

private theorem norm_graph_le (v : Q) : ‖v‖ ≤ ∑ o, ‖v.val o‖ := by
  let b := ∑ o, ‖v.val o‖
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  change ‖v.val‖ ≤ b
  apply (sq_le_sq₀ (norm_nonneg _) hb).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    (∑ o, ‖v.val o‖^2) ≤ ∑ o, ‖v.val o‖ * b := by
      refine Finset.sum_le_sum fun o _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j => ‖v.val j‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ o)) (norm_nonneg _)
    _ = b^2 := by rw [← Finset.sum_mul, sq] <;> rfl

private theorem graph_gradient (v : Q) (u : H) (G : Fin n → Fin 3 → H)
    (he : oneHoleExteriorEmbed S n z w v = oneHoleSmoothMask S n z w u)
    (hu : ∀ a σ, sectorMemH1 S (columnSlice u a σ))
    (hg : ∀ i j a σ, columnSlice (G i j) a σ =
      hardySectorGradient S (columnSlice u a σ) i j) (i : Fin n) (j : Fin 3) :
    let D := oneHoleSmoothFirstDerivatives S n z w
    v.val (some (i,j)) =
      columnMult S (D.d i j) u + oneHoleSmoothMask S n z w (G i j) := by
  intro D
  change v.val none = oneHoleSmoothMask S n z w u at he
  apply oneHole_ext_slices
  intro a σ
  rw [← (oneHoleExteriorGraph_slice v a σ).2 i j, he, oneHoleSmoothMask_slice,
    oneHoleSlice_add, columnSlice_columnMult_eq, oneHoleSmoothMask_slice, hg]
  exact (D.mult_H1 _ (hu a σ)).2 i j

theorem sphere_graph (z : Cell) (w : ℝ) (u : Ω → H) (G : Fin n → Fin 3 → Ω → H)
    (hu : Integrable u sphMeasure) (hg : ∀ i j, Integrable (G i j) sphMeasure)
    (hd : ∀ᵐ ω ∂sphMeasure,
      OneHoleFormDomain z w (oneHoleSmoothMask S n z w (u ω)))
    (h₁ : ∀ᵐ ω ∂sphMeasure, ∀ a σ, sectorMemH1 S (columnSlice (u ω) a σ))
    (hG : ∀ᵐ ω ∂sphMeasure, ∀ i j a σ, columnSlice (G i j ω) a σ =
      hardySectorGradient S (columnSlice (u ω) a σ) i j) :
    ∃ V : Ω → oneHoleExteriorGraph S n z w, Integrable V sphMeasure ∧
      ∀ᵐ ω ∂sphMeasure,
        oneHoleExteriorEmbed S n z w (V ω) = oneHoleSmoothMask S n z w (u ω) := by
  let A := ↥(oneHoleExteriorGraph S n z w)
  let I := oneHoleExteriorEmbed S n z w
  let B := oneHoleSmoothMask S n z w
  let _ : SecondCountableTopology A :=
    secondCountable_of_injective_hilbert_map I (oneHoleExteriorEmbed_injective S n z w)
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  have hI : MeasurableEmbedding I := I.continuous.measurableEmbedding
    (oneHoleExteriorEmbed_injective S n z w)
  let V : Ω → A := fun ω => hI.invFun (B (u ω))
  have hv : ∀ᵐ ω ∂sphMeasure, I (V ω) = B (u ω) := by
    filter_upwards [hd] with ω home
    apply hI.leftInverse_invFun.rightInvOn_range
    change B (u ω) ∈ range (oneHoleExteriorEmbed S n z w)
    rw [range_oneHoleExteriorEmbed]
    exact home
  have hb : Integrable (fun ω => B (u ω)) sphMeasure := B.integrable_comp hu
  have meas : AEStronglyMeasurable V sphMeasure :=
    (hI.measurable_invFun.comp_aemeasurable hb.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have coord (o : Option (Fin n × Fin 3)) : Integrable (fun ω => (V ω).val o) sphMeasure := by
    rcases o with _ | ⟨i,j⟩
    · exact hb.congr (hv.mono fun _ eq => eq.symm)
    · let D := oneHoleSmoothFirstDerivatives S n z w
      obtain ⟨P, hp⟩ := column_multiplier S (D.d i j)
      refine ((P.integrable_comp hu).add (B.integrable_comp (hg i j))).congr ?_
      filter_upwards [hv, h₁, hG] with ω he hu₁ eq
      change P (u ω) + B (G i j ω) = (V ω).val (some (i,j))
      rw [hp]
      exact (graph_gradient (V ω) (u ω) (fun i j => G i j ω) he hu₁ eq i j).symm
  refine ⟨V, ?_, hv⟩
  have total : Integrable (fun ω => ∑ o, ‖(V ω).val o‖) sphMeasure :=
    integrable_finsetSum _ fun o _ => (coord o).norm
  exact total.mono' meas (ae_of_all _ fun ω => norm_graph_le (V ω))

end ThermalCrystals.Ground.AnnularResidual
