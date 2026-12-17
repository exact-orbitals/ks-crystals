import ThermalCrystals.Ground.G2TopLogProjection
import ThermalCrystals.Ground.G2TopShellSelector

/-! # From the joint log shell to a single receiver-valued tower -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- The exceptional set may concern an L² representative, with no
measurability assumption on the predicate. Use one good angular fibre
in the polar product. -/
theorem g2_top_ae_radius (k : ℕ) {P : ℝ → Prop}
    (h : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), P ‖X‖) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), P r := by
  let E := PartialWaveSpace k
  have hZ : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton _).compl
  have h₁ : ∀ᵐ (z : ({0}ᶜ : Set E)) ∂(Measure.comap ((↑) : ({0}ᶜ : Set E) → E) volume),
      P ‖(z : E)‖ := by
    have h' : ∀ᵐ x ∂(Measure.map ((↑) : ({0}ᶜ : Set E) → E)
        (Measure.comap ((↑) : ({0}ᶜ : Set E) → E) volume)), P ‖x‖ := by
      rw [map_comap_subtype_coe hZ]
      exact ae_restrict_of_ae h
    exact (MeasurableEmbedding.subtype_coe hZ).ae_map_iff.1 h'
  let e := homeomorphUnitSphereProd E
  let σ := (volume : Measure E).toSphere
  let d := 2*k+2
  have mp : MeasurePreserving e (Measure.comap ((↑) : ({0}ᶜ : Set E) → E) volume)
      (σ.prod (Measure.volumeIoiPow d)) := by
    simpa [finrank_euclideanSpace, E, PartialWaveSpace, d, e, σ] using
      (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have h₂ : ∀ᵐ p : sphere (0:E) 1 × Ioi (0:ℝ) ∂(σ.prod (Measure.volumeIoiPow d)),
      P (p.2 : ℝ) := by
    rw [← mp.map_eq, e.measurableEmbedding.ae_map_iff]
    simpa only [e, homeomorphUnitSphereProd_apply_snd_coe] using h₁
  have : (ae σ).NeBot := ae_neBot.2 (Measure.toSphere_ne_zero _)
  obtain ⟨_,hv⟩ := (Measure.ae_ae_of_ae_prod h₂).exists
  have hm : Measurable (fun r : Ioi (0:ℝ) => ENNReal.ofReal ((r : ℝ) ^ d)) := by fun_prop
  rw [Measure.volumeIoiPow, ae_withDensity_iff hm] at hv
  rw [← map_comap_subtype_coe measurableSet_Ioi]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff.2
  filter_upwards [hv] with r hr
  exact hr (by simpa using pow_pos r.2 d)

/-- Receiver-valued rows of the literal normalized log tower. -/
def g2TopLogRows {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ν : Measure Phys) (k : ℕ) (a : Fin (2*k+1)) (κ χ : ℝ)
    (u : ℕ → Phys × Phys → K) (j : ℕ) (q : ℝ) : Lp K 2 ν :=
  g2TopSlice ν (fun y => g1LogLiftTower k a κ (fun _ => 1) χ (fun i x => u i (x,y)) j q)

/-- The mass clause of the normalized shell budget, with the a.e. radial
representative at every order. The input rows and their signs are fixed
once for all shells, including the outermost one. -/
theorem g2_top_radial_rows (k N : ℕ) (κ χ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (a : Fin (2*k+1))
    (Y : Set Phys), MeasurableSet Y → ∀ (u : ℕ → Phys × Phys → K) (B α : ℝ), 0 ≤ B →
    let ν := (volume : Measure Phys).restrict Y
    let v := g2TopLogRows ν k a κ χ u
    (∀ i ≤ N, ∀ t : ℝ, 0 < t → t ≤ R/2 →
      let A := g1RungTwoAnnulus t ×ˢ Y
      MemLp (u i) 2 (volume.restrict A) ∧
        t ^ (-(3:ℝ)) * (∫ z in A, ‖u i z‖ ^ 2) ≤ (B * t ^ ((k:ℝ) + α)) ^ 2) →
    ∀ j ≤ N,
      (∀ t : ℝ, 0 < t → t ≤ R/2 →
        let S : Set (PartialWaveSpace k) := g1ClosedShell t
        MemLp (fun X : PartialWaveSpace k => v j (Real.log ‖X‖)) 2 (volume.restrict S) ∧
        t ^ (-(2*(k:ℝ)+3)) * (∫ X in S, ‖v j (Real.log ‖X‖)‖ ^ 2) ≤ (D * B * t ^ α) ^ 2) ∧
      (∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), r < R → ∀ᵐ y ∂ν,
        v j (Real.log r) y =
          g1LogLiftTower k a κ (fun _ => 1) χ (fun i x => u i (x,y)) j (Real.log r)) := by
  choose C hC hc using fun j => g2_top_joint_log_cost k j κ χ hR
  let D := ∑ j ∈ Finset.range (N+1), C j
  refine ⟨D, Finset.sum_nonneg fun j _ => hC j, ?_⟩
  intro K _ _ _ _ a Y hY u B α hB ν v hu j hj
  have hD : C j ≤ D :=
    Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let F (z : PartialWaveSpace k × Phys) :=
    g1LogLiftTower k a κ (fun _ => 1) χ (fun i x => u i (x,z.2)) j (Real.log ‖z.1‖)
  have mass (t : ℝ) (ht : 0 < t) (htR : t ≤ R/2) :
      let μ := (volume : Measure (PartialWaveSpace k)).restrict (g1ClosedShell t)
      MemLp F 2 (μ.prod ν) ∧
      t ^ (-(2*(k:ℝ)+3)) * (∫ z, ‖F z‖ ^ 2 ∂μ.prod ν) ≤ (C j * B * t ^ α) ^ 2 := by
    have h := hc j K a Y hY u t B α ht htR hB
      (fun i hi => hu i (hi.trans hj) t ht htR)
    change MemLp F 2 (volume.restrict (g1ClosedShell t ×ˢ Y)) ∧
      t ^ (-(2*(k:ℝ)+3)) * (∫ z in g1ClosedShell t ×ˢ Y, ‖F z‖ ^ 2) ≤
        (C j * B * t ^ α) ^ 2 at h
    rw [Measure.volume_eq_prod (PartialWaveSpace k) Phys, ← Measure.prod_restrict] at h
    exact h
  constructor
  · intro t ht htR S
    obtain ⟨hm,hb⟩ := mass t ht htR
    obtain ⟨hv,he,_⟩ := g2_top_slice_mass hm
    refine ⟨hv, ?_⟩
    change t ^ (-(2*(k:ℝ)+3)) * (∫ X in S, ‖g2TopSlice ν (fun y => F (X,y))‖ ^ 2) ≤ _
    rw [he]
    refine hb.trans (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (hC j) hB) (Real.rpow_nonneg ht.le _)) ?_ 2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hB) (Real.rpow_nonneg ht.le _)
  · let P (r : ℝ) := ∀ᵐ y ∂ν, v j (Real.log r) y =
        g1LogLiftTower k a κ (fun _ => 1) χ (fun i x => u i (x,y)) j (Real.log r)
    have he (m : ℕ) : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0),
        r ∈ Icc (dyadicShellRadius (R/2) m / 2) (2 * dyadicShellRadius (R/2) m) → P r := by
      let t := dyadicShellRadius (R/2) m
      have ht : 0 < t := dyadicShellRadius_pos (half_pos hR) m
      have htR : t ≤ R/2 := by
        change R/2 * (1/2 : ℝ)^m ≤ R/2
        exact mul_le_of_le_one_right (half_pos hR).le (pow_le_one₀ (by norm_num) (by norm_num))
      have hS : MeasurableSet (g1ClosedShell t : Set (PartialWaveSpace k)) :=
        measurableSet_Icc.preimage measurable_norm
      exact g2_top_ae_radius k (P := fun r => r ∈ Icc (t/2) (2*t) → P r)
        ((ae_restrict_iff' hS).1 (g2_top_slice_mass (mass t ht htR).1).2.2)
    filter_upwards [ae_all_iff.mpr he, ae_restrict_mem measurableSet_Ioi] with r hr hr0 hrR
    obtain ⟨m,_,_,hlo,hhi,_⟩ := g2_top_shell_selector hr0 hrR
    exact hr m ⟨hlo.le,hhi.le⟩

end ThermalCrystals.Ground
