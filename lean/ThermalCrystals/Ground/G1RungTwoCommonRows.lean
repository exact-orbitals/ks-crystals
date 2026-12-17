import ThermalCrystals.Ground.G1RungTwoLogNull
import ThermalCrystals.Ground.G1RungTwoPairedWindow
import ThermalCrystals.Ground.DyadicAssemblyShells

/-! # Joint representatives for all paid log rows on a common chart -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground

variable {K : Type} [NormedAddCommGroup K]

/-- The largest closed shell reaches 4R. Smaller shells cover all
positive radii below 2R, including the overlaps of the mesh. -/
private theorem g1_joint_log_row (k : ℕ) {R : ℝ} (hR : 0 < R) (u : ℝ → Phys → K)
    (h : ∀ t : ℝ, 0 < t → t ≤ 2*R →
      AEStronglyMeasurable (fun z : PartialWaveSpace k × Phys => u (Real.log ‖z.1‖) z.2)
        (volume.restrict (g1ClosedShell t ×ˢ univ))) :
    ∃ f : ℝ → Phys → K, StronglyMeasurable (fun z : ℝ × Phys => f z.1 z.2) ∧
      ∀ᵐ z ∂(volume : Measure (ℝ × Phys)), Real.exp z.1 ≤ 4*R → f z.1 z.2 = u z.1 z.2 := by
  let X := PartialWaveSpace k
  let F := fun z : X × Phys => u (Real.log ‖z.1‖) z.2
  let D : Set (X × Phys) := {z | 0 < ‖z.1‖ ∧ ‖z.1‖ ≤ 4*R}
  have hd : MeasurableSet D := by
    change MeasurableSet ({z : X × Phys | (0 : ℝ) < ‖z.1‖} ∩ {z : X × Phys | ‖z.1‖ ≤ 4*R})
    exact (measurableSet_lt measurable_const measurable_fst.norm).inter
      (measurableSet_le measurable_fst.norm measurable_const)
  let S (n : ℕ) : Set (X × Phys) := g1ClosedShell (dyadicShellRadius (2*R) n) ×ˢ univ
  have hs (n : ℕ) : AEStronglyMeasurable F (volume.restrict (S n)) := by
    refine h _ (dyadicShellRadius_pos (by positivity : 0 < 2*R) n) ?_
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have cover : D ⊆ ⋃ n, S n := by
    intro z hz
    change 0 < ‖z.1‖ ∧ ‖z.1‖ ≤ 4*R at hz
    by_cases he : ‖z.1‖ ≤ 2*R
    · obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iUnion_dyadicShell (norm_pos_iff.mp hz.1) he)
      have hlo : dyadicShellRadius (2*R) n / 2 ≤ ‖z.1‖ := by
        rw [← dyadicShellRadius_succ]
        exact hn.1
      have hu : ‖z.1‖ ≤ dyadicShellRadius (2*R) n := hn.2
      exact mem_iUnion.mpr ⟨n,⟨hlo,by linarith only [hu,hz.1]⟩,mem_univ _⟩
    · refine mem_iUnion.mpr ⟨0,?_,mem_univ _⟩
      change dyadicShellRadius (2*R) 0 / 2 ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 2*dyadicShellRadius (2*R) 0
      simp only [dyadicShellRadius,pow_zero,mul_one]
      constructor <;> linarith only [hR,he,hz.2]
  have hm : AEStronglyMeasurable F (volume.restrict D) :=
    (aestronglyMeasurable_iUnion_iff.mpr hs).mono_measure (Measure.restrict_mono_set _ cover)
  let G := hm.mk F
  have he : ∀ᵐ z ∂(volume : Measure (X × Phys)), z ∈ D → F z = G z :=
    (ae_restrict_iff' hd).mp hm.ae_eq_mk
  obtain ⟨v,hv,hray⟩ := g1_log_product_ray k (P := fun z => z ∈ D → F z = G z) he
  let f := fun (s : ℝ) (y : Phys) => G (Real.exp s • v,y)
  have hf : StronglyMeasurable (fun z : ℝ × Phys => f z.1 z.2) :=
    hm.stronglyMeasurable_mk.comp_measurable (((Real.measurable_exp.comp measurable_fst).smul
      (measurable_const : Measurable (fun _ : ℝ × Phys => v))).prodMk measurable_snd)
  refine ⟨f,hf,?_⟩
  filter_upwards [hray] with z hz htop
  have hn : ‖Real.exp z.1 • v‖ = Real.exp z.1 := by
    rw [norm_smul,hv,mul_one,Real.norm_of_nonneg (Real.exp_pos _).le]
  have hz' : (Real.exp z.1 • v,z.2) ∈ D := by
    change 0 < ‖Real.exp z.1 • v‖ ∧ ‖Real.exp z.1 • v‖ ≤ 4*R
    rw [hn]
    exact ⟨Real.exp_pos _,htop⟩
  simpa only [F,f,hn,Real.log_exp] using (hz hz').symm

/-- Simultaneous equality in both product spaces. The same null sets
work for all orders and all half-log windows. The original signed
representatives and their two costs are retained shell by shell. -/
theorem g1_rungTwo_common_rows (k : ℕ) {R ε₀ : ℝ} (hR : 0 < R)
    (A B : ℕ → List (Fin 3) → ℝ) (U : ℕ → List (Fin 3) → ℝ → Phys → K)
    (paid : ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ 2*R →
      G1PairedShell k t ε₀ (A j v) (B j v) (U j v)) :
    ∃ V : ℕ → List (Fin 3) → ℝ → Phys → K,
      (∀ j v, StronglyMeasurable (fun z : ℝ × Phys => V j v z.1 z.2)) ∧
      (∀ᵐ z ∂(volume : Measure (ℝ × Phys)), Real.exp z.1 ≤ 4*R →
        ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 → V j v z.1 z.2 = U j v z.1 z.2) ∧
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), ‖z.1‖ ≤ 4*R →
        ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 →
          V j v (Real.log ‖z.1‖) z.2 = U j v (Real.log ‖z.1‖) z.2) ∧
      (∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ 2*R →
        G1PairedShell k t ε₀ (A j v) (B j v) (V j v)) := by
  classical
  have slot (j : ℕ) (v : List (Fin 3)) :
      ∃ f : ℝ → Phys → K, StronglyMeasurable (fun z : ℝ × Phys => f z.1 z.2) ∧
        ∀ᵐ z ∂(volume : Measure (ℝ × Phys)), Real.exp z.1 ≤ 4*R →
          j ≤ k+1 → v.length ≤ 2 → f z.1 z.2 = U j v z.1 z.2 := by
    by_cases h : j ≤ k+1 ∧ v.length ≤ 2
    · have sm (t : ℝ) (ht : 0 < t) (htR : t ≤ 2*R) :
          AEStronglyMeasurable (fun z : PartialWaveSpace k × Phys => U j v (Real.log ‖z.1‖) z.2)
            (volume.restrict (g1ClosedShell t ×ˢ univ)) := by
        obtain ⟨F,G,hF,hG,_,_,he⟩ := paid j h.1 v h.2 t ht htR
        exact (hF.add hG).aestronglyMeasurable.congr (he.mono fun _ h' => h'.symm)
      obtain ⟨f,hf,he⟩ := g1_joint_log_row k hR (U j v) sm
      exact ⟨f,hf,he.mono fun _ h' ht _ _ => h' ht⟩
    · exact ⟨fun _ _ => 0,stronglyMeasurable_const,.of_forall fun _ _ hj hv => (h ⟨hj,hv⟩).elim⟩
  choose V hm he using slot
  have joint : ∀ᵐ z ∂(volume : Measure (ℝ × Phys)), Real.exp z.1 ≤ 4*R →
      ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 → V j v z.1 z.2 = U j v z.1 z.2 := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (he j)] with z hz ht j hj v hv
    exact hz j v ht hj hv
  have lift : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), ‖z.1‖ ≤ 4*R →
      ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 →
        V j v (Real.log ‖z.1‖) z.2 = U j v (Real.log ‖z.1‖) z.2 := by
    have pos : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), 0 < ‖z.1‖ := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae
        (((volume : Measure (PartialWaveSpace k)).ae_ne 0).mono fun _ hx => norm_pos_iff.mpr hx)
    filter_upwards [g1_ae_joint_log_norm k joint,pos] with z hz hp htop
    exact hz ((Real.exp_log hp).le.trans htop)
  refine ⟨V,hm,joint,lift,?_⟩
  intro j hj v hv t ht htR
  obtain ⟨F,G,hF,hG,hA,hB,heq⟩ := paid j hj v hv t ht htR
  refine ⟨F,G,hF,hG,hA,hB,?_⟩
  have hs : MeasurableSet (g1ClosedShell t : Set (PartialWaveSpace k)) :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  filter_upwards [heq,ae_restrict_of_ae lift,ae_restrict_mem (hs.prod MeasurableSet.univ)]
    with z hz hz' hd
  exact (hz' (hd.1.2.trans (by linarith only [htR])) j hj v hv).trans hz

end ThermalCrystals.Ground
