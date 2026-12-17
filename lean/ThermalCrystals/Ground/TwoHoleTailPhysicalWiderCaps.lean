import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftPad
import ThermalCrystals.Ground.TwoHoleTailPhysicalWiderRoot

/-! Both payments from the same attained next-pad section family. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
  (G : AngularChartDomain F Q H n) (J : G.Mask)
  (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ i, ‖G.dy i f‖ ^ 2)
  (J₂ : F →L[ℂ] F) (u : Lp F 2 μ) (χ ψ : ℝ → ℝ)
  (hψ : MemLp (fun x : Phys => ψ ‖x‖) ⊤ μ) {Bd : ℝ} (hBd : 0 ≤ Bd)
  (dom : ∀ r f, ‖χ r • J₂ f‖ ^ 2 ≤ Bd * ‖ψ r • J.full f‖ ^ 2)
  {k : ℕ} {a δ E : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hE : 0 ≤ E)

include norming hψ hBd dom ha hδ hE in
theorem physical_wider_drift_cap {α : ℝ} (embed : ‖G.embed‖ ^ 2 ≤ α)
    (nest : ∀ r, |χ r| ≤ ψ r) (root : PhysicalRootSection G J ψ u k a δ E) :
    driftMass J₂ (J.value.comp G.kinetic) χ a δ k u ≤ (Bd + α) * E := by
  obtain ⟨D, hu, hJ, hχ, hf, en⟩ := root
  have ne : (secEnergySet G.fibre k a δ (G.kinetic.compLp u) J.value ψ
      (slotForm J k a δ ψ u)).Nonempty := ⟨D.energy, D, hu, hJ, hχ, hf, rfl⟩
  have le := physical_driftYc_le_wider_secEnergy G J norming J₂ (fun _ => u) [] χ ψ
    hψ nest hBd dom ha hδ ne
  rw [driftYc_nil] at le
  exact le.trans ((mul_le_mul_of_nonneg_left ((secEnergy_le D hu hJ hχ hf).trans en)
    (add_nonneg hBd (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl embed) hE))

include norming hψ hBd dom ha hδ hE in
theorem physical_wider_kernel_cap {ε : ℝ} (he : ε < 1/4) (hm : Measurable χ)
    (hχ : MemLp (fun x : Phys => χ ‖x‖) ⊤ μ) {m₀ : ℕ} (hk : k ≤ m₀+2)
    (root : PhysicalRootSection G J ψ u k a δ E)
    (lower : ∀ d : Fin k, PhysicalRootSection G J ψ u d (angularExponent d ε) δ E) :
    yMass J₂ χ a δ ε k u ≤ Bd * (((m₀ : ℝ) + 3) * E) := by
  obtain ⟨D, hu, hJ, hcut, hf, en⟩ := root
  unfold PhysicalRootSection at lower
  choose L lu lJ lcut lf len using lower
  have le := physical_yMass_le_wider_sections G J norming J₂ u χ ψ hm hχ hψ hBd dom
    ha hδ he D hu hJ hcut (by rw [hcut]; exact hf) L lu lJ lcut
    (fun d => by rw [lcut d]; exact lf d)
  apply le.trans
  apply mul_le_mul_of_nonneg_left _ hBd
  have sl : ∑ d : Fin k, (L d).energy ≤ (k:ℝ) * E := by
    calc
      _ ≤ ∑ _d : Fin k, E := Finset.sum_le_sum fun d _ => len d
      _ = _ := by simp
  have cast : (k:ℝ) ≤ (m₀:ℝ) + 2 := by exact_mod_cast hk
  calc
    _ ≤ E + (k:ℝ) * E := add_le_add en sl
    _ = ((k:ℝ) + 1) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hE

/-- The derivative of the mask is charged in the coefficient of the
drift estimate. Its mass has no lower modes. The kernel uses the lower
modes and the column selected by each actual source. -/
theorem physical_wider_source_caps (G : AngularChartDomain F Q H n)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (col : List ConormalGenerator → Lp F 2 μ)
    {j₀ m₀ N : ℕ} {ε δ E Bd α : ℝ} (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ)
    (hE : 0 ≤ E) (hBd : 0 ≤ Bd) (embed : ‖G.embed‖ ^ 2 ≤ α)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ i, ‖G.dy i f‖ ^ 2)
    (J₂ : ℕ → F →L[ℂ] F) (hm : ∀ j, Measurable (χ j))
    (hχ : ∀ j, MemLp (fun x : Phys => χ j ‖x‖) ⊤ μ)
    (nest : ∀ j r, |χ j r| ≤ χ (j+1) r)
    (dom : ∀ j ≤ 2*N+2, ∀ r f, ‖χ j r • J₂ j f‖ ^ 2 ≤
      Bd * ‖χ (j+1) r • (J (j+1)).full f‖ ^ 2)
    (root : PhysicalWiderRoot G J χ col j₀ m₀ N ε δ E) :
    ∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage),
      w.length ≤ j₀ → st.slot ≤ m₀+2 →
      (∀ s ∈ ySources w, yMass (J₂ j) (χ j) (st.lemA ε) δ ε st.lemK (col s.column) ≤
        Bd * (((m₀ : ℝ) + 3) * E)) ∧
      driftMass (J₂ j) ((J (j+1)).value.comp G.kinetic) (χ j) (st.lemA ε) δ st.lemK (col w) ≤
        (Bd + α) * E := by
  intro j hj w st hw hst
  have ha := (stage_hyps st hε he).1
  constructor
  · intro s hs
    have hc := (ySources_length w s hs).trans hw
    exact physical_wider_kernel_cap G (J (j+1)) norming (J₂ j) (col s.column)
      (χ j) (χ (j+1)) (hχ _) hBd (dom j hj) ha hδ hE he (hm j) (hχ j)
      ((lemK_le_slot st).trans hst) (root j hj s.column st hc hst)
      (fun d => root j hj s.column (.weighted d) hc ((lower_slot_lt (st := st) d.isLt).le.trans hst))
  · exact physical_wider_drift_cap G (J (j+1)) norming (J₂ j) (col w)
      (χ j) (χ (j+1)) (hχ _) hBd (dom j hj) ha hδ hE embed (nest j) (root j hj w st hw hst)

end ThermalCrystals.Ground.ColumnEngine
