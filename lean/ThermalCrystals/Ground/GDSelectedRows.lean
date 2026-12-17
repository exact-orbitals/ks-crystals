import ThermalCrystals.Ground.GDNuclearKinetic
import ThermalCrystals.Ground.OneHoleNuclearGateCover
import ThermalCrystals.Ground.OneHoleNuclearG1Graph

/-! The only physical
inputs are the slim jet and residual. The larger gate does not enlarge
the hole required by the weighted kinetic theorem.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian GateKinetic RadialCountGate Transport
open private oneHoleNuclear_eventual_packet_injectivity
  from ThermalCrystals.Ground.OneHoleNuclearG1Graph

theorem oneHoleNuclear_gd_selected_rows
    (hJet : oneHole_trace_jet_statement) (hRes : oneHole_uniform_trace_residual_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hole : 2*r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ)
    {b : ℝ} (hb : 0 < b) (wide : 2*r₀ < b) :
    ∃ (A B : ℝ) (L : ℕ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
        (a : Fin (2*k+1)) (y : Phys) (hn : 1 ≤ spectators M l),
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := oneHoleMaskedTrace E c Z δ k a
      let χ := physicalCountProfile S y hb
      ∃ (fit : ChartFits S (2*r₀))
        (hf : ∀ r σ, columnSlice z r σ ∈ FermionSpace S n)
        (hu : ∀ r σ, sectorMemH2 S (columnSlice z r σ)),
      let θ := oneHoleNuclear_original_profile S hr₀ y fit
      ∀ (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)), (∀ s, ‖g s‖ = 1) →
      ∀ (j : ℕ) (I : Finset (Fin 2 × (Fin 3 → ℤ))),
        (∑' r : ℕ, ∑ σ : Fin 2,
          let u : FermionSpace S n := ⟨columnSlice z r σ, hf r σ⟩
          (n : ℝ≥0∞) * (∫⁻ q, oneHoleNuclear_cut_energy S ⟨0,hn⟩ (centredChart S y)
            (fun t => s3aChartBump hr₀ (t-y)) u.val q ∂fermionConfigMeasure S n) +
          ENNReal.ofReal (∑ p ∈ I, oneHoleNuclear_cut_mode θ g (physicalShell S n χ.val j u) p)) ≤
          ENNReal.ofReal A ∧
        (∑' r : ℕ, ∑ σ : Fin 2,
          let u : FermionSpace S n := ⟨columnSlice z r σ, hf r σ⟩
          ENNReal.ofReal (oneHoleNuclear_replacement_row θ.val g
            (shellGateKineticKet χ j u (hu r σ)) I)) ≤ ENNReal.ofReal B := by
  have counts : oneHole_uniform_trace_count_moments_statement :=
    oneHole_uniform_trace_count_moments_of_slim_jet hJet
  obtain ⟨W,Lw,hW,sector⟩ := cfinalGD_nuclear_weighted_sector_bound
    hJet hRes M c ρ_c Z δ r₀ hc hδ hr₀ hole k
  obtain ⟨D,F,Lc,hD,hF,cut⟩ := oneHoleNuclear_cut_ensemble
    hRes counts M c ρ_c Z δ r₀ hc hδ hr₀ k
  obtain ⟨G,H,T,Lg,hG,hH,gate⟩ := oneHoleNuclear_gate_ensemble
    hRes counts M c ρ_c Z δ r₀ hc hδ hr₀ k hb wide.le
  obtain ⟨Li,inj⟩ := oneHoleNuclear_eventual_packet_injectivity Λ (2*b)
  refine ⟨D*(F+W),G*(H+T.card*W),max (max Lc Lg) (max Lw Li),by positivity,by positivity,?_⟩
  intro l hl large E a y hn S n z χ
  have hw := sector l hl (le_of_max_le_left (le_of_max_le_right large)) E a
  have fit := (hw y).1
  have big := inj l hl (le_of_max_le_right (le_of_max_le_right large))
  obtain ⟨_,cutRow⟩ := cut l hl (le_of_max_le_left (le_of_max_le_left large))
    E a y hn fit hb wide big
  obtain ⟨hf,hu,gateRow⟩ := gate l hl (le_of_max_le_right (le_of_max_le_left large))
    E a y hn fit big
  refine ⟨fit,hf,hu,?_⟩
  intro θ g unit j I
  have localBound (x : Phys) : oneHoleNuclear_sectorEnergy S x (2*r₀) z ≤ ENNReal.ofReal W :=
    (hw x).2.2
  constructor
  · rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_add hF hW]
    exact (cutRow g unit j I).trans (mul_le_mul' le_rfl (add_le_add le_rfl (localBound y)))
  · have total : (∑ v ∈ T, oneHoleNuclear_sectorEnergy S (y+v) (2*r₀) z) ≤
        ENNReal.ofReal (T.card*W) := by
      refine (Finset.sum_le_sum (s := T) fun v _ => localBound (y+v)).trans_eq ?_
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_mul hG, ENNReal.ofReal_add hH (by positivity)]
    exact (gateRow g unit j I).trans (mul_le_mul' le_rfl (add_le_add le_rfl total))

end ThermalCrystals.Ground
