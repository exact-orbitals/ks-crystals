import ThermalCrystals.Ground.GDSelectedRows
import ThermalCrystals.Ground.GDNuclearOffCentre
import ThermalCrystals.Ground.OneHoleNuclearCubic

/-! # The selected Fourier input from the unshifted physical row

The only two physical
inputs are the existing slim jet and the uniform residual. The smear
is fixed once with radius at most a/8. The observation point for the
signed field is a translation in the original chart centred at c.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary TaggedHessian RadialCountGate GateKinetic Transport FieldWeightedJets OneHoleField

theorem oneHoleNuclear_gd_cubic
    (hJet : oneHole_trace_jet_statement) (hRes : oneHole_uniform_trace_residual_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hρ : 2*r₀ ≤ ρ_c) (hole : 2*r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ)
    {a : ℝ} (ha : 0 < a) (wide : 2*r₀ ≤ a/2) :
    ∃ (A : ℝ) (L : ℕ), 0 ≤ A ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (hn : spectators M l = (spectators M l - 1) + 1)
        (α : Fin (2*k+1)) (p : (_ : M.Site) × (Fin 3 → ℤ)),
        let S := Λ.supercell l hl
        let y := crystalNucleus M p
        let z := oneHoleMaskedTrace E c Z δ k α
        greenProjection S c ≠ greenProjection S y →
        ∀ j : ℕ,
          let χ := (physicalCountProfile S y (mul_pos two_pos ha)).val
          let f := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ 0 j z)
          ∀ I : Finset (Fin 3 → ℤ),
            S.vol * (∑ i ∈ I, (S.kin 0 i)^2 * ‖f i‖^2) ≤ A * weightedShellCap j^3 := by
  obtain ⟨η,δs,ρ,_,_,hη,hs,sep,h2ρ,_,_,_,hρa,_,_,_⟩ :=
    oneHole_ground_patch_energy_first_moment M hδ (by positivity : 0 < a/8)
  obtain ⟨F,Lf,_,field⟩ := cfinalGD_field_on_prescribed_patch
    hJet M c hc hδ k η hη hs sep h2ρ (2*a)
  have hfld : oneHole_restored_field_small_smear_statement :=
    oneHole_restored_field_of_even_patch hJet
  have h2 : oneHole_lifted_regularity_and_residual_statement :=
    oneHole_lifted_regularity_and_residual_of_slim_jet_and_physical_estimates
      hJet hRes (cfinalGD_traceField_of_smallSmear hfld)
  obtain ⟨M₀,R₀,Lm,_,data,cnt⟩ := cfinalGD_patchData_of_oneHole h2 M c ρ_c Z δ hc hδ k
  obtain ⟨C,_,count⟩ := cnt (2*(a/2)) (by positivity)
  obtain ⟨B,G,Lr,_,_,rows⟩ := oneHoleNuclear_gd_selected_rows
    hJet hRes M c ρ_c Z δ r₀ hc hδ hr₀ hole k (mul_pos two_pos ha) (by linarith)
  obtain ⟨A,hA,event⟩ := oneHoleNuclear_cubic_shells M c ρ_c Z δ r₀ hc hδ hr₀ hρ hole k
    ha wide hη (by linarith) M₀ (R₀^2) B G F (C 2)
  obtain ⟨Ls,shell⟩ := eventually_atTop.1 event
  refine ⟨A,max (max Lm Lf) (max Lr Ls),hA,?_⟩
  intro l hl large E hn α p S y z hne
  have hm := le_of_max_le_left (le_of_max_le_left large)
  have hf := le_of_max_le_right (le_of_max_le_left large)
  have hr := le_of_max_le_left (le_of_max_le_right large)
  have hS := le_of_max_le_right (le_of_max_le_right large)
  obtain ⟨⟨R,hz,source⟩,mass⟩ := data l hl hm E α
  obtain ⟨fit,_,_,cost⟩ := rows l hl hr E α y (by omega)
  have hc₂ : oneHoleNuclear_count_sum (countWindow S y (a/2)) z ≤ ENNReal.ofReal (C 2) :=
    ENNReal.ofReal_le_ofReal (count l hl hm E α 2 y)
  exact shell l hS hl E hn α p hne R hz mass
    (pow_le_pow_left₀ (norm_nonneg _) source 2) hc₂ (field l hl hf E α (y-c)) fit cost

/-- At a = 4r₀ the gate has radius 8r₀. The selected zero-shift
column, the original bump and the factor √n are unchanged. -/
theorem oneHoleNuclear_gd_selected_fourier
    (hJet : oneHole_trace_jet_statement) (hRes : oneHole_uniform_trace_residual_statement) :
    CFinalGDSelectedFourier := by
  intro Λ M c ρ_c Z δ r₀ hc hδ hr₀ hρ hole k
  have ha : 0 < 4*r₀ := by positivity
  obtain ⟨A,L,hA,price⟩ := oneHoleNuclear_gd_cubic hJet hRes M c ρ_c Z δ r₀
    hc hδ hr₀ hρ hole k ha (by linarith)
  exact oneHoleNuclear_uniform_fourier_of_cubic
    (oneHole_uniform_trace_count_moments_of_slim_jet hJet)
    M c ρ_c Z δ r₀ hc hδ hr₀ k (mul_pos two_pos ha) (by linarith) L hA
    (fun l hl hL E hn α p hne j _ => price l hl hL E hn α p hne j)

end ThermalCrystals.Ground
