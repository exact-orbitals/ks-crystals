import ThermalCrystals.Ground.OneHoleNuclearPhysicalRow
import ThermalCrystals.Ground.OneHoleNuclearShellGrowth
import ThermalCrystals.Ground.TransportHoleLower

/-! # Uniform cubic bound from the original physical rows

Only cell-level outputs of the masked-column estimates are consumed here.
The bank, nuclear charge, window volume and lower shift have their own
uniform producers. The observation point enters after the size threshold.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian GateKinetic RadialCountGate Transport

private theorem many_spectators {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (h : 3 ≤ l) :
    2 ≤ spectators M l := by
  have hq : 1 ≤ M.q := M.q_pos
  have h₃ : 3 ≤ M.q * l^3 := by
    calc
      3 ≤ 1 * (3:ℕ)^3 := by decide
      _ ≤ _ := Nat.mul_le_mul hq (Nat.pow_le_pow_left h 3)
  unfold spectators
  omega

theorem oneHoleNuclear_cubic_shells {Λ : Lattice} (M : NeutralMotif Λ)
    (c : Phys) (ρ_c Z δ r₀ : ℝ) (hc : OneHoleCentre M c ρ_c Z)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hρ : 2*r₀ ≤ ρ_c)
    (hole : 2*r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ)
    {a ρ : ℝ} (ha : 0 < a) (wide : 2*r₀ ≤ a/2)
    {η : NeutralSmear} (hη : GreenSmear ρ η.profile) (small : 8*ρ ≤ a)
    (M₀ R₀ B G F C : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (hn : spectators M l = (spectators M l - 1) + 1)
      (α : Fin (2*k+1)) (p : (_ : M.Site) × (Fin 3 → ℤ)),
      let S := Λ.supercell l hl
      let n := spectators M l
      let y := crystalNucleus M p
      let z := oneHoleMaskedTrace E c Z δ k α
      let hb := mul_pos two_pos ha
      let χ := physicalCountProfile S y hb
      greenProjection S c ≠ greenProjection S y →
      ∀ (R : ColumnSpace S n) (hz : IsOneHoleSpectatorResidual E c z R),
      ‖z‖^2 ≤ M₀ → ‖R‖^2 ≤ R₀ →
      oneHoleNuclear_count_sum (countWindow S y (a/2)) z ≤ ENNReal.ofReal C →
      (∫⁻ X, ENNReal.ofReal (WardShell.fieldEnergy (closedBall (y-c) (2*a))
          (smearChart S E.cell.green η (chargeList M hl X) (toCoord S c)))
        ∂tagConfigLaw S (particles_succ M hl) (cellPoint S c) z) ≤ ENNReal.ofReal F →
      ∀ (fit : ChartFits S (2*r₀)),
      let θ := oneHoleNuclear_original_profile S hr₀ y fit
      (∀ (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)), (∀ s, ‖g s‖ = 1) →
       ∀ (j : ℕ) (I : Finset (Fin 2 × (Fin 3 → ℤ))),
        let u := fun r σ => (⟨columnSlice z r σ,hz.opDomain.fermion r σ⟩ : FermionSpace S n)
        oneHoleNuclear_rows (fun r σ =>
          oneHoleNuclear_hardy_row (show 1 ≤ n by unfold n; omega) hr₀ y (columnSlice z r σ) +
          ENNReal.ofReal (∑ q ∈ I,
            oneHoleNuclear_cut_mode θ g (physicalShell S n χ.val j (u r σ)) q)) ≤ ENNReal.ofReal B ∧
        oneHoleNuclear_rows (fun r σ => ENNReal.ofReal (oneHoleNuclear_replacement_row θ.val g
          (shellGateKineticKet χ j (u r σ) (hz.opDomain.memH2 r σ)) I)) ≤ ENNReal.ofReal G) →
      ∀ j : ℕ,
        let f := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ.val 0 j z)
        ∀ I : Finset (Fin 3 → ℤ),
          S.vol * (∑ i ∈ I, (S.kin 0 i)^2 * ‖f i‖^2) ≤ A * weightedShellCap j^3 := by
  obtain ⟨P,D,hP,hD,pack⟩ := oneHoleNuclear_donors hr₀
  obtain ⟨A₀,Z₀,_,hZ₀,signed⟩ := oneHoleNuclear_signed_slice M ha hr₀ wide hη small
  obtain ⟨V,_,vol⟩ := countWindow_measure_bound Λ ha
  obtain ⟨Q,_,charge⟩ := windowNuclearCharge_bound M (by positivity : 0 < 2*a)
  obtain ⟨L,L₀,lower⟩ := oneHoleLowerAt_physical M c r₀ hr₀
  let W := oneHoleNuclear_field_coefficient a η A₀ Z₀ (2*V) F C
  let H := oneHoleNuclear_hardy_coefficient (2*V) Q
  let A := oneHoleNuclear_graph_coefficient D M₀ B G R₀ L P W H
  have hW : W ≠ ⊤ := oneHoleNuclear_field_coefficient_finite _ _ _ _ _ _ _
  have hH : H ≠ ⊤ := by unfold H oneHoleNuclear_hardy_coefficient; finiteness
  have hA : A ≠ ⊤ := by unfold A oneHoleNuclear_graph_coefficient; finiteness
  refine ⟨A.toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [signed,eventually_windowFit Λ ha,eventually_ge_atTop L₀,
    eventually_ge_atTop (3:ℕ)] with l price hw large three
  intro hl E hn α p S n y z hb χ hne R hz mass source count field fit θ rows j f I
  have hm : 2 ≤ n := many_spectators M three
  have hn' : 1 ≤ n := le_trans (by decide : 1 ≤ (2:ℕ)) hm
  have hrad : 4*a < greenInjectivityRadius S := (hw hl).fit
  have big : 2*(2*a) < greenInjectivityRadius S := by linarith
  have wide' : 2*r₀ ≤ 2*a := by linarith
  let J : ℕ := 8 * 2^j
  have hJ : 0 < J := by unfold J; positivity
  have size : 8 * (2:ℝ)^j ≤ J := by unfold J; push_cast <;> exact le_rfl
  obtain ⟨g,U,hg,unit,meas,supp,inside,dis,dens,donor⟩ :=
    pack S y (by linarith) j
  have sup (t : Fin J) : ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ radialCoreBall S y (2*r₀) → g t x = 0 := by
    filter_upwards [supp t] with x hx
    exact fun off => hx (fun h => off (inside t h))
  have hV : spaceSpinMeasure S (Prod.fst ⁻¹' countWindow S y (a/2)) ≤ ENNReal.ofReal (2*V) := by
    rw [spaceSpin_window, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (vol l hl y)
  have hf := oneHoleNuclear_field_cubic E c y a η A₀ hZ₀ j z hV field count
  have hh := oneHoleNuclear_hardy_cubic M hl y a (weightedShellCap_one_le j) hV (charge l hl y)
  have hK := zero_le_one.trans (weightedShellCap_one_le j)
  have ht : 0 ≤ A.toReal * weightedShellCap j^3 :=
    mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hK 3)
  apply (ENNReal.ofReal_le_ofReal_iff ht).mp
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA]
  refine oneHoleNuclear_physical_row hn hn' y hr₀ fit hb wide' big j I hJ g unit hg z R
    hz.opDomain.fermion hz.opDomain.memH2 (oneHoleNuclear_fibre_source hz)
    (B := B) (G := G) (L := L) (P := P) hD mass source donor
    (fun r σ => oneHoleNuclear_field_row E c y a η A₀ Z₀ j σ (columnSlice z r σ))
    hf hh ?_ ?_
  · intro r σ
    let u : FermionSpace S n := ⟨columnSlice z r σ,hz.opDomain.fermion r σ⟩
    let w : FermionSpace S n := ⟨columnSlice R r σ,oneHoleNuclear_fibre_source hz r σ⟩
    let gate := physicalShell S n χ.val j
    let T := shellGateKineticKet χ j u (hz.opDomain.memH2 r σ)
    let Y := ENNReal.ofReal P * (oneHoleNuclear_field_row E c y a η A₀ Z₀ j σ u.val +
      oneHoleNuclear_hardy_factor M hl y a (weightedShellCap j) *
        oneHoleNuclear_hardy_row hn' hr₀ y u.val)
    exact oneHoleNuclear_grouped θ g hg (gate u) T (gate w) L
      (oneHoleNuclear_fibrePotential E c) I Y
      (oneHoleNuclear_original_probe_cost E c hc hδ hr₀ hρ hole hb wide' big fit
        (lower l hl large E) hm k α hz p hne j hJ size g unit hg U meas supp inside dis r σ)
      (fun s C' test => price hl E c y σ hn' fit j s u (hz.opDomain.memH1 r σ)
        hJ g sup hP dens C' test I)
  · exact fun t => rows (fun _ => g t) (fun _ => unit t) j (Finset.univ ×ˢ I)

end ThermalCrystals.Ground
