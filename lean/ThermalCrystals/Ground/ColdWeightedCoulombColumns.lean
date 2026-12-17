import ThermalCrystals.Ground.ColdWeightedCoulombBank
import ThermalCrystals.Ground.ColdCoulombKernel
import ThermalCrystals.WeightedShellCoulombColumns

/-! # Fourier columns for the signed Coulomb replacement on the shrinking ground-state banks -/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary WardShell TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

section Kernel
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => (M.q*l^3 : ℕ)
open private selectedCoulomb_memLp from ThermalCrystals.Ground.ColdCoulombKernel

/-- The labelled tensor multiplier applies to every continuous receiver cutoff and every H²
source. In particular it constructs the individual cube kernels even at zero-weight levels. -/
theorem GroundCell.relocKernel_memLp (Γ : GroundCell M l hl)
    (g : Lp ℂ 2 (spaceSpinMeasure S)) (hg : sectorMemH2 S (oneElectron S g))
    (θ : C(Cell, ℝ)) (u : FermionSpace S N) (hu : sectorMemH2 S u.val) :
    MemLp (relocKernel S (particles_pos M hl) (coulomb M l hl Γ.cell.green) g θ u) 2
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) := by
  classical
  let hN := particles_pos M hl
  let i₀ : Fin N := ⟨0, hN⟩
  let μ := (fermionConfigMeasure S N).prod (spaceSpinMeasure S)
  let v := insertMode S N g u.val
  have hv : sectorMemH2 S v := (insertMode_graph S g hg u.val hu).choose
  let G := Γ.cell.green_eq.1.aestronglyMeasurable.mk Γ.cell.green
  have hG : Γ.cell.green =ᵐ[μcell] G := Γ.cell.green_eq.1.aestronglyMeasurable.ae_eq_mk
  have hGm : Measurable G := Γ.cell.green_eq.1.aestronglyMeasurable.measurable_mk
  have hG2 : MemLp G 2 μcell := (periodicGreen_memLp_two Γ.cell.green_eq).ae_eq hG
  let V := coulomb M l hl G
  let e : Fin N → Fin (N+1) := Function.update Fin.succ i₀ 0
  have he : Injective e := by
    intro i k h
    by_cases hi : i = i₀ <;> by_cases hk : k = i₀ <;> simp_all [e, Function.update_of_ne]
    exact (Fin.succ_ne_zero _ h.symm).elim
  let pull (p : SectorConfig N × (Cell × Fin 2)) :=
    tagJoin (show N+1 = N+1 from rfl) ((p.1 i₀), Function.update p.1 i₀ p.2)
  have mp : MeasurePreserving pull μ (fermionConfigMeasure S (N+1)) :=
    (measurePreserving_tagJoin S rfl).comp ((Measure.measurePreserving_swap).comp (measurePreserving_tagSwap S hN))
  have head (p) : pull p 0 = p.1 i₀ := by simp [pull, tagJoin_apply]
  have tail (p) : pull p ∘ Fin.succ = Function.update p.1 i₀ p.2 := by
    funext i
    simp [pull, tagJoin_apply]
  have selected (p) : pull p ∘ e = p.1 := by
    funext i
    by_cases h : i = i₀
    · simp [h, e, head]
    · simp [e, pull, tagJoin_apply, h]
  have d := ((selectedCoulomb_memLp e he hGm hG2 v hv).sub
    (selectedCoulomb_memLp Fin.succ (Fin.succ_injective _) hGm hG2 v hv)).comp_measurePreserving mp
  have cutoff : MemLp (fun p : SectorConfig N × (Cell × Fin 2) => (θ p.2.1 : ℂ)) ⊤ μ :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp (θ.continuous.comp
      (continuous_fst.comp continuous_snd))).aestronglyMeasurable ‖θ‖
      (.of_forall fun p => by simpa using θ.norm_coe_le_norm p.2.1)
  have actual := coulomb_congr_ae M l hl hG
  have ha₁ := (Measure.quasiMeasurePreserving_fst (μ := fermionConfigMeasure S N)
    (ν := spaceSpinMeasure S)).ae_eq_comp actual
  have ha₂ := (quasiMeasurePreserving_update_zero S hN).ae_eq_comp actual
  refine (d.mul cutoff).ae_eq ?_
  filter_upwards [ha₁, ha₂, mp.quasiMeasurePreserving.ae_eq_comp (insertMode_ae S g u.val)] with p h₁ h₂ hprod
  change coulomb M l hl Γ.cell.green p.1 = V p.1 at h₁
  change coulomb M l hl Γ.cell.green (Function.update p.1 i₀ p.2) = V (Function.update p.1 i₀ p.2) at h₂
  change v (pull p) = g (pull p 0) * u.val (pull p ∘ Fin.succ) at hprod
  change (((V (pull p ∘ e) : ℂ) * v (pull p) - (V (pull p ∘ Fin.succ) : ℂ) * v (pull p)) * (θ p.2.1 : ℂ)) =
    ((coulomb M l hl Γ.cell.green p.1 - coulomb M l hl Γ.cell.green (Function.update p.1 i₀ p.2) : ℝ) : ℂ) *
      g (p.1 i₀) * (θ p.2.1 : ℂ) * u.val (Function.update p.1 i₀ p.2)
  rw [h₁,h₂,selected,tail,hprod,head,tail,Complex.ofReal_sub]
  ring

/-- A tagged count is at most the total number of particles. Thus each counted cube mass
is finite for each physical joint L² kernel, including at levels with zero ground weight. -/
theorem GroundCell.cubeCoulombMass_ne_top (Γ : GroundCell M l hl) {y : Phys} {a R h₀ A : ℝ}
    (ha : 0 < a) {m : ℕ} (Q : WeightedShellBanks S y R h₀ A m) (s : Fin 2) (j t : ℕ)
    (c : Index) (k : Fin (8*2^j)) : cubeCoulombMass Γ.cell ha Q s j t c k ≠ ⊤ := by
  let U := countWindow S y (a/2)
  let χ := physicalCountProfile S y ha
  let h := weightedShellSpacing h₀ (weightedShellCap j) m
  let θ := shellCubeCutoff S (toCell (toCoord S y)) h c
  let u := physicalShell S N χ.val j (Γ.cell.fermionKet t)
  let g := (Q.cube j c s).g k
  let K := relocKernel S (particles_pos M hl) (coulomb M l hl Γ.cell.green) g θ u
  let μ := fermionConfigMeasure S N
  let ν := spaceSpinMeasure S
  have hu : sectorMemH2 S u.val :=
    (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) (Γ.cell.fermionKet t) (Γ.cell.graph t)).choose
  have joint : MemLp K 2 (μ.prod ν) := Γ.relocKernel_memLp g ((Q.cube j c s).domain k) θ u hu
  have mass : (∫⁻ p, ‖K p‖ₑ^2 ∂μ.prod ν) < ⊤ := by
    have hi := (memLp_two_iff_integrable_sq_norm joint.aestronglyMeasurable).mp joint
    have h := (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mp hi.hasFiniteIntegral
    simpa only [enorm_sq_eq] using h
  have cap (x : SectorConfig N) : ENNReal.ofReal (max 1 (taggedCount U x)) ≤ ENNReal.ofReal (1+(N:ℝ)) := by
    apply ENNReal.ofReal_le_ofReal
    exact max_le (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by linarith [(taggedCount_le U x).2])
  change (∫⁻ x, ENNReal.ofReal (max 1 (taggedCount U x)) * ∫⁻ r, ‖K (x,r)‖ₑ^2 ∂ν ∂μ) ≠ ⊤
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top mass.ne)
  rw [lintegral_prod _ (joint.aestronglyMeasurable.aemeasurable.eNorm.pow_const 2),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => mul_le_mul' (cap x) le_rfl

end Kernel

open private real_bank_le from ThermalCrystals.WeightedShellCoulombColumns

/-- Fourier columns of the bare Coulomb commutator for all spins and levels. The squared
column sum on any finite set of shells and ground truncation is paid by the localized
kinetic energy, count moment, and unweighted ground field energy. -/
theorem weighted_ground_coulomb_columns (Λ : Lattice) (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ R h₀ A a : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hρa : 2*ρ ≤ a) (ha : 0 < a) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a) (m : ℕ) :
    ∃ b₀ H C : ℝ, 0 < b₀ ∧ 0 ≤ H ∧ 0 ≤ C ∧ ∀ (b : ℝ) (hb : 0 < b), b₀ ≤ b → ∀ᶠ l in atTop,
      ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl) (y : Phys) (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m),
      let S := Λ.supercell l hl
      let N := M.q*l^3
      let k := weightedShellDegree m
      let ζ := (physicalCountProfile S y hb).val
      let χ := (physicalCountProfile S y ha).val
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let θ j c := shellCubeCutoff S (toCell (toCoord S y)) (h j) c
      ∃ X : (j t : ℕ) → Index → Fin (8*2^j) → Fin 2 × (Fin 3 → ℤ) → FermionSpace S N,
        (∀ j t c, c ∈ labels R (h j) → ∀ k e v, inner ℂ v (X j t c k e) =
          replacementKernel S (cutoffPlaneWave S (θ j c) e.1 e.2) ((Q.cube j c e.1).g k)
            (coulomb M l hl Γ.cell.green) v (physicalShell S N χ j (Γ.cell.fermionKet t))) ∧
        (∀ j t c k, Summable (fun e => ‖X j t c k e‖^2)) ∧
        ∀ (F : Finset ℕ) (J : ℕ), (∑ t ∈ Finset.range J, Γ.weight t * ∑ j ∈ F,
          (weightedShellCap j)^m * ∑ c ∈ labels R (h j), (((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, ∑' e, ‖X j t c k e‖^2) ≤
          H+C*((∑ t ∈ Finset.range J, Γ.weight t * (WardPilot.weightedKinetic S ζ ζ k (Γ.cell.ψ t) +
             WardPilot.moment S (countWindow S y b) (2*(k+2)+1) (Γ.cell.ψ t))) +
            (∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 b) (fullSmearChart Γ.cell η x (toCoord S y)))
              ∂Γ.configurationLaw).toReal) := by
  obtain ⟨b₀,H,C,hb₀,hH,hC,work⟩ := weighted_ground_coulomb_bank Λ M η hη hN hρa ha hR hA hh₀ cover m
  refine ⟨b₀,2*H,2*C,hb₀,by positivity,by positivity,?_⟩
  intro b hb bb
  filter_upwards [work b hb bb,eventually_fit Λ (mul_pos two_pos hb)] with l bank fit
  intro hl Γ y Q S N k ζ χ h θ
  let p := Γ.weight
  let G (J : ℕ) := (∑ t ∈ Finset.range J, p t*(WardPilot.weightedKinetic S ζ ζ k (Γ.cell.ψ t) +
    WardPilot.moment S (countWindow S y b) (2*(k+2)+1) (Γ.cell.ψ t))) +
    (∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 b) (fullSmearChart Γ.cell η x (toCoord S y))) ∂Γ.configurationLaw).toReal
  have G0 (J) : 0 ≤ G J := by
    have z0 (x) : 0 ≤ ζ x := profile_nonneg S y hb (fit hl) x
    exact add_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (Γ.weight_nonneg _)
      (add_nonneg (weightedKinetic_nonneg _ _ _ z0 z0 _) (moment_nonneg _ _ _))) ENNReal.toReal_nonneg
  let u (j t) := physicalShell S N χ j (Γ.cell.fermionKet t)
  have build (j t : ℕ) (c : Index) (s : Fin 2) (v : Fin (8*2^j)) :
      ∃ Y : (Fin 3 → ℤ) → FermionSpace S N, Summable (fun q => ‖Y q‖^2) ∧
        (c ∈ labels R (h j) → (∀ q z, inner ℂ z (Y q) =
          replacementKernel S (cutoffPlaneWave S (θ j c) s q) ((Q.cube j c s).g v)
            (coulomb M l hl Γ.cell.green) z (u j t)) ∧
          ENNReal.ofReal (∑' q, ‖Y q‖^2) ≤ (N:ℝ≥0∞)*cubeCoulombMass Γ.cell ha Q s j t c v) := by
    by_cases hc : c ∈ labels R (h j)
    · have fin := Γ.cubeCoulombMass_ne_top ha Q s j t c v
      obtain ⟨Y,rep,sm,bd⟩ := cube_coulomb_columns Γ.cell ha hh₀ cover Q s j t hc v fin
      exact ⟨Y,sm,fun _ => ⟨rep,bd⟩⟩
    · exact ⟨0,by simp,fun hc' => (hc hc').elim⟩
  choose Y sm prop using build
  let X (j t : ℕ) (c : Index) (v : Fin (8*2^j)) (e : Fin 2 × (Fin 3 → ℤ)) := Y j t c e.1 v e.2
  have spins (j t c v) := fin_prod_tsum (fun e => ‖X j t c v e‖^2) (fun _ => sq_nonneg _) (fun s => sm j t c s v)
  refine ⟨X,fun j t c hc v e => (prop j t c e.1 v hc).1 e.2,fun j t c v => (spins j t c v).1,?_⟩
  intro F J
  let value (s : Fin 2) (j t : ℕ) (c : Index) (v : Fin (8*2^j)) := ∑' q, ‖Y j t c s v q‖^2
  let shell (s : Fin 2) (j t : ℕ) := (weightedShellCap j)^m * ∑ c ∈ labels R (h j),
    (((8*2^j:ℕ):ℝ))⁻¹ * ∑ v, value s j t c v
  let total (s : Fin 2) := ∑ t ∈ Finset.range J, p t*∑ j ∈ F, shell s j t
  have v0 (s j t c v) : 0 ≤ value s j t c v := tsum_nonneg fun _ => sq_nonneg _
  have s0 (s j t) : 0 ≤ shell s j t := by
    have pos := zero_le_one.trans (weightedShellCap_one_le j)
    dsimp only [shell]
    exact mul_nonneg (pow_nonneg pos _) (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun v _ => v0 s j t c v))
  have fixed (s) : total s ≤ H+C*G J := by
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hH (mul_nonneg hC (G0 J)))).mp
    refine le_trans ?_ (bank hl Γ y Q s F J)
    dsimp only [total]
    rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (Γ.weight_nonneg _)
      (Finset.sum_nonneg fun j _ => s0 s j t))]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [ENNReal.ofReal_mul (Γ.weight_nonneg _),ENNReal.ofReal_sum_of_nonneg (fun j _ => s0 s j t),Finset.mul_sum _ _ (N:ℝ≥0∞)]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact real_bank_le Γ.cell ha Q s j t (value s j t) (v0 s j t) (fun c hc v => (prop j t c s v hc).2)
  have eq (j t c v) : ∑' e, ‖X j t c v e‖^2 = value 0 j t c v + value 1 j t c v := by
    rw [(spins j t c v).2,Fin.sum_univ_two]
  calc _ = total 0 + total 1 := by
         simp_rw [eq]
         simp only [total,shell,Finset.sum_add_distrib,mul_add,p]
       _ ≤ (H+C*G J)+(H+C*G J) := add_le_add (fixed 0) (fixed 1)
       _ = _ := by change _ = 2*H+2*C*G J; ring


end ThermalCrystals.Ground
