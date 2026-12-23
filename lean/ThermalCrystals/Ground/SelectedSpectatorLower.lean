module

public import ThermalCrystals.Ground.SpectatorFormLowerBound
public import ThermalCrystals.Ground.SelectedSpectatorForm
public import ThermalCrystals.Ground.OrbitalNearHole
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.L2Norm

/-! # The kinetic energy of one selected spectator

A vector of the spectators vanishes when a spectator enters a fixed ball about the centre.
One spectator is selected and confined to a patch, and the vector is antisymmetric in the
others. The kinetic energy of the selected spectator is at most the energy of the vector
above the ground energy, plus its nuclear attraction and a local count.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground

open Interacting Spectator Transport LocalEnergy FieldWeightedJets

variable {Λ : Lattice}

/-- A projected ball about a point of another projected ball lies in the enlarged ball. -/
theorem torusBall_subset_of_mem (S : Lattice) {y y₀ : Phys} {ρ R : ℝ}
    (h : reducePosition S y ∈ torusBall S y₀ ρ) :
    torusBall S y R ⊆ torusBall S y₀ (R + ρ) := by
  obtain ⟨z, hz, e⟩ := h
  intro θ hθ
  have e' : toCell (toCoord S y) = toCell (toCoord S z) := e.symm
  rw [mem_radialCoreBall_iff_sub, e', ← mem_radialCoreBall_iff_sub] at hθ
  exact torusBall_mono S (by rw [mem_closedBall] at hz; linarith) hθ

/-- A property of almost every physical point holds at a representative of almost every tag. -/
theorem ae_tag_of_ae_phys (S : Lattice) {P : Phys → Prop} (h : ∀ᵐ y : Phys, P y) :
    ∀ᵐ p ∂spaceSpinMeasure S, ∃ y : Phys, reducePosition S y = p.1 ∧ P y := by
  have cell : ∀ᵐ x ∂cellMeasure S, P (chartLift S 0 x) :=
    (measurePreserving_hardyChartPosition S 0).quasiMeasurePreserving.ae (ae_restrict_of_ae h)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae cell] with p hp
  exact ⟨_, lift_hardyChartPosition S 0 p.1, hp⟩

/-- The nuclear potential of one particle maps the kinetic domain into `L²`. -/
theorem memLp_nuclearPotential_mul {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {G : Cell → ℝ}
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) {n : ℕ} (i : Fin n)
    (v : SpaceSpinL2 (Λ.supercell l hl) n) (hv : sectorMemH2 (Λ.supercell l hl) v) :
    MemLp (fun q => (nuclearPotential M l hl G (q i).1 : ℂ) * v q) 2
      (fermionConfigMeasure (Λ.supercell l hl) n) := by
  let _ := M.fintypeSite
  have eq : (fun q => (nuclearPotential M l hl G (q i).1 : ℂ) * v q) =
      fun q => ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        (M.charge s : ℂ) * ((G ((q i).1 - nucleusCell M l hl j s) : ℂ) * v q) := by
    funext q
    unfold nuclearPotential
    push_cast
    simp only [Finset.sum_mul, mul_assoc]
  rw [eq]
  exact memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun s _ =>
    (memLp_green_sub_const_mul hG i _ v hv).const_mul _

private theorem orbitalCell_subset {S : Lattice} {c : Phys} {r : ℝ} {A : Set Phys}
    (hA : A ⊆ ball (0 : Phys) r) {spin : Fin 2} {p : Cell × Fin 2}
    (hp : p ∈ annulusOrbitalCell S (reducePosition S c) spin A) : p.1 ∈ torusBall S c r := by
  obtain ⟨_, v, hvA, hv⟩ := hp
  have hball := hA hvA
  rw [mem_ball_zero_iff] at hball
  refine ⟨c - v, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hball.le
  · change greenProjection S (c - v) = p.1
    rw [greenProjection_sub]
    change reducePosition S c - greenProjection S v = p.1
    rw [hv]
    abel

/-- The square of one plus a local count, as a bounded measurable weight. -/
private theorem countWeight_data {n : ℕ} {B : Set Cell} (hB : MeasurableSet B) {C : ℝ}
    (hC : 0 ≤ C) :
    Measurable (fun q : SectorConfig n => C * (1 + electronCount B q) ^ 2) ∧
      ∀ q : SectorConfig n, |C * (1 + electronCount B q) ^ 2| ≤ C * (1 + n) ^ 2 := by
  refine ⟨(((measurable_electronCount hB).const_add 1).pow_const 2).const_mul C, fun q => ?_⟩
  have h0 := electronCount_nonneg B q
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exact electronCount_le_card B q

/-- The mass is at most the integral of the squared count. -/
theorem norm_sq_le_integral_count {S : Lattice} {n : ℕ} {B : Set Cell} (hB : MeasurableSet B)
    (v : SpaceSpinL2 S n) :
    ‖v‖ ^ 2 ≤ ∫ q, (1 + electronCount B q) ^ 2 * ‖v q‖ ^ 2 ∂fermionConfigMeasure S n := by
  obtain ⟨m, b⟩ := countWeight_data (n := n) hB zero_le_one
  simp only [one_mul] at m b
  have iv := integrable_norm_sq_Lp v
  rw [← integral_norm_sq_Lp v]
  refine integral_mono iv (iv.bdd_mul m.aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_eq_abs]; exact b q)) fun q => ?_
  have h0 := electronCount_nonneg B q
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))

/-- The inserted orbital raises a local count by at most one. -/
private theorem inserted_count_le {S : Lattice} {n : ℕ} {B : Set Cell} (hB : MeasurableSet B)
    {C : ℝ} (hC : 0 ≤ C) {f : OneMode S} (hf : ‖f‖ = 1) (v : SpaceSpinL2 S n)
    (Y : SpaceSpinL2 S (n + 1)) (hY : Y =ᵐ[fermionConfigMeasure S (n + 1)]
      fun x => ((C * (1 + electronCount B x) ^ 2 : ℝ) : ℂ) * insertMode S n f v x) :
    (inner ℂ (insertMode S n f v) Y).re ≤
      4 * C * ∫ q, (1 + electronCount B q) ^ 2 * ‖v q‖ ^ 2 ∂fermionConfigMeasure S n := by
  obtain ⟨m, b⟩ := countWeight_data (n := n) hB (show 0 ≤ 4 * C by positivity)
  let Z := weightMul S _ m _ b v
  have hZ := weightMul_ae S _ m _ b v
  have tail : QuasiMeasurePreserving (fun x : SectorConfig (n + 1) => x ∘ Fin.succ)
      (fermionConfigMeasure S (n + 1)) (fermionConfigMeasure S n) :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  have hI : insertMode S n f Z =ᵐ[fermionConfigMeasure S (n + 1)]
      fun x => ((4 * C * (1 + electronCount B (x ∘ Fin.succ)) ^ 2 : ℝ) : ℂ) *
        insertMode S n f v x := by
    filter_upwards [insertMode_ae S f Z, insertMode_ae S f v, tail.ae hZ] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    ring
  obtain ⟨i₁, e₁⟩ := re_inner_potential _ Y hY
  obtain ⟨i₂, e₂⟩ := re_inner_potential _ _ hI
  rw [re_inner_insertMode_self hf, (re_inner_potential v Z hZ).2] at e₂
  have e₃ : ∫ q, 4 * C * (1 + electronCount B q) ^ 2 * ‖v q‖ ^ 2 ∂fermionConfigMeasure S n =
      4 * C * ∫ q, (1 + electronCount B q) ^ 2 * ‖v q‖ ^ 2 ∂fermionConfigMeasure S n := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun q => by ring)
  rw [e₁, ← e₃, e₂]
  refine integral_mono i₁ i₂ fun x => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have split : electronCount B x ≤ 1 + electronCount B (x ∘ Fin.succ) := by
    rw [electronCount_eq_sum, electronCount_eq_sum, Fin.sum_univ_succ]
    exact add_le_add (indicator_le_self' (fun _ _ => zero_le_one) _) le_rfl
  have h0 := electronCount_nonneg B x
  have h1 := electronCount_nonneg B (x ∘ Fin.succ)
  calc C * (1 + electronCount B x) ^ 2
      ≤ C * (2 * (1 + electronCount B (x ∘ Fin.succ))) ^ 2 := by gcongr; linarith
    _ = 4 * C * (1 + electronCount B (x ∘ Fin.succ)) ^ 2 := by ring

private theorem integral_weights {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b g : α → ℝ}
    {k : ℝ} (h : Integrable (fun q => (a q + b q + k) * g q) μ)
    (hb : Integrable (fun q => b q * g q) μ) (hg : Integrable g μ) :
    ∫ q, (a q + b q + k) * g q ∂μ =
      (∫ q, a q * g q ∂μ) + (∫ q, b q * g q ∂μ) + k * ∫ q, g q ∂μ := by
  have hk : Integrable (fun q => k * g q) μ := hg.const_mul k
  have hbk : Integrable (fun q => b q * g q + k * g q) μ := hb.add hk
  have ha : ∫ q, a q * g q ∂μ = ∫ q, ((a q + b q + k) * g q - (b q * g q + k * g q)) ∂μ :=
    integral_congr_ae (ae_of_all _ fun q => by ring)
  rw [ha, integral_sub h hbk, integral_add hb hk, integral_const_mul]
  ring

/-- The form with the selected particle held at one point, plus the count term and the nuclear
attraction of that particle, is nonnegative. -/
private theorem held_form_nonneg {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) {C R ρ : ℝ} (hC : 0 ≤ C) {y y₀ : Phys} {p : Cell × Fin 2}
    (hy : reducePosition (Λ.supercell l hl) y = p.1)
    (near : p.1 ∈ torusBall (Λ.supercell l hl) y₀ ρ)
    (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hw : sectorMemH2 (Λ.supercell l hl) w)
    (low : -C * ∫ q, (1 + electronCount (torusBall (Λ.supercell l hl) y R) q) ^ 2 * ‖w q‖ ^ 2
          ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l) ≤
        (inner ℂ w (sectorKinOp (Λ.supercell l hl) w hw)).re +
          (∫ q, coulomb M l hl E.cell.green
              (tagJoin (particles_succ M hl) ((greenProjection (Λ.supercell l hl) y, 0), q)) *
                ‖w q‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) -
          E.groundEnergy * ‖w‖ ^ 2 +
          nuclearPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) * ‖w‖ ^ 2)
    (int : Integrable (fun q =>
      (coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) (p, q)) +
        C * (1 + electronCount (torusBall (Λ.supercell l hl) y₀ (R + ρ))
          (tagJoin (rfl : spectators M l + 1 = spectators M l + 1) (p, q))) ^ 2 +
        (nuclearPotential M l hl E.cell.green p.1 - E.groundEnergy)) * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))) :
    0 ≤ (inner ℂ w (sectorKinOp (Λ.supercell l hl) w hw)).re +
      ∫ q, (coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) (p, q)) +
        C * (1 + electronCount (torusBall (Λ.supercell l hl) y₀ (R + ρ))
          (tagJoin (rfl : spectators M l + 1 = spectators M l + 1) (p, q))) ^ 2 +
        (nuclearPotential M l hl E.cell.green p.1 - E.groundEnergy)) * ‖w q‖ ^ 2
        ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l) := by
  let S := Λ.supercell l hl
  let n := spectators M l
  let B := torusBall S y₀ (R + ρ)
  have hB : MeasurableSet B := measurableSet_radialCoreBall S _ _
  have proj : greenProjection S y = p.1 := hy
  rw [proj] at low
  have spin (q : SectorConfig n) : coulomb M l hl E.cell.green
      (tagJoin (particles_succ M hl) ((p.1, 0), q)) =
      coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) (p, q)) := by
    rw [coulomb_tagJoin_eq_taggedCoulomb, coulomb_tagJoin_eq_taggedCoulomb]
  simp only [spin] at low
  have sub : torusBall S y R ⊆ B :=
    torusBall_subset_of_mem S (by rw [hy]; exact near)
  have count (q : SectorConfig n) : electronCount (torusBall S y R) q ≤
      electronCount B (tagJoin (rfl : n + 1 = n + 1) (p, q)) := by
    rw [electronCount_eq_sum, electronCount_eq_sum, Fin.sum_univ_succ]
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      (le_add_of_nonneg_left (indicator_nonneg (fun _ _ => zero_le_one) _))
    exact indicator_le_indicator_of_subset sub (fun _ => zero_le_one) (q i).1
  have iw := integrable_norm_sq_Lp w
  obtain ⟨m₁, b₁⟩ := countWeight_data (n := n) (measurableSet_radialCoreBall S y R) hC
  obtain ⟨m₂, b₂⟩ := countWeight_data (n := n + 1) hB hC
  have join : Measurable fun q : SectorConfig n => tagJoin (rfl : n + 1 = n + 1) (p, q) :=
    (tagJoin rfl).measurable.comp measurable_prodMk_left
  have i₁ : Integrable (fun q => C * (1 + electronCount (torusBall S y R) q) ^ 2 * ‖w q‖ ^ 2)
      (fermionConfigMeasure S n) :=
    iw.bdd_mul m₁.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]; exact b₁ q)
  have i₂ : Integrable (fun q => C * (1 + electronCount B
      (tagJoin (rfl : n + 1 = n + 1) (p, q))) ^ 2 * ‖w q‖ ^ 2) (fermionConfigMeasure S n) :=
    iw.bdd_mul (m₂.comp join).aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]; exact b₂ _)
  have split := integral_weights int i₂ iw
  rw [integral_norm_sq_Lp] at split
  have mono : C * ∫ q, (1 + electronCount (torusBall S y R) q) ^ 2 * ‖w q‖ ^ 2
        ∂fermionConfigMeasure S n ≤
      ∫ q, C * (1 + electronCount B (tagJoin (rfl : n + 1 = n + 1) (p, q))) ^ 2 * ‖w q‖ ^ 2
        ∂fermionConfigMeasure S n := by
    rw [← integral_const_mul]
    have e : (fun q => C * ((1 + electronCount (torusBall S y R) q) ^ 2 * ‖w q‖ ^ 2)) =
        fun q => C * (1 + electronCount (torusBall S y R) q) ^ 2 * ‖w q‖ ^ 2 := by
      funext q; ring
    rw [e]
    refine integral_mono i₁ i₂ fun q => ?_
    have h0 := electronCount_nonneg (torusBall S y R) q
    have h1 := count q
    dsimp only
    gcongr
  rw [split]
  linarith

/-- **Form bound after selecting a spectator.** The bound for a vector whose first spectator
is selected. -/
theorem selected_head_form_lower (M : NeutralMotif Λ) {b ρ : ℝ} (hb : 0 < b) (hρ : 0 ≤ ρ) :
    ∃ C ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (c y₀ : Phys) {m : ℕ} (hm : spectators M l = m + 1),
      let S := Λ.supercell l hl
      let μ := fermionConfigMeasure S (spectators M l)
      ∀ (v : SpaceSpinL2 S (spectators M l)) (hv : sectorMemH2 S v),
        (∀ᵐ p ∂spaceSpinMeasure S, tagSlice S hm v p ∈ FermionSpace S m) →
        (∀ᵐ q ∂μ, electronCount (torusBall S c b) q ≠ 0 → v q = 0) →
        (∀ᵐ q ∂μ, (q (tagIndex hm)).1 ∉ torusBall S y₀ ρ → v q = 0) →
        (1 / 2 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient S v (tagIndex hm) d‖ ^ 2 ≤
          (inner ℂ v (sectorKinOp S v hv)).re +
            (∫ q, jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q * ‖v q‖ ^ 2 ∂μ) -
            E.groundEnergy * ‖v‖ ^ 2 +
            (∫ q, nuclearPotential M l hl E.cell.green (q (tagIndex hm)).1 * ‖v q‖ ^ 2 ∂μ) +
            C * ∫ q, (1 + electronCount (torusBall S y₀ R) q) ^ 2 * ‖v q‖ ^ 2 ∂μ := by
  classical
  obtain ⟨C₁, hC₁, R₁, hR₁, L₁, low⟩ := spectatorForm_lower M
  obtain ⟨A, ψ, C₂, hC₂, hA, hAb, hψ, hrad, hsupp, hunit, packet⟩ :=
    exists_orbital_near_hole M hb
  obtain ⟨L₂, inj⟩ := exists_supercell_injectivity_gt Λ (b / 32)
  refine ⟨4 * C₁ + C₂, by positivity, R₁ + ρ, by positivity, max L₁ L₂, ?_⟩
  intro l hl large E c y₀ m hm S μ v hv anti hole loc
  let n := spectators M l
  have hN : M.q * l ^ 3 = n + 1 := particles_succ M hl
  let z := reducePosition S c
  let s := tagIndex hm
  let G := E.cell.green
  let V := nuclearPotential M l hl G
  let B := torusBall S y₀ (R₁ + ρ)
  let D := torusBall S y₀ ρ
  have hB : MeasurableSet B := measurableSet_radialCoreBall S _ _
  obtain ⟨f, hf, hfr, hf1, hfC, hKC, hfk⟩ :=
    annulusOrbital_of_profile (show 0 < b / 32 by positivity) hA hAb hψ hrad hsupp hunit S
      (inj l hl ((le_max_right _ _).trans large)) 0 z
  -- The potential of the inserted state with the selected particle in front.
  let W : SectorConfig (n + 1) → ℝ := fun x => D.indicator (fun θ =>
    coulomb M l hl G (x ∘ Fin.cast hN) + C₁ * (1 + electronCount B x) ^ 2 +
      (V θ - E.groundEnergy)) (x 0).1
  have hWjoin (p : Cell × Fin 2) (q : SectorConfig n) : W (tagJoin rfl (p, q)) =
      D.indicator (fun θ => coulomb M l hl G (tagJoin hN (p, q)) +
        C₁ * (1 + electronCount B (tagJoin (rfl : n + 1 = n + 1) (p, q))) ^ 2 +
        (V θ - E.groundEnergy)) p.1 := by
    have e : tagJoin (rfl : n + 1 = n + 1) (p, q) ∘ Fin.cast hN = tagJoin hN (p, q) := by
      funext i
      simp only [Function.comp_apply, tagJoin_apply]
      rfl
    simp only [W, e]
    rfl
  have hWperm (τ : Equiv.Perm (Fin n)) : ∀ᵐ p ∂spaceSpinMeasure S,
      ∀ᵐ q ∂fermionConfigMeasure S n, W (tagJoin rfl (p, q ∘ τ)) = W (tagJoin rfl (p, q)) := by
    have hcount : ∀ᵐ p ∂spaceSpinMeasure S, ∀ᵐ q ∂fermionConfigMeasure S n,
        electronCount B (tagJoin (rfl : n + 1 = n + 1) (p, q ∘ τ)) =
          electronCount B (tagJoin (rfl : n + 1 = n + 1) (p, q)) :=
      ae_tagJoin_perm rfl (fun σ => ae_of_all _ fun x => by
        rw [electronCount_eq_sum, electronCount_eq_sum]
        exact Equiv.sum_comp σ (fun i => B.indicator (fun _ => (1 : ℝ)) (x i).1)) τ
    filter_upwards [ae_tagJoin_perm hN E.coulomb_perm_ae τ, hcount] with p h1 h2
    filter_upwards [h1, h2] with q e1 e2
    rw [hWjoin, hWjoin, e1, e2]
  have hWlow : ∀ᵐ p ∂spaceSpinMeasure S, ∀ w ∈ FermionSpace S n, ∀ hw : sectorMemH2 S w,
      Integrable (fun q => W (tagJoin rfl (p, q)) * ‖w q‖ ^ 2) (fermionConfigMeasure S n) →
      0 ≤ (inner ℂ w (sectorKinOp S w hw)).re +
        ∫ q, W (tagJoin rfl (p, q)) * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n := by
    filter_upwards [ae_tag_of_ae_phys S (low l hl ((le_max_left _ _).trans large) E)]
      with p ⟨y, hy, hlow⟩ w hwF hw int
    simp only [hWjoin] at int ⊢
    by_cases near : p.1 ∈ D
    · simp only [indicator_of_mem near] at int ⊢
      exact held_form_nonneg E hC₁ hy near w hw (hlow w hwF hw) int
    · simp only [indicator_of_notMem near, zero_mul, integral_zero, add_zero]
      rw [← re_sectorKin_eq w hw]
      exact (sectorKin_self_nonneg S w).2
  -- The potential of the inserted state with the orbital in front.
  obtain ⟨hΨ, _⟩ := insertMode_graph S f hf v hv
  let Ψ := insertMode S n f v
  have hY₁ := memLp_coulomb_cast_mul (M := M) (hl := hl) E.cell.green_eq Ψ hΨ
  let Y₁ : SpaceSpinL2 S (n + 1) := hY₁.toLp _
  obtain ⟨m₂, b₂⟩ := countWeight_data (n := n + 1) hB hC₁
  let Y₂ : SpaceSpinL2 S (n + 1) := weightMul S _ m₂ _ b₂ Ψ
  have hV := memLp_nuclearPotential_mul (M := M) (hl := hl) E.cell.green_eq s v hv
  let Z : SpaceSpinL2 S n := hV.toLp _ - (E.groundEnergy : ℂ) • v
  let Y := Y₁ + Y₂ + insertMode S n f Z
  have tail : QuasiMeasurePreserving (fun x : SectorConfig (n + 1) => x ∘ Fin.succ)
      (fermionConfigMeasure S (n + 1)) (fermionConfigMeasure S n) :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  have hZ : ∀ᵐ q ∂fermionConfigMeasure S n, Z q = ((V (q s).1 - E.groundEnergy : ℝ) : ℂ) * v q := by
    filter_upwards [Lp.coeFn_sub (hV.toLp _) ((E.groundEnergy : ℂ) • v), hV.coeFn_toLp,
      Lp.coeFn_smul (E.groundEnergy : ℂ) v] with q h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hY : Y =ᵐ[fermionConfigMeasure S (n + 1)]
      fun x => (W (x ∘ Equiv.swap 0 s.succ) : ℂ) * Ψ x := by
    filter_upwards [Lp.coeFn_add (Y₁ + Y₂) (insertMode S n f Z), Lp.coeFn_add Y₁ Y₂,
      hY₁.coeFn_toLp, weightMul_ae S _ m₂ _ b₂ Ψ, insertMode_ae S f Z, insertMode_ae S f v,
      tail.ae hZ, tail.ae loc, ae_cast_perm hN E.coulomb_perm_ae (Equiv.swap 0 s.succ)]
      with x e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
    have front : (x ∘ Equiv.swap 0 s.succ) 0 = x s.succ := by simp
    have count : electronCount B (x ∘ Equiv.swap 0 s.succ) = electronCount B x := by
      rw [electronCount_eq_sum, electronCount_eq_sum]
      exact Equiv.sum_comp (Equiv.swap 0 s.succ) (fun i => B.indicator (fun _ => (1 : ℝ)) (x i).1)
    have hx : Y x = (coulomb M l hl G (x ∘ Fin.cast hN) : ℂ) * Ψ x +
        ((C₁ * (1 + electronCount B x) ^ 2 : ℝ) : ℂ) * Ψ x +
        ((V (x s.succ).1 - E.groundEnergy : ℝ) : ℂ) * Ψ x := by
      rw [e₀, Pi.add_apply, e₁, Pi.add_apply]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) e₂ e₃) ?_
      rw [e₄, e₆, e₅]
      simp only [Function.comp_apply]
      ring
    rw [hx]
    by_cases near : (x s.succ).1 ∈ D
    · have hW : W (x ∘ Equiv.swap 0 s.succ) = coulomb M l hl G (x ∘ Fin.cast hN) +
          C₁ * (1 + electronCount B x) ^ 2 + (V (x s.succ).1 - E.groundEnergy) := by
        simp only [W]
        rw [front, indicator_of_mem near, count, e₈]
      rw [hW]
      push_cast
      ring
    · have h0 : Ψ x = 0 := by
        rw [e₅, e₇ near, mul_zero]
      rw [h0]
      simp only [mul_zero, add_zero]
  have hole' : ∀ᵐ q ∂fermionConfigMeasure S n,
      (∃ r, q r ∈ annulusOrbitalCell S z 0 A) → v q = 0 := by
    filter_upwards [hole] with q hq ⟨r, hr⟩
    refine hq fun h0 => ?_
    have mem : (q r).1 ∈ torusBall S c b := by
      refine torusBall_mono S (R := b / 32) (by rw [dist_self]; linarith) ?_
      exact orbitalCell_subset hAb hr
    have one := Finset.single_le_sum
      (f := fun j => (torusBall S c b).indicator (fun _ => (1 : ℝ)) (q j).1)
      (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ r)
    rw [← electronCount_eq_sum, h0] at one
    simp only [indicator_of_mem mem] at one
    linarith
  have pos := selected_form_nonneg_of_eq hm hWperm hWlow f hf hf1 hfC hKC v hv anti hole' Y hY
  have split : (inner ℂ Ψ Y).re =
      (inner ℂ Ψ Y₁).re + (inner ℂ Ψ Y₂).re + (inner ℂ v Z).re := by
    rw [← re_inner_insertMode_self hf1 v Z]
    simp only [Y, inner_add_right, Complex.add_re]
    rfl
  have h₁ := packet l hl E.cell.green_eq z hfr hf hfk v hv Y₁ hY₁.coeFn_toLp
  have h₂ := inserted_count_le hB hC₁ hf1 v Y₂ (weightMul_ae S _ m₂ _ b₂ Ψ)
  obtain ⟨i₃, h₃⟩ := re_inner_potential (V := fun q => V (q s).1 - E.groundEnergy) v Z hZ
  have iv := integrable_norm_sq_Lp v
  have h₄ : ∫ q, (V (q s).1 - E.groundEnergy) * ‖v q‖ ^ 2 ∂μ =
      (∫ q, V (q s).1 * ‖v q‖ ^ 2 ∂μ) - E.groundEnergy * ‖v‖ ^ 2 := by
    have := integral_weights (a := fun q => V (q s).1) (b := fun _ => 0) (k := -E.groundEnergy)
      (g := fun q => ‖v q‖ ^ 2) (μ := μ) (by simpa only [add_zero, sub_eq_add_neg] using i₃)
      (by simp) iv
    simp only [add_zero, zero_mul, integral_zero] at this
    rw [integral_norm_sq_Lp] at this
    simp only [sub_eq_add_neg, this]
    ring
  have mass := norm_sq_le_integral_count hB v
  have kin : (inner ℂ v (sectorKinOp S v hv)).re =
      (1 / 2 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient S v s d‖ ^ 2 +
        (inner ℂ v (restKinOp S s v)).re := by
    rw [sectorKinOp_split S s hv, inner_add_right, Complex.add_re, tagGradient_normSq S s hv]
    ring
  have h₅ := mul_le_mul_of_nonneg_left mass hC₂
  rw [kin]
  rw [split, h₃, h₄] at pos
  linarith

end ThermalCrystals.Ground
