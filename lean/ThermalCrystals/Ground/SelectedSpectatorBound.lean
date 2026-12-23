module

public import ThermalCrystals.Ground.TagNuclearAbsorption
public import ThermalCrystals.Ground.SpectatorFormSlice

/-! # The kinetic bound for any selected spectator

Relabelling the spectators moves the selected one to the first place. The kinetic energy,
the local counts and the Coulomb energy of the hole do not change, so the bound for the
first spectator holds for every spectator. The nuclear attraction is absorbed.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground

open Interacting Spectator Transport FieldWeightedJets


variable {Λ : Lattice} {S : Lattice} {n : ℕ}

/-- The kinetic operator commutes with a relabelling. -/
theorem fermionPerm_graph (σ : Equiv.Perm (Fin n)) (u : SpaceSpinL2 S n) (hu : sectorMemH2 S u) :
    ∃ h : sectorMemH2 S (fermionPerm S σ u),
      sectorKinOp S (fermionPerm S σ u) h = fermionPerm S σ (sectorKinOp S u hu) :=
  SmoothMultiplier.graph_of_coeff S _ _ (kinetic_perm_coeff σ u hu)

/-- A relabelling changes variables in an integral against the density. -/
theorem integral_fermionPerm (σ : Equiv.Perm (Fin n)) (u : SpaceSpinL2 S n)
    (F : SectorConfig n → ℝ) :
    ∫ x, F x * ‖fermionPerm S σ u x‖ ^ 2 ∂fermionConfigMeasure S n =
      ∫ x, F (x ∘ σ.symm) * ‖u x‖ ^ 2 ∂fermionConfigMeasure S n := by
  symm
  have mp := perm_preserving S σ
  have emb : MeasurableEmbedding fun x : SectorConfig n => x ∘ σ :=
    (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl _)).measurableEmbedding
  rw [← mp.integral_comp emb fun x => F (x ∘ σ.symm) * ‖u x‖ ^ 2]
  refine integral_congr_ae ?_
  filter_upwards [fermionPerm_apply_ae σ u] with x hx
  rw [hx, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- A vector that is antisymmetric in the particles other than the tag has antisymmetric
slices. -/
theorem ae_tagSlice_mem_fermionSpace_of_fixing {N : ℕ} (hN : N = n + 1) {v : SpaceSpinL2 S N}
    (h : ∀ τ : Equiv.Perm (Fin N), τ (tagIndex hN) = tagIndex hN →
      fermionPerm S τ v = ((Equiv.Perm.sign τ : ℤ) : ℂ) • v) :
    ∀ᵐ p ∂spaceSpinMeasure S, tagSlice S hN v p ∈ FermionSpace S n := by
  subst hN
  have all : ∀ τ : Equiv.Perm (Fin n), ∀ᵐ p ∂spaceSpinMeasure S,
      ∀ᵐ q ∂fermionConfigMeasure S n, v (tagJoin rfl (p, q ∘ τ)) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * v (tagJoin rfl (p, q)) := by
    intro τ
    let τ' : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), τ)
    have sign : Equiv.Perm.sign τ' = Equiv.Perm.sign τ := by
      simp [τ', Equiv.Perm.decomposeFin.symm_sign]
    have perm : ∀ᵐ x ∂fermionConfigMeasure S (n + 1),
        v (x ∘ τ') = ((Equiv.Perm.sign τ' : ℤ) : ℂ) * v x := by
      filter_upwards [fermionPerm_apply_ae τ' v,
        Lp.coeFn_smul ((Equiv.Perm.sign τ' : ℤ) : ℂ) v] with x h₁ h₂
      rw [← h₁, h τ' (by simp [τ', tagIndex]), h₂]
      rfl
    filter_upwards [Measure.ae_ae_of_ae_prod ((measurePreserving_tagJoin S
      (rfl : n + 1 = n + 1)).quasiMeasurePreserving.ae perm)] with p hp
    filter_upwards [hp] with q hq
    rw [tagJoin_comp_perm, hq, sign]
  filter_upwards [ae_all_iff.2 all, ae_tagSlice_eq rfl v] with p hp hs
  refine (mem_fermionSpace _).2 fun τ => ?_
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae τ (tagSlice S rfl v p),
    Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) (tagSlice S rfl v p), hs,
    (perm_preserving S τ).quasiMeasurePreserving.ae_eq_comp hs, hp τ] with q h₁ h₂ h₃ h₄ h₅
  have h₄' : (tagSlice S rfl v p) (q ∘ τ) = v (tagJoin rfl (p, q ∘ τ)) := h₄
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄', h₅]

/-- The Coulomb energy of the spectators does not depend on their order. -/
theorem GroundCell.jetHoleCoulomb_perm_ae {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (z : Cell) (σ : Equiv.Perm (Fin (spectators M l))) :
    ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      jetHoleCoulomb M l hl E.cell.green z (q ∘ σ) = jetHoleCoulomb M l hl E.cell.green z q := by
  let S := Λ.supercell l hl
  let _ := M.fintypeSite
  have ne : spaceSpinMeasure S ≠ 0 := by
    intro h
    have hp : spaceSpinMeasure S (univ ×ˢ univ) = 0 := by rw [h]; rfl
    rw [spaceSpinMeasure, Measure.prod_prod, cellMeasure_univ, mul_eq_zero,
      ENNReal.ofReal_eq_zero] at hp
    exact hp.elim (not_le.2 (vol_pos S)) (by simp)
  have : (ae (spaceSpinMeasure S)).NeBot := ae_neBot.2 ne
  obtain ⟨p, hp⟩ := (ae_tagJoin_perm (particles_succ M hl) E.coulomb_perm_ae σ).exists
  have sum (z : Cell) (q : SectorConfig (spectators M l)) :
      ∑ k, E.cell.green (((q ∘ σ) k).1 - z) = ∑ k, E.cell.green ((q k).1 - z) :=
    Equiv.sum_comp σ fun k => E.cell.green ((q k).1 - z)
  filter_upwards [hp] with q hq
  rw [coulomb_tagJoin_eq_taggedCoulomb, coulomb_tagJoin_eq_taggedCoulomb, taggedCoulomb_split,
    taggedCoulomb_split, sum] at hq
  unfold jetHoleCoulomb
  rw [sum]
  linarith

/-- **Kinetic bound for a selected spectator.** The vector vanishes when a spectator is in
the ball of radius `b` about `c` or when spectator `i` is outside a fixed ball about `y₀`,
and it is antisymmetric in the other spectators. A quarter of the squared gradient of
spectator `i` is at most the energy above the ground energy plus the squared count on a
larger ball about `y₀`. -/
theorem selected_kinetic_le (M : NeutralMotif Λ) {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ C ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (c y₀ : Phys),
      let S := Λ.supercell l hl
      let μ := fermionConfigMeasure S (spectators M l)
      ∀ (i : Fin (spectators M l)) (v : SpaceSpinL2 S (spectators M l)) (hv : sectorMemH2 S v),
        (∀ τ : Equiv.Perm (Fin (spectators M l)), τ i = i →
          fermionPerm S τ v = ((Equiv.Perm.sign τ : ℤ) : ℂ) • v) →
        (∀ᵐ q ∂μ, electronCount (torusBall S c b) q ≠ 0 → v q = 0) →
        (∀ᵐ q ∂μ, (q i).1 ∉ torusBall S y₀ ρ → v q = 0) →
        (1 / 4 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient S v i d‖ ^ 2 ≤
          (inner ℂ v (sectorKinOp S v hv)).re +
            (∫ q, jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q * ‖v q‖ ^ 2 ∂μ) -
            E.groundEnergy * ‖v‖ ^ 2 +
            C * ∫ q, (1 + electronCount (torusBall S y₀ R) q) ^ 2 * ‖v q‖ ^ 2 ∂μ := by
  obtain ⟨C₁, hC₁, R, hR, L₁, head⟩ := selected_head_form_lower M hb hρ.le
  obtain ⟨C₂, hC₂, nuc⟩ := nuclear_attraction_le M hρ
  obtain ⟨L₂, fit⟩ := chartFits_supercell Λ (2 * ρ)
  refine ⟨C₁ + C₂, by positivity, R, hR, max L₁ L₂, ?_⟩
  intro l hl large E c y₀ S μ i v hv anti hole conf
  obtain ⟨m, hm⟩ : ∃ m, spectators M l = m + 1 := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  let s := tagIndex hm
  let σ := Equiv.swap s i
  have hσ : σ i = s := Equiv.swap_apply_right s i
  have hσs : σ s = i := Equiv.swap_apply_left s i
  obtain ⟨hw, kin⟩ := fermionPerm_graph σ v hv
  let w := fermionPerm S σ v
  have move {P : SectorConfig (spectators M l) → Prop} (h : ∀ᵐ q ∂μ, P q → v q = 0) :
      ∀ᵐ q ∂μ, P (q ∘ σ) → w q = 0 := by
    filter_upwards [fermionPerm_apply_ae σ v,
      (perm_preserving S σ).quasiMeasurePreserving.ae h] with q h₁ h₂ hq
    rw [h₁]
    exact h₂ hq
  have count (B : Set Cell) (τ : Equiv.Perm (Fin (spectators M l)))
      (q : SectorConfig (spectators M l)) : electronCount B (q ∘ τ) = electronCount B q := by
    rw [electronCount_eq_sum, electronCount_eq_sum]
    exact Equiv.sum_comp τ fun k => B.indicator (fun _ => (1 : ℝ)) (q k).1
  have antiw : ∀ τ : Equiv.Perm (Fin (spectators M l)), τ s = s →
      fermionPerm S τ w = ((Equiv.Perm.sign τ : ℤ) : ℂ) • w := by
    intro τ hτ
    have e : τ * σ = σ * (σ⁻¹ * τ * σ) := by group
    change fermionPerm S τ (fermionPerm S σ v) = _
    rw [← fermionPerm_mul, e, fermionPerm_mul, anti _ (by
      simp only [Equiv.Perm.mul_apply, hσ, hτ]
      rw [← hσ]
      exact σ.symm_apply_apply i), map_smul]
    simp only [map_mul, Equiv.Perm.sign_inv]
    rw [mul_right_comm, Int.units_mul_self, one_mul]
  have holew : ∀ᵐ q ∂μ, electronCount (torusBall S c b) q ≠ 0 → w q = 0 := by
    filter_upwards [move hole] with q hq h
    exact hq (by rwa [count])
  have confw : ∀ᵐ q ∂μ, (q s).1 ∉ torusBall S y₀ ρ → w q = 0 := by
    filter_upwards [move conf] with q hq h
    exact hq (by rwa [Function.comp_apply, hσ])
  have h₁ : (1 / 2 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient S w s d‖ ^ 2 ≤
      (inner ℂ w (sectorKinOp S w hw)).re +
        (∫ q, jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q * ‖w q‖ ^ 2 ∂μ) -
        E.groundEnergy * ‖w‖ ^ 2 +
        (∫ q, nuclearPotential M l hl E.cell.green (q s).1 * ‖w q‖ ^ 2 ∂μ) +
        C₁ * ∫ q, (1 + electronCount (torusBall S y₀ R) q) ^ 2 * ‖w q‖ ^ 2 ∂μ :=
    head l hl ((le_max_left _ _).trans large) E c y₀ hm w hw
    (ae_tagSlice_mem_fermionSpace_of_fixing hm antiw) holew confw
  have h₂ : ∫ q, nuclearPotential M l hl E.cell.green (q s).1 * ‖w q‖ ^ 2 ∂μ ≤
      (1 / 4 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient S w s d‖ ^ 2 + C₂ * ‖w‖ ^ 2 :=
    nuc l hl (fit l hl ((le_max_right _ _).trans large)) E y₀ s w hw.memH1 confw
  have grad (d : Fin 3) :
      ‖hardySectorGradient S w s d‖ = ‖hardySectorGradient S v i d‖ := by
    rw [← hσ, hardySectorGradient_perm σ v hv.memH1, LinearIsometryEquiv.norm_map]
  have norm : ‖w‖ = ‖v‖ := LinearIsometryEquiv.norm_map _ _
  have kinetic : inner ℂ w (sectorKinOp S w hw) = inner ℂ v (sectorKinOp S v hv) := by
    rw [kin]
    exact fermionPerm_unitary σ _ _
  have coul : ∫ q, jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q * ‖w q‖ ^ 2 ∂μ =
      ∫ q, jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q * ‖v q‖ ^ 2 ∂μ := by
    refine (integral_fermionPerm σ v _).trans (integral_congr_ae ?_)
    filter_upwards [E.jetHoleCoulomb_perm_ae (reducePosition S c) σ.symm] with q hq
    rw [hq]
  have cnt : ∫ q, (1 + electronCount (torusBall S y₀ R) q) ^ 2 * ‖w q‖ ^ 2 ∂μ =
      ∫ q, (1 + electronCount (torusBall S y₀ R) q) ^ 2 * ‖v q‖ ^ 2 ∂μ := by
    refine (integral_fermionPerm σ v _).trans (integral_congr_ae (ae_of_all _ fun q => ?_))
    simp only [count]
  have mass := norm_sq_le_integral_count (measurableSet_radialCoreBall S y₀ R) v
  have h₃ := mul_le_mul_of_nonneg_left mass hC₂
  simp only [grad, norm, kinetic, coul, cnt] at h₁ h₂
  rw [add_mul]
  linarith

end ThermalCrystals.Ground
