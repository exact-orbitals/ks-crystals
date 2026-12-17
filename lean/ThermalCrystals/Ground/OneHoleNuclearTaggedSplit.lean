import ThermalCrystals.Ground.OneHoleNuclearSignedProfile
import ThermalCrystals.Ground.SpectatorFormDensityHardy
import ThermalCrystals.SharedTaggedHessianShortPole
import ThermalCrystals.NewtonShellLaw

/-! # Exact tagged split of the signed relocation profile

The original tag is fixed, even when it sits at a nucleus. All changes of
representative below take place in the spectator variables. The tag–ion
value is a constant, which cancels before taking any absolute value.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator Transport
open private qmp_eval_sub qmp_pair_diff from ThermalCrystals.Ground.EmptyShellGreen
open private pair_sum_perm from ThermalCrystals.PhysicalSpectatorCoulombAssembly
open private taggedCoulomb_congr_ae from ThermalCrystals.Ground.SpectatorFormDensityHardy

private local instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "n" => spectators M l

/-- Exchange the selected spectator with the original tag, retaining both. -/
def oneHoleNuclear_swap (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (hN : 1 ≤ spectators M l) : Equiv.Perm (Fin (M.q*l^3)) :=
  Equiv.swap ⟨0, particles_pos M hl⟩
    (Fin.cast (particles_succ M hl).symm (Fin.succ ⟨0, hN⟩))

def oneHoleNuclear_promote (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (hN : 1 ≤ spectators M l) (p : Cell × Fin 2) (q : SectorConfig (spectators M l)) :
    SectorConfig (M.q*l^3) :=
  tagJoin (particles_succ M hl) (p,q) ∘ oneHoleNuclear_swap M hl hN

theorem oneHoleNuclear_promote_head (hN : 1 ≤ n) (p : Cell × Fin 2) (q : SectorConfig n) :
    oneHoleNuclear_promote M hl hN p q ⟨0, particles_pos M hl⟩ = q ⟨0,hN⟩ := by
  have head : Fin.cast (particles_succ M hl)
      (oneHoleNuclear_swap M hl hN ⟨0, particles_pos M hl⟩) = Fin.succ ⟨0,hN⟩ := by
    simp [oneHoleNuclear_swap]
  change tagJoin (particles_succ M hl) (p,q)
    (oneHoleNuclear_swap M hl hN ⟨0, particles_pos M hl⟩) = q ⟨0,hN⟩
  rw [tagJoin_apply, head, Fin.cons_succ]

theorem oneHoleNuclear_promote_update (hN : 1 ≤ n) (p : Cell × Fin 2)
    (q : SectorConfig n) (t : Cell × Fin 2) :
    oneHoleNuclear_promote M hl hN p (Function.update q ⟨0,hN⟩ t) =
      Function.update (oneHoleNuclear_promote M hl hN p q) ⟨0, particles_pos M hl⟩ t := by
  let π := oneHoleNuclear_swap M hl hN
  funext i
  by_cases hi : i = ⟨0, particles_pos M hl⟩
  · subst i
    rw [Function.update_self, oneHoleNuclear_promote_head, Function.update_self]
  rw [Function.update_of_ne hi]
  have ha : Fin.cast (particles_succ M hl) (π i) ≠ Fin.succ ⟨0,hN⟩ := by
    have he : Fin.cast (particles_succ M hl) (π ⟨0, particles_pos M hl⟩) =
        Fin.succ ⟨0,hN⟩ := by simp [π, oneHoleNuclear_swap]
    exact fun h => hi (π.injective ((finCongr (particles_succ M hl)).injective (h.trans he.symm)))
  change tagJoin (particles_succ M hl) (p,Function.update q ⟨0,hN⟩ t) (π i) =
    tagJoin (particles_succ M hl) (p,q) (π i)
  rw [tagJoin_apply, tagJoin_apply]
  generalize Fin.cast (particles_succ M hl) (π i) = a at ha ⊢
  cases a using Fin.cases with
  | zero => rfl
  | succ j =>
    have hj : j ≠ ⟨0,hN⟩ := fun e => ha (congrArg Fin.succ e)
    simp only [Fin.cons_succ, Function.update_of_ne hj]

private theorem tagged_perm (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    {H : Cell → ℝ} (he : ∀ᵐ z ∂μcell, H (-z) = H z) (p : Cell × Fin 2)
    (π : Equiv.Perm (Fin (M.q*l^3))) :
    ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      coulomb M l hl H (tagJoin (particles_succ M hl) (p,q) ∘ π) =
        coulomb M l hl H (tagJoin (particles_succ M hl) (p,q)) := by
  classical
  let _ := M.fintypeSite
  let X := fun q => tagJoin (particles_succ M hl) (p,q)
  have tag (i : Fin (spectators M l)) :
      ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
        H (p.1 - (q i).1) = H ((q i).1 - p.1) := by
    filter_upwards [(qmp_eval_sub (Λ.supercell l hl) i p.1).ae he] with q h
    change H (-((q i).1 - p.1)) = H ((q i).1 - p.1) at h
    rwa [neg_sub] at h
  have pairs (i j : Fin (M.q*l^3)) :
      ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
        H ((X q i).1 - (X q j).1) = H ((X q j).1 - (X q i).1) := by
    simp only [X, tagJoin_apply]
    cases Fin.cast (particles_succ M hl) i using Fin.cases with
    | zero =>
      cases Fin.cast (particles_succ M hl) j using Fin.cases with
      | zero => exact ae_of_all _ fun _ => rfl
      | succ b => exact tag b
    | succ a =>
      cases Fin.cast (particles_succ M hl) j using Fin.cases with
      | zero => exact (tag a).mono fun _ h => h.symm
      | succ b =>
        by_cases h : b = a
        · subst b
          exact ae_of_all _ fun _ => rfl
        filter_upwards [(qmp_pair_diff (Λ.supercell l hl) a b h).ae he] with q hq
        change H (-((q a).1 - (q b).1)) = H ((q a).1 - (q b).1) at hq
        rw [neg_sub] at hq
        exact hq.symm
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (pairs i)] with q hq
  unfold coulomb
  dsimp only
  congr 1
  · exact pair_sum_perm (fun i j => H ((X q i).1 - (X q j).1)) hq π
  · exact Equiv.sum_comp π (fun i => ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * H ((X q i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a))))

private theorem tagged_split (E : GroundCell M l hl) (c : Phys) (σ : Fin 2) (hN : 1 ≤ n)
    {η : NeutralSmear} {ρ : ℝ} (hη : GreenSmear ρ η.profile) :
    let X := oneHoleNuclear_promote M hl hN (cellPoint S c, σ)
    ∃ d : ℝ, ∀ᵐ q ∂fermionConfigMeasure S n, oneHoleNuclear_fibrePotential E c q =
      (smearedCoulomb η l hl E.cell (X q) + coulomb M l hl (positiveShort S η) (X q)) + d := by
  intro X
  let z := cellPoint S c
  let K := symmetricSmearPair S E.cell.green η
  let W := positiveShort S η
  let b := -(shortKernelMass η.profile / Lattice.vol S)
  let H := K + W + fun _ => b
  have split : E.cell.green =ᵐ[μcell] H := by
    filter_upwards [green_smear_split newtonEnclosedMassLaw euclidean_newton_poisson hη E.cell.green_eq,
      positiveShort_eq_ae S η hη newtonEnclosedMassLaw] with θ h₁ h₂
    change E.cell.green θ = symmetricSmearPair S E.cell.green η θ + positiveShort S η θ +
      -(shortKernelMass η.profile / Lattice.vol S)
    rw [symmetricSmearPair_eq_greenPhysicalConvolution S E.cell.green_eq η hη θ, h₂]
    exact h₁.trans (sub_eq_add_neg _ _)
  have ev : ∀ᵐ z ∂μcell, H (-z) = H z := by
    filter_upwards [split, (Measure.measurePreserving_neg μcell).quasiMeasurePreserving.ae split,
      periodicGreen_ae_even E.cell.green_eq] with t ht hneg he
    exact hneg.symm.trans (he.trans ht)
  refine ⟨-b * ((N : ℕ) : ℝ) * (((N : ℕ) : ℝ) + 1) / 2 +
    (shortNuclearPotential M hl H z - shortNuclearPotential M hl E.cell.green z) +
    nuclearPotential M l hl E.cell.green z - E.groundEnergy, ?_⟩
  filter_upwards [taggedCoulomb_congr_ae M l hl split z,
    tagged_perm M hl ev (z,σ) (oneHoleNuclear_swap M hl hN)] with q hq hp
  rw [coulomb_tagJoin_eq_taggedCoulomb] at hp
  rw [taggedCoulomb_eq_holeCoulomb_sub, ← hp] at hq
  change holeCoulomb M l hl E.cell.green z q - nuclearPotential M l hl E.cell.green z =
    coulomb M l hl (K + W + fun _ => b) (X q) + _ at hq
  rw [coulomb_add, coulomb_add, coulomb_constant] at hq
  change holeCoulomb M l hl E.cell.green z q - E.groundEnergy =
    (coulomb M l hl K (X q) + coulomb M l hl W (X q)) + _
  linarith only [hq]

/-- The actual signed profile on the spectator sector. The short pole
includes the original tag, all other spectators and all nuclei. -/
theorem oneHoleNuclear_tagged_split (E : GroundCell M l hl) (c : Phys) (σ : Fin 2)
    (hN : 1 ≤ n) {η : NeutralSmear} {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    {U : Set Cell} (hu : MeasurableSet U) :
    ∀ᵐ q ∂fermionConfigMeasure S n,
      let X := oneHoleNuclear_promote M hl hN (cellPoint S c,σ) q
      relocProfile S hN (oneHoleNuclear_fibrePotential E c) U q ≤
        2 * relocProfile S (particles_pos M hl) (smearedCoulomb η l hl E.cell) U X +
        2 * shortPoleProfile M l hl η U X := by
  let X := oneHoleNuclear_promote M hl hN (cellPoint S c,σ)
  let A := smearedCoulomb η l hl E.cell
  let B := coulomb M l hl (positiveShort S η)
  have hj : Measurable (fun q : SectorConfig n =>
      tagJoin (particles_succ M hl) ((cellPoint S c,σ),q)) :=
    (tagJoin (particles_succ M hl)).measurable.comp
      ((measurable_const (a := (cellPoint S c,σ))).prodMk measurable_id)
  have hm : Measurable X := by
    refine measurable_pi_iff.mpr fun i => ?_
    exact (measurable_pi_iff.mp hj) (oneHoleNuclear_swap M hl hN i)
  have ha : Measurable A := coulomb_measurable_of M l hl
    (symmetricSmearPair_continuous S E.cell.green_eq η).measurable
  have hb : Measurable B := coulomb_measurable_of M l hl (positiveShort_measurable S η hη)
  obtain ⟨d, hd⟩ := tagged_split E c σ hN hη
  have eq := relocProfile_congr S hN (V' := fun q => A (X q) + B (X q)) hd U
  have sub := relocProfile_add_le S hN (ha.comp hm).aestronglyMeasurable
    (hb.comp hm).aestronglyMeasurable U hu
  filter_upwards [eq, sub] with q he hs
  have lift (D : SectorConfig N → ℝ) : relocProfile S hN (D ∘ X) U q =
      relocProfile S (particles_pos M hl) D U (X q) := by
    simp only [relocProfile, Function.comp_apply, X, oneHoleNuclear_promote_update]
  exact he.le.trans (hs.trans (add_le_add (mul_le_mul' le_rfl (lift A).le)
    (mul_le_mul' le_rfl ((lift B).le.trans (relocProfile_short_le η U (X q))))))

end ThermalCrystals.Ground
