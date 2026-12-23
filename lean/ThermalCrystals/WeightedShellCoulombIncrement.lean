module

public import ThermalCrystals.WeightedShellAnchorLaw
public import ThermalCrystals.GibbsFarFieldTagged

/-!
# The change of the smeared Coulomb energy when an electron moves within a cube

The electron moves to a random point with the averaged density of the orbitals of the cube. The
squared change is bounded by the mean field energy near the cube. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal Convolution
namespace ThermalCrystals.Interacting
open CubePartition

/-- The change of the smeared Coulomb energy when electron `i` moves to `z` is an integral of the
averaged potential against the difference of the two smeared charges. -/
theorem shell_smearedCoulomb_increment {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) (p : Fin 3 → ℝ) (z : Phys) (s : Fin 2) :
    let S := Λ.supercell l hl
    let y := inputPoint S (toCell p) (x i).1
    let H := S.lift (fun q => coulomb M l hl B.green (moveTag x i q))
    let V := η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] H
    (∫ t, V (fromCoord S p+t) * (η.profile (t-z) - η.profile (t-y))) =
      smearedCoulomb η l hl B (Function.update x i (toCell (p+toCoord S z),s)) -
        smearedCoulomb η l hl B x := by
  intro S y H V
  let K := symmetricSmearPair S B.green η
  let r := toCell (p+toCoord S z)
  have tag : toCell (p+toCoord S y) = (x i).1 := chart_inputPoint S p _
  have shift (u : Phys) : toCell (toCoord S (u-y)) = toCell (p+toCoord S u) - (x i).1 := by
    rw [← tag, show toCoord S (u-y) = toCoord S u-toCoord S y from Matrix.mulVec_sub _ _ _]
    change toCell (toCoord S u-toCoord S y) = toCell ((p+toCoord S u)-(p+toCoord S y))
    exact congrArg toCell (by abel)
  have self (u : Phys) : selfInteraction S B.green η (u-y) = K (toCell (p+toCoord S u)-(x i).1) := by
    exact (symmetricSmearPair_at S B.green_eq η (u-y)).symm.trans (congrArg K (shift u))
  have self0 := self y
  rw [sub_self, tag, sub_self] at self0
  have selfZ := self z
  have old : moveTag x i (x i).1 = x := by simp [moveTag]
  have changeH := coulomb_move_difference M hl K x i r (x i).1
  rw [old] at changeH
  rw [← shell_input_restoredMove_eq_smeared_coulomb_increment B η x i p z]
  unfold restoredMove
  change dipole η.profile (smearChart S B.green η (chargeList M hl x) p) y z +
    (selfInteraction S B.green η 0-selfInteraction S B.green η (z-y)) = _
  rw [dipole_smearChart S B.green_eq, tag, self0, selfZ]
  unfold smearedCoulomb
  rw [coulomb_update_eq_moveTag, changeH,
    tagPotential_eq_configuration_sub_self M hl K (symmetricSmearPair_neg S B.green η),
    tagPotential_eq_configuration_sub_self M hl K (symmetricSmearPair_neg S B.green η),
    doubleSmearPotential_chargeList_configuration, doubleSmearPotential_chargeList_configuration, sub_self]
  change -configurationPotential M hl K x (x i).1 - -configurationPotential M hl K x r +
    (K 0-K (r-(x i).1)) = _
  ring

/-- The term `weightedLongAnchorCost` is the sum over the cubes and electrons of the mean squared
change of the smeared Coulomb energy. -/
theorem weightedLongAnchorCost_eq_smearedCoulomb {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig (M.q*l^3)) (p : Fin 3 → ℝ) (R h₀ K : ℝ) (m : ℕ)
    (P : FourierMode → Measure Phys) (s : Fin 2) :
    let S := Λ.supercell l hl
    let h := weightedShellSpacing h₀ K m
    weightedLongAnchorCost B η x p R h₀ K m P =
      ENNReal.ofReal (K^(m+1)) * ∑ c ∈ labels R h, ∑ i,
        ENNReal.ofReal ((theta S (toCell p) h c (x i).1)^2) * ∫⁻ z,
          ENNReal.ofReal ((smearedCoulomb η l hl B (Function.update x i (toCell (p+toCoord S z),s)) -
            smearedCoulomb η l hl B x)^2) ∂P c := by
  intro S h
  unfold weightedLongAnchorCost
  simp_rw [shell_smearedCoulomb_increment B η x _ p _ s]
  rfl

/-- For the orbitals of the cubes this term is the average over the orbitals of the integral of
the squared change against their densities. -/
theorem weightedLongAnchorCost_le_orbital_sum {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (y : Phys) (R h₀ K : ℝ) (m : ℕ) (s : Fin 2) {J : ℕ} (hJ : 0 < J) :
    let S := Λ.supercell l hl
    let h := weightedShellSpacing h₀ K m
    0 ≤ h → 4*h < greenInjectivityRadius S →
    ∀ Q : (c : FourierMode) → WeightedCubeAnchors S s (y+center h c) h J,
    ∃ P : FourierMode → Measure Phys, (∀ c, IsProbabilityMeasure (P c)) ∧
      (∀ c, ∀ᵐ z ∂P c, z ∈ Metric.closedBall (center h c) (4*h)) ∧
      ∀ x : SectorConfig (M.q*l^3), weightedLongAnchorCost B η x (toCoord S y) R h₀ K m P =
        ENNReal.ofReal (K^(m+1)) * ∑ c ∈ labels R h, ∑ i,
          ENNReal.ofReal ((theta S (toCell (toCoord S y)) h c (x i).1)^2) *
          ((J:ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ t, ENNReal.ofReal (‖(Q c).g k t‖^2) *
            ENNReal.ofReal ((smearedCoulomb η l hl B (Function.update x i (t.1,s)) -
              smearedCoulomb η l hl B x)^2) ∂spaceSpinMeasure S) := by
  intro S h hh fit Q
  choose P prob ball obs using fun c => (Q c).lifted_law hJ hh fit
  refine ⟨P,prob,ball,?_⟩
  intro x
  rw [weightedLongAnchorCost_eq_smearedCoulomb B η x _ _ _ _ _ _ s]
  congr 1
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
  apply congrArg (_ * ·)
  let f := fun r : Cell => ENNReal.ofReal ((smearedCoulomb η l hl B (Function.update x i (r,s)) -
    smearedCoulomb η l hl B x)^2)
  have cm : Continuous (smearedCoulomb η l hl B) := by
    unfold smearedCoulomb coulomb
    have ck := symmetricSmearPair_continuous S B.green_eq η
    fun_prop
  have upd : Continuous (fun r : Cell => Function.update x i (r,s)) := by fun_prop
  have mf : Measurable f := (((cm.comp upd).sub continuous_const).pow 2).measurable.ennreal_ofReal
  refine (lintegral_congr fun z => ?_).trans (obs c f mf)
  change f (toCell (toCoord S y + toCoord S z)) = f (toCell (toCoord S (y+z)))
  rw [show toCoord S (y+z) = toCoord S y + toCoord S z from Matrix.mulVec_add _ _ _]

open TaggedHessian RadialCountCutoff in
/-- The sum over the shells of these terms in the mixture is bounded by the mean field energy
in a fixed ball, for every exponent `m`. -/
theorem weighted_smearedCoulomb_sum (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0:ℝ), ∀ {R h₀ : ℝ}, 0 ≤ R → 0 < h₀ → ∃ b : ℝ, 0 < b ∧
    ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : StateMixture M β l hl) (y : Phys)
      {a : ℝ} (ha : 0 < a) (m J : ℕ) (F : Finset ℕ) (s : Fin 2),
      let S := Λ.supercell l hl
      let K := fun j : ℕ => 4*(2:ℝ)^j
      let h := fun j => weightedShellSpacing h₀ (K j) m
      let n := fun j : ℕ => 8*2^j
      3*(R+3*h₀) ≤ a → 2*a < greenInjectivityRadius S → 4*h₀ < greenInjectivityRadius S →
      ∀ Q : (j : ℕ) → (c : FourierMode) → WeightedCubeAnchors S s (y+center (h j) c) (h j) (n j),
      (∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellCutoff j (∑ i, (countProfile_cartesian S y ha).val (x i).1)^2) *
        (ENNReal.ofReal ((K j)^(m+1)) * ∑ c ∈ labels R (h j), ∑ i,
          ENNReal.ofReal ((theta S (toCell (toCoord S y)) (h j) c (x i).1)^2) *
          (((n j):ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ t, ENNReal.ofReal (‖(Q j c).g k t‖^2) *
            ENNReal.ofReal ((smearedCoulomb η l hl B.toGibbsCell (Function.update x i (t.1,s)) -
              smearedCoulomb η l hl B.toGibbsCell x)^2) ∂spaceSpinMeasure S)) ∂B.truncatedConfigurationLaw J) ≤
        5 * (ENNReal.ofReal (125*C*h₀^4) + ENNReal.ofReal (125*128*h₀^2*smearMass η.profile) *
          ∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 b)
            (fullSmearChart B.toGibbsCell η x (toCoord S y))) ∂B.configurationLaw) := by
  obtain ⟨C,hC,work⟩ := weighted_long_shell_sum Λ η
  refine ⟨C,hC,?_⟩
  intro R h₀ hR hh₀
  obtain ⟨b,hb,estimate⟩ := work hR hh₀
  refine ⟨b,hb,?_⟩
  intro M l hl β B y a ha m J F s S K h n cover fit small Q
  have orbitals (j : ℕ) := weightedLongAnchorCost_le_orbital_sum B.toGibbsCell η y R h₀ (K j) m s
    (J := n j) (by dsimp [n]; positivity)
  have hk (j : ℕ) : 1 ≤ K j := by
    dsimp [K]; have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j); linarith
  have spacing (j : ℕ) : 0 ≤ h j ∧ 4*h j < greenInjectivityRadius S := by
    have hs : 1 ≤ Real.sqrt ((K j)^m) := by simpa using Real.sqrt_le_sqrt (one_le_pow₀ (hk j) (n := m))
    have hn := div_nonneg hh₀.le (Real.sqrt_nonneg ((K j)^m))
    have le : h j ≤ h₀ := (div_le_self hn (hk j)).trans (div_le_self hh₀.le hs)
    exact ⟨div_nonneg hn (zero_le_one.trans (hk j)), by linarith⟩
  choose P prob support cost using fun j => orbitals j (spacing j).1 (spacing j).2 (Q j)
  have e := estimate M l hl β B y ha m J F cover fit (fun _ => P) (fun _ => prob)
    (fun _ j _ c _ => support j c)
  convert e using 1
  exact Finset.sum_congr rfl fun j _ => lintegral_congr fun x => congrArg (_ * ·) (cost j x).symm

end ThermalCrystals.Interacting
