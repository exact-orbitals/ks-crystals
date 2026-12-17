import ThermalCrystals.SharedCountReplacementCoulomb
import ThermalCrystals.NewtonShellLaw
import ThermalCrystals.NewtonPoint

/-!
# The two classical inputs of the blob Coulomb comparison

This file proves the two classical facts that `SharedCountReplacementCoulomb`
takes as hypotheses.

* `pointShortMass_pair`: the Ewald correction of a convolution is the sum of
  the corrections, `pointShortMass (ρ ⋆ σ) = pointShortMass ρ + pointShortMass σ`.
  The proof is the pointwise identity
  `pointShort (ρ ⋆ σ) = pointShort ρ + pointShort σ ⋆ ρ`
  (associativity of the Coulomb convolution), integrated with `∫ ρ = 1`.
  Hence `pairEwaldSubadditive : PairEwaldSubadditive`.
* `greenPeriodize_eq_periodizedSmear`: the tile periodization of
  `GreenSmearing` is the lattice-translate sum of `NeutralField`, for every
  function. With it, the difference of two one-sided splits of `G` (for two
  smears) is a continuous function on the torus, hence zero everywhere since
  it is zero almost everywhere. So one representative of `G` satisfies every
  split at every point: `greenPointSplitRep_exists`.

Both use Newton's theorem, now proved (`newtonEnclosedMassLaw`), and the
Poisson identity (`euclidean_newton_poisson`).
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Convolution ENNReal ContDiff

namespace ThermalCrystals

private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

private abbrev mulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ

private theorem bare_locallyIntegrable : LocallyIntegrable greenBareCoulomb volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
  exact Eventually.of_forall (fun x => by simp [greenBareCoulomb, Real.rpow_neg_one])

theorem GreenSmear.hasCompactSupport' {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) :
    HasCompactSupport ρ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 a)
    (hρ.support_ball.trans ball_subset_closedBall)

/-- The Coulomb potential of a smear is smooth. -/
theorem bare_smear_smooth {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) :
    ContDiff ℝ ∞ (greenBareCoulomb ⋆[mulR, volume] ρ) :=
  hρ.hasCompactSupport'.contDiff_convolution_right _ bare_locallyIntegrable hρ.smooth

/-- Associativity of the Coulomb convolution against two smears. -/
theorem bare_conv_assoc {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ) (hσ : GreenSmear b σ)
    (x : Phys) :
    ((greenBareCoulomb ⋆[mulR, volume] σ) ⋆[mulR, volume] ρ) x =
      (greenBareCoulomb ⋆[mulR, volume] (σ ⋆[mulR, volume] ρ)) x := by
  have nV : (fun y => ‖greenBareCoulomb y‖) = greenBareCoulomb :=
    funext fun y => Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))
  have nσ : (fun y => ‖σ y‖) = σ := funext fun y => Real.norm_of_nonneg (hσ.nonneg y)
  have nρ : (fun y => ‖ρ y‖) = ρ := funext fun y => Real.norm_of_nonneg (hρ.nonneg y)
  have hc := greenSmear_convolution_data hσ hρ
  refine convolution_assoc mulR mulR mulR mulR (fun x y z => by simp [mul_assoc])
    bare_locallyIntegrable.aestronglyMeasurable hσ.smooth.continuous.aestronglyMeasurable
    hρ.smooth.continuous.aestronglyMeasurable ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      hσ.hasCompactSupport'.convolutionExists_right _ bare_locallyIntegrable hσ.smooth.continuous y
  · rw [nσ, nρ]
    exact Eventually.of_forall fun y => hρ.hasCompactSupport'.convolutionExists_right _
      hσ.integrable.locallyIntegrable hρ.smooth.continuous y
  · rw [nV, nσ, nρ]
    exact hc.hasCompactSupport'.convolutionExists_right _ bare_locallyIntegrable hc.smooth.continuous x

/-- **Pair identity for the point-minus-smear kernel.** -/
theorem pointShort_pair {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ) (hσ : GreenSmear b σ)
    (x : Phys) :
    pointShort (PhysicalBoundary.blobPairProfile ρ σ) x =
      pointShort ρ x + (pointShort σ ⋆[mulR, volume] ρ) x := by
  have i1 := hρ.hasCompactSupport'.convolutionExists_right mulR bare_locallyIntegrable
    hρ.smooth.continuous x
  have i2 := hρ.hasCompactSupport'.convolutionExists_right mulR
    ((bare_smear_smooth hσ).continuous.locallyIntegrable (μ := volume)) hρ.smooth.continuous x
  have e1 : (pointShort σ ⋆[mulR, volume] ρ) x =
      (greenBareCoulomb ⋆[mulR, volume] ρ) x -
        ((greenBareCoulomb ⋆[mulR, volume] σ) ⋆[mulR, volume] ρ) x := by
    show (∫ t, mulR (pointShort σ t) (ρ (x - t))) = (∫ t, mulR (greenBareCoulomb t) (ρ (x - t))) -
      ∫ t, mulR ((greenBareCoulomb ⋆[mulR, volume] σ) t) (ρ (x - t))
    rw [← integral_sub i1 i2]
    congr 1
    funext t
    simp only [pointShort, ContinuousLinearMap.mul_apply']
    ring
  have symm : σ ⋆[mulR, volume] ρ = ρ ⋆[mulR, volume] σ :=
    convolution_symm mulR (by ext; simp)
  rw [e1, bare_conv_assoc hρ hσ x, symm]
  simp only [pointShort, PhysicalBoundary.blobPairProfile]
  ring

/-- **Additivity of the Ewald correction** under convolution of smears. -/
theorem pointShortMass_pair {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ) (hσ : GreenSmear b σ) :
    pointShortMass (PhysicalBoundary.blobPairProfile ρ σ) = pointShortMass ρ + pointShortMass σ := by
  have hN : NewtonEnclosedMassLaw := newtonEnclosedMassLaw
  have hfun : pointShort (PhysicalBoundary.blobPairProfile ρ σ) =
      fun x => pointShort ρ x + (pointShort σ ⋆[mulR, volume] ρ) x := funext (pointShort_pair hρ hσ)
  unfold pointShortMass
  rw [hfun, integral_add (pointShort_integrable hN hρ)
    ((pointShort_integrable hN hσ).integrable_convolution _ hρ.integrable),
    integral_convolution _ (pointShort_integrable hN hσ) hρ.integrable, hρ.mass_one]
  simp

/-- `PairEwaldSubadditive` holds (with equality). -/
theorem PhysicalBoundary.pairEwaldSubadditive : PhysicalBoundary.PairEwaldSubadditive :=
  fun _ _ _ _ hρ hσ => (pointShortMass_pair hρ hσ).le

/-! ### The common pointwise representative -/

theorem toCell_add_int (x : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    toCell (x + fun i => (m i : ℝ)) = toCell x := by
  funext i
  have h0 : (((m i : ℤ) : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨m i, by simp⟩
  show (((x i + (m i : ℝ)) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add, h0, add_zero]

theorem toCell_surjective : Function.Surjective toCell := fun θ =>
  ⟨fun i => Classical.choose (QuotientAddGroup.mk_surjective (θ i)),
    funext fun i => Classical.choose_spec (QuotientAddGroup.mk_surjective (θ i))⟩

/-- The tile periodization is the lattice-translate sum. -/
theorem greenPeriodize_eq_periodizedSmear (Λ : Lattice) (f : Phys → ℝ) :
    greenPeriodize Λ f = periodizedSmear Λ f := by
  funext θ
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  rw [periodizedSmear_toCell]
  let c : Fin 3 → ℤ := fun i => ⌈x i⌉ - 1
  show ∑' j : Fin 3 → ℤ, f (fromCoord Λ ((UnitAddTorus.measurableEquivPiIoc
      (fun i => (j i : ℝ)) (toCell x)).val)) = _
  rw [← (Equiv.addRight c).tsum_eq]
  congr 1
  funext m
  congr 2
  let e := UnitAddTorus.measurableEquivPiIoc (fun i => (((Equiv.addRight c) m) i : ℝ))
  have mem : ∀ i, (x + fun i => (m i : ℝ)) i ∈
      Ioc (((Equiv.addRight c) m i : ℤ) : ℝ) ((((Equiv.addRight c) m i : ℤ) : ℝ) + 1) := by
    intro i
    simp only [Equiv.coe_addRight, Pi.add_apply, c, Int.cast_add, Int.cast_sub, Int.cast_one]
    constructor
    · linarith [Int.ceil_lt_add_one (x i)]
    · linarith [Int.le_ceil (x i)]
  have h : e.symm ⟨_, mem⟩ = toCell x := by
    rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply]
    exact toCell_add_int x m
  change (e (toCell x)).val = _
  rw [← h, e.apply_symm_apply]
  rfl

private theorem toCell_isOpenQuotientMap : IsOpenQuotientMap toCell :=
  IsOpenQuotientMap.piMap (fun _ : Fin 3 =>
    (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle))))

theorem IsSmoothCell.continuous' {f : Cell → ℝ} (hf : IsSmoothCell f) : Continuous f :=
  toCell_isOpenQuotientMap.isQuotientMap.continuous_iff.mpr hf.continuous

/-- Periodization of a smooth compactly supported function is continuous. -/
theorem greenPeriodize_continuous (Λ : Lattice) {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Continuous (greenPeriodize Λ f) := by
  rw [greenPeriodize_eq_periodizedSmear]
  exact (periodizedSmear_smooth Λ hf hc).continuous'

/-- Physical Green convolution against a continuous periodic density is continuous. -/
theorem greenPhysicalConvolution_continuous (Λ : Lattice) {G φ : Cell → ℝ} (hG : Integrable G μcell)
    (hφ : Continuous φ) : Continuous (greenPhysicalConvolution Λ G φ) := by
  have e : greenPhysicalConvolution Λ G φ =
      fun θ => (ENNReal.ofReal Λ.vol).toReal • (G ⋆[mulR, μcell] φ) θ := by
    funext θ
    show (∫ ζ, G (θ - ζ) * φ ζ ∂(ENNReal.ofReal Λ.vol • μcell)) = _
    rw [integral_smul_measure, convolution_eq_swap]
    rfl
  rw [e]
  exact ((HasCompactSupport.of_compactSpace φ).continuous_convolution_right mulR
    hG.locallyIntegrable hφ).const_smul ((ENNReal.ofReal Λ.vol).toReal)

/-- Finitely many lattice translates of a point meet a bounded set. -/
theorem translates_finite (Λ : Lattice) (x : Fin 3 → ℝ) (R : ℝ) :
    {m : Fin 3 → ℤ | ‖fromCoord Λ (x + fun i => (m i : ℝ))‖ ≤ R}.Finite := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0:Phys) R).image ((Matrix.toLin' Λ.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous : Continuous (toCoord Λ))).isBounded.subset_closedBall
    (0 : Fin 3 → ℝ)
  obtain ⟨M, hM⟩ := exists_int_gt (C + ‖x‖)
  apply (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-M) M)).finite_toSet.subset
  intro m hm
  have hy : toCoord Λ (fromCoord Λ (x + fun i => (m i : ℝ))) ∈ closedBall (0 : Fin 3 → ℝ) C :=
    hC ⟨_, mem_closedBall_zero_iff.mpr hm, rfl⟩
  rw [toCoord_fromCoord, mem_closedBall_zero_iff] at hy
  have hiNorm : ‖(fun i => (m i : ℝ))‖ ≤ C + ‖x‖ := by
    calc _ = ‖(x + fun i => (m i : ℝ)) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + fun i => (m i : ℝ)‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  apply Finset.mem_coe.mpr
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  have hcoord : |(m i : ℝ)| ≤ ‖(fun i => (m i : ℝ))‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun i => (m i : ℝ)) i
  have habs : |(m i : ℝ)| ≤ C + ‖x‖ := hcoord.trans hiNorm
  constructor
  · exact_mod_cast (show -(M : ℝ) ≤ (m i : ℝ) by linarith [(abs_le.mp habs).1])
  · exact_mod_cast (show (m i : ℝ) ≤ (M : ℝ) by linarith [(abs_le.mp habs).2])

/-- Periodization is additive on functions with bounded support. -/
theorem greenPeriodize_sub (Λ : Lattice) {f g : Phys → ℝ} {R : ℝ}
    (hf : Function.support f ⊆ closedBall 0 R) (hg : Function.support g ⊆ closedBall 0 R) (θ : Cell) :
    greenPeriodize Λ (fun y => f y - g y) θ = greenPeriodize Λ f θ - greenPeriodize Λ g θ := by
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  simp only [greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  have fin := translates_finite Λ x R
  have sf : Summable (fun m : Fin 3 → ℤ => f (fromCoord Λ (x + fun i => (m i : ℝ)))) := by
    apply summable_of_ne_finset_zero (s := fin.toFinset)
    intro m hm
    by_contra hne
    exact hm (fin.mem_toFinset.mpr (mem_closedBall_zero_iff.mp (hf hne)))
  have sg : Summable (fun m : Fin 3 → ℤ => g (fromCoord Λ (x + fun i => (m i : ℝ)))) := by
    apply summable_of_ne_finset_zero (s := fin.toFinset)
    intro m hm
    by_contra hne
    exact hm (fin.mem_toFinset.mpr (mem_closedBall_zero_iff.mp (hg hne)))
  exact sf.tsum_sub sg

end ThermalCrystals

namespace ThermalCrystals
open PhysicalBoundary

/-- The right side of the one-sided split of `G` for the smear `ρ`. -/
def pointSplitRhs (S : Lattice) (G : Cell → ℝ) (ρ : Phys → ℝ) (θ : Cell) : ℝ :=
  smearPotential S G ρ θ + greenPeriodize S (pointShort ρ) θ - pointShortMass ρ / S.vol

private instance : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance

/-- **The split does not depend on the smear, at any point.** The two right
sides differ by a continuous function (a Green convolution of continuous
periodic densities plus the periodization of the smooth compactly supported
difference of Coulomb potentials), which vanishes almost everywhere. -/
theorem pointSplitRhs_eq {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ) (hσ : GreenSmear b σ) :
    pointSplitRhs S G ρ = pointSplitRhs S G σ := by
  have hN : NewtonEnclosedMassLaw := newtonEnclosedMassLaw
  have hP := euclidean_newton_poisson
  let R := max a b
  let h : Phys → ℝ := fun y => pointShort ρ y - pointShort σ y
  have hsupρ : Function.support (pointShort ρ) ⊆ closedBall 0 R :=
    (pointShort_support hN hρ).trans (closedBall_subset_closedBall (le_max_left _ _))
  have hsupσ : Function.support (pointShort σ) ⊆ closedBall 0 R :=
    (pointShort_support hN hσ).trans (closedBall_subset_closedBall (le_max_right _ _))
  have hheq : h = fun y => (greenBareCoulomb ⋆[mulR, volume] σ) y - (greenBareCoulomb ⋆[mulR, volume] ρ) y := by
    funext y; simp only [h, pointShort]; ring
  have hsmooth : ContDiff ℝ ∞ h := by
    rw [hheq]; exact (bare_smear_smooth hσ).sub (bare_smear_smooth hρ)
  have hcomp : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Phys) R)
    intro y hy
    by_contra hout
    apply hy
    have e1 : pointShort ρ y = 0 := Function.notMem_support.mp fun hh => hout (hsupρ hh)
    have e2 : pointShort σ y = 0 := Function.notMem_support.mp fun hh => hout (hsupσ hh)
    simp only [h, e1, e2, sub_zero]
  let D : Cell → ℝ := fun θ =>
    greenPhysicalConvolution S G (greenPeriodize S ρ) θ - greenPhysicalConvolution S G (greenPeriodize S σ) θ +
      greenPeriodize S h θ - (pointShortMass ρ / S.vol - pointShortMass σ / S.vol)
  have hD : ∀ θ, pointSplitRhs S G ρ θ - pointSplitRhs S G σ θ = D θ := by
    intro θ
    have e := greenPeriodize_sub S hsupρ hsupσ θ
    simp only [pointSplitRhs, D, smearPotential]
    rw [show greenPeriodize S h θ = greenPeriodize S (pointShort ρ) θ - greenPeriodize S (pointShort σ) θ from e]
    ring
  have Dcont : Continuous D :=
    (((greenPhysicalConvolution_continuous S hG.1
      (greenPeriodize_continuous S hρ.smooth hρ.hasCompactSupport')).sub
      (greenPhysicalConvolution_continuous S hG.1
      (greenPeriodize_continuous S hσ.smooth hσ.hasCompactSupport'))).add
      (greenPeriodize_continuous S hsmooth hcomp)).sub continuous_const
  have Dae : D =ᵐ[μcell] fun _ => 0 := by
    filter_upwards [green_point_split hN hP hρ hG, green_point_split hN hP hσ hG] with θ h1 h2
    rw [← hD]
    simp only [pointSplitRhs, smearPotential]
    linarith
  have D0 := (Dcont.ae_eq_iff_eq μcell continuous_const).mp Dae
  funext θ
  have := hD θ
  rw [D0] at this
  linarith

/-- **`GreenPointSplitRep` holds** for every periodic Green function: the
right side of the split for any one smear is a representative of `G`
satisfying every split at every point. -/
theorem greenPointSplitRep_exists {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) :
    ∃ Ĝ, GreenPointSplitRep S G Ĝ := by
  by_cases hex : ∃ (a : ℝ) (ρ : Phys → ℝ), GreenSmear a ρ
  · obtain ⟨a₀, ρ₀, h₀⟩ := hex
    refine ⟨pointSplitRhs S G ρ₀, green_point_split newtonEnclosedMassLaw euclidean_newton_poisson h₀ hG, ?_⟩
    intro a ρ hρ θ _
    exact (congrFun (pointSplitRhs_eq hG hρ h₀) θ).symm
  · exact ⟨G, ae_eq_refl _, fun a ρ hρ => (hex ⟨a, ρ, hρ⟩).elim⟩

end ThermalCrystals
