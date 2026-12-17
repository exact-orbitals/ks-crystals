import ThermalCrystals.GibbsRadialCorePairGain
import ThermalCrystals.GibbsShortRangeGreenTransfer
import ThermalCrystals.GibbsExteriorSampling
import ThermalCrystals.ElectronicKernelSampling

/-!
# Coulomb comparison of the blob replacement, one configuration at a time

The replacement trial removes the electrons labelled by `I` (those inside the
collar sphere) and puts a smeared unit charge `ρ i` at each old position. The
classical part of the change of the Coulomb energy is `blobCoulombChange`:

* inside pairs: point pair `G(X j - X i)` replaced by the potential of `ρ i ⋆ ρ j`;
* the self energy `½ ∫∫ G ρ_i ρ_i` of every blob;
* inside–exterior pairs: point pair replaced by the potential of `ρ i` at `X k`;
* inside–nuclear pairs: the clamped attraction of the point charge replaced by
  that of the smeared charge.

Each of these four terms is compared separately:

* `green_point_split` (one-sided Newton split, in `GreenSmearing`) writes each
  smeared potential as `G - w + m`, with the periodized point-minus-smear
  kernel `w ≥ 0` (Newton comparison, `pointShort_bounds`) and its mean `m ≥ 0`
  (the common Ewald correction);
* `labelPairs_mean_le` and `neutral_mean_cancellation` cancel the far mean
  terms: per inside electron the mean appears with the coefficient
  `(n-1) + (N-n) - ∑ Z = -1` by neutrality `∑ Z = N`;
* the exterior and noncore pair kernels `w` enter with the favourable sign and
  are dropped;
* the nuclear kernels are kept: they are the near-nuclear loss paid by Hardy;
* the core pairs give exactly the signed crowded-core readout
  `G - radialBlobPair` of `SharedCountCoreGain`.

The result, `blobCoulombChange_le` and its almost-sure form
`ae_blobCoulombChange_le`, is

`blobCoulombChange ≤ -(core pair gain) + nuclearShortLoss + blobSelfEnergy`.

Two classical inputs enter as named hypotheses: one common pointwise
representative of `G` off the pole for all smears (`GreenPointSplitRep`), and
subadditivity of the Ewald correction under convolution (`PairEwaldSubadditive`,
the additivity of second moments in Newton's theorem).
-/

noncomputable section
open MeasureTheory Set Finset
open scoped Convolution

namespace ThermalCrystals.PhysicalBoundary

variable {Λ : Lattice}

/-- Ordered distinct pairs of a label set. `radialCorePairs U x` is
`labelPairs (radialCoreLabels U x)`. -/
def labelPairs {N : ℕ} (I : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (I ×ˢ I).filter fun p => p.1 < p.2

/-- Torus potential of a unit charge smeared by `ρ`, at displacement `θ`. -/
def smearPotential (S : Lattice) (G : Cell → ℝ) (ρ : Phys → ℝ) (θ : Cell) : ℝ :=
  greenPhysicalConvolution S G (greenPeriodize S ρ) θ

/-- Torus position of a replicated nucleus. -/
def nucleusCell (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (j : Fin 3 → Fin l) (s : M.Site) : Cell :=
  toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j s))

/-- Convolution of two charge profiles: the charge profile of their direct interaction. -/
abbrev blobPairProfile (ρ σ : Phys → ℝ) : Phys → ℝ := ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ

/-- **The classical Coulomb change of the blob replacement** at a
configuration `x`, for the replaced labels `I` and the profiles `ρ`
(trial minus old). -/
def blobCoulombChange (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    (I : Finset (Fin (M.q*l^3))) (ρ : Fin (M.q*l^3) → Phys → ℝ) (x : SectorConfig (M.q*l^3)) : ℝ :=
  letI := M.fintypeSite
  let S := Λ.supercell l hl
  let X := fun i => (x i).1
  (∑ p ∈ labelPairs I, (smearPotential S G (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) - G (X p.2 - X p.1))) +
    (∑ i ∈ I, smearPotential S G (blobPairProfile (ρ i) (ρ i)) 0 / 2) +
    (∑ i ∈ I, ∑ k ∈ Iᶜ, (smearPotential S G (ρ i) (X k - X i) - G (X k - X i))) -
    (∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
      (smearPotential S G (ρ i) (X i - nucleusCell M l hl j s) - G (X i - nucleusCell M l hl j s)))

/-- The near-nuclear loss: the clamped attraction lost by smearing each
replaced electron, the periodized point-minus-smear kernel at each nucleus. -/
def nuclearShortLoss (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (I : Finset (Fin (M.q*l^3))) (ρ : Fin (M.q*l^3) → Phys → ℝ) (x : SectorConfig (M.q*l^3)) : ℝ :=
  letI := M.fintypeSite
  ∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
    greenPeriodize (Λ.supercell l hl) (pointShort (ρ i)) ((x i).1 - nucleusCell M l hl j s)

/-- The self energy `½ ∫∫ G ρ_i ρ_i` of the replacement blobs. -/
def blobSelfEnergy (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    (I : Finset (Fin (M.q*l^3))) (ρ : Fin (M.q*l^3) → Phys → ℝ) : ℝ :=
  ∑ i ∈ I, smearPotential (Λ.supercell l hl) G (blobPairProfile (ρ i) (ρ i)) 0 / 2

/-- The signed crowded-core readout of `SharedCountCoreGain`, on the labels `C`. -/
def corePairReadout (S : Lattice) (G : Cell → ℝ) (ζ : NeutralSmear) {N : ℕ}
    (C : Finset (Fin N)) (x : SectorConfig N) : ℝ :=
  ∑ p ∈ labelPairs C, (G ((x p.2).1 - (x p.1).1) - radialBlobPair S G ζ (x p.2).1 (x p.1).1)

/-- One pointwise representative `Ĝ` of the periodic Green function `G`: it
equals `G` almost everywhere, and off the torus pole it satisfies
the one-sided smearing split `green_point_split` for *every* smear at once.
(`green_point_split` gives each split almost everywhere; the null set depends
on the smear. The common representative is the continuous-off-pole version of
both sides.) -/
def GreenPointSplitRep (S : Lattice) (G Ĝ : Cell → ℝ) : Prop :=
  G =ᵐ[μcell] Ĝ ∧
    ∀ (a : ℝ) (ρ : Phys → ℝ), GreenSmear a ρ → ∀ θ : Cell, θ ≠ 0 →
      Ĝ θ = smearPotential S G ρ θ + greenPeriodize S (pointShort ρ) θ - pointShortMass ρ / S.vol

/-- Subadditivity of the Ewald correction under convolution. By Newton's
theorem `pointShortMass ρ = (2π/3) ∫ |y|² ρ(y) dy`, and second moments of
centred radial charges add under convolution, so equality holds. -/
def PairEwaldSubadditive : Prop :=
  ∀ (a b : ℝ) (ρ σ : Phys → ℝ), GreenSmear a ρ → GreenSmear b σ →
    pointShortMass (blobPairProfile ρ σ) ≤ pointShortMass ρ + pointShortMass σ

/-- Neutrality of the supercell: the replicated nuclear charges add up to the
electron number. -/
theorem nuclear_charge_total (M : NeutralMotif Λ) (l : ℕ) :
    letI := M.fintypeSite
    (∑ _j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s) = ((M.q*l^3 : ℕ) : ℝ) := by
  letI := M.fintypeSite
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← M.charge_sum, nsmul_eq_mul]
  push_cast
  ring

/-- Each ordered pair contributes its two endpoints; together they are at
most every label counted `|I|` times. -/
theorem labelPairs_mean_le {N : ℕ} (I : Finset (Fin N)) (m : Fin N → ℝ) (hm : ∀ i ∈ I, 0 ≤ m i) :
    (∑ p ∈ labelPairs I, (m p.1 + m p.2)) ≤ (I.card : ℝ) * ∑ i ∈ I, m i := by
  classical
  let P := labelPairs I
  let Q := P.image Prod.swap
  have hQ : (∑ p ∈ P, m p.2) = ∑ p ∈ Q, m p.1 := by
    rw [Finset.sum_image (fun p _ q _ h => Prod.swap_injective h)]
    rfl
  have disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp hpQ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hpQ
    have h1 : q.2 < q.1 := (Finset.mem_filter.mp hp).2
    have h2 : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    exact lt_asymm h1 h2
  have sub : P ∪ Q ⊆ I ×ˢ I := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a, b⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_product.mpr ⟨b, a⟩
  calc (∑ p ∈ P, (m p.1 + m p.2)) = ∑ p ∈ P ∪ Q, m p.1 := by
        rw [Finset.sum_add_distrib, hQ, Finset.sum_union disj]
    _ ≤ ∑ p ∈ I ×ˢ I, m p.1 := Finset.sum_le_sum_of_subset_of_nonneg sub (fun p hp _ =>
        hm _ (Finset.mem_product.mp hp).1)
    _ = (I.card : ℝ) * ∑ i ∈ I, m i := by
        rw [Finset.sum_product, Finset.mul_sum]
        simp [mul_comm]

/-- **Neutral cancellation of the far mean terms.** Each replaced electron
carries its Ewald mean `m i` against all `N - |I|` exterior electrons and
against all nuclei, whose charges sum to `N`; together with the pair means
(bounded by `PairEwaldSubadditive`) the total is at most zero. -/
theorem neutral_mean_cancellation {N : ℕ} (I : Finset (Fin N)) (m : Fin N → ℝ)
    (hm : ∀ i ∈ I, 0 ≤ m i) (mp : Fin N × Fin N → ℝ)
    (hmp : ∀ p ∈ labelPairs I, mp p ≤ m p.1 + m p.2) (Z : ℝ) (hZ : Z = N) :
    (∑ p ∈ labelPairs I, mp p) + (∑ i ∈ I, ∑ _k ∈ Iᶜ, m i) - (∑ i ∈ I, Z * m i) ≤ 0 := by
  classical
  have h1 := (Finset.sum_le_sum hmp).trans (labelPairs_mean_le I m hm)
  have h2 : (∑ i ∈ I, ∑ _k ∈ Iᶜ, m i) = ((N:ℝ) - I.card) * ∑ i ∈ I, m i := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
    rw [Nat.cast_sub (by simpa using Finset.card_le_univ I), Finset.mul_sum]
  have h3 : (∑ i ∈ I, Z * m i) = (N:ℝ) * ∑ i ∈ I, m i := by rw [hZ, Finset.mul_sum]
  rw [h2, h3]
  nlinarith

/-- **Coulomb comparison of the blob replacement at one configuration.**
With a common pointwise split representative, at every configuration with
distinct electrons away from the nuclei, the classical Coulomb change is at
most minus the crowded-core readout plus the near-nuclear loss plus the blob
self energy. The noncore inside pairs and all inside–exterior pairs keep the
favourable Newton sign; the far mean terms cancel by neutrality. -/
theorem blobCoulombChange_le (hN : NewtonEnclosedMassLaw) (hadd : PairEwaldSubadditive)
    (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G Ĝ : Cell → ℝ}
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) (rep : GreenPointSplitRep (Λ.supercell l hl) G Ĝ)
    (x : SectorConfig (M.q*l^3)) (I C : Finset (Fin (M.q*l^3))) (hC : C ⊆ I)
    (ρ : Fin (M.q*l^3) → Phys → ℝ) (rad : Fin (M.q*l^3) → ℝ)
    (hρ : ∀ i ∈ I, GreenSmear (rad i) (ρ i))
    (ζ : NeutralSmear) {rζ : ℝ} (hζ : GreenSmear rζ ζ.profile) (hcore : ∀ i ∈ C, ρ i = ζ.profile)
    (dist : ∀ i k, i ≠ k → (x k).1 - (x i).1 ≠ 0)
    (nuc : ∀ i j s, (x i).1 - nucleusCell M l hl j s ≠ 0)
    (agree : ∀ i k, i ≠ k → G ((x k).1 - (x i).1) = Ĝ ((x k).1 - (x i).1))
    (agreeN : ∀ i j s, G ((x i).1 - nucleusCell M l hl j s) = Ĝ ((x i).1 - nucleusCell M l hl j s)) :
    blobCoulombChange M l hl G I ρ x ≤
      -corePairReadout (Λ.supercell l hl) G ζ C x + nuclearShortLoss M l hl I ρ x +
        blobSelfEnergy M l hl G I ρ := by
  classical
  letI := M.fintypeSite
  set S := Λ.supercell l hl
  set X := fun i => (x i).1
  obtain ⟨_, split⟩ := rep
  let w := fun (σ : Phys → ℝ) (θ : Cell) => greenPeriodize S (pointShort σ) θ
  let mm := fun (σ : Phys → ℝ) => pointShortMass σ / S.vol
  have volpos : 0 < S.vol := abs_pos.mpr S.det_ne_zero
  have wnn : ∀ (a : ℝ) (σ : Phys → ℝ), GreenSmear a σ → ∀ θ : Cell, θ ≠ 0 → 0 ≤ w σ θ :=
    fun a σ hσ θ hθ => greenPeriodize_nonneg (fun y hy => (pointShort_bounds hN hσ hy).1) hθ
  have mnn : ∀ (a : ℝ) (σ : Phys → ℝ), GreenSmear a σ → 0 ≤ mm σ :=
    fun a σ hσ => div_nonneg (pointShortMass_nonneg hN hσ) volpos.le
  -- the split at a point where `G` agrees with `Ĝ`
  have pt : ∀ (a : ℝ) (σ : Phys → ℝ), GreenSmear a σ → ∀ θ : Cell, θ ≠ 0 → G θ = Ĝ θ →
      smearPotential S G σ θ - G θ = -w σ θ + mm σ := by
    intro a σ hσ θ hθ hGθ
    rw [hGθ, split a σ hσ θ hθ]
    ring
  have pairMem : ∀ p ∈ labelPairs I, p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 < p.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_product.mp h1).1, (Finset.mem_product.mp h1).2, h2⟩
  have pairSmear : ∀ p ∈ labelPairs I, GreenSmear (rad p.1 + rad p.2) (blobPairProfile (ρ p.1) (ρ p.2)) :=
    fun p hp => greenSmear_convolution_data (hρ _ (pairMem p hp).1) (hρ _ (pairMem p hp).2.1)
  -- (1) inside pairs
  have T1 : (∑ p ∈ labelPairs I, (smearPotential S G (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) -
      G (X p.2 - X p.1))) = ∑ p ∈ labelPairs I, (-w (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) +
        mm (blobPairProfile (ρ p.1) (ρ p.2))) := by
    apply Finset.sum_congr rfl
    intro p hp
    have ne := (pairMem p hp).2.2.ne
    exact pt _ _ (pairSmear p hp) _ (dist _ _ ne) (agree _ _ ne)
  -- (2) inside–exterior pairs
  have T2 : (∑ i ∈ I, ∑ k ∈ Iᶜ, (smearPotential S G (ρ i) (X k - X i) - G (X k - X i))) =
      ∑ i ∈ I, ∑ k ∈ Iᶜ, (-w (ρ i) (X k - X i) + mm (ρ i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    have ne : i ≠ k := by rintro rfl; exact (Finset.mem_compl.mp hk) hi
    exact pt _ _ (hρ i hi) _ (dist _ _ ne) (agree _ _ ne)
  -- (3) inside–nuclear pairs
  have T3 : (∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
      (smearPotential S G (ρ i) (X i - nucleusCell M l hl j s) - G (X i - nucleusCell M l hl j s))) =
      ∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        (-w (ρ i) (X i - nucleusCell M l hl j s) + mm (ρ i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro s _
    rw [pt _ _ (hρ i hi) _ (nuc i j s) (agreeN i j s)]
  -- the nuclear means: neutrality
  have nucMean : (∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * mm (ρ i)) =
      ∑ i ∈ I, ((M.q*l^3 : ℕ) : ℝ) * mm (ρ i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← nuclear_charge_total M l]
    simp only [Finset.sum_mul]
  have nucSplit : (∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
      (-w (ρ i) (X i - nucleusCell M l hl j s) + mm (ρ i))) =
      -nuclearShortLoss M l hl I ρ x + ∑ i ∈ I, ((M.q*l^3 : ℕ) : ℝ) * mm (ρ i) := by
    rw [← nucMean]
    simp only [nuclearShortLoss, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rfl
  -- signs
  have extSign : (∑ i ∈ I, ∑ k ∈ Iᶜ, (-w (ρ i) (X k - X i) + mm (ρ i))) ≤
      ∑ i ∈ I, ∑ _k ∈ Iᶜ, mm (ρ i) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro k hk
    have ne : i ≠ k := by rintro rfl; exact (Finset.mem_compl.mp hk) hi
    linarith [wnn _ _ (hρ i hi) _ (dist _ _ ne)]
  have coreSub : labelPairs C ⊆ labelPairs I := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨a, b⟩ := Finset.mem_product.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC a, hC b⟩, h2⟩
  have pairW : -(∑ p ∈ labelPairs I, w (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1)) ≤
      -(∑ p ∈ labelPairs C, w (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1)) := by
    apply neg_le_neg
    apply Finset.sum_le_sum_of_subset_of_nonneg coreSub
    intro p hp _
    exact wnn _ _ (pairSmear p hp) _ (dist _ _ (pairMem p hp).2.2.ne)
  -- the core readout in split form
  have coreEq : corePairReadout S G ζ C x =
      ∑ p ∈ labelPairs C, (w (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) - mm (blobPairProfile (ρ p.1) (ρ p.2))) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpI := coreSub hp
    have hc1 := hcore _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hc2 := hcore _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have e := pt _ _ (pairSmear p hpI) _ (dist _ _ (pairMem p hpI).2.2.ne) (agree _ _ (pairMem p hpI).2.2.ne)
    have blob : radialBlobPair S G ζ (X p.2) (X p.1) =
        smearPotential S G (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) := by
      rw [radialBlobPair_eq S hG, symmetricSmearPair_eq_greenPhysicalConvolution S hG ζ hζ, hc1, hc2]
      rfl
    change G (X p.2 - X p.1) - radialBlobPair S G ζ (X p.2) (X p.1) = _
    rw [blob]
    linarith
  have coreMean : 0 ≤ ∑ p ∈ labelPairs C, mm (blobPairProfile (ρ p.1) (ρ p.2)) :=
    Finset.sum_nonneg fun p hp => mnn _ _ (pairSmear p (coreSub hp))
  -- the mean terms
  have means := neutral_mean_cancellation I (fun i => mm (ρ i)) (fun i hi => mnn _ _ (hρ i hi))
    (fun p => mm (blobPairProfile (ρ p.1) (ρ p.2)))
    (fun p hp => by
      have h := hadd _ _ _ _ (hρ _ (pairMem p hp).1) (hρ _ (pairMem p hp).2.1)
      change pointShortMass _ / S.vol ≤ pointShortMass _ / S.vol + pointShortMass _ / S.vol
      rw [← add_div]
      exact div_le_div_of_nonneg_right h volpos.le)
    (((M.q*l^3 : ℕ) : ℝ)) rfl
  have expand : blobCoulombChange M l hl G I ρ x =
      (∑ p ∈ labelPairs I, (-w (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) + mm (blobPairProfile (ρ p.1) (ρ p.2)))) +
        blobSelfEnergy M l hl G I ρ +
        (∑ i ∈ I, ∑ k ∈ Iᶜ, (-w (ρ i) (X k - X i) + mm (ρ i))) -
        (-nuclearShortLoss M l hl I ρ x + ∑ i ∈ I, ((M.q*l^3 : ℕ) : ℝ) * mm (ρ i)) := by
    rw [← T1, ← T2, ← nucSplit, ← T3]
    rfl
  have s1 : (∑ p ∈ labelPairs I, (-w (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) +
      mm (blobPairProfile (ρ p.1) (ρ p.2)))) =
      -(∑ p ∈ labelPairs I, w (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1)) +
        ∑ p ∈ labelPairs I, mm (blobPairProfile (ρ p.1) (ρ p.2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have s2 : (∑ p ∈ labelPairs C, (w (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) -
      mm (blobPairProfile (ρ p.1) (ρ p.2)))) =
      (∑ p ∈ labelPairs C, w (blobPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1)) -
        ∑ p ∈ labelPairs C, mm (blobPairProfile (ρ p.1) (ρ p.2)) := Finset.sum_sub_distrib _ _
  rw [expand, coreEq, s1, s2]
  linarith

private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-- Under the physical Gibbs law, almost surely all electrons are at distinct
positions away from the nuclei, and the Green function agrees with any fixed
a.e. representative at every electron–electron and electron–nucleus
displacement, in both orientations. -/
theorem GibbsCell.ae_blob_sampling {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) {Ĝ : Cell → ℝ} (hĜ : B.green =ᵐ[μcell] Ĝ) :
    ∀ᵐ x ∂B.configurationLaw,
      (∀ i k, i ≠ k → (x k).1 - (x i).1 ≠ 0) ∧
      (∀ i j s, (x i).1 - nucleusCell M l hl j s ≠ 0) ∧
      (∀ i k, i ≠ k → B.green ((x k).1 - (x i).1) = Ĝ ((x k).1 - (x i).1)) ∧
      (∀ i j s, B.green ((x i).1 - nucleusCell M l hl j s) = Ĝ ((x i).1 - nucleusCell M l hl j s)) := by
  classical
  have null : μcell ({0} : Set Cell) = 0 := by
    by_contra hn
    exact (measure_ne_top μcell Set.univ) (Set.infinite_univ.meas_eq_top ⟨μcell ({0} : Set Cell),hn,fun x _ =>
      le_of_eq (by simp)⟩)
  have off : (fun θ : Cell => if θ=0 then (1:ℝ) else 0) =ᵐ[μcell] (fun _ => 0) := by
    filter_upwards [compl_mem_ae_iff.mpr null] with θ hθ
    simp [show θ ≠ 0 from hθ]
  have neg : (fun θ => B.green (-θ)) =ᵐ[μcell] (fun θ => Ĝ (-θ)) :=
    (Measure.measurePreserving_neg μcell).quasiMeasurePreserving.ae_eq_comp hĜ
  filter_upwards [B.configurationLaw_ac.ae_le (radial_kernel_arguments M l hl hĜ),
    B.configurationLaw_ac.ae_le (radial_kernel_arguments M l hl neg),
    B.configurationLaw_ac.ae_le (radial_kernel_arguments M l hl off)] with x h1 h2 h3
  have offne : ∀ θ : Cell, (if θ = 0 then (1:ℝ) else 0) = 0 → θ ≠ 0 := by
    intro θ h e
    simp [e] at h
  refine ⟨?_, fun i j s => offne _ (h3.2 i j s), ?_, h1.2⟩
  · intro i k ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact offne _ (h3.1 k i h)
    · intro e
      apply offne _ (h3.1 i k h)
      rw [← neg_sub, e, neg_zero]
  · intro i k ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact h1.1 k i h
    · have e := h2.1 i k h
      simp only [neg_sub] at e
      exact e

/-- **Almost-sure Coulomb comparison of the blob replacement** for the
physical Gibbs state. The replaced labels `I`, the core labels `C ⊆ I` and the
blob profiles may depend on the configuration. -/
theorem GibbsCell.ae_blobCoulombChange_le (hN : NewtonEnclosedMassLaw) (hadd : PairEwaldSubadditive)
    {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) {Ĝ : Cell → ℝ}
    (rep : GreenPointSplitRep (Λ.supercell l hl) B.green Ĝ) (ζ : NeutralSmear) {rζ : ℝ}
    (hζ : GreenSmear rζ ζ.profile) :
    ∀ᵐ x ∂B.configurationLaw, ∀ (I C : Finset (Fin (M.q*l^3))), C ⊆ I →
      ∀ (ρ : Fin (M.q*l^3) → Phys → ℝ) (rad : Fin (M.q*l^3) → ℝ),
      (∀ i ∈ I, GreenSmear (rad i) (ρ i)) → (∀ i ∈ C, ρ i = ζ.profile) →
      blobCoulombChange M l hl B.green I ρ x ≤
        -corePairReadout (Λ.supercell l hl) B.green ζ C x + nuclearShortLoss M l hl I ρ x +
          blobSelfEnergy M l hl B.green I ρ := by
  filter_upwards [B.ae_blob_sampling rep.1] with x ⟨dist, nuc, agree, agreeN⟩
  intro I C hC ρ rad hρ hcore
  exact blobCoulombChange_le hN hadd M l hl B.green_eq rep x I C hC ρ rad hρ ζ hζ hcore dist nuc agree agreeN

end ThermalCrystals.PhysicalBoundary
