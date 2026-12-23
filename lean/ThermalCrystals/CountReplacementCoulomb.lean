module

public import ThermalCrystals.GibbsRadialCorePairGain
public import ThermalCrystals.GibbsShortRangeGreenTransfer
public import ThermalCrystals.SmearedChargePair
public import ThermalCrystals.GibbsExteriorSampling
public import ThermalCrystals.ElectronicKernelSampling
public import ThermalCrystals.CellMeasure

/-! # The change of the classical Coulomb energy at one configuration

The trial replaces each electron `i` in the set `I` inside the ball by a smeared unit charge `ρ_i`
centred at its position. The classical change of the Coulomb energy, `bumpCoulombChange`, has four
parts: the repulsion of the inside pairs, the self energy of the smeared charges, the repulsion
between inside and outside electrons, and the attraction to the nuclei.

Every smeared potential is written as `G - w + m`, where `w ≥ 0` is the periodized difference of
the point and the smeared potential, and `m ≥ 0` is a constant. The constants cancel by
neutrality: per inside electron they appear `(n-1) + (N-n) - ∑ Z = -1` times. For pairs of
electrons `w` has the favourable sign, and it is kept only for the pairs in the inner ball. For
the nuclei it gives the loss of nuclear attraction. The result is

`bumpCoulombChange ≤ -(gain of the pairs in the inner ball) + nuclearShortLoss + bumpSelfEnergy`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped Convolution

namespace ThermalCrystals.Interacting

variable {Λ : Lattice}

/-- The pairs `i < j` of labels in `I`. -/
def labelPairs {N : ℕ} (I : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (I ×ˢ I).filter fun p => p.1 < p.2

/-- The periodic potential of the unit charge smeared by `ρ`, at the displacement `θ`. -/
def smearPotential (S : Lattice) (G : Cell → ℝ) (ρ : Phys → ℝ) (θ : Cell) : ℝ :=
  greenConvolution S G (greenPeriodize S ρ) θ

theorem smearPotential_congr_ae (S : Lattice) {G G' : Cell → ℝ} (h : G =ᵐ[μcell] G')
    (ρ : Phys → ℝ) (θ : Cell) :
    smearPotential S G ρ θ = smearPotential S G' ρ θ := by
  unfold smearPotential greenConvolution
  have hmp : MeasurePreserving (fun ζ : Cell => θ + -ζ) μcell μcell :=
    (measurePreserving_add_left μcell θ).comp (Measure.measurePreserving_neg μcell)
  refine integral_congr_ae ((ae_cellMeasure_iff S).mpr
    ((hmp.quasiMeasurePreserving.ae_eq_comp h).mono fun ζ hζ => ?_))
  have hζ' : G (θ + -ζ) = G' (θ + -ζ) := hζ
  dsimp only
  rw [sub_eq_add_neg, hζ']

/-- Torus position of a replicated nucleus. -/
def nucleusCell (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (j : Fin 3 → Fin l) (s : M.Site) : Cell :=
  toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j s))

/-- **The change of the classical Coulomb energy** at the configuration `x` when the electrons in
`I` are replaced by smeared charges with the profiles `ρ`. -/
def bumpCoulombChange (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    (I : Finset (Fin (M.q*l^3))) (ρ : Fin (M.q*l^3) → Phys → ℝ) (x : SectorConfig (M.q*l^3)) : ℝ :=
  letI := M.fintypeSite
  let S := Λ.supercell l hl
  let X := fun i => (x i).1
  (∑ p ∈ labelPairs I, (smearPotential S G (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) - G (X p.2 - X p.1))) +
    (∑ i ∈ I, smearPotential S G (bumpPairProfile (ρ i) (ρ i)) 0 / 2) +
    (∑ i ∈ I, ∑ k ∈ Iᶜ, (smearPotential S G (ρ i) (X k - X i) - G (X k - X i))) -
    (∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
      (smearPotential S G (ρ i) (X i - nucleusCell M l hl j s) - G (X i - nucleusCell M l hl j s)))

/-- The loss of nuclear attraction: the periodized differences of the point and the smeared
potential at the nuclei. -/
def nuclearShortLoss (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (I : Finset (Fin (M.q*l^3))) (ρ : Fin (M.q*l^3) → Phys → ℝ) (x : SectorConfig (M.q*l^3)) : ℝ :=
  letI := M.fintypeSite
  ∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
    greenPeriodize (Λ.supercell l hl) (pointShort (ρ i)) ((x i).1 - nucleusCell M l hl j s)

/-- The self energy `½ ∑_i ∫∫ G ρ_i ρ_i` of the smeared charges. -/
def bumpSelfEnergy (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    (I : Finset (Fin (M.q*l^3))) (ρ : Fin (M.q*l^3) → Phys → ℝ) : ℝ :=
  ∑ i ∈ I, smearPotential (Λ.supercell l hl) G (bumpPairProfile (ρ i) (ρ i)) 0 / 2

/-- The decrease of the repulsion of the pairs in `C` when both charges are smeared with the
profile `ζ`. -/
def innerPairGain (S : Lattice) (G : Cell → ℝ) (ζ : NeutralSmear) {N : ℕ}
    (C : Finset (Fin N)) (x : SectorConfig N) : ℝ :=
  ∑ p ∈ labelPairs C, (G ((x p.2).1 - (x p.1).1) - radialBumpPair S G ζ (x p.2).1 (x p.1).1)

/-- One representative `Ĝ` of the periodic Green function for which `Ĝ = (smeared potential) + w -
m` holds at every point except the origin, for every smeared charge. -/
def GreenPointSplitRep (S : Lattice) (G Ĝ : Cell → ℝ) : Prop :=
  G =ᵐ[μcell] Ĝ ∧
    ∀ (a : ℝ) (ρ : Phys → ℝ), GreenSmear a ρ → ∀ θ : Cell, θ ≠ 0 →
      Ĝ θ = smearPotential S G ρ θ + greenPeriodize S (pointShort ρ) θ - pointShortMass ρ / S.vol

/-- Neutrality: the nuclear charges of the supercell add up to the number of electrons. -/
theorem nuclear_charge_total (M : NeutralMotif Λ) (l : ℕ) :
    letI := M.fintypeSite
    (∑ _j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s) = ((M.q*l^3 : ℕ) : ℝ) := by
  let := M.fintypeSite
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← M.charge_sum, nsmul_eq_mul]
  push_cast
  ring

/-- Summed over the pairs in `I`, the terms `m_i + m_j` give at most `|I| ∑_i m_i`. -/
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

/-- **The constants cancel by neutrality.** Each inside electron has its constant with all `N -
|I|` outside electrons and with nuclei of total charge `N`. Together with the constants of the
inside pairs the sum is not positive. -/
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

/-- **The change of the classical Coulomb energy at one configuration** with distinct electrons
away from the nuclei. It is at most minus the gain of the pairs in `C`, plus the loss of nuclear
attraction, plus the self energy. -/
theorem bumpCoulombChange_le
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
    bumpCoulombChange M l hl G I ρ x ≤
      -innerPairGain (Λ.supercell l hl) G ζ C x + nuclearShortLoss M l hl I ρ x +
        bumpSelfEnergy M l hl G I ρ := by
  classical
  let := M.fintypeSite
  set S := Λ.supercell l hl
  set X := fun i => (x i).1
  obtain ⟨_, split⟩ := rep
  let w := fun (σ : Phys → ℝ) (θ : Cell) => greenPeriodize S (pointShort σ) θ
  let mm := fun (σ : Phys → ℝ) => pointShortMass σ / S.vol
  have volpos : 0 < S.vol := abs_pos.mpr S.det_ne_zero
  have wnn : ∀ (a : ℝ) (σ : Phys → ℝ), GreenSmear a σ → ∀ θ : Cell, θ ≠ 0 → 0 ≤ w σ θ :=
    fun a σ hσ θ hθ => greenPeriodize_nonneg (fun y hy => (pointShort_bounds hσ hy).1) hθ
  have mnn : ∀ (a : ℝ) (σ : Phys → ℝ), GreenSmear a σ → 0 ≤ mm σ :=
    fun a σ hσ => div_nonneg (pointShortMass_nonneg hσ) volpos.le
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
  have pairSmear : ∀ p ∈ labelPairs I, GreenSmear (rad p.1 + rad p.2) (bumpPairProfile (ρ p.1) (ρ p.2)) :=
    fun p hp => greenSmear_convolution_data (hρ _ (pairMem p hp).1) (hρ _ (pairMem p hp).2.1)
  -- (1) inside pairs
  have T1 : (∑ p ∈ labelPairs I, (smearPotential S G (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) -
      G (X p.2 - X p.1))) = ∑ p ∈ labelPairs I, (-w (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) +
        mm (bumpPairProfile (ρ p.1) (ρ p.2))) := by
    apply Finset.sum_congr rfl
    intro p hp
    have ne := (pairMem p hp).2.2.ne
    exact pt _ _ (pairSmear p hp) _ (dist _ _ ne) (agree _ _ ne)
  --   -- (2) pairs of an inside and an outside electron
  have T2 : (∑ i ∈ I, ∑ k ∈ Iᶜ, (smearPotential S G (ρ i) (X k - X i) - G (X k - X i))) =
      ∑ i ∈ I, ∑ k ∈ Iᶜ, (-w (ρ i) (X k - X i) + mm (ρ i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    have ne : i ≠ k := by rintro rfl; exact (Finset.mem_compl.mp hk) hi
    exact pt _ _ (hρ i hi) _ (dist _ _ ne) (agree _ _ ne)
  --   -- (3) inside electrons and nuclei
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
  --   -- the constants of the nuclei: neutrality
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
  have pairW : -(∑ p ∈ labelPairs I, w (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1)) ≤
      -(∑ p ∈ labelPairs C, w (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1)) := by
    apply neg_le_neg
    apply Finset.sum_le_sum_of_subset_of_nonneg coreSub
    intro p hp _
    exact wnn _ _ (pairSmear p hp) _ (dist _ _ (pairMem p hp).2.2.ne)
  --   -- the gain of the pairs in `C`
  have coreEq : innerPairGain S G ζ C x =
      ∑ p ∈ labelPairs C, (w (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) - mm (bumpPairProfile (ρ p.1) (ρ p.2))) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpI := coreSub hp
    have hc1 := hcore _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hc2 := hcore _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have e := pt _ _ (pairSmear p hpI) _ (dist _ _ (pairMem p hpI).2.2.ne) (agree _ _ (pairMem p hpI).2.2.ne)
    have blob : radialBumpPair S G ζ (X p.2) (X p.1) =
        smearPotential S G (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) := by
      rw [radialBumpPair_eq S hG, symmetricSmearPair_eq_greenConvolution S hG ζ hζ, hc1, hc2]
      rfl
    change G (X p.2 - X p.1) - radialBumpPair S G ζ (X p.2) (X p.1) = _
    rw [blob]
    linarith
  have coreMean : 0 ≤ ∑ p ∈ labelPairs C, mm (bumpPairProfile (ρ p.1) (ρ p.2)) :=
    Finset.sum_nonneg fun p hp => mnn _ _ (pairSmear p (coreSub hp))
  --   -- the constants
  have means := neutral_mean_cancellation I (fun i => mm (ρ i)) (fun i hi => mnn _ _ (hρ i hi))
    (fun p => mm (bumpPairProfile (ρ p.1) (ρ p.2)))
    (fun p hp => by
      have h := (pointShortMass_pair (hρ _ (pairMem p hp).1) (hρ _ (pairMem p hp).2.1)).le
      change pointShortMass _ / S.vol ≤ pointShortMass _ / S.vol + pointShortMass _ / S.vol
      rw [← add_div]
      exact div_le_div_of_nonneg_right h volpos.le)
    (((M.q*l^3 : ℕ) : ℝ)) rfl
  have expand : bumpCoulombChange M l hl G I ρ x =
      (∑ p ∈ labelPairs I, (-w (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) + mm (bumpPairProfile (ρ p.1) (ρ p.2)))) +
        bumpSelfEnergy M l hl G I ρ +
        (∑ i ∈ I, ∑ k ∈ Iᶜ, (-w (ρ i) (X k - X i) + mm (ρ i))) -
        (-nuclearShortLoss M l hl I ρ x + ∑ i ∈ I, ((M.q*l^3 : ℕ) : ℝ) * mm (ρ i)) := by
    rw [← T1, ← T2, ← nucSplit, ← T3]
    rfl
  have s1 : (∑ p ∈ labelPairs I, (-w (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) +
      mm (bumpPairProfile (ρ p.1) (ρ p.2)))) =
      -(∑ p ∈ labelPairs I, w (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1)) +
        ∑ p ∈ labelPairs I, mm (bumpPairProfile (ρ p.1) (ρ p.2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have s2 : (∑ p ∈ labelPairs C, (w (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1) -
      mm (bumpPairProfile (ρ p.1) (ρ p.2)))) =
      (∑ p ∈ labelPairs C, w (bumpPairProfile (ρ p.1) (ρ p.2)) (X p.2 - X p.1)) -
        ∑ p ∈ labelPairs C, mm (bumpPairProfile (ρ p.1) (ρ p.2)) := Finset.sum_sub_distrib _ _
  rw [expand, coreEq, s1, s2]
  linarith

/-- In the Gibbs state, almost surely the electrons are at distinct positions away from the
nuclei, and the Green function agrees with a given representative at all displacements between
electrons and between electrons and nuclei. -/
theorem GibbsCell.ae_bump_sampling {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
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

/-- **The change of the classical Coulomb energy, almost surely in the Gibbs state.** The set `I`
of replaced electrons, the subset `C` and the profiles may depend on the configuration. -/
theorem GibbsCell.ae_bumpCoulombChange_le
    {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) {Ĝ : Cell → ℝ}
    (rep : GreenPointSplitRep (Λ.supercell l hl) B.green Ĝ) (ζ : NeutralSmear) {rζ : ℝ}
    (hζ : GreenSmear rζ ζ.profile) :
    ∀ᵐ x ∂B.configurationLaw, ∀ (I C : Finset (Fin (M.q*l^3))), C ⊆ I →
      ∀ (ρ : Fin (M.q*l^3) → Phys → ℝ) (rad : Fin (M.q*l^3) → ℝ),
      (∀ i ∈ I, GreenSmear (rad i) (ρ i)) → (∀ i ∈ C, ρ i = ζ.profile) →
      bumpCoulombChange M l hl B.green I ρ x ≤
        -innerPairGain (Λ.supercell l hl) B.green ζ C x + nuclearShortLoss M l hl I ρ x +
          bumpSelfEnergy M l hl B.green I ρ := by
  filter_upwards [B.ae_bump_sampling rep.1] with x ⟨dist, nuc, agree, agreeN⟩
  intro I C hC ρ rad hρ hcore
  exact bumpCoulombChange_le M l hl B.green_eq rep x I C hC ρ rad hρ ζ hζ hcore dist nuc agree agreeN

end ThermalCrystals.Interacting
