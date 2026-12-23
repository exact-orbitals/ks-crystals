module

public import ThermalCrystals.OneBodyInverse
public import ThermalCrystals.GibbsLimitExistence
public import ThermalCrystals.GibbsBasicEstimates
public import ThermalCrystals.SpinInsertionBound

/-! # Each spin density at positive temperature has its own potential

Every limit of the density of the electrons of one spin, unless it vanishes, is the density of
non-interacting electrons in a potential (`spin_density_representation`). The proof is the one
for the total density: the signed equation passes to the limit (`IsSpinGibbsLimit.regular_density`),
and the one-body inverse gives the potential (`potential_of_signed_density`). -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}

/-! ## The limit -/

/-- **One lower bound for all limits.** For every mass `q₀ > 0` there is one `m > 0` below the
density of every limit of mass more than `q₀`. -/
theorem spin_density_floor (M : NeutralMotif Λ) (hβ : 0 < β) (S : Finset (Fin 2)) {q₀ : ℝ}
    (hq : 0 < q₀) : ∃ m > (0:ℝ), ∀ t (ν : Measure Cell),
      IsSpinGibbsLimit M β t S ν → q₀ < ν.real univ → ∀ d : C(Cell, ℝ), (∀ x, 0 ≤ d x) →
        ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x)) → ∀ x, m ≤ d x := by
  obtain ⟨η,hη,c,A,K,D,r₀,hc,hA,hK,hD,hr₀,readout⟩ := insertionBound M hβ S q₀ hq
  refine ⟨((c/2)/(A + K*Real.exp (β*max 1 ((4*D/c)^4)/2)))^2, by positivity,
    fun t ν ⟨_,l,hl,B,size,_,weak⟩ mass d hd rep => ?_⟩
  have large : ∀ᶠ j in atTop, q₀ ≤ ((B j).spinMeasure S).real univ := by
    have one := weak 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at one
    exact one.eventually_const_le mass
  exact (floor_of_insertion_bounds Λ hη weak hd rep hc hA hK hD hr₀
    fun x r hr R hR => (((size.eventually (readout x r hr R hR)).and large).mono
      fun j hj => hj.1 (hl j) (B j) hj.2).frequently).2

/-- **Limits of the density of the electrons with spin in `S`.** A limit of positive mass has a
continuous density with a positive lower bound, a Laplacian in `L²` and a signed remainder in
`L³`. -/
theorem IsSpinGibbsLimit.regular_density (hβ : 0 < β) {S : Finset (Fin 2)}
    {t : ∀ l : ℕ, SpinTrace (M.q * l ^ 3)} {ν : Measure Cell} (hν : IsSpinGibbsLimit M β t S ν)
    (pos : ν ≠ 0)
    {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    ∃ (d : C(Cell, ℝ)) (g : Cell → ℝ),
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x)) ∧
      (∃ m > (0:ℝ), ∀ x, m ≤ d x) ∧ IsLaplacian Λ d g ∧ MemLp g 2 μcell ∧
      MemLp (fun x => g x + 4 * nuclear Λ M G x * d x) 3 μcell := by
  obtain ⟨_,l,hl,B,size,-,weak⟩ := id hν
  have hG₂ := periodicGreen_memLp_two hG
  obtain ⟨U,K,est⟩ := (gibbs_basicEstimates M hβ).regular_density hβ hG hG₂
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (size.eventually est)
  have tail (j : ℕ) := hJ (j+J) (Nat.le_add_left J j) (hl _) (B _).toMixture ⟨_, rfl⟩ S
  choose R cubic cap eqn using fun j => (tail j).2
  obtain ⟨d,g,rep,bounds,lap,hg,signed⟩ := regular_density_limit Λ (nuclear_l2 Λ M hG₂)
    (fun j => ((B (j+J)).toMixture.measurable_spinDensity S).aestronglyMeasurable)
    (fun j => (tail j).1.mono fun x hx => ⟨ENNReal.toReal_nonneg,hx⟩) cubic cap eqn
    (fun h => ((weak h).comp (tendsto_add_atTop_nat J)).congr fun j =>
      (B (j+J)).toMixture.spinDensity_test S h)
  have mass : 0 < ν.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr pos) (measure_ne_top ν univ)
  obtain ⟨m,hm,floor⟩ := spin_density_floor M hβ S (half_pos mass)
  exact ⟨d,g,rep,⟨m,hm,floor t ν hν (half_lt_self mass) d bounds rep⟩,lap,hg,signed⟩

/-! ## The potential -/

/-- **The potential of a density with a signed remainder.** Let `n` be continuous with a positive
lower bound, a Laplacian `g` in `L²` and `g + 4 V n` in `L³`, where `V` is the nuclear potential.
Then a Kato potential `v` in weak `L³` represents `n`, and `v + V` lies in `L³`. The potential is
unique up to the chemical potential, and no potential in `L³` represents `n`. -/
theorem potential_of_signed_density (hβ : 0 < β) {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (M : NeutralMotif Λ) (n : C(Cell, ℝ)) {g : Cell → ℝ}
    (floor : ∃ m > (0:ℝ), ∀ x, m ≤ n x) (lap : IsLaplacian Λ n g) (hg : MemLp g 2 μcell)
    (signed : MemLp (fun x => g x + 4 * nuclear Λ M G x * n x) 3 μcell) :
    ∃ v : Cell → ℝ, Kato Λ v ∧ WeakCellL3 Λ v ∧ Nonempty (BlochFDRep Λ β 0 v n) ∧
      MemLp (fun x => v x + nuclear Λ M G x) 3 μcell ∧
      (∀ w μ, Kato Λ w → Nonempty (BlochFDRep Λ β μ w n) → w =ᵐ[μcell] fun x => v x + μ) ∧
      ∀ w μ, MemLp w 3 μcell → ¬ Nonempty (BlochFDRep Λ β μ w n) := by
  obtain ⟨v,hv,rep,residual,unique⟩ := (one_body_inverse Λ n.continuous floor lap hg).1 β hβ
  have cubic := Ground.ground_nuclear_remainder n.continuous floor signed residual
  obtain ⟨weak,pole⟩ := nuclear_weak_not_strong_cubic M hG
  refine ⟨v, kato_of_memLp Λ (s := 2) (by norm_num) (by simpa using hv),
    by simpa using (weakCellL3_of_memLp Λ cubic).sub weak, rep, cubic, unique,
    fun w μ hw W => pole (((cubic.sub hw).add (memLp_const μ)).ae_eq ?_)⟩
  filter_upwards [unique w μ (kato_of_memLp Λ (s := 3) (by norm_num) (by simpa using hw)) W]
    with x hx
  simp only [Pi.add_apply, Pi.sub_apply, hx]
  ring

/-- A potential represents the density `n` of one spin exactly when it represents `2 n` with the
occupations of both spins. -/
theorem nonempty_spinBlochFDRep_iff {μ : ℝ} {v n : Cell → ℝ} :
    Nonempty (SpinBlochFDRep Λ β μ v n) ↔ Nonempty (BlochFDRep Λ β μ v fun x => 2 * n x) := by
  have occupation (ε : ℝ) : fd β μ ε = 2 * spinOccupation β μ ε := by
    rw [fd, spinOccupation, mul_one_div]
  have fibre {κ : Fin 3 → ℝ} (E : Eigenbasis Λ v κ) (θ : Cell) : fibreDensity β μ E θ =
      2 * ∑' i, spinOccupation β μ (E.ε i) * ‖E.φ i θ‖ ^ 2 := by
    simp only [fibreDensity, occupation, mul_assoc, tsum_mul_left]
  constructor <;> rintro ⟨B⟩
  · refine ⟨⟨B.E, fun κ hκ θ => ?_, ?_, ?_⟩⟩
    · simpa only [occupation, mul_assoc] using (B.summable κ hκ θ).mul_left 2
    · simpa only [fibre] using B.integrable.const_mul 2
    · filter_upwards [B.density] with θ h
      simp only [fibre, integral_const_mul, ← h]
      ring
  · refine ⟨⟨B.E, fun κ hκ θ => ?_, ?_, ?_⟩⟩
    · simpa only [occupation, mul_assoc, summable_mul_left_iff (two_ne_zero (α := ℝ))] using
        B.summable κ hκ θ
    · simpa only [fibre, integrable_const_mul_iff (isUnit_iff_ne_zero.2 (two_ne_zero (α := ℝ)))]
        using B.integrable
    · filter_upwards [B.density] with θ h
      simp only [fibre, integral_const_mul] at h
      linarith

/-- **Representation of each spin density at positive temperature.** Let `ν` be a limit of the
density of the electrons of one spin, not zero, and let `V` be the nuclear potential of a periodic
Green function `G`. Then `ν` has a continuous density `n` with a positive minimum and second
derivatives in `L²`. A Kato potential `v` in weak `L³` represents `n` at `(β, 0)`, with the
occupations of one spin, and `v + V` is in `L³`. Every Kato potential that represents `n` at
`(β, μ)` equals `v + μ`, and no potential in `L³` represents `n`. -/
theorem spin_density_representation {Λ : Lattice} (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) {β : ℝ} (hβ : 0 < β) (t : ∀ l : ℕ, SpinTrace (M.q * l ^ 3))
    (s : Fin 2) (ν : Measure Cell) (hν : IsSpinGibbsLimit M β t {s} ν) (pos : ν ≠ 0) :
    ∃ (n : C(Cell, ℝ)) (v : Cell → ℝ),
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)) ∧
      (∃ m > (0:ℝ), ∀ x, m ≤ n x) ∧ InW2p Λ 2 n ∧
      Kato Λ v ∧ WeakCellL3 Λ v ∧ Nonempty (SpinBlochFDRep Λ β 0 v n) ∧
      MemLp (fun x => v x + nuclear Λ M G x) 3 μcell ∧
      (∀ w μ, Kato Λ w → Nonempty (SpinBlochFDRep Λ β μ w n) → w =ᵐ[μcell] fun x => v x + μ) ∧
      ∀ w μ, MemLp w 3 μcell → ¬ Nonempty (SpinBlochFDRep Λ β μ w n) := by
  obtain ⟨n,g,rep,⟨m,hm,floor⟩,lap,hg,signed⟩ := hν.regular_density hβ pos hG
  obtain ⟨v,potential⟩ :=
    potential_of_signed_density hβ hG M ⟨fun x => 2 * n x, by fun_prop⟩ (g := fun x => 2 * g x)
      ⟨m, hm, fun x => by change m ≤ 2 * n x; linarith [floor x]⟩ (isLaplacian_smul 2 lap)
      (hg.const_mul 2) ((signed.const_mul 2).ae_eq (.of_forall fun x => by
        simp only [ContinuousMap.coe_mk]; ring))
  refine ⟨n, v, rep, ⟨m,hm,floor⟩, ⟨n.continuous.memLp_of_hasCompactSupport (.of_compactSpace _),
    g, lap, hg⟩, ?_⟩
  simp only [nonempty_spinBlochFDRep_iff]
  exact potential

/-- Every density limit is the sum of a limit for spin up and a limit for spin down. The proof takes
the limit of the pair of spin densities, which is one measure on `Cell × Fin 2`. -/
theorem IsGibbsLimit.exists_spin_limits {t : ∀ l : ℕ, SpinTrace (M.q * l ^ 3)} {ν : Measure Cell}
    (hν : IsGibbsLimit M β t ν) :
    ∃ ρ : Fin 2 → Measure Cell, (∀ s, IsSpinGibbsLimit M β t {s} (ρ s)) ∧ ν = ρ 0 + ρ 1 := by
  obtain ⟨_, l, hl, B, size, trace, weak⟩ := hν
  have fin (j : ℕ) (S : Finset (Fin 2)) : IsFiniteMeasure ((B j).spinMeasure S) := by
    have : IsFiniteMeasure (B j).toMixture.primitiveMeasure :=
      (⟨by simp [(B j).mass]⟩ : IsFiniteMeasure (B j).primitiveMeasure)
    exact isFiniteMeasure_of_le _ ((B j).toMixture.spinMeasure_le S)
  have add (j : ℕ) : (B j).spinMeasure {0} + (B j).spinMeasure {1} = (B j).primitiveMeasure :=
    (B j).toMixture.spinMeasure_add
  have tag (s : Fin 2) : Measurable fun x : Cell => (x, s) := measurable_prodMk_right
  let joint (j : ℕ) : Measure (Cell × Fin 2) :=
    ∑ s : Fin 2, ((B j).spinMeasure {s}).map (·, s)
  have mass (j : ℕ) : joint j univ = ENNReal.ofReal M.q := by
    simp only [joint, Fin.sum_univ_two, add_apply, Measure.map_apply (tag _) .univ,
      preimage_univ]
    rw [← add_apply, add, (B j).mass, ENNReal.ofReal_natCast]
  obtain ⟨φ, ρ, _, hφ, -, lim⟩ :=
    measure_tendsto_subseq joint (Nat.cast_pos.mpr M.q_pos) mass
  let part (s : Fin 2) : Measure Cell := (ρ.restrict {p | p.2 = s}).map Prod.fst
  have conv (s : Fin 2) (f : C(Cell, ℝ)) :
      Tendsto (fun j => ∫ θ, f θ ∂(B (φ j)).spinMeasure {s}) atTop (𝓝 (∫ θ, f θ ∂part s)) := by
    let F : C(Cell × Fin 2, ℝ) := ⟨fun p => if p.2 = s then f p.1 else 0, by
      have clopen : IsClopen {p : Cell × Fin 2 | p.2 = s} :=
        (isClopen_discrete {s}).preimage continuous_snd
      exact continuous_if (fun p hp => by simp [clopen.frontier_eq] at hp)
        (by fun_prop) continuousOn_const⟩
    have left (j : ℕ) : (∫ p, F p ∂joint j) = ∫ θ, f θ ∂(B j).spinMeasure {s} := by
      have int (t : Fin 2) : Integrable F (((B j).spinMeasure {t}).map (·, t)) :=
        F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      simp only [joint]
      rw [integral_finsetSum_measure fun t _ => int t, Finset.sum_eq_single s]
      · rw [integral_map (tag s).aemeasurable F.continuous.aestronglyMeasurable]
        simp [F]
      · intro t _ hts
        rw [integral_map (tag t).aemeasurable F.continuous.aestronglyMeasurable]
        simp [F, hts]
      · simp
    have right : (∫ p, F p ∂ρ) = ∫ θ, f θ ∂part s := by
      rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
        ← integral_indicator (measurableSet_eq_fun measurable_snd measurable_const)]
      simp only [indicator_apply, mem_ofPred_eq]
      rfl
    simpa only [left, right] using lim F
  refine ⟨part, fun s => ⟨inferInstance, _, fun j => hl (φ j), fun j => B (φ j),
    size.comp hφ.tendsto_atTop, fun j => trace (φ j), conv s⟩, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have int (μ : Measure Cell) [IsFiniteMeasure μ] : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add_measure (int _) (int _)]
  refine tendsto_nhds_unique ((weak f.toContinuousMap).comp hφ.tendsto_atTop)
    (((conv 0 f.toContinuousMap).add (conv 1 f.toContinuousMap)).congr fun j => ?_)
  simp only [Function.comp_apply, ← add]
  exact (integral_add_measure (int _) (int _)).symm

end ThermalCrystals.Interacting
