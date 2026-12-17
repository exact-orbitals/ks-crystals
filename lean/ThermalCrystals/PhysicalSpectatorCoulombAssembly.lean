import ThermalCrystals.PhysicalSpectatorCoulombKernel
import ThermalCrystals.PhysicalSpectatorResidualAssembly
import ThermalCrystals.ElectronicKernelSampling
import ThermalCrystals.Uniqueness.Fourier
import ThermalCrystals.PhysicalSpectatorCommutatorBound
import ThermalCrystals.SpectatorInterpolationProof

/-! # The Coulomb commutator bound from the relocation cost of the Gibbs law

This file reduces `CollarCoulombCommutatorBound` to one configuration-space
estimate, `CollarRelocationCost`: the Gibbs expectation of the relocation cost is
bounded uniformly in the supercell and in the inserted position.

The operator part is in `PhysicalSpectatorCoulombKernel.lean`. Here:
* the actual Green function is almost everywhere even, so the configuration
  Coulomb energy has an exactly relabelling-symmetric measurable representative;
* the per-ket bound is summed with the canonical weights, and the commutator
  vectors are built in `L²`.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace ENNReal ContDiff Laplacian
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator GateKinetic AdjointCoulomb

private abbrev Tag := Cell × Fin 2
private local instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private local instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-! ## The actual Green function is even -/

theorem periodicGreen_ae_even {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) :
    ∀ᵐ x ∂μcell, G (-x) = G x := by
  obtain ⟨H, hH, _, heven⟩ := periodicGreen_exists S
  have hGi : Integrable (fun θ => (G θ : ℂ)) μcell := Integrable.ofReal hG.1
  have hHi : Integrable (fun θ => (H θ : ℂ)) μcell := Integrable.ofReal hH.1
  have hc (n : Fin 3 → ℤ) : coeff (fun θ => (G θ : ℂ) - (H θ : ℂ)) n =
      coeff (fun θ => (G θ : ℂ)) n - coeff (fun θ => (H θ : ℂ)) n := by
    unfold coeff
    simp_rw [mul_sub]
    apply integral_sub
    · exact hGi.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun θ => (norm_mFourier_apply (-n) θ).le)
    · exact hHi.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun θ => (norm_mFourier_apply (-n) θ).le)
  have he := Uniqueness.ae_zero_of_coeff_zero (hGi.sub hHi) (fun n => by
    change coeff (fun θ => (G θ : ℂ) - (H θ : ℂ)) n = 0
    rw [hc, periodicGreen_coeff hG, periodicGreen_coeff hH, sub_self])
  have GH : G =ᵐ[μcell] H := by
    filter_upwards [he] with θ hθ
    exact Complex.ofReal_injective (sub_eq_zero.mp hθ)
  have neg : ∀ᵐ x ∂μcell, G (-x) = H (-x) :=
    (Measure.measurePreserving_neg μcell).quasiMeasurePreserving.ae GH
  filter_upwards [GH, neg, heven] with x h1 h2 h3
  rw [h2, h3, h1]

/-- A measurable, exactly even representative of a periodic Green function. -/
def evenGreen {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (θ : Cell) : ℝ :=
  (hG.1.aestronglyMeasurable.mk G θ + hG.1.aestronglyMeasurable.mk G (-θ)) / 2

theorem evenGreen_measurable {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) :
    Measurable (evenGreen hG) := by
  have m := hG.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  exact (m.add (m.comp measurable_neg)).div_const 2

theorem evenGreen_neg {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (θ : Cell) :
    evenGreen hG (-θ) = evenGreen hG θ := by
  simp only [evenGreen, neg_neg]; ring

theorem evenGreen_ae {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) :
    evenGreen hG =ᵐ[μcell] G := by
  have hm := hG.1.aestronglyMeasurable.ae_eq_mk
  have hneg : ∀ᵐ x ∂μcell, G (-x) = hG.1.aestronglyMeasurable.mk G (-x) :=
    (Measure.measurePreserving_neg μcell).quasiMeasurePreserving.ae hm
  filter_upwards [hm, hneg, periodicGreen_ae_even hG] with x h1 h2 h3
  simp only [evenGreen, ← h1, ← h2, h3]; ring

/-! ## Relabelling symmetry of the configuration energy -/

private theorem pair_sum_symm {N : ℕ} (F : Fin N → Fin N → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j ∈ Finset.Iio i, F i j = ((∑ i, ∑ j, F i j) - ∑ i, F i i) / 2 := by
  classical
  have split (i : Fin N) : ∑ j, F i j = ∑ j ∈ Finset.Iio i, F i j + F i i + ∑ j ∈ Finset.Ioi i, F i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j => ¬ j < i) (fun j => j = i)]
    have e1 : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
    have e2 : (Finset.univ.filter fun j => ¬ j < i).filter (fun j => j = i) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨lt_irrefl _, rfl⟩
    have e3 : (Finset.univ.filter fun j => ¬ j < i).filter (fun j => ¬ j = i) = Finset.Ioi i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      · intro h; exact ⟨not_lt.mpr h.le, (ne_of_lt h).symm⟩
    rw [e1, e2, e3, Finset.sum_singleton]; ring
  have swap : ∑ i, ∑ j ∈ Finset.Ioi i, F i j = ∑ i, ∑ j ∈ Finset.Iio i, F i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi, Finset.mem_Iio] at hp ⊢; exact hp
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi, Finset.mem_Iio] at hp ⊢; exact hp
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; exact hF _ _
  simp_rw [split, Finset.sum_add_distrib, swap]
  ring

private theorem pair_sum_perm {N : ℕ} (F : Fin N → Fin N → ℝ) (hF : ∀ i j, F i j = F j i)
    (σ : Equiv.Perm (Fin N)) :
    ∑ i, ∑ j ∈ Finset.Iio i, F (σ i) (σ j) = ∑ i, ∑ j ∈ Finset.Iio i, F i j := by
  rw [pair_sum_symm _ (fun i j => hF _ _), pair_sum_symm _ hF]
  congr 2
  · rw [Equiv.sum_comp σ (fun i => ∑ j, F i (σ j))]
    exact Finset.sum_congr rfl (fun i _ => Equiv.sum_comp σ (F i))
  · exact Equiv.sum_comp σ (fun i => F i i)

/-- For an even kernel the configuration energy is exactly relabelling symmetric. -/
theorem coulomb_perm_of_even {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (heven : ∀ θ, G (-θ) = G θ) (σ : Equiv.Perm (Fin (M.q*l^3)))
    (x : SectorConfig (M.q*l^3)) : coulomb M l hl G (x ∘ σ) = coulomb M l hl G x := by
  classical
  let _ := M.fintypeSite
  unfold coulomb
  dsimp only
  congr 1
  · exact pair_sum_perm (fun i j => G ((x i).1 - (x j).1))
      (fun i j => by rw [← heven, neg_sub]) σ
  · exact Equiv.sum_comp σ (fun i => ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * G ((x i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a))))

theorem coulomb_measurable_of {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : Measurable G) : Measurable (coulomb M l hl G) := by
  classical
  let _ := M.fintypeSite
  unfold coulomb
  dsimp only
  fun_prop


/-! ## The relocation cost in every particle sector -/

/-- Spectator damping weight read from a periodic cell profile. -/
def cellWeight (ε : ℝ) (c : Cell → ℝ) {n : ℕ} (y : SectorConfig n) : ℝ :=
  Real.exp (-ε * ∑ i, c (y i).1 ^ 4)

/-- The relocation cost in every particle sector (zero on the vacuum). -/
def slotRelocCostAll : {N : ℕ} → (SectorConfig N → ℝ) → (Tag → ℝ) → Set Cell → Set Cell → ℝ →
    (Cell → ℝ) → Tag → SectorConfig N → ℝ≥0∞
  | 0, _, _, _, _, _, _, _ => fun _ => 0
  | _+1, V, v, E, K, ε, c, x₀ => slotRelocCost V v E K (cellWeight ε c) x₀

theorem allProbe_commutator_bound (S : Lattice) {N : ℕ} (V : SectorConfig N → ℝ)
    (hVm : Measurable V) (sym : ∀ (σ : Equiv.Perm (Fin N)) q, V (q ∘ σ) = V q)
    (f g u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) (E K : Set Cell) (hE : MeasurableSet E)
    (hK : MeasurableSet K) (hsupp : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ E → u t = 0)
    (hfK : ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ K → f x = 0)
    (v : Tag → ℝ) (hg : ∀ᵐ x ∂spaceSpinMeasure S, g x = (v x : ℂ) * f x)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (ψ Vψ : FermionSpace S N)
    (hV : Vψ.val =ᵐ[fermionConfigMeasure S N] fun q => (V q : ℂ) * ψ.val q) :
    (∫⁻ q, ‖(V q : ℂ) * (allProbeColumn S u hu (fun n => sectorDamping S n hε hh hp) ψ f).val q -
        (allProbeColumn S u hu (fun n => sectorDamping S n hε hh hp) Vψ f).val q -
        (allProbeColumn S u hu (fun n => sectorDamping S n hε hh hp) ψ g).val q‖ₑ^2
        ∂fermionConfigMeasure S N) ≤
      ∫⁻ x₀, ‖f x₀‖ₑ^2 * ∫⁻ q, slotRelocCostAll V v E K ε (fun θ => h (pos θ)) x₀ q * ‖ψ.val q‖ₑ^2
        ∂fermionConfigMeasure S N ∂spaceSpinMeasure S := by
  cases N with
  | zero =>
    have e : ∀ q : SectorConfig 0,
        (V q : ℂ) * (allProbeColumn S u hu (fun n => sectorDamping S n hε hh hp) ψ f).val q -
          (allProbeColumn S u hu (fun n => sectorDamping S n hε hh hp) Vψ f).val q -
          (allProbeColumn S u hu (fun n => sectorDamping S n hε hh hp) ψ g).val q =
        (V q : ℂ) * (0 : SpaceSpinL2 S 0) q - (0 : SpaceSpinL2 S 0) q - (0 : SpaceSpinL2 S 0) q :=
      fun q => rfl
    simp_rw [e]
    refine le_of_eq_of_le (lintegral_eq_zero_of_ae_eq_zero ?_) (zero_le)
    filter_upwards [Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S 0)] with q hq
    rw [hq]
    simp
  | succ n =>
    exact damped_commutator_ket_bound S V hVm sym f g u hu E K hE hK hsupp hfK v hg hε hh hp ψ Vψ hV

theorem slotRelocCostAll_congr (S : Lattice) {N : ℕ} {V V' : SectorConfig N → ℝ}
    (hVV : V =ᵐ[fermionConfigMeasure S N] V') (v : Tag → ℝ) (E K : Set Cell) (ε : ℝ) (c : Cell → ℝ) :
    ∀ᵐ x₀ ∂spaceSpinMeasure S,
      slotRelocCostAll V v E K ε c x₀ =ᵐ[fermionConfigMeasure S N] slotRelocCostAll V' v E K ε c x₀ := by
  cases N with
  | zero => exact ae_of_all _ (fun _ => ae_of_all _ (fun _ => rfl))
  | succ n =>
    have h1 : ∀ᵐ t ∂spaceSpinMeasure S, ∀ᵐ y ∂fermionConfigMeasure S n,
        V (frozenTag 0 y t) = V' (frozenTag 0 y t) :=
      Measure.ae_ae_of_ae_prod ((frozenTag_preserving S n).quasiMeasurePreserving.ae hVV)
    filter_upwards [h1] with x₀ hx₀
    have A : ∀ᵐ q ∂fermionConfigMeasure S (n+1),
        slotRelocTerm V v E K (cellWeight ε c) x₀ q = slotRelocTerm V' v E K (cellWeight ε c) x₀ q := by
      filter_upwards [hVV, (kernelTail_qmp S n).ae hx₀] with q h1 h2
      simp only [slotRelocTerm, h1, h2]
    have each : ∀ i : Fin (n+1), ∀ᵐ q ∂fermionConfigMeasure S (n+1),
        slotRelocTerm V v E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) =
          slotRelocTerm V' v E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) := fun i =>
      (kernelPerm_preserving S _).quasiMeasurePreserving.ae A
    filter_upwards [ae_all_iff.2 each] with q hq
    change ∑ i : Fin (n+1), slotRelocTerm V v E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) =
      ∑ i : Fin (n+1), slotRelocTerm V' v E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i)
    exact Finset.sum_congr rfl (fun i _ => hq i)

/-- The canonical configuration law integrates any nonnegative observable
spectrally, without measurability of the observable. -/
theorem GibbsCell.configurationLaw_lintegral {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ}
    {hl : 1 ≤ l} (B : GibbsCell M β l hl) (F : SectorConfig (M.q*l^3) → ℝ≥0∞) :
    (∫⁻ q, F q ∂B.configurationLaw) = ∑' j, ENNReal.ofReal (canonicalGibbs B.levels j) *
      ∫⁻ q, F q * ‖B.ψ j q‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
  rw [GibbsCell.configurationLaw, lintegral_sum_measure]
  refine tsum_congr (fun j => ?_)
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hm : AEMeasurable (fun x => ENNReal.ofReal (‖B.ψ j x‖^2))
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) :=
    ((Lp.aestronglyMeasurable (B.ψ j)).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hm
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine lintegral_congr (fun q => ?_)
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]

theorem coulomb_tsum_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : ℕ → α → ℝ≥0∞) :
    ∑' j, ∫⁻ a, g j a ∂μ ≤ ∫⁻ a, ∑' j, g j a ∂μ := by
  refine ENNReal.tsum_le_of_sum_range_le (fun n => ?_)
  have fin : ∀ n, ∑ j ∈ Finset.range n, ∫⁻ a, g j a ∂μ ≤ ∫⁻ a, ∑ j ∈ Finset.range n, g j a ∂μ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      calc _ ≤ (∫⁻ a, ∑ j ∈ Finset.range k, g j a ∂μ) + ∫⁻ a, g k a ∂μ := by gcongr
        _ ≤ _ := le_lintegral_add _ _
  exact (fin n).trans (lintegral_mono (fun a => Summable.sum_le_tsum _ (fun _ _ => zero_le) CompleteLattice.summable))

theorem coulomb_real_tsum_of_ennreal {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑' j, ENNReal.ofReal (a j) ≤ ENNReal.ofReal B) : Summable a ∧ ∑' j, a j ≤ B := by
  have hne : ∑' j, ENNReal.ofReal (a j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable a := by
    have hs' : Summable (fun j => (a j).toNNReal) := ENNReal.tsum_coe_ne_top_iff_summable.mp hne
    have := NNReal.summable_coe.mpr hs'
    simpa [Real.coe_toNNReal _ (h0 _)] using this
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_tsum_of_nonneg h0 hs]
  exact h


/-! ## The collar relocation cost and the reduction -/

theorem projection_closedBall_eq (S : Lattice) {A r : ℝ} (hA : 0 ≤ A)
    (fit : A < greenInjectivityRadius S) (hr : r ≤ A) :
    greenProjection S '' closedBall 0 r = chartSection S A ⁻¹' closedBall 0 r := by
  obtain ⟨_, right, left, _⟩ := chartSection_spec S hA fit
  ext θ
  constructor
  · rintro ⟨y, hy, rfl⟩
    change chartSection S A (greenProjection S y) ∈ closedBall 0 r
    rw [left y (closedBall_subset_closedBall hr hy)]; exact hy
  · intro hθ
    exact ⟨chartSection S A θ, hθ, right θ⟩

/-- The relocation cost of the floor probe on the actual Gibbs cell: actual
configuration Coulomb energy, bare poles `v_K = finiteCoulomb a Rn` read in the
chart of radius `4R`, donor set the image of `closedBall 0 R`, spectator count
in the image of `closedBall 0 (3R)`, and the collar damping weight. -/
def collarRelocCost {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) {R : ℝ} (hR : 0 < R) (ε : ℝ) {m : ℕ} (a : Fin m → ℝ) (Rn : Fin m → Phys)
    (x₀ : Tag) : SectorConfig (M.q*l^3) → ℝ≥0∞ :=
  slotRelocCostAll (coulomb M l hl B.green)
    (fun x => finiteCoulomb a Rn (chartSection (Λ.supercell l hl) (4*R) x.1))
    (greenProjection (Λ.supercell l hl) '' closedBall 0 R)
    (greenProjection (Λ.supercell l hl) '' closedBall 0 (3*R)) ε
    (collarField (Λ.supercell l hl) (mul_pos two_pos hR)) x₀

/-- **The collar relocation cost.** For a fixed
finite set of bare nuclear poles, the canonical expectation of the relocation
cost is bounded uniformly in the supercell, for almost every inserted position
in the image of the ball of radius `3R`. Written out, for such `x₀`:

`E Σ_i 1_E(x_i) (1 + N_K(x̂_i)) J(x̂_i)² |V(x[i↦x₀]) − V(x) − v_K(x₀)|² ≤ C²`,

with `V` the actual configuration Coulomb energy, `J = exp(−ε Σ c⁴)` the collar
damping of the spectators, `E` the donor ball and `K` the probe ball. This is
a statement about the configuration law only; no operator enters. -/
def CollarRelocationCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (a : Fin m → ℝ) (Rn : Fin m → Phys) (C : ℝ), 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      ∀ᵐ x₀ ∂spaceSpinMeasure (Λ.supercell l hl),
        x₀.1 ∈ greenProjection (Λ.supercell l hl) '' ball 0 (3*R) →
        (∫⁻ q, collarRelocCost M B hR ε a Rn x₀ q ∂B.configurationLaw) ≤ ENNReal.ofReal (C^2)

/-- **`CollarCoulombCommutatorBound` from the collar relocation cost.** The
kernel formula, the `(N_K+1)` insertion bound, Cauchy–Schwarz in the removed
position and the Gibbs-weighted assembly are proved; the bound on the
configuration-law expectation is the only input. -/
theorem collarCoulombCommutatorBound_of_relocation {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hcost : CollarRelocationCost Λ M β) : CollarCoulombCommutatorBound Λ M β := by
  intro R hR ε hε0 Kd
  have hε : 0 ≤ ε := hε0.le
  obtain ⟨m, a, Rn, C, hC, hev⟩ := hcost R hR ε hε0
  refine ⟨m, a, Rn, C, hC, ?_⟩
  filter_upwards [hev, eventually_chart_fits Λ (R := R)] with l hl1 fitl
  intro hl B pos hp hpos s u hu _hus hsupp _hkin φ hφ hc hsφ hb f
  let S := Λ.supercell l hl
  have fit := fitl hl
  have hA : (0:ℝ) ≤ 4*R := by positivity
  let μ := fermionConfigMeasure S (M.q*l^3)
  let μ1 := spaceSpinMeasure S
  -- a measurable, exactly symmetric representative of the configuration energy
  let V' := coulomb M l hl (evenGreen B.green_eq)
  have hV'm : Measurable V' := coulomb_measurable_of M l hl (evenGreen_measurable B.green_eq)
  have sym : ∀ (σ : Equiv.Perm (Fin (M.q*l^3))) q, V' (q ∘ σ) = V' q :=
    coulomb_perm_of_even M l hl (evenGreen_neg B.green_eq)
  have hVV : coulomb M l hl B.green =ᵐ[μ] V' :=
    coulomb_congr_ae M l hl (evenGreen_ae B.green_eq).symm
  -- the probes
  let vK : Phys → ℝ := finiteCoulomb a Rn
  let g := chartMode S (4*R) s (fun x => (vK x : ℂ) * φ x)
  let v : Tag → ℝ := fun x => vK (chartSection S (4*R) x.1)
  let E := greenProjection S '' closedBall 0 R
  let K := greenProjection S '' closedBall 0 (3*R)
  have hE : MeasurableSet E := by
    change MeasurableSet (greenProjection S '' closedBall 0 R)
    rw [projection_closedBall_eq S hA fit (by linarith)]
    exact (chartSection_spec S hA fit).1 measurableSet_closedBall
  have hK : MeasurableSet K := by
    change MeasurableSet (greenProjection S '' closedBall 0 (3*R))
    rw [projection_closedBall_eq S hA fit (by linarith)]
    exact (chartSection_spec S hA fit).1 measurableSet_closedBall
  have hφL : MemLp φ 2 (volume.restrict (closedBall (0:Phys) (4*R))) := test_memLp hφ.continuous hc _
  obtain ⟨hΔ, hΔc, _⟩ := laplacian_complex_test hφ hc
  have hL : MemLp (fun x => -(1/2 : ℂ) * Δ φ x) 2 (volume.restrict (closedBall (0:Phys) (4*R))) :=
    test_memLp (continuous_const.mul hΔ) hΔc.mul_left _
  have hvL : MemLp (fun x => (vK x : ℂ) * φ x) 2 (volume.restrict (closedBall (0:Phys) (4*R))) := by
    have := (coulombTest_memLp a Rn (A := 4*R) hφ hc).sub hL
    convert this using 1
    funext x
    simp [coulombTest, vK]
  have chart_zero (t : Tag) (ht : t.1 ∉ greenProjection S '' ball 0 (3*R)) :
      chartFun S (4*R) s φ t = 0 := by
    unfold chartFun
    split_ifs
    · by_cases hin : chartSection S (4*R) t.1 ∈ closedBall (0:Phys) (4*R)
      · rw [indicator_of_mem hin]
        by_contra hne
        apply ht
        refine ⟨chartSection S (4*R) t.1, hsφ (subset_tsupport _ hne), (chartSection_spec S hA fit).2.1 _⟩
      · exact indicator_of_notMem hin _
    · rfl
  have hfB : ∀ᵐ x ∂μ1, x.1 ∉ greenProjection S '' ball 0 (3*R) → f x = 0 := by
    filter_upwards [chartMode_ae S hA fit s hφL] with x hx hxK
    change chartMode S (4*R) s φ x = 0
    rw [hx, chart_zero x hxK]
  have hfK : ∀ᵐ x ∂μ1, x.1 ∉ K → f x = 0 := by
    filter_upwards [hfB] with x hx hxK
    exact hx (fun h => hxK (image_mono ball_subset_closedBall h))
  have hg : ∀ᵐ x ∂μ1, g x = (v x : ℂ) * f x := by
    filter_upwards [chartMode_ae S hA fit s hφL, chartMode_ae S hA fit s hvL] with x h1 h2
    change chartMode S (4*R) s (fun x => (vK x : ℂ) * φ x) x = _ * chartMode S (4*R) s φ x
    rw [h1, h2]
    unfold chartFun
    split_ifs
    · by_cases hin : chartSection S (4*R) x.1 ∈ closedBall (0:Phys) (4*R)
      · rw [indicator_of_mem hin, indicator_of_mem hin]
      · rw [indicator_of_notMem hin, indicator_of_notMem hin, mul_zero]
    · rw [mul_zero]
  -- the weight
  have hw : (fun θ => collarBump (mul_pos two_pos hR) (pos θ)) = collarField S (mul_pos two_pos hR) :=
    funext hpos
  -- per-ket bound
  let Jf := fun n => sectorDamping S n hε hb hp
  let W (j : ℕ) : FermionSpace S (M.q*l^3) := ⟨B.wardCoulombKet j, B.wardCoulombKet_fermionic j⟩
  have hVj (j : ℕ) : (W j).val =ᵐ[μ] fun q => (V' q : ℂ) * (B.fermionKet j).val q := by
    filter_upwards [B.wardCoulombKet_ae j, hVV] with q h1 h2
    change B.wardCoulombKet j q = _
    rw [h1, h2]; rfl
  let Z (j : ℕ) (q : SectorConfig (M.q*l^3)) : ℂ :=
    (V' q : ℂ) * (allProbeColumn S u hu Jf (B.fermionKet j) f).val q -
      (allProbeColumn S u hu Jf (W j) f).val q - (allProbeColumn S u hu Jf (B.fermionKet j) g).val q
  let X (j : ℕ) := ∫⁻ q, ‖Z j q‖ₑ^2 ∂μ
  let cost (x₀ : Tag) := collarRelocCost M B hR ε a Rn x₀
  let cost' (x₀ : Tag) := slotRelocCostAll V' v E K ε (collarField S (mul_pos two_pos hR)) x₀
  have ket (j : ℕ) : X j ≤ ∫⁻ x₀, ‖f x₀‖ₑ^2 * ∫⁻ q, cost' x₀ q * ‖B.ψ j q‖ₑ^2 ∂μ ∂μ1 := by
    have := allProbe_commutator_bound S V' hV'm sym f g u hu E K hE hK hsupp hfK v hg hε hb hp
      (B.fermionKet j) (W j) (hVj j)
    rw [hw] at this
    exact this
  have congr_cost : ∀ᵐ x₀ ∂μ1, cost' x₀ =ᵐ[μ] cost x₀ :=
    slotRelocCostAll_congr S hVV.symm v E K ε _
  -- Gibbs sum
  let p (j : ℕ) := canonicalGibbs B.levels j
  have gibbs : ∑' j, ENNReal.ofReal (p j) * X j ≤ ENNReal.ofReal (C^2) * ENNReal.ofReal (‖f‖^2) := by
    calc ∑' j, ENNReal.ofReal (p j) * X j
        ≤ ∑' j, ∫⁻ x₀, ENNReal.ofReal (p j) * (‖f x₀‖ₑ^2 * ∫⁻ q, cost' x₀ q * ‖B.ψ j q‖ₑ^2 ∂μ) ∂μ1 := by
          refine Summable.tsum_le_tsum (fun j => ?_) CompleteLattice.summable CompleteLattice.summable
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact ket j
      _ ≤ ∫⁻ x₀, ∑' j, ENNReal.ofReal (p j) * (‖f x₀‖ₑ^2 * ∫⁻ q, cost' x₀ q * ‖B.ψ j q‖ₑ^2 ∂μ) ∂μ1 :=
          coulomb_tsum_lintegral_le _ _
      _ ≤ ∫⁻ x₀, ‖f x₀‖ₑ^2 * ENNReal.ofReal (C^2) ∂μ1 := by
          refine lintegral_mono_ae ?_
          filter_upwards [hl1 hl B, congr_cost, hfB] with x₀ hb1 hb2 hb3
          have law : ∑' j, ENNReal.ofReal (p j) * ∫⁻ q, cost' x₀ q * ‖B.ψ j q‖ₑ^2 ∂μ =
              ∫⁻ q, cost x₀ q ∂B.configurationLaw := by
            rw [B.configurationLaw_lintegral]
            refine tsum_congr (fun j => ?_)
            congr 1
            refine lintegral_congr_ae ?_
            filter_upwards [hb2] with q hq
            rw [hq]
          simp_rw [mul_left_comm (ENNReal.ofReal (p _))]
          rw [ENNReal.tsum_mul_left, law]
          by_cases hx : x₀.1 ∈ greenProjection S '' ball 0 (3*R)
          · gcongr
            exact hb1 hx
          · rw [hb3 hx]; simp
      _ = ENNReal.ofReal (C^2) * ENNReal.ofReal (‖f‖^2) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm, ← kernel_lintegral_norm_sq f]
          congr 1
          refine lintegral_congr (fun x => ?_)
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have finite (j : ℕ) : X j < ⊤ := by
    have hp0 : 0 < p j := canonicalGibbs_pos _ _
    have le1 : ENNReal.ofReal (p j) * X j ≤ ENNReal.ofReal (C^2) * ENNReal.ofReal (‖f‖^2) :=
      (CompleteLattice.summable.le_tsum (f := fun j => ENNReal.ofReal (p j) * X j) j (fun _ _ => zero_le)).trans gibbs
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by simpa using hp0)] at le1
    exact (not_le.mpr (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) le1
  have mZ (j : ℕ) : Measurable (Z j) :=
    (((Complex.measurable_ofReal.comp hV'm).mul (Lp.stronglyMeasurable _).measurable).sub
      (Lp.stronglyMeasurable _).measurable).sub (Lp.stronglyMeasurable _).measurable
  have memZ (j : ℕ) : MemLp (Z j) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (mZ j).aestronglyMeasurable).mpr
      ⟨((mZ j).norm.pow_const 2).aestronglyMeasurable, ?_⟩
    change ∫⁻ q, ‖‖Z j q‖^2‖ₑ ∂μ < ⊤
    refine lt_of_eq_of_lt (lintegral_congr (fun q => ?_)) (finite j)
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  let Bg (j : ℕ) := B.dampedTransferKet u hu hε hb hp g j
  refine ⟨fun j => (memZ j).toLp (Z j) + Bg j, fun j => ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add ((memZ j).toLp (Z j)) (Bg j), (memZ j).coeFn_toLp, hVV] with q h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp only [Z, Bg, GibbsCell.dampedTransferKet]
    ring
  · have norm_eq (j : ℕ) : ENNReal.ofReal (p j * ‖(memZ j).toLp (Z j) + Bg j - Bg j‖^2) =
        ENNReal.ofReal (p j) * X j := by
      rw [add_sub_cancel_right, ENNReal.ofReal_mul (canonicalGibbs_pos _ _).le,
        ← kernel_lintegral_norm_sq]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [(memZ j).coeFn_toLp] with q hq
      rw [hq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have bound := coulomb_real_tsum_of_ennreal (a := fun j => p j * ‖(memZ j).toLp (Z j) + Bg j - Bg j‖^2)
      (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _)) (sq_nonneg (C * ‖f‖))
      (by
        simp_rw [norm_eq]
        refine gibbs.trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow])
    exact bound

/-- The warm-floor readouts from the collar relocation cost: one hypothesis
of `eventualSpectatorReadouts_of_coulomb` is replaced by `CollarRelocationCost`. -/
theorem eventualSpectatorReadouts_of_relocation {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (hGN : SpectatorInterpolation) (hN : NewtonEnclosedMassLaw)
    (hP : NewtonPotentialPoisson) (hW : HarmonicWeylLaw) (hcost : CollarRelocationCost Λ M β) :
    EventualSpectatorReadouts Λ M β :=
  eventualSpectatorReadouts_of_coulomb M hβ hGN hN hP hW
    (collarCoulombCommutatorBound_of_relocation M hcost)

/-- **The warm floor from the collar relocation cost**, with the interpolation
input discharged by `spectatorInterpolation`. -/
theorem eventualSpectatorReadouts_of_relocationCost {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson)
    (hW : HarmonicWeylLaw) (hcost : CollarRelocationCost Λ M β) :
    EventualSpectatorReadouts Λ M β :=
  eventualSpectatorReadouts_of_relocation M hβ spectatorInterpolation hN hP hW hcost

end ThermalCrystals.PhysicalBoundary
