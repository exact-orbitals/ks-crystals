import ThermalCrystals.SharedTaggedHessianCoulombTerm

/-! # The Coulomb relocation cost without anchors and shells

`CoulombRelocationCost` averages the window-counted `L²` costs of the
relocation kernels over the anchors of each count shell and sums over shells.
The anchors enter only through their pointwise density bound
`(8·2^j)⁻¹ Σ_k |g_{jsk}|² ≤ P`, and the shells only through the bounded
overlap `Σ_j G_j² ≤ 5`. Exchanging the relocated tag with the new position
(`tagSwap`, a measure-preserving involution of configuration × tag) turns the
cost into one Gibbs average of the **relocation profile**

`Γ_V(x) = ∫_{r ∈ U} |V(x with tag 0 moved to r) - V(x)|² dr`,  `U = countWindow y (a/2)`,

weighted by `(1 + n_U(x))·θ(x₀)²` (`relocProfileCost`). This is proved for
an arbitrary a.e.-measurable potential `V`, so the profile bound may be split
additively over any decomposition of the Coulomb energy. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

/-! ## The tag-swap involution -/

section Swap

variable {N : ℕ}

/-- Move tag `0` to the extra position and record its old position. -/
def tagSwap (hN : 1 ≤ N) (p : SectorConfig N × (Cell × Fin 2)) : SectorConfig N × (Cell × Fin 2) :=
  (Function.update p.1 ⟨0, hN⟩ p.2, p.1 ⟨0, hN⟩)

theorem tagSwap_involutive (hN : 1 ≤ N) (p : SectorConfig N × (Cell × Fin 2)) :
    tagSwap hN (tagSwap hN p) = p := by
  obtain ⟨q, r⟩ := p
  simp [tagSwap]

theorem measurable_tagSwap (hN : 1 ≤ N) : Measurable (tagSwap hN) :=
  measurable_update'.prodMk ((measurable_pi_apply _).comp measurable_fst)

/-- `tagSwap` as a measurable equivalence. -/
def tagSwapEquiv (hN : 1 ≤ N) : SectorConfig N × (Cell × Fin 2) ≃ᵐ SectorConfig N × (Cell × Fin 2) where
  toFun := tagSwap hN
  invFun := tagSwap hN
  left_inv := tagSwap_involutive hN
  right_inv := tagSwap_involutive hN
  measurable_toFun := measurable_tagSwap hN
  measurable_invFun := measurable_tagSwap hN

private theorem coordinate_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun p : (α × β) × α => ((p.2, p.1.2), p.1.1))
      ((μ.prod ν).prod μ) ((μ.prod ν).prod μ) := by
  have h1 := measurePreserving_prodAssoc μ ν μ
  have h2 : MeasurePreserving (Prod.swap : α × (β × α) → (β × α) × α) (μ.prod (ν.prod μ)) ((ν.prod μ).prod μ) :=
    Measure.measurePreserving_swap
  have h3 : MeasurePreserving (Prod.map (Prod.swap : β × α → α × β) id) ((ν.prod μ).prod μ) ((μ.prod ν).prod μ) :=
    (Measure.measurePreserving_swap).prod (MeasurePreserving.id μ)
  exact (h3.comp (h2.comp h1))

theorem measurePreserving_tagSwap (S : Lattice) (hN : 1 ≤ N) :
    MeasurePreserving (tagSwap hN) ((fermionConfigMeasure S N).prod (spaceSpinMeasure S))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  let μ := spaceSpinMeasure S
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) 0)
  have he : MeasurePreserving e (fermionConfigMeasure S (n+1)) (μ.prod (fermionConfigMeasure S n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  have h0 : MeasurePreserving (Prod.map e id) ((fermionConfigMeasure S (n+1)).prod μ)
      ((μ.prod (fermionConfigMeasure S n)).prod μ) := he.prod (MeasurePreserving.id μ)
  have h1 : MeasurePreserving (Prod.map e.symm id) ((μ.prod (fermionConfigMeasure S n)).prod μ)
      ((fermionConfigMeasure S (n+1)).prod μ) := he.symm.prod (MeasurePreserving.id μ)
  have hT := h1.comp ((coordinate_swap μ (fermionConfigMeasure S n)).comp h0)
  convert hT using 1
  funext p
  obtain ⟨q, r⟩ := p
  simp only [Function.comp_apply, Prod.map_apply, id_eq, tagSwap]
  refine Prod.ext ?_ rfl
  change Function.update q 0 r = frozenTag 0 (q ∘ Fin.succ) r
  rw [frozenTag_zero_update]

/-- **Tag swap.** Exchanging the relocated tag with the new position
preserves iterated integrals over configuration × tag. -/
theorem lintegral_tagSwap (S : Lattice) (hN : 1 ≤ N) (F : SectorConfig N × (Cell × Fin 2) → ℝ≥0∞)
    (hF : AEMeasurable F ((fermionConfigMeasure S N).prod (spaceSpinMeasure S))) :
    (∫⁻ q, ∫⁻ r, F (q, r) ∂spaceSpinMeasure S ∂fermionConfigMeasure S N) =
      ∫⁻ x, ∫⁻ r, F (Function.update x ⟨0, hN⟩ r, x ⟨0, hN⟩) ∂spaceSpinMeasure S ∂fermionConfigMeasure S N := by
  have hm := measurePreserving_tagSwap S hN
  have hF' : AEMeasurable (F ∘ tagSwap hN) ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    hF.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
  rw [← lintegral_prod F hF, ← hm.lintegral_comp_emb (tagSwapEquiv hN).measurableEmbedding F]
  exact lintegral_prod _ hF'

/-- The relocation map is quasi measure preserving. -/
theorem quasiMeasurePreserving_update_zero (S : Lattice) (hN : 1 ≤ N) :
    QuasiMeasurePreserving (fun p : SectorConfig N × (Cell × Fin 2) => Function.update p.1 ⟨0, hN⟩ p.2)
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) (fermionConfigMeasure S N) :=
  Measure.quasiMeasurePreserving_fst.comp (measurePreserving_tagSwap S hN).quasiMeasurePreserving

theorem relocKernel_aestronglyMeasurable (S : Lattice) (hN : 1 ≤ N) {V : SectorConfig N → ℝ}
    (hV : AEStronglyMeasurable V (fermionConfigMeasure S N)) (g : Mode S) (θ : C(Cell,ℝ))
    (u : FermionSpace S N) :
    AEStronglyMeasurable (relocKernel S hN V g θ u) ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) := by
  have hq := quasiMeasurePreserving_update_zero S hN
  have v1 : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => V p.1)
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    hV.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have v2 : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => V (Function.update p.1 ⟨0, hN⟩ p.2))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) := hV.comp_quasiMeasurePreserving hq
  have dv : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) =>
      ((V p.1 - V (Function.update p.1 ⟨0, hN⟩ p.2) : ℝ) : ℂ))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (v1.sub v2)
  have hg : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => g (p.1 ⟨0, hN⟩))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    ((Lp.stronglyMeasurable g).comp_measurable ((measurable_pi_apply _).comp measurable_fst)).aestronglyMeasurable
  have hθ : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => ((θ p.2.1 : ℝ) : ℂ))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    (Complex.continuous_ofReal.comp (θ.continuous.comp (continuous_fst.comp continuous_snd))).aestronglyMeasurable
  have hu : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => u.val (Function.update p.1 ⟨0, hN⟩ p.2))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    (Lp.aestronglyMeasurable u.val).comp_quasiMeasurePreserving hq
  exact ((dv.mul hg).mul hθ).mul hu

/-- Moving one tag changes a region count by at most one. -/
theorem taggedCount_update_le (U : Set Cell) (x : SectorConfig N) (i : Fin N) (r : Cell × Fin 2) :
    taggedCount U (Function.update x i r) ≤ 1 + taggedCount U x := by
  classical
  have he (z : SectorConfig N) : taggedCount U z = ∑ k, U.indicator (fun _ => (1:ℝ)) (z k).1 := by
    simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]
  rw [he, he, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have rest : ∑ k ∈ Finset.univ.erase i, U.indicator (fun _ => (1:ℝ)) ((Function.update x i r k).1) =
      ∑ k ∈ Finset.univ.erase i, U.indicator (fun _ => (1:ℝ)) (x k).1 :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [rest]
  have h1 : U.indicator (fun _ => (1:ℝ)) ((Function.update x i r i).1) ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have h2 : 0 ≤ U.indicator (fun _ => (1:ℝ)) (x i).1 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  linarith

theorem taggedCount_mono {U U' : Set Cell} (h : U ⊆ U') (x : SectorConfig N) :
    taggedCount U x ≤ taggedCount U' x := by
  classical
  have he (V : Set Cell) (z : SectorConfig N) : taggedCount V z = ∑ k, V.indicator (fun _ => (1:ℝ)) (z k).1 := by
    simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]
  rw [he, he]
  exact Finset.sum_le_sum fun k _ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

end Swap

/-! ## Elementary `ℝ≥0∞` bounds -/

theorem ofReal_integral_le_lintegral_of_ae_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ)
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

theorem finset_sum_lintegral_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-! ## Potential relocation kernels on the Gibbs columns -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- The relocation kernel of any potential `V` on the shell-gated Gibbs column. -/
def GibbsCell.potReloc (B : GibbsCell M β l hl) (V : SectorConfig N → ℝ) (y : Phys) {a : ℝ} (ha : 0 < a)
    (g : Mode S) (j t : ℕ) : SectorConfig N × (Cell × Fin 2) → ℂ :=
  relocKernel S (particles_pos M hl) V g (physicalCountProfile S y (div_pos ha four_pos)).val
    (physicalShell S N (physicalCountProfile S y ha).val j (B.fermionKet t))

/-- The window-counted `L²` cost of the relocation kernel of `V`. -/
def GibbsCell.potRelocCost (B : GibbsCell M β l hl) (V : SectorConfig N → ℝ) (y : Phys) {a : ℝ}
    (ha : 0 < a) (U : Set Cell) (g : Mode S) (j t : ℕ) : ℝ :=
  ((N : ℕ) : ℝ) * ∫ q, taggedCount U q *
    (∫ x, ‖B.potReloc V y ha g j t (q, x)‖^2 ∂spaceSpinMeasure S) ∂fermionConfigMeasure S N

/-- A potential on every Gibbs cell. -/
abbrev CellPotential (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Type :=
  ∀ (l : ℕ) (hl : 1 ≤ l), GibbsCell M β l hl → SectorConfig (M.q*l^3) → ℝ

/-- `CoulombRelocationCost` for an arbitrary potential. -/
def PotentialRelocationCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (V : CellPotential Λ M β)
    (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∀ P : ℝ, ∃ A C : ℝ, 0 ≤ C ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ) (Q : ShellAnchors B y ha),
      AnchorAdmissible Q.g Q.hg P →
        (∀ j s kk t, MemLp (B.potReloc (V l hl B) y ha (Q.g j s kk) j t) 2
          ((fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)).prod (spaceSpinMeasure (Λ.supercell l hl)))) ∧
        ∑ j ∈ Finset.range (2*(M.q*l^3)+2), ((8*2^j : ℕ) : ℝ)⁻¹ * ∑ s : Fin 2, ∑ kk : Fin (8*2^j),
          ∑ t ∈ Finset.range J, canonicalGibbs B.levels t * B.potRelocCost (V l hl B) y ha (Q.E j s kk) (Q.g j s kk) j t ≤
          A + C * W l hl B y a ha J k

/-! ## The relocation profile -/

/-- **Relocation profile.** The squared change of `V` when tag `0` moves to a
point of `U`, integrated over the new position and spin. -/
def relocProfile (S' : Lattice) {n : ℕ} (hN : 1 ≤ n) (V : SectorConfig n → ℝ) (U : Set Cell)
    (x : SectorConfig n) : ℝ≥0∞ :=
  ∫⁻ r, (Prod.fst ⁻¹' U).indicator (fun r => ‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2) r ∂spaceSpinMeasure S'

/-- The Gibbs-column cost of the relocation profile: tag `0` carries the
cutoff `θ_{a/4}²`, and the window count of `countWindow y (a/2)` is paid once. -/
def GibbsCell.relocProfileCost (B : GibbsCell M β l hl) (V : SectorConfig N → ℝ) (y : Phys) {a : ℝ}
    (ha : 0 < a) (t : ℕ) : ℝ≥0∞ :=
  ((N : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((1 + taggedCount (countWindow S y (a/2)) x) *
      ((physicalCountProfile S y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2) *
    relocProfile S (particles_pos M hl) V (countWindow S y (a/2)) x * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S N

/-- **Relocation profile cost (anchor-free form of `PotentialRelocationCost`).**
The Gibbs average of the relocation profile of `V` on every small window is
at most `A + C·W`, uniformly in the supercell, the centre and the truncation. -/
def RelocationProfileCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (V : CellPotential Λ M β)
    (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∃ A C : ℝ, 0 ≤ C ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) * B.relocProfileCost (V l hl B) y ha t ≤
        ENNReal.ofReal (A + C * W l hl B y a ha J k)

/-! ## The swap bound for one anchor family -/

theorem enorm_complex_real (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

theorem enorm_sq_eq (z : ℂ) : ‖z‖ₑ^2 = ENNReal.ofReal (‖z‖^2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem relocKernel_swap {n : ℕ} (S' : Lattice) (hN : 1 ≤ n) (V : SectorConfig n → ℝ) (g : Mode S')
    (θ : C(Cell,ℝ)) (u : FermionSpace S' n) (x : SectorConfig n) (r : Cell × Fin 2) :
    ‖relocKernel S' hN V g θ u (Function.update x ⟨0, hN⟩ r, x ⟨0, hN⟩)‖ₑ^2 =
      ‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * ‖g r‖ₑ^2 *
        (ENNReal.ofReal ((θ (x ⟨0, hN⟩).1)^2) * ‖u.val x‖ₑ^2) := by
  have h1 : Function.update (Function.update x ⟨0, hN⟩ r) ⟨0, hN⟩ (x ⟨0, hN⟩) = x := by simp
  simp only [relocKernel, h1, Function.update_self, eNorm_mul, mul_pow]
  rw [show ‖((V (Function.update x ⟨0, hN⟩ r) - V x : ℝ) : ℂ)‖ₑ = ‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ from
    enorm_complex_real _, show ‖((θ (x ⟨0, hN⟩).1 : ℝ) : ℂ)‖ₑ = ‖θ (x ⟨0, hN⟩).1‖ₑ from enorm_complex_real _,
    ← ofReal_norm (θ (x ⟨0, hN⟩).1), ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  ring

/-- **Swap bound.** For a family of anchors with pointwise density at most
`D` on the window `U`, and weights paid by one plus the window count, the
weighted `L²` masses of the relocation kernels sum to at most `D` times the
Gibbs integral of the relocation profile. -/
theorem relocKernel_swap_bound {n : ℕ} (S' : Lattice) (hN : 1 ≤ n) {V : SectorConfig n → ℝ}
    (hV : AEStronglyMeasurable V (fermionConfigMeasure S' n)) (θ : C(Cell,ℝ)) (u : FermionSpace S' n)
    (U : Set Cell) {m : ℕ} (wt : Fin m → SectorConfig n → ℝ≥0∞) (hwt : ∀ k, Measurable (wt k))
    (hwtb : ∀ k x r, wt k (Function.update x ⟨0, hN⟩ r) ≤ ENNReal.ofReal (1 + taggedCount U x))
    (g : Fin m → Mode S') {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (dens : ∀ᵐ r ∂spaceSpinMeasure S', ∑ k, ‖g k r‖ₑ^2 ≤ (Prod.fst ⁻¹' U).indicator (fun _ => D) r) :
    ∑ k, ∫⁻ q, wt k q * ∫⁻ r, ‖relocKernel S' hN V (g k) θ u (q, r)‖ₑ^2 ∂spaceSpinMeasure S'
        ∂fermionConfigMeasure S' n ≤
      D * ∫⁻ x, ENNReal.ofReal ((1 + taggedCount U x) * (θ (x ⟨0, hN⟩).1)^2) *
        relocProfile S' hN V U x * ‖u.val x‖ₑ^2 ∂fermionConfigMeasure S' n := by
  have hK (k : Fin m) := relocKernel_aestronglyMeasurable S' hN hV (g k) θ u
  have finwt (k : Fin m) (q : SectorConfig n) : wt k q ≠ ⊤ := by
    have := hwtb k q (q ⟨0, hN⟩)
    rw [Function.update_eq_self] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  have step (k : Fin m) : (∫⁻ q, wt k q * ∫⁻ r, ‖relocKernel S' hN V (g k) θ u (q, r)‖ₑ^2
      ∂spaceSpinMeasure S' ∂fermionConfigMeasure S' n) =
      ∫⁻ x, ∫⁻ r, wt k (Function.update x ⟨0, hN⟩ r) *
        (‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * ‖g k r‖ₑ^2 *
          (ENNReal.ofReal ((θ (x ⟨0, hN⟩).1)^2) * ‖u.val x‖ₑ^2)) ∂spaceSpinMeasure S' ∂fermionConfigMeasure S' n := by
    have e1 : (fun q => wt k q * ∫⁻ r, ‖relocKernel S' hN V (g k) θ u (q, r)‖ₑ^2 ∂spaceSpinMeasure S') =
        fun q => ∫⁻ r, wt k q * ‖relocKernel S' hN V (g k) θ u (q, r)‖ₑ^2 ∂spaceSpinMeasure S' :=
      funext fun q => (lintegral_const_mul' _ _ (finwt k q)).symm
    rw [e1, lintegral_tagSwap S' hN (fun p => wt k p.1 * ‖relocKernel S' hN V (g k) θ u p‖ₑ^2)
      (((hwt k).comp measurable_fst).aemeasurable.mul ((hK k).aemeasurable.eNorm.pow_const 2))]
    simp only [relocKernel_swap]
  simp_rw [step]
  -- sum inside
  refine (finset_sum_lintegral_le _ _).trans ?_
  rw [← lintegral_const_mul' _ _ hD]
  refine lintegral_mono fun x => ?_
  refine (finset_sum_lintegral_le _ _).trans ?_
  set c := ENNReal.ofReal (1 + taggedCount U x)
  set T := ENNReal.ofReal ((θ (x ⟨0, hN⟩).1)^2) * ‖u.val x‖ₑ^2
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hT : T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
  calc ∫⁻ r, ∑ k, wt k (Function.update x ⟨0, hN⟩ r) *
          (‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * ‖g k r‖ₑ^2 * T) ∂spaceSpinMeasure S'
      ≤ ∫⁻ r, (D * (c * T)) * (Prod.fst ⁻¹' U).indicator
          (fun r => ‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2) r ∂spaceSpinMeasure S' := by
        refine lintegral_mono_ae (dens.mono fun r hr => ?_)
        have h1 : ∑ k, wt k (Function.update x ⟨0, hN⟩ r) *
            (‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * ‖g k r‖ₑ^2 * T) ≤
            ∑ k, c * (‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * ‖g k r‖ₑ^2 * T) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_left (hwtb k x r) _
        refine h1.trans ?_
        rw [← Finset.mul_sum]
        have h2 : ∑ k, ‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * ‖g k r‖ₑ^2 * T =
            ‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * T * ∑ k, ‖g k r‖ₑ^2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [h2]
        by_cases hr' : r ∈ Prod.fst ⁻¹' U
        · rw [Set.indicator_of_mem hr'] at hr ⊢
          calc c * (‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * T * ∑ k, ‖g k r‖ₑ^2)
              ≤ c * (‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * T * D) := by gcongr
            _ = _ := by ring
        · rw [Set.indicator_of_notMem hr'] at hr ⊢
          rw [nonpos_iff_eq_zero.mp hr]; simp
    _ = D * (c * T * relocProfile S' hN V U x) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hD (ENNReal.mul_ne_top hc hT))]
        simp only [relocProfile]
        ring
    _ = _ := by
        congr 1
        simp only [c, T]
        rw [ENNReal.ofReal_mul (by linarith [(taggedCount_le U x).1])]
        ring

/-! ## From the relocation profile to the relocation cost -/

theorem ofReal_potRelocCost_le (B : GibbsCell M β l hl) (V : SectorConfig N → ℝ) (y : Phys) {a : ℝ}
    (ha : 0 < a) (U : Set Cell) (g : Mode S) (j t : ℕ) :
    ENNReal.ofReal (B.potRelocCost V y ha U g j t) ≤ ((N : ℕ) : ℝ≥0∞) * ∫⁻ q, ENNReal.ofReal (taggedCount U q) *
      ∫⁻ r, ‖B.potReloc V y ha g j t (q, r)‖ₑ^2 ∂spaceSpinMeasure S ∂fermionConfigMeasure S N := by
  unfold GibbsCell.potRelocCost
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  refine (ofReal_integral_le_lintegral_of_ae_nonneg _ (.of_forall fun q =>
    mul_nonneg (taggedCount_le U q).1 (integral_nonneg fun _ => sq_nonneg _))).trans (lintegral_mono fun q => ?_)
  rw [ENNReal.ofReal_mul (taggedCount_le U q).1]
  gcongr
  refine (ofReal_integral_le_lintegral_of_ae_nonneg _ (.of_forall fun _ => sq_nonneg _)).trans (le_of_eq ?_)
  simp only [enorm_sq_eq]

theorem physicalShell_enorm_sq (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S N) :
    ∀ᵐ x ∂fermionConfigMeasure S N, ‖(physicalShell S N χ j u).val x‖ₑ^2 =
      ENNReal.ofReal (shellGate j (∑ i, χ (x i).1)^2) * ‖u.val x‖ₑ^2 := by
  filter_upwards [countMultiplier_ae S χ ⟨shellGate j, shellProfile_smooth.continuous.comp
    (continuous_const.add continuous_id |>.div_const _)⟩ u] with x hx
  change ‖(countMultiplier S N χ _ u).val x‖ₑ^2 = _
  rw [hx, eNorm_mul, mul_pow, enorm_complex_real, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]
  rfl

/-- **The relocation cost from the relocation profile cost**, for any
a.e.-measurable potential and any eventually nonnegative cost functional. -/
theorem potentialRelocationCost_of_profile {V : CellPotential Λ M β} {W : ShellCost Λ M β} {k : ℕ}
    (hV : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      AEStronglyMeasurable (V l hl B) (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)))
    (hW : ∀ a (ha : 0 < a), ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      0 ≤ W l hl B y a ha J k)
    (h : RelocationProfileCost Λ M β V W k) : PotentialRelocationCost Λ M β V W k := by
  obtain ⟨a₀, ha₀, h⟩ := h
  refine ⟨a₀, ha₀, fun a ha hle P => ?_⟩
  obtain ⟨A, C, hC, ev⟩ := h a ha hle
  set Pp := max P 0 with hPp
  have hPp0 : 0 ≤ Pp := le_max_right _ _
  refine ⟨10 * Pp * max A 0, 10 * Pp * C, by positivity, ?_⟩
  filter_upwards [ev, hW a ha, eventually_fit Λ (show 0 < 2*a by positivity)] with l hev hWl hfit hl B y J Q hQ
  have hN := particles_pos M hl
  let θ := (physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val
  let χ := (physicalCountProfile (Λ.supercell l hl) y ha).val
  let U := countWindow (Λ.supercell l hl) y (a/2)
  let p := canonicalGibbs B.levels
  let Vb := V l hl B
  let Gm (j : ℕ) (x : SectorConfig (M.q*l^3)) : ℝ := shellGate j (∑ i, χ (x i).1)
  let wt (x : SectorConfig (M.q*l^3)) : ℝ≥0∞ :=
    ENNReal.ofReal ((1 + taggedCount U x) * (θ (x ⟨0, hN⟩).1)^2) * relocProfile (Λ.supercell l hl) hN Vb U x
  let Γ (t : ℕ) : ℝ≥0∞ := ∫⁻ x, wt x * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  let col (j t : ℕ) := physicalShell (Λ.supercell l hl) (M.q*l^3) χ j (B.fermionKet t)
  have hcost (t : ℕ) : B.relocProfileCost Vb y ha t = (((M.q*l^3) : ℕ) : ℝ≥0∞) * Γ t := rfl
  -- finiteness of each column cost
  have fin (t : ℕ) : Γ t ≠ ⊤ := by
    have h1 := hev hl B y (t+1)
    have h2 : ENNReal.ofReal (p t) * B.relocProfileCost Vb y ha t ≤ ENNReal.ofReal (A + C * W l hl B y a ha (t+1) k) :=
      (Finset.single_le_sum (f := fun t => ENNReal.ofReal (p t) * B.relocProfileCost Vb y ha t)
        (fun _ _ => zero_le) (Finset.self_mem_range_succ t)).trans h1
    rw [hcost] at h2
    have hp : ENNReal.ofReal (p t) ≠ 0 := ENNReal.ofReal_pos.mpr (canonicalGibbs_pos _ _) |>.ne'
    have hn : (((M.q*l^3) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show ((M.q*l^3) : ℕ) ≠ 0 by omega)
    intro htop
    rw [htop, ENNReal.mul_top hn, ENNReal.mul_top hp] at h2
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h2)
  -- the shell columns
  have shellI (j t : ℕ) : (∫⁻ x, ENNReal.ofReal ((1 + taggedCount U x) * (θ (x ⟨0, hN⟩).1)^2) *
      relocProfile (Λ.supercell l hl) hN Vb U x * ‖(col j t).val x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) =
      ∫⁻ x, wt x * (ENNReal.ofReal (Gm j x ^ 2) * ‖B.ψ t x‖ₑ^2) ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
    refine lintegral_congr_ae ((physicalShell_enorm_sq χ j (B.fermionKet t)).mono fun x hx => ?_)
    change _ * ‖((physicalShell (Λ.supercell l hl) (M.q*l^3) χ j) (B.fermionKet t)).val x‖ₑ^2 = _
    rw [hx]; simp only [wt, Gm]; rfl
  have shellLe (j t : ℕ) : (∫⁻ x, wt x * (ENNReal.ofReal (Gm j x ^ 2) * ‖B.ψ t x‖ₑ^2) ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) ≤ Γ t := by
    refine lintegral_mono fun x => mul_le_mul_right ?_ _
    calc ENNReal.ofReal (Gm j x ^ 2) * ‖B.ψ t x‖ₑ^2 ≤ 1 * ‖B.ψ t x‖ₑ^2 := by
          gcongr
          exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (shellGate_nonneg _ _) (shellProfile_range _).2)
      _ = _ := one_mul _
  -- anchor density on the window
  have dens (j : ℕ) (s : Fin 2) : ∀ᵐ r ∂spaceSpinMeasure (Λ.supercell l hl), ∑ kk, ‖Q.g j s kk r‖ₑ^2 ≤
      (Prod.fst ⁻¹' U).indicator (fun _ => ENNReal.ofReal ((8*2^j : ℕ) * Pp)) r := by
    have supp : ∀ᵐ r ∂spaceSpinMeasure (Λ.supercell l hl), ∀ kk, r.1 ∉ Q.E j s kk → Q.g j s kk r = 0 :=
      ae_all_iff.mpr fun kk => (Q.anchors j s kk).2.2.2.2
    filter_upwards [hQ.2 j s, supp] with r hr hs
    by_cases hU : r ∈ Prod.fst ⁻¹' U
    · rw [Set.indicator_of_mem hU]
      simp only [enorm_sq_eq]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hpos : (0:ℝ) < ((8*2^j : ℕ) : ℝ) := by positivity
      have := (inv_mul_le_iff₀ hpos).mp hr
      nlinarith [le_max_left P 0]
    · rw [Set.indicator_of_notMem hU]
      have z (kk : Fin (8*2^j)) : Q.g j s kk r = 0 :=
        hs kk fun hE => hU ((Q.anchors j s kk).2.2.2.1 hE)
      simp [z]
  have hDne (j : ℕ) : ENNReal.ofReal ((8*2^j : ℕ) * Pp) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- per column, anchor-summed bound
  have colBound (j : ℕ) (s : Fin 2) (t : ℕ) (wk : Fin (8*2^j) → SectorConfig (M.q*l^3) → ℝ≥0∞)
      (hwk : ∀ kk, Measurable (wk kk))
      (hwkb : ∀ kk x r, wk kk (Function.update x ⟨0, hN⟩ r) ≤ ENNReal.ofReal (1 + taggedCount U x)) :
      ∑ kk, ∫⁻ q, wk kk q * ∫⁻ r, ‖B.potReloc Vb y ha (Q.g j s kk) j t (q, r)‖ₑ^2 ∂spaceSpinMeasure (Λ.supercell l hl)
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤
      ENNReal.ofReal ((8*2^j : ℕ) * Pp) * ∫⁻ x, wt x * (ENNReal.ofReal (Gm j x ^ 2) * ‖B.ψ t x‖ₑ^2)
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
    rw [← shellI]
    exact relocKernel_swap_bound (Λ.supercell l hl) hN (hV l hl B) θ (col j t) U wk hwk hwkb (Q.g j s) (hDne j) (dens j s)
  refine ⟨fun j s kk t => ?_, ?_⟩
  · -- square integrability
    have hK := relocKernel_aestronglyMeasurable (Λ.supercell l hl) hN (hV l hl B) (Q.g j s kk) θ (col j t)
    refine (memLp_two_iff_integrable_sq_norm hK).mpr ⟨hK.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    simp only [← enorm_sq_eq]
    rw [lintegral_prod _ (hK.aemeasurable.eNorm.pow_const 2)]
    let wk (kk' : Fin (8*2^j)) : SectorConfig (M.q*l^3) → ℝ≥0∞ := fun _ => if kk' = kk then 1 else 0
    have hb := colBound j s t wk (fun _ => measurable_const) (fun kk' x r => by
      simp only [wk]; split_ifs
      · exact ENNReal.one_le_ofReal.mpr (by linarith [(taggedCount_le U x).1])
      · exact zero_le)
    have hsum : (∑ kk', ∫⁻ q, wk kk' q * ∫⁻ r, ‖B.potReloc Vb y ha (Q.g j s kk') j t (q, r)‖ₑ^2
        ∂spaceSpinMeasure (Λ.supercell l hl) ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) =
        ∫⁻ q, ∫⁻ r, ‖B.potReloc Vb y ha (Q.g j s kk) j t (q, r)‖ₑ^2 ∂spaceSpinMeasure (Λ.supercell l hl)
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
      rw [Finset.sum_eq_single kk (fun kk' _ hne => by simp [wk, hne]) (by simp)]
      simp [wk]
    rw [hsum] at hb
    refine lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lt_of_le_of_lt (shellLe j t) (lt_top_iff_ne_top.mpr (fin t))
  · -- the averaged cost
    let c (j : ℕ) : ℝ := ((8*2^j : ℕ) : ℝ)⁻¹
    let R (j : ℕ) (s : Fin 2) (kk : Fin (8*2^j)) (t : ℕ) : ℝ :=
      B.potRelocCost Vb y ha (Q.E j s kk) (Q.g j s kk) j t
    have hR (j s kk t) : 0 ≤ R j s kk t :=
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun q => mul_nonneg (taggedCount_le _ q).1
        (integral_nonneg fun _ => sq_nonneg _))
    have hc (j : ℕ) : 0 ≤ c j := by positivity
    have hp (t : ℕ) : 0 ≤ p t := (canonicalGibbs_pos _ _).le
    let Ij (j t : ℕ) : ℝ≥0∞ := ∫⁻ x, wt x * (ENNReal.ofReal (Gm j x ^ 2) * ‖B.ψ t x‖ₑ^2) ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
    -- one shell, spin and column
    have one (j : ℕ) (s : Fin 2) (t : ℕ) :
        ENNReal.ofReal (c j * ∑ kk, R j s kk t) ≤ (((M.q*l^3) : ℕ) : ℝ≥0∞) * ENNReal.ofReal Pp * Ij j t := by
      rw [ENNReal.ofReal_mul (hc j), ENNReal.ofReal_sum_of_nonneg (fun kk _ => hR j s kk t)]
      have hb := colBound j s t (fun kk q => ENNReal.ofReal (taggedCount (Q.E j s kk) q))
        (fun kk => (measurable_taggedCount (Q.anchors j s kk).2.2.1).ennreal_ofReal)
        (fun kk x r => ENNReal.ofReal_le_ofReal ((taggedCount_mono (Q.anchors j s kk).2.2.2.1 _).trans
          (taggedCount_update_le U x _ r)))
      calc ENNReal.ofReal (c j) * ∑ kk, ENNReal.ofReal (R j s kk t)
          ≤ ENNReal.ofReal (c j) * ((((M.q*l^3) : ℕ) : ℝ≥0∞) * ∑ kk, ∫⁻ q, ENNReal.ofReal (taggedCount (Q.E j s kk) q) *
              ∫⁻ r, ‖B.potReloc Vb y ha (Q.g j s kk) j t (q, r)‖ₑ^2 ∂spaceSpinMeasure (Λ.supercell l hl) ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
            gcongr
            rw [Finset.mul_sum]
            gcongr with kk
            exact ofReal_potRelocCost_le B Vb y ha _ _ j t
        _ ≤ ENNReal.ofReal (c j) * ((((M.q*l^3) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((8*2^j : ℕ) * Pp) * Ij j t)) := by
            gcongr
        _ = (((M.q*l^3) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (c j * ((8*2^j : ℕ) * Pp))) * Ij j t := by
            rw [ENNReal.ofReal_mul (hc j)]; ring
        _ = _ := by
            congr 3
            have : c j * ((8*2^j : ℕ) : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
            rw [← mul_assoc, this, one_mul]
    -- sum of the shells
    have shells (t : ℕ) : ∑ j ∈ Finset.range (2*(M.q*l^3)+2), Ij j t ≤ 5 * Γ t := by
      refine (finset_sum_lintegral_le _ _).trans ?_
      rw [← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun x => ?_
      have g5 : ∑ j ∈ Finset.range (2*(M.q*l^3)+2), ENNReal.ofReal (Gm j x ^ 2) ≤ 5 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        have := shell_overlap (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
          (countProfile_le_window (Λ.supercell l hl) y ha (hfit hl) (x i).1).1.1) (Finset.range (2*(M.q*l^3)+2))
        exact (ENNReal.ofReal_le_ofReal this).trans_eq (by norm_num)
      calc ∑ j ∈ Finset.range (2*(M.q*l^3)+2), wt x * (ENNReal.ofReal (Gm j x ^ 2) * ‖B.ψ t x‖ₑ^2)
          = wt x * ‖B.ψ t x‖ₑ^2 * ∑ j ∈ Finset.range (2*(M.q*l^3)+2), ENNReal.ofReal (Gm j x ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ wt x * ‖B.ψ t x‖ₑ^2 * 5 := by gcongr
        _ = _ := by ring
    have total : ENNReal.ofReal (∑ j ∈ Finset.range (2*(M.q*l^3)+2), c j * ∑ s : Fin 2, ∑ kk : Fin (8*2^j),
        ∑ t ∈ Finset.range J, p t * R j s kk t) ≤
        ENNReal.ofReal (10 * Pp) * ENNReal.ofReal (A + C * W l hl B y a ha J k) := by
      have reorg (j : ℕ) : c j * ∑ s : Fin 2, ∑ kk : Fin (8*2^j), ∑ t ∈ Finset.range J, p t * R j s kk t =
          ∑ t ∈ Finset.range J, p t * ∑ s : Fin 2, c j * ∑ kk, R j s kk t := by
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun kk _ => by ring
      simp_rw [reorg]
      have nn (j : ℕ) (t : ℕ) (s : Fin 2) : 0 ≤ c j * ∑ kk, R j s kk t :=
        mul_nonneg (hc j) (Finset.sum_nonneg fun kk _ => hR j s kk t)
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg (hp t) (Finset.sum_nonneg fun s _ => nn j t s))]
      calc ∑ j ∈ Finset.range (2*(M.q*l^3)+2), ENNReal.ofReal (∑ t ∈ Finset.range J, p t * ∑ s : Fin 2, c j * ∑ kk, R j s kk t)
          ≤ ∑ j ∈ Finset.range (2*(M.q*l^3)+2), ∑ t ∈ Finset.range J, ENNReal.ofReal (p t) *
              (2 * ((((M.q*l^3) : ℕ) : ℝ≥0∞) * ENNReal.ofReal Pp * Ij j t)) := by
            gcongr with j _
            rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (hp t) (Finset.sum_nonneg fun s _ => nn j t s))]
            gcongr with t _
            rw [ENNReal.ofReal_mul (hp t), ENNReal.ofReal_sum_of_nonneg (fun s _ => nn j t s)]
            gcongr
            calc ∑ s : Fin 2, ENNReal.ofReal (c j * ∑ kk, R j s kk t)
                ≤ ∑ _s : Fin 2, (((M.q*l^3) : ℕ) : ℝ≥0∞) * ENNReal.ofReal Pp * Ij j t := Finset.sum_le_sum fun s _ => one j s t
              _ = _ := by simp
        _ = 2 * ENNReal.ofReal Pp * ∑ t ∈ Finset.range J, ENNReal.ofReal (p t) *
              ((((M.q*l^3) : ℕ) : ℝ≥0∞) * ∑ j ∈ Finset.range (2*(M.q*l^3)+2), Ij j t) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 2 * ENNReal.ofReal Pp * ∑ t ∈ Finset.range J, ENNReal.ofReal (p t) *
              ((((M.q*l^3) : ℕ) : ℝ≥0∞) * (5 * Γ t)) := by
            gcongr with t _
            exact shells t
        _ = 10 * ENNReal.ofReal Pp * ∑ t ∈ Finset.range J, ENNReal.ofReal (p t) * B.relocProfileCost Vb y ha t := by
            simp only [hcost]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            ring
        _ ≤ 10 * ENNReal.ofReal Pp * ENNReal.ofReal (A + C * W l hl B y a ha J k) := by
            gcongr; exact hev hl B y J
        _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hWn := hWl hl B y J
    have rhs0 : 0 ≤ 10 * Pp * (max A 0 + C * W l hl B y a ha J k) := by positivity
    have key : ENNReal.ofReal (10 * Pp) * ENNReal.ofReal (A + C * W l hl B y a ha J k) ≤
        ENNReal.ofReal (10 * Pp * (max A 0 + C * W l hl B y a ha J k)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      gcongr
      exact le_max_left _ _
    have := (ENNReal.ofReal_le_ofReal_iff rhs0).mp (total.trans key)
    simp only [R, c, p] at this
    linarith

end ThermalCrystals.PhysicalBoundary
