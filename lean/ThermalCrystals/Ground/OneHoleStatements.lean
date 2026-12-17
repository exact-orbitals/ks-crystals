import ThermalCrystals.Ground.OneHoleNuclearJetProp
import ThermalCrystals.Ground.TwoHolePacketGeometry
import ThermalCrystals.Ground.SignedTransportDensityPremises
import ThermalCrystals.Ground.ColumnSignedAntisymm
import ThermalCrystals.Ground.TransportHoleLower
import ThermalCrystals.Ground.SlotHarmonicBase
import ThermalCrystals.Ground.SobolevTraceRadial
import ThermalCrystals.Ground.GenericAngularEnergy

/-!
# Slice `1H = S1c.3a`: One-hole spectator mask, harmonic profile, lifted trace, and statements

Concrete definitions, proved structural properties, polar-Fubini annular-moment identity, and exact
statement propositions for slice `1H = S1c.3a` (one-hole instantiation of the generic column layer:
weighted angular tail, lifted regularity, harmonic trace asymptotics, and `D`-independent per-nucleus nuclear-chart regularity):

* **Section 1 (`OneHoleCentre`, `oneHolePhysRadius`)**: physical centre separation and charge
  packaging covering both nuclear (`Z = M.charge s > 0`) and interstitial (`Z = 0`) centres, plus
  physical-to-reduced hole scaling `oneHolePhysRadius Λ δ = δ / max 1 ‖toCoordCLM Λ‖`.
* **Section 2 (`oneHoleSmoothSymbol`, `oneHoleSmoothMask`)**: smooth `C^∞` torus-distance product
  spectator mask on `ColumnSpace S n` at reduced radius `δ / (l : ℝ)` built from `holeFactor`,
  with self-adjointness, contraction, sharp-mask sandwich between `2 * (δ / l)` and `δ / l`,
  inner/outer sharp-mask absorption, spectator-permutation symmetry, preservation of
  `Transport.ColumnSpectatorAntisymm` and `Transport.ColumnSpectatorSymm`, physical `c`-hole
  property `Transport.HasHole`, and `l`-independent physical configuration gradient `≤ K₀ / δ²`.
* **Section 3 (`oneHoleRadialMoment`, `oneHoleAnnularMoment`, `oneHoleLiftedProfile`,
  `oneHoleFreeCoeff`, `oneHoleMaskedTrace`)**: spherical-harmonic radial profile `f_{E, k, a}(t)`,
  exact polar-Fubini identity relating the 3D annular moment (`crossRadiusMoment`) to
  `oneHoleRadialMoment`, cusp-gauged lift `U_{E, k, a}(X)` on `PartialWaveSpace k = ℝ^{2k+3}`,
  free harmonic coefficient `v_{E, k, a}` on the inner half-hole, and smooth masked trace
  `z_{E, k, a} = b v_{E, k, a}`, with unconditional `ColumnSpectatorAntisymm`,
  `ColumnSpectatorSymm`, and `Transport.HasHole`.
* **Section 4 (`IsOneHoleSpectatorResidual` and `_statement` propositions `(1)`–`(4)`)**:
  - `(1)` `oneHole_weighted_angular_tail_statement`,
  - `(2)` `oneHole_lifted_regularity_and_residual_statement` (hole residual,
    uniform translated count moments, and patch restored-field energy),
  - `(3)` `oneHole_harmonic_trace_asymptotics_statement` and
    `oneHole_annular_moment_asymptotics_statement` (`S1c.3c` annular-moment corollary, proved from
    statement `(3)` via `oneHole_annular_moment_asymptotics_of_trace_asymptotics`),
  - `(4)` `oneHole_nuclear_chart_regularity_statement` (`D`-independent uniform per-nucleus
    `H^{7/4}` physical Fourier bound, count-weighted order-`1` `OneHoleNuclearSliceJetBound`,
    spectator antisymmetry/symmetry, and `c`-hole support).
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic

open private holeFactor_lift_deriv from ThermalCrystals.Ground.TwoHoleMask

/-! ## 1. One-hole centre geometry and physical-to-reduced hole scaling -/

/-- Physical one-hole chart centre hypothesis at `c : Phys`: positive separation scale `0 < ρ_c`,
every crystal nucleus other than `c` lies at Euclidean distance at least `4 * ρ_c` from `c`, and
`Z = centreCharge M c` (`M.charge p₀.1` when `crystalNucleus M p₀ = c`, and `0` at an interstitial
centre). -/
structure OneHoleCentre {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z : ℝ) : Prop where
  radius_pos : 0 < ρ_c
  separated : ChartSeparated M c (4 * ρ_c)
  charge_eq : Z = centreCharge M c

theorem OneHoleCentre.charge_nonneg {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {ρ_c Z : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) : 0 ≤ Z := by
  rw [hc.charge_eq]
  exact centreCharge_nonneg M c

theorem OneHoleCentre.of_chartSeparated {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c : ℝ} (hρ : 0 < ρ_c) (hsep : ChartSeparated M c (4 * ρ_c)) :
    OneHoleCentre M c ρ_c (centreCharge M c) :=
  ⟨hρ, hsep, rfl⟩

/-- Physical Euclidean hole radius guaranteed inside the reduced torus `2 * (δ / l)` box on every
supercell `Λ.supercell l hl`, regardless of `‖toCoordCLM Λ‖`. -/
def oneHolePhysRadius (Λ : Lattice) (δ : ℝ) : ℝ :=
  δ / max 1 ‖toCoordCLM Λ‖

theorem oneHolePhysRadius_pos (Λ : Lattice) {δ : ℝ} (hδ : 0 < δ) :
    0 < oneHolePhysRadius Λ δ :=
  div_pos hδ (lt_max_of_lt_left zero_lt_one)

theorem oneHolePhysRadius_le (Λ : Lattice) {δ : ℝ} (hδ : 0 ≤ δ) :
    oneHolePhysRadius Λ δ ≤ δ :=
  div_le_self hδ (le_max_left 1 ‖toCoordCLM Λ‖)

theorem mul_oneHolePhysRadius_le (Λ : Lattice) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖toCoordCLM Λ‖ * oneHolePhysRadius Λ δ ≤ δ := by
  unfold oneHolePhysRadius
  have hmax : 0 < max (1 : ℝ) ‖toCoordCLM Λ‖ := lt_max_of_lt_left zero_lt_one
  rw [← mul_div_assoc, div_le_iff₀ hmax]
  exact (mul_comm ‖toCoordCLM Λ‖ δ).le.trans
    (mul_le_mul_of_nonneg_left (le_max_right 1 ‖toCoordCLM Λ‖) hδ)

theorem mul_oneHolePhysRadius_lt_two_mul (Λ : Lattice) {δ : ℝ} (hδ : 0 < δ) :
    ‖toCoordCLM Λ‖ * oneHolePhysRadius Λ δ < 2 * δ :=
  (mul_oneHolePhysRadius_le Λ hδ.le).trans_lt (by linarith)

/-- Whenever `‖toCoordCLM Λ‖ * r < 2 * δ`, the projected physical closed ball
`radialCoreBall (Λ.supercell l hl) c r` lies strictly inside the reduced torus open ball
`ball (Transport.cellPoint (Λ.supercell l hl) c) (2 * (δ / (l : ℝ)))`. -/
theorem radialCoreBall_subset_oneHoleBall {Λ : Lattice} {l : ℕ} (hl : 1 ≤ l)
    {c : Phys} {r δ : ℝ} (hfit : ‖toCoordCLM Λ‖ * r < 2 * δ) :
    radialCoreBall (Λ.supercell l hl) c r ⊆
      ball (Transport.cellPoint (Λ.supercell l hl) c) (2 * (δ / (l : ℝ))) :=
  radialCoreBall_subset_twoHoleBox hl (a := 0) (b := r) (le_of_eq (dist_self c))
    (by simpa only [zero_add] using hfit)

/-! ## 2. Smooth physical-radius one-hole spectator mask -/

section OneTagMultiplier

variable (S : Lattice) (n : ℕ)

open Classical in
/-- Multiplication on `ColumnSpace S n` by a real function of the one-tag column index (zero if
not essentially bounded). -/
@[irreducible] def spectatorMul (g : ColumnIndex n → ℝ) :
    ColumnSpace S n →L[ℂ] ColumnSpace S n :=
  if h : MemLp (fun p => (g p : ℂ)) ∞ (columnMeasure S n) then
    (ContinuousLinearMap.mul ℂ ℂ).holderL (columnMeasure S n) ∞ 2 2 (h.toLp _)
  else 0

variable {S n}

theorem memLp_top_columnMeasure_of_bounded {g : ColumnIndex n → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ p, |g p| ≤ B) : MemLp (fun p => (g p : ℂ)) ∞ (columnMeasure S n) :=
  memLp_top_of_bound (Complex.measurable_ofReal.comp hg).aestronglyMeasurable B
    (ae_of_all _ fun p => by simpa [Complex.norm_real] using hB p)

theorem spectatorMul_coe {g : ColumnIndex n → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ p, |g p| ≤ B) (u : ColumnSpace S n) :
    spectatorMul S n g u =ᵐ[columnMeasure S n] fun p => (g p : ℂ) * u p := by
  have hm := memLp_top_columnMeasure_of_bounded (S := S) hg hB
  unfold spectatorMul
  classical
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp _) u
  filter_upwards [h, hm.coeFn_toLp] with p hp hsp
  exact hp.trans (by rw [hsp]; rfl)

theorem isSelfAdjoint_spectatorMul {g : ColumnIndex n → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ p, |g p| ≤ B) : IsSelfAdjoint (spectatorMul S n g) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spectatorMul_coe hg hB u, spectatorMul_coe hg hB v] with p hu hv
  change inner ℂ ((spectatorMul S n g u) p) (v p) = inner ℂ (u p) ((spectatorMul S n g v) p)
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem norm_spectatorMul_le {g : ColumnIndex n → ℝ} (hg : Measurable g) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ p, |g p| ≤ B) : ‖spectatorMul S n g‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB0
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [spectatorMul_coe hg hB u] with p hp
  rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB p) (norm_nonneg _)

end OneTagMultiplier

/-- Smooth one-hole symbol on `ColumnIndex n`: product over spectators of `holeFactor c_cell δ_red`.
On `S = Λ.supercell l hl` with physical radius `δ > 0`, use `δ_red = δ / (l : ℝ)`. -/
def oneHoleSmoothSymbol (c_cell : Cell) (δ_red : ℝ) (n : ℕ) (p : ColumnIndex n) : ℝ :=
  ∏ i : Fin n, holeFactor c_cell δ_red (p.2.2 i).1

/-- Smooth one-hole spectator mask on `ColumnSpace S n`. -/
def oneHoleSmoothMask (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    ColumnSpace S n →L[ℂ] ColumnSpace S n :=
  spectatorMul S n (oneHoleSmoothSymbol c_cell δ_red n)

theorem oneHoleSmoothSymbol_nonneg (c_cell : Cell) (δ_red : ℝ) (n : ℕ) (p : ColumnIndex n) :
    0 ≤ oneHoleSmoothSymbol c_cell δ_red n p :=
  Finset.prod_nonneg fun _ _ => (holeFactor_mem c_cell δ_red _).1

theorem oneHoleSmoothSymbol_le_one (c_cell : Cell) (δ_red : ℝ) (n : ℕ) (p : ColumnIndex n) :
    oneHoleSmoothSymbol c_cell δ_red n p ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (holeFactor_mem c_cell δ_red _).1)
    fun _ _ => (holeFactor_mem c_cell δ_red _).2

theorem abs_oneHoleSmoothSymbol_le (c_cell : Cell) (δ_red : ℝ) (n : ℕ) (p : ColumnIndex n) :
    |oneHoleSmoothSymbol c_cell δ_red n p| ≤ 1 := by
  rw [abs_of_nonneg (oneHoleSmoothSymbol_nonneg c_cell δ_red n p)]
  exact oneHoleSmoothSymbol_le_one c_cell δ_red n p

theorem continuous_holeFactor (c_cell : Cell) (δ_red : ℝ) :
    Continuous (holeFactor c_cell δ_red) :=
  Real.continuous_cos.comp (continuous_const.mul (continuous_holeBox c_cell δ_red))

theorem measurable_oneHoleSmoothSymbol (c_cell : Cell) (δ_red : ℝ) (n : ℕ) :
    Measurable (oneHoleSmoothSymbol c_cell δ_red n) := by
  unfold oneHoleSmoothSymbol
  exact Finset.measurable_prod _ fun i _ =>
    (continuous_holeFactor c_cell δ_red).measurable.comp
      (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))

theorem oneHoleSmoothMask_coe (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ)
    (u : ColumnSpace S n) :
    oneHoleSmoothMask S n c_cell δ_red u =ᵐ[columnMeasure S n]
      fun p => (oneHoleSmoothSymbol c_cell δ_red n p : ℂ) * u p :=
  spectatorMul_coe (measurable_oneHoleSmoothSymbol c_cell δ_red n)
    (abs_oneHoleSmoothSymbol_le c_cell δ_red n) u

theorem isSelfAdjoint_oneHoleSmoothMask (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    IsSelfAdjoint (oneHoleSmoothMask S n c_cell δ_red) :=
  isSelfAdjoint_spectatorMul (measurable_oneHoleSmoothSymbol c_cell δ_red n)
    (abs_oneHoleSmoothSymbol_le c_cell δ_red n)

theorem norm_oneHoleSmoothMask_le (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    ‖oneHoleSmoothMask S n c_cell δ_red‖ ≤ 1 :=
  norm_spectatorMul_le (measurable_oneHoleSmoothSymbol c_cell δ_red n) zero_le_one
    (abs_oneHoleSmoothSymbol_le c_cell δ_red n)

theorem norm_oneHoleSmoothMask_apply_le (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ)
    (u : ColumnSpace S n) :
    ‖oneHoleSmoothMask S n c_cell δ_red u‖ ≤ ‖u‖ :=
  ((oneHoleSmoothMask S n c_cell δ_red).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right (norm_oneHoleSmoothMask_le S n c_cell δ_red)
      (norm_nonneg u)).trans_eq (one_mul _))

/-- Continuous spectator-sector multiplier packaging of `oneHoleSmoothSymbol`. -/
def oneHoleSmoothRep (c_cell : Cell) (δ_red : ℝ) (n : ℕ) : Rep n :=
  ⟨fun q => ∏ i : Fin n, holeFactor c_cell δ_red (q i).1, by
    have hc : ∀ i : Fin n, Continuous (fun q : Fin n → Cell × Fin 2 =>
        holeFactor c_cell δ_red (q i).1) := fun i =>
      (continuous_holeFactor c_cell δ_red).comp (continuous_fst.comp (continuous_apply i))
    fun_prop⟩

theorem oneHoleSmoothMask_eq_columnMult (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ)
    (u : ColumnSpace S n) :
    oneHoleSmoothMask S n c_cell δ_red u = columnMult S (oneHoleSmoothRep c_cell δ_red n) u := by
  apply Lp.ext
  filter_upwards [oneHoleSmoothMask_coe S n c_cell δ_red u,
    columnMult_ae (oneHoleSmoothRep c_cell δ_red n) u] with p h1 h2
  rw [h1, h2]
  rfl

/-- `oneHoleSmoothSymbol` equals `1` wherever the sharp `2 * δ_red` symbol equals `1`. -/
theorem oneHoleSmoothSymbol_eq_one {c_cell : Cell} {δ_red : ℝ} (hδ : 0 < δ_red) {n : ℕ}
    {p : ColumnIndex n} (hp : p ∈ oneHoleSupport c_cell (2 * δ_red) n) :
    oneHoleSmoothSymbol c_cell δ_red n p = 1 :=
  Finset.prod_eq_one fun i _ => holeFactor_eq_one hδ (by linarith [hp i])

/-- `oneHoleSmoothSymbol` vanishes wherever the sharp `δ_red` symbol vanishes. -/
theorem oneHoleSmoothSymbol_eq_zero {c_cell : Cell} {δ_red : ℝ} (hδ : 0 < δ_red) {n : ℕ}
    {p : ColumnIndex n} (hp : p ∉ oneHoleSupport c_cell δ_red n) :
    oneHoleSmoothSymbol c_cell δ_red n p = 0 := by
  simp only [oneHoleSupport, mem_ofPred_eq, not_forall, not_le] at hp
  obtain ⟨i, hi⟩ := hp
  exact Finset.prod_eq_zero (Finset.mem_univ i) (holeFactor_eq_zero hδ hi)

/-- Inner sharp-mask absorption: `oneHoleSmoothMask δ_red` absorbs `oneHoleMask (δ_red / 2)`. -/
theorem oneHoleSmoothMask_comp_inner_oneHoleMask (S : Lattice) (n : ℕ) (c_cell : Cell)
    {δ_red : ℝ} (hδ : 0 < δ_red) (u : ColumnSpace S n) :
    oneHoleSmoothMask S n c_cell δ_red (oneHoleMask S n c_cell (δ_red / 2) u) =
      oneHoleSmoothMask S n c_cell δ_red u := by
  apply Lp.ext
  filter_upwards [oneHoleSmoothMask_coe S n c_cell δ_red (oneHoleMask S n c_cell (δ_red / 2) u),
    oneHoleMask_coe S n c_cell (δ_red / 2) u,
    oneHoleSmoothMask_coe S n c_cell δ_red u] with p h1 h2 h3
  rw [h1, h2, h3]
  by_cases hp : p ∈ oneHoleSupport c_cell δ_red n
  · have hp_half : p ∈ oneHoleSupport c_cell (δ_red / 2) n :=
      oneHoleSupport_anti c_cell (by linarith) n hp
    simp [oneHoleComplexSymbol, oneHoleSymbol, hp_half]
  · simp [oneHoleSmoothSymbol_eq_zero hδ hp]

/-- Outer sharp-mask absorption: `oneHoleMask (2 * δ_red)` absorbs `oneHoleSmoothMask δ_red`. -/
theorem oneHoleMask_two_comp_oneHoleSmoothMask (S : Lattice) (n : ℕ) (c_cell : Cell)
    {δ_red : ℝ} (hδ : 0 < δ_red) (u : ColumnSpace S n) :
    oneHoleMask S n c_cell (2 * δ_red) (oneHoleSmoothMask S n c_cell δ_red u) =
      oneHoleMask S n c_cell (2 * δ_red) u := by
  apply Lp.ext
  filter_upwards [oneHoleMask_coe S n c_cell (2 * δ_red) (oneHoleSmoothMask S n c_cell δ_red u),
    oneHoleSmoothMask_coe S n c_cell δ_red u,
    oneHoleMask_coe S n c_cell (2 * δ_red) u] with p h1 h2 h3
  rw [h1, h2, h3]
  by_cases hp : p ∈ oneHoleSupport c_cell (2 * δ_red) n
  · simp [oneHoleComplexSymbol, oneHoleSymbol, hp, oneHoleSmoothSymbol_eq_one hδ hp]
  · simp [oneHoleComplexSymbol, oneHoleSymbol, hp]

/-- Spectator-permutation symmetry of `oneHoleSmoothSymbol`. -/
theorem oneHoleSmoothSymbol_perm (c_cell : Cell) (δ_red : ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : ColumnIndex n) :
    oneHoleSmoothSymbol c_cell δ_red n (p.1, p.2.1, p.2.2 ∘ σ) =
      oneHoleSmoothSymbol c_cell δ_red n p := by
  unfold oneHoleSmoothSymbol
  exact Equiv.prod_comp σ (fun i => holeFactor c_cell δ_red (p.2.2 i).1)

/-- `oneHoleSmoothMask` preserves signed spectator antisymmetry (`Transport.ColumnSpectatorAntisymm`). -/
theorem columnSpectatorAntisymm_oneHoleSmoothMask (S : Lattice) {n : ℕ} (c_cell : Cell)
    (δ_red : ℝ) {v : ColumnSpace S n} (hv : Transport.ColumnSpectatorAntisymm S v) :
    Transport.ColumnSpectatorAntisymm S (oneHoleSmoothMask S n c_cell δ_red v) :=
  Transport.columnSpectatorAntisymm_of_ae_mul
    (fun p => (oneHoleSmoothSymbol c_cell δ_red n p : ℂ))
    (fun σ => Eventually.of_forall fun p =>
      congrArg (fun r : ℝ => (r : ℂ)) (oneHoleSmoothSymbol_perm c_cell δ_red σ p))
    (oneHoleSmoothMask_coe S n c_cell δ_red v) hv

/-- Physical `c`-hole property of `oneHoleSmoothMask` at reduced radius `δ / (l : ℝ)` whenever
`‖toCoordCLM Λ‖ * r < 2 * δ`. -/
theorem hasHole_oneHoleSmoothMask_of_fit {Λ : Lattice} {l : ℕ} (hl : 1 ≤ l) (n : ℕ)
    (c : Phys) {r δ : ℝ} (hδ : 0 < δ) (hfit : ‖toCoordCLM Λ‖ * r < 2 * δ)
    (u : ColumnSpace (Λ.supercell l hl) n) :
    Transport.HasHole (Λ.supercell l hl) c r
      (oneHoleSmoothMask (Λ.supercell l hl) n
        (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) u) := by
  let S := Λ.supercell l hl
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hδ_red : 0 < δ / (l : ℝ) := div_pos hδ hl_pos
  have hsub := radialCoreBall_subset_oneHoleBall hl (c := c) hfit
  filter_upwards [oneHoleSmoothMask_coe S n (Transport.cellPoint S c) (δ / (l : ℝ)) u]
    with p hp hne
  have hsupp : p ∈ oneHoleSupport (Transport.cellPoint S c) (δ / (l : ℝ)) n := by
    by_contra hnot
    apply hne
    rw [hp, oneHoleSmoothSymbol_eq_zero hδ_red hnot]
    simp
  have hout : ∀ i : Fin n, (p.2.2 i).1 ∉ radialCoreBall S c r := by
    intro i hi
    have hlt := mem_ball.mp (hsub hi)
    rw [dist_comm] at hlt
    exact (not_lt_of_ge (hsupp i)) hlt
  classical
  unfold taggedCount regionTagCount
  suffices hcard :
      (Finset.univ.filter fun i : Fin n =>
        (p.2.2 i).1 ∈ radialCoreBall (Λ.supercell l hl) c r) = ∅ by
    rw [hcard]
    simp
  rw [Finset.filter_eq_empty_iff]
  intro i _
  exact hout i

/-- Unconditional physical `c`-hole property of `oneHoleSmoothMask` at physical radius
`oneHolePhysRadius Λ δ`. -/
theorem hasHole_oneHoleSmoothMask {Λ : Lattice} {l : ℕ} (hl : 1 ≤ l) (n : ℕ)
    (c : Phys) {δ : ℝ} (hδ : 0 < δ) (u : ColumnSpace (Λ.supercell l hl) n) :
    Transport.HasHole (Λ.supercell l hl) c (oneHolePhysRadius Λ δ)
      (oneHoleSmoothMask (Λ.supercell l hl) n
        (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) u) :=
  hasHole_oneHoleSmoothMask_of_fit hl n c hδ (mul_oneHolePhysRadius_lt_two_mul Λ hδ) u

/-- Per-spectator physical pullback of `holeFactor`. -/
def oneHoleFactorPhys (S : Lattice) (c_cell : Cell) (δ_red : ℝ) (y : Phys) : ℝ :=
  holeFactor c_cell δ_red (S.lift id y)

/-- Configuration gradient of the smooth one-hole mask on an arbitrary lattice `S`, independent
of the number of spectators `n`. -/
theorem oneHoleSmooth_configGradient :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (S : Lattice) (c_cell : Cell) (δ_red : ℝ), 0 < δ_red →
      ∀ (n : ℕ) (Y : Fin n → Phys),
        ∑ i : Fin n, ‖fderiv ℝ (fun y => ∏ j : Fin n,
            oneHoleFactorPhys S c_cell δ_red (Function.update Y i y j)) (Y i)‖ ^ 2 ≤
          K₀ * ‖toCoordCLM S‖ ^ 2 / δ_red ^ 2 := by
  obtain ⟨K, hK0, hK, hz⟩ := holeStep_deriv
  refine ⟨(Real.pi / 2 * (3 * (16 * Real.pi * K))) ^ 2, by positivity, ?_⟩
  intro S c_cell δ_red hδ n Y
  refine prod_config_grad_sum_le (by positivity)
    (fun y => holeFactor_mem c_cell δ_red (S.lift id y)) (fun y => ?_) Y
  obtain ⟨D, hD, hDb⟩ := holeFactor_lift_deriv hK0 hK hz S c_cell hδ y
  refine ⟨D, hD, ?_⟩
  have hQ : (Real.pi / 2 * (3 * (16 * Real.pi * K / δ_red) * ‖toCoordCLM S‖)) ^ 2 =
      (Real.pi / 2 * (3 * (16 * Real.pi * K))) ^ 2 * ‖toCoordCLM S‖ ^ 2 / δ_red ^ 2 := by
    field_simp
  rwa [← hQ]

/-! ## 3. One-hole radial harmonic profile, polar-Fubini identity, lift, and masked trace -/

/-- Degree-`k`, component-`a` spherical-harmonic radial moment of `E.chartColumn c`:
`f_{E, k, a}(t) = ∫_{S²} Y_{k, a}(ω) • E.chartColumn c (t • ω) dσ(ω)`. -/
def oneHoleRadialMoment {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (k : ℕ) (a : Fin (2 * k + 1)) (t : ℝ) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  angCoeff ⟨k, a⟩ (E.chartColumn c) t

/-- Compactly supported angular test `ψ_a(ξ) = η(|ξ|) Y_{k, a}(ξ / |ξ|)` (`rfl`-identical to
`crossRadiusTest`). -/
def oneHoleAnnularTest (k : ℕ) (η : ℝ → ℝ) (a : Fin (2 * k + 1)) (x : Phys) : ℂ :=
  ((η ‖x‖ * sphHarm k a (‖x‖⁻¹ • x) : ℝ) : ℂ)

/-- Annular harmonic moment `U_{E, k, η, a}(r) = r^{-k} ∫_{ℝ³} ψ_a(ξ) • E.chartColumn c (r • ξ) dξ`
(`rfl`-identical to `GroundSequence.crossRadiusMoment` on member `E = G.ensemble j`). -/
def oneHoleAnnularMoment {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (k : ℕ) (η : ℝ → ℝ) (a : Fin (2 * k + 1)) (r : ℝ) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  (((r ^ k)⁻¹ : ℝ) : ℂ) •
    ∫ x : Phys, oneHoleAnnularTest k η a x • E.chartColumn c (r • x)

/-- Radial profile normalization `I = ∫_0^∞ t^{k + 2} η(t) dt` (`rfl`-identical to
`crossRadiusI`). -/
def oneHoleAnnularI (k : ℕ) (η : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (k + 2) * η t

/-- Smooth annular support conditions on `η : ℝ → ℝ` (directly implied by
`CrossRadiusProfile`). -/
structure OneHoleAnnularProfile (η : ℝ → ℝ) (r₁ r₂ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  support : tsupport η ⊆ Icc r₁ r₂
  inner_pos : 0 < r₁
  outer_le_one : r₂ ≤ 1

theorem OneHoleAnnularProfile.continuous {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂) : Continuous η :=
  hη.smooth.continuous

theorem OneHoleAnnularProfile.eq_zero_of_lt {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂) {t : ℝ} (ht : t < r₁) : η t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem => not_le_of_gt ht (hη.support hmem).1

theorem OneHoleAnnularProfile.eq_zero_of_gt {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂) {t : ℝ} (ht : r₂ < t) : η t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem => not_le_of_gt ht (hη.support hmem).2

theorem OneHoleAnnularProfile.continuous_annularTest {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂) (k : ℕ) (a : Fin (2 * k + 1)) :
    Continuous (oneHoleAnnularTest k η a) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hev : oneHoleAnnularTest k η a =ᶠ[𝓝 (0 : Phys)] fun _ => (0 : ℂ) := by
      filter_upwards [ball_mem_nhds (0 : Phys) hη.inner_pos] with y hy
      have hnorm : ‖y‖ < r₁ := by simpa using hy
      simp [oneHoleAnnularTest, hη.eq_zero_of_lt hnorm]
    exact (continuousAt_const : ContinuousAt (fun _ : Phys => (0 : ℂ)) 0).congr hev.symm
  · have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hdir : ContinuousAt (fun y : Phys => ‖y‖⁻¹ • y) x :=
      (continuous_norm.continuousAt.inv₀ hnorm_ne).smul continuousAt_id
    have hreal : ContinuousAt (fun y : Phys => η ‖y‖ * sphHarm k a (‖y‖⁻¹ • y)) x :=
      (hη.continuous.continuousAt.comp continuous_norm.continuousAt).mul
        ((continuous_sphHarm k a).continuousAt.comp hdir)
    exact Complex.continuous_ofReal.continuousAt.comp hreal

theorem OneHoleAnnularProfile.hasCompactSupport_annularTest {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂) (k : ℕ) (a : Fin (2 * k + 1)) :
    HasCompactSupport (oneHoleAnnularTest k η a) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Phys) r₂) fun x hx => ?_
  have hgt : r₂ < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
  simp [oneHoleAnnularTest, hη.eq_zero_of_gt hgt]

/-- Periodic lift of any `L²(cellMeasure S)` function is locally integrable on physical space `Phys`. -/
theorem locallyIntegrable_lift_of_memLp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Lattice) {F : Cell → H} (hF : MemLp F 2 (cellMeasure S)) :
    LocallyIntegrable (S.lift F) (volume : Measure Phys) := by
  intro y₀
  let b := Transport.centredChart S y₀
  have hchart : MemLp (S.lift F) 2 (volume.restrict (hardyChartRegion S b)) := by
    change MemLp (fun y => F (S.lift id y)) 2 (volume.restrict (hardyChartRegion S b))
    exact hF.comp_measurePreserving (SharedWard.project_chart_preserving S b)
  let U : Set Phys :=
    {y : Phys | ∀ d : Fin 3, |toCoordCLM S y d - toCoord S y₀ d| < 1 / 4} ∩ ball y₀ 1
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ isOpen_ball
    rw [show {y : Phys | ∀ d : Fin 3, |toCoordCLM S y d - toCoord S y₀ d| < 1 / 4} =
      ⋂ d : Fin 3, {y : Phys | |toCoordCLM S y d - toCoord S y₀ d| < 1 / 4} by
      ext y; simp]
    exact isOpen_iInter_of_finite fun d =>
      isOpen_lt ((((ContinuousLinearMap.proj d).comp (toCoordCLM S)).continuous.sub
        continuous_const).abs) continuous_const
  have hy₀ : y₀ ∈ U := by
    refine ⟨fun d => ?_, mem_ball_self zero_lt_one⟩
    change |toCoord S y₀ d - toCoord S y₀ d| < 1 / 4
    norm_num
  have hU_sub : U ⊆ hardyChartRegion S b := by
    intro y hy
    refine ⟨toCoord S y, fun d => ?_, fromCoord_toCoord S y⟩
    have hd : |toCoord S y d - toCoord S y₀ d| < 1 / 4 := hy.1 d
    rw [abs_lt] at hd
    simp only [b, Transport.centredChart, mem_Ioc]
    exact ⟨by linarith, by linarith⟩
  have hU_memLp : MemLp (S.lift F) 2 (volume.restrict U) :=
    hchart.mono_measure (Measure.restrict_mono hU_sub le_rfl)
  have hU_fin : volume U < (∞ : ℝ≥0∞) :=
    (measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin⟩
  exact ⟨U, hU_open.mem_nhds hy₀, hU_memLp.integrable (by norm_num)⟩

/-- `x ↦ E.chartColumn c (r • x)` is locally integrable on `Phys` for every `c : Phys` and `r : ℝ`. -/
theorem locallyIntegrable_chartColumn_smul {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (r : ℝ) :
    LocallyIntegrable (fun x : Phys => E.chartColumn c (r • x)) (volume : Measure Phys) := by
  by_cases hr : r = 0
  · subst hr
    simpa [zero_smul] using
      (locallyIntegrable_const (E.chartColumn c 0) :
        LocallyIntegrable (fun _ : Phys => E.chartColumn c 0) (volume : Measure Phys))
  · let S := Λ.supercell l hl
    have hli := locallyIntegrable_lift_of_memLp S E.column_memLp
    intro x₀
    obtain ⟨V, hV_nhds, hV_int⟩ := hli (c + r • x₀)
    obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let B := ball (c + r • x₀) ε
    have hB_int : Integrable (B.indicator (S.lift E.column)) (volume : Measure Phys) :=
      (integrable_indicator_iff measurableSet_ball).mpr (hV_int.mono_set hball_sub)
    have hshift_int : Integrable (fun y : Phys => B.indicator (S.lift E.column) (c + y))
        (volume : Measure Phys) :=
      hB_int.comp_add_left c
    have hmap : MemLp (fun y : Phys => B.indicator (S.lift E.column) (c + y)) 1
        (Measure.map (fun x : Phys => r • x) (volume : Measure Phys)) := by
      rw [Measure.map_addHaar_smul (volume : Measure Phys) hr]
      exact (memLp_one_iff_integrable.mpr hshift_int).smul_measure ENNReal.ofReal_ne_top
    have hsmul_int : Integrable (fun x : Phys => B.indicator (S.lift E.column) (c + r • x))
        (volume : Measure Phys) :=
      memLp_one_iff_integrable.mp
        (hmap.comp_of_map
          (continuous_const_smul r : Continuous fun x : Phys => r • x).aemeasurable)
    let W : Set Phys := (fun x : Phys => c + r • x) ⁻¹' B
    have hW_open : IsOpen W :=
      isOpen_ball.preimage (continuous_const.add (continuous_const_smul r))
    have hx₀W : x₀ ∈ W := show c + r • x₀ ∈ B from mem_ball_self hε
    have hind_eq : (fun x : Phys => B.indicator (S.lift E.column) (c + r • x)) =
        W.indicator (fun x : Phys => E.chartColumn c (r • x)) := by
      funext x
      by_cases hx : x ∈ W
      · have hxB : c + r • x ∈ B := hx
        simp [S, W, GroundCell.chartColumn, hx, hxB]
      · have hxB : c + r • x ∉ B := hx
        simp [W, hx, hxB]
    rw [hind_eq] at hsmul_int
    exact ⟨W, hW_open.mem_nhds hx₀W,
      (integrable_indicator_iff hW_open.measurableSet).mp hsmul_int⟩

/-- Bochner integrability of the 3D annular-moment integrand for every `c : Phys` and `r : ℝ`. -/
theorem integrable_oneHoleAnnularIntegrand {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (k : ℕ) {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂) (a : Fin (2 * k + 1)) (r : ℝ) :
    Integrable (fun x : Phys => oneHoleAnnularTest k η a x • E.chartColumn c (r • x))
      (volume : Measure Phys) :=
  (locallyIntegrable_chartColumn_smul E c r).integrable_smul_left_of_hasCompactSupport
    (hη.continuous_annularTest k a) (hη.hasCompactSupport_annularTest k a)

/-- **Exact Polar-Fubini Identity (`1H` bridge):** for any `0 < r` and smooth compactly
supported annular profile `η`, the 3D annular moment `oneHoleAnnularMoment E c k η a r`
(`= G.crossRadiusMoment`) equals the 1D radial integral of `oneHoleRadialMoment`:
`∫_{u > 0} (u^{k + 2} η(u)) • ((r u)^{-k} • f_{E, k, a}(r u)) du`. -/
theorem oneHoleAnnularMoment_eq_radialIntegral {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (k : ℕ)
    {η : ℝ → ℝ} {r₁ r₂ : ℝ} (hη : OneHoleAnnularProfile η r₁ r₂)
    (a : Fin (2 * k + 1)) {r : ℝ} (hr : 0 < r) :
    IntegrableOn
      (fun u : ℝ =>
        (u ^ (k + 2) * η u) • (((r * u) ^ k)⁻¹ • oneHoleRadialMoment E c k a (r * u)))
      (Ioi (0 : ℝ)) volume ∧
    oneHoleAnnularMoment E c k η a r =
      ∫ u in Ioi (0 : ℝ),
        (u ^ (k + 2) * η u) • (((r * u) ^ k)⁻¹ • oneHoleRadialMoment E c k a (r * u)) := by
  let S := Λ.supercell l hl
  let n := spectators M l
  let ν := Measure.volumeIoiPow 2
  let e := homeomorphUnitSphereProd Phys
  have hpunct : MeasurableSet ({0}ᶜ : Set Phys) := (measurableSet_singleton 0).compl
  have he : MeasurePreserving e ((volume : Measure Phys).comap (↑)) (sphMeasure.prod ν) := by
    have h := (volume : Measure Phys).measurePreserving_homeomorphUnitSphereProd
    simpa [e, ν, finrank_euclideanSpace] using h
  let g : Phys → ColumnSpace S n :=
    fun x => oneHoleAnnularTest k η a x • E.chartColumn c (r • x)
  have hg_int : Integrable g (volume : Measure Phys) :=
    integrable_oneHoleAnnularIntegrand E c k hη a r
  let G : sphere (0 : Phys) 1 × Ioi (0 : ℝ) → ColumnSpace S n :=
    fun p => (η (p.2 : ℝ) * sphHarm k a p.1) • E.chartColumn c ((r * (p.2 : ℝ)) • (p.1 : Phys))
  have hcomp : ∀ z : ({0}ᶜ : Set Phys), G (e z) = g (z : Phys) := by
    intro z
    have hz : (z : Phys) ≠ 0 := z.2
    have hn : 0 < ‖(z : Phys)‖ := norm_pos_iff.mpr hz
    dsimp only [G, g, oneHoleAnnularTest]
    rw [Complex.coe_smul]
    simp only [e, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    congr 2
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
  have hg_punct : Integrable (g ∘ Subtype.val) ((volume : Measure Phys).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hpunct).mp hg_int.integrableOn
  have hGe_int : Integrable (G ∘ e) ((volume : Measure Phys).comap Subtype.val) :=
    hg_punct.congr (ae_of_all _ fun z => (hcomp z).symm)
  have hG_int : Integrable G (sphMeasure.prod ν) := by
    rwa [← he.map_eq, (Homeomorph.measurableEmbedding e).integrable_map_iff]
  have hinner_eq : ∀ u : Ioi (0 : ℝ),
      (∫ s_sph : sphere (0 : Phys) 1, G (s_sph, u) ∂sphMeasure) =
        η (u : ℝ) • oneHoleRadialMoment E c k a (r * (u : ℝ)) := by
    intro u
    dsimp only [G, oneHoleRadialMoment, angCoeff, Yk]
    simp_rw [mul_smul]
    exact integral_smul (η (u : ℝ)) _
  have hν_int : Integrable (fun u : Ioi (0 : ℝ) =>
      η (u : ℝ) • oneHoleRadialMoment E c k a (r * (u : ℝ))) ν := by
    simpa only [hinner_eq] using hG_int.integral_prod_right
  have hdens_meas : Measurable (fun u : Ioi (0 : ℝ) => ENNReal.ofReal ((u : ℝ) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const 2)
  have hdens_lt : ∀ᵐ u : Ioi (0 : ℝ) ∂((volume : Measure ℝ).comap (↑)),
      ENNReal.ofReal ((u : ℝ) ^ 2) < (∞ : ℝ≥0∞) :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hcomap_int : Integrable
      (fun u : Ioi (0 : ℝ) =>
        ((u : ℝ) ^ 2 * η (u : ℝ)) • oneHoleRadialMoment E c k a (r * (u : ℝ)))
      ((volume : Measure ℝ).comap (↑)) := by
    have h1 := (integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt).mp hν_int
    refine h1.congr (ae_of_all _ fun u => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg (u : ℝ)), mul_smul]
  have hIoi_int_raw : IntegrableOn
      (fun u : ℝ => (u ^ 2 * η u) • oneHoleRadialMoment E c k a (r * u))
      (Ioi (0 : ℝ)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hcomap_int
  have hscalar_eq : ∀ u ∈ Ioi (0 : ℝ),
      (r ^ k)⁻¹ • ((u ^ 2 * η u) • oneHoleRadialMoment E c k a (r * u)) =
        (u ^ (k + 2) * η u) • (((r * u) ^ k)⁻¹ • oneHoleRadialMoment E c k a (r * u)) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hu_pow_ne : u ^ k ≠ 0 := (pow_pos hu_pos k).ne'
    rw [smul_smul, smul_smul]
    congr 1
    rw [mul_pow, mul_inv, pow_add]
    field_simp [hu_pow_ne]
  have hIoi_int : IntegrableOn
      (fun u : ℝ =>
        (u ^ (k + 2) * η u) • (((r * u) ^ k)⁻¹ • oneHoleRadialMoment E c k a (r * u)))
      (Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun (hIoi_int_raw.smul (r ^ k)⁻¹) hscalar_eq measurableSet_Ioi
  refine ⟨hIoi_int, ?_⟩
  have hint_eq : (∫ x : Phys, g x) =
      ∫ u in Ioi (0 : ℝ), (u ^ 2 * η u) • oneHoleRadialMoment E c k a (r * u) := by
    calc
      (∫ x : Phys, g x)
        = ∫ z : ({0}ᶜ : Set Phys), g (z : Phys) ∂((volume : Measure Phys).comap (↑)) := by
          rw [integral_subtype_comap hpunct g, restrict_compl_singleton]
      _ = ∫ z : ({0}ᶜ : Set Phys), G (e z) ∂((volume : Measure Phys).comap (↑)) :=
          integral_congr_ae (ae_of_all _ fun z => (hcomp z).symm)
      _ = ∫ p, G p ∂(sphMeasure.prod ν) :=
          he.integral_comp (Homeomorph.measurableEmbedding e) G
      _ = ∫ u : Ioi (0 : ℝ), (∫ s_sph : sphere (0 : Phys) 1, G (s_sph, u) ∂sphMeasure) ∂ν :=
          integral_prod_symm G hG_int
      _ = ∫ u : Ioi (0 : ℝ), (η (u : ℝ) • oneHoleRadialMoment E c k a (r * (u : ℝ))) ∂ν := by
          simp_rw [hinner_eq]
      _ = ∫ u in Ioi (0 : ℝ), (u ^ 2 * η u) • oneHoleRadialMoment E c k a (r * u) := by
          simp only [ν, Measure.volumeIoiPow, ENNReal.ofReal]
          rw [integral_withDensity_eq_integral_smul
            ((measurable_subtype_coe.pow_const 2).real_toNNReal),
            integral_subtype_comap measurableSet_Ioi
              (fun u : ℝ => Real.toNNReal (u ^ 2) • (η u • oneHoleRadialMoment E c k a (r * u)))]
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg u), mul_smul]
  unfold oneHoleAnnularMoment
  rw [Complex.coe_smul]
  change (r ^ k)⁻¹ • (∫ x : Phys, g x) = _
  rw [hint_eq, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioi hscalar_eq

/-- Kato cusp rate `κ_k = Z / (k + 1)` at angular degree `k` (`κ_k (2k + 2) / 2 = Z`). -/
def oneHoleCuspRate (Z : ℝ) (k : ℕ) : ℝ :=
  Z / ((k : ℝ) + 1)

theorem oneHoleCuspRate_nonneg {Z : ℝ} (hZ : 0 ≤ Z) (k : ℕ) :
    0 ≤ oneHoleCuspRate Z k :=
  div_nonneg hZ (by positivity)

/-- Cusp-gauged lifted partial-wave profile on `PartialWaveSpace k = ℝ^{2k + 3}`:
`U_{E, k, a}(X) = (exp(κ_k ‖X‖) * (‖X‖ ^ k)⁻¹) • f_{E, k, a}(‖X‖)`. -/
def oneHoleLiftedProfile {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (Z : ℝ) (k : ℕ) (a : Fin (2 * k + 1))
    (X : PartialWaveSpace k) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  (Real.exp (oneHoleCuspRate Z k * ‖X‖) * (‖X‖ ^ k)⁻¹) •
    oneHoleRadialMoment E c k a ‖X‖

/-- Inner sharp-hole lifted profile excising `{∃ i, dist(c_cell, y_i) < δ / l}` so the `X → 0`
limit lies in `ColumnSpace S n` for every angular degree `k : ℕ` (avoiding the `|y_i - c|^{1 - k}`
electron-electron cusp singularity at `y_i = c` when `k ≥ 3`), while remaining completely untapered
on the support `{∀ i, dist(c_cell, y_i) ≥ 2 * (δ / l)}` of `oneHoleSmoothMask ... (δ / l)`. -/
def oneHoleInnerLiftedProfile {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (k : ℕ) (a : Fin (2 * k + 1))
    (X : PartialWaveSpace k) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  oneHoleMask (Λ.supercell l hl) (spectators M l)
    (Transport.cellPoint (Λ.supercell l hl) c) (δ / (2 * (l : ℝ)))
    (oneHoleLiftedProfile E c Z k a X)

open Classical in
/-- Free harmonic coefficient `v_{E, k, a}` on the inner half-hole `{∀ i, dist(c_cell, y_i) ≥ δ / l}`,
defined with zero proof hypotheses as the `L²`-ball average trace `hilbertRep ... 0` when convergent
(and `0` otherwise). -/
def oneHoleFreeCoeff {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (k : ℕ) (a : Fin (2 * k + 1)) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  if ∃ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      Tendsto
        (fun r : ℝ =>
          ⨍ X in ball (0 : PartialWaveSpace k) r,
            oneHoleInnerLiftedProfile E c Z δ k a X ∂(volume : Measure (PartialWaveSpace k)))
        (𝓝[>] (0 : ℝ)) (𝓝 v)
  then hilbertRep (oneHoleInnerLiftedProfile E c Z δ k a) 0
  else 0

/-- Smooth physical-radius masked harmonic trace `z_{E, k, a} = b_δ v_{E, k, a}` at reduced mask
radius `δ / (l : ℝ)`. -/
def oneHoleMaskedTrace {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (k : ℕ) (a : Fin (2 * k + 1)) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  oneHoleSmoothMask (Λ.supercell l hl) (spectators M l)
    (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ))
    (oneHoleFreeCoeff E c Z δ k a)

/-- Smooth-masked lifted profile `b_δ U_{E, k, a}(X)` on `PartialWaveSpace k`. -/
def oneHoleMaskedLiftedProfile {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (k : ℕ) (a : Fin (2 * k + 1))
    (X : PartialWaveSpace k) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  oneHoleSmoothMask (Λ.supercell l hl) (spectators M l)
    (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ))
    (oneHoleLiftedProfile E c Z k a X)

theorem oneHoleFreeCoeff_eq_of_tendsto {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (k : ℕ) (a : Fin (2 * k + 1))
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : Tendsto
      (fun r : ℝ =>
        ⨍ X in ball (0 : PartialWaveSpace k) r,
          oneHoleInnerLiftedProfile E c Z δ k a X ∂(volume : Measure (PartialWaveSpace k)))
      (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    oneHoleFreeCoeff E c Z δ k a = v := by
  classical
  unfold oneHoleFreeCoeff
  have hex : ∃ w : ColumnSpace (Λ.supercell l hl) (spectators M l),
      Tendsto
        (fun r : ℝ =>
          ⨍ X in ball (0 : PartialWaveSpace k) r,
            oneHoleInnerLiftedProfile E c Z δ k a X ∂(volume : Measure (PartialWaveSpace k)))
        (𝓝[>] (0 : ℝ)) (𝓝 w) := ⟨v, hv⟩
  simp only [hex, ↓reduceIte]
  exact hv.limUnder_eq

/-- Whenever `oneHoleInnerLiftedProfile` agrees a.e. on an open neighbourhood `U ∋ 0` with a
function `G` continuous on `U` and `0 < δ`, `oneHoleMaskedTrace E c Z δ k a` equals both
`b_δ (G 0)` and `hilbertRep (oneHoleMaskedLiftedProfile E c Z δ k a) 0`. -/
theorem oneHoleMaskedTrace_eq_hilbertRep_of_continuousOn {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (Z : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (a : Fin (2 * k + 1))
    {U : Set (PartialWaveSpace k)} (hU : IsOpen U) (h0U : (0 : PartialWaveSpace k) ∈ U)
    {G : PartialWaveSpace k → ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hG : ContinuousOn G U)
    (hae : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
      X ∈ U → oneHoleInnerLiftedProfile E c Z δ k a X = G X) :
    oneHoleMaskedTrace E c Z δ k a =
      hilbertRep (oneHoleMaskedLiftedProfile E c Z δ k a) 0 ∧
    oneHoleMaskedTrace E c Z δ k a =
      oneHoleSmoothMask (Λ.supercell l hl) (spectators M l)
        (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (G 0) := by
  let S := Λ.supercell l hl
  let n := spectators M l
  let b := oneHoleSmoothMask S n (Transport.cellPoint S c) (δ / (l : ℝ))
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hδ_red : 0 < δ / (l : ℝ) := div_pos hδ hl_pos
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have htend : Tendsto
      (fun r : ℝ =>
        ⨍ X in ball (0 : PartialWaveSpace k) r,
          oneHoleInnerLiftedProfile E c Z δ k a X ∂(volume : Measure (PartialWaveSpace k)))
      (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ₂, hδ₂, hc⟩ :=
      Metric.continuousAt_iff.mp (hG.continuousAt (hU.mem_nhds h0U)) (η / 2) (half_pos hη)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε hδ₂)] with r hr
    have hsub : closedBall (0 : PartialWaveSpace k) r ⊆ U :=
      (closedBall_subset_ball (hr.2.trans_le (min_le_left _ _))).trans hballU
    rw [setAverage_congr_fun measurableSet_ball
      (hae.mono fun y hy hyb => hy (hsub (ball_subset_closedBall hyb)))]
    have hmem : (⨍ y in ball (0 : PartialWaveSpace k) r, G y) ∈ closedBall (G 0) (η / 2) := by
      refine (convex_closedBall _ _).set_average_mem isClosed_closedBall
        (measure_ball_pos volume 0 hr.1).ne' measure_ball_lt_top.ne
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
        (((hG.mono hsub).integrableOn_compact (isCompact_closedBall 0 r)).mono_set
          ball_subset_closedBall)
      exact mem_closedBall.mpr
        (hc ((mem_ball.mp hy).trans (hr.2.trans_le (min_le_right _ _)))).le
    exact (mem_closedBall.mp hmem).trans_lt (half_lt_self hη)
  have hfree : oneHoleFreeCoeff E c Z δ k a = G 0 :=
    oneHoleFreeCoeff_eq_of_tendsto E c Z δ k a htend
  have hmasked_eq : oneHoleMaskedTrace E c Z δ k a = b (G 0) := by
    unfold oneHoleMaskedTrace
    rw [hfree]
  have habsorb : ∀ X : PartialWaveSpace k,
      oneHoleMaskedLiftedProfile E c Z δ k a X =
        b (oneHoleInnerLiftedProfile E c Z δ k a X) := by
    intro X
    unfold oneHoleMaskedLiftedProfile oneHoleInnerLiftedProfile
    rw [show δ / (2 * (l : ℝ)) = (δ / (l : ℝ)) / 2 by ring]
    exact (oneHoleSmoothMask_comp_inner_oneHoleMask S n (Transport.cellPoint S c) hδ_red _).symm
  have hrep : hilbertRep (oneHoleMaskedLiftedProfile E c Z δ k a) 0 = b (G 0) :=
    hilbertRep_eqOn_of_continuousOn hU (b.continuous.comp_continuousOn hG)
      (hae.mono fun X hX hXU => by rw [habsorb X, hX hXU]; rfl) h0U
  exact ⟨hmasked_eq.trans hrep.symm, hmasked_eq⟩

private theorem oneHole_ae_translate {P : Phys → Prop} (c : Phys) (h : ∀ᵐ y : Phys, P y) :
    ∀ᵐ x : Phys, P (c + x) :=
  (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae h

private theorem ae_columnSpectatorAntisymm_chartColumn {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) :
    ∀ᵐ x : Phys, Transport.ColumnSpectatorAntisymm (Λ.supercell l hl) (E.chartColumn c x) := by
  have hae_phys := ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl)
    (Transport.colTrace_groundColumn_antisymm E)
  exact (oneHole_ae_translate c hae_phys).mono fun _ hx => hx

private theorem columnSpectatorAntisymm_angCoeff {S : Lattice} {n : ℕ} (idx : SphIdx)
    (u : Phys → ColumnSpace S n) (t : ℝ)
    (ht : ∀ᵐ s_sph : sphere (0 : Phys) 1 ∂sphMeasure,
      Transport.ColumnSpectatorAntisymm S (u (t • (s_sph : Phys)))) :
    Transport.ColumnSpectatorAntisymm S (angCoeff idx u t) := by
  unfold angCoeff
  exact Transport.columnSpectatorAntisymm_integral
    (ht.mono fun s_sph hs => Transport.columnSpectatorAntisymm_smul (Yk idx s_sph) hs)

/-- For almost every radius `t > 0`, `oneHoleRadialMoment E c k a t` is signed antisymmetric in
the spectators. -/
theorem ae_columnSpectatorAntisymm_oneHoleRadialMoment {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (k : ℕ) (a : Fin (2 * k + 1)) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      Transport.ColumnSpectatorAntisymm (Λ.supercell l hl) (oneHoleRadialMoment E c k a t) :=
  (ae_sphere_of_ae (ae_columnSpectatorAntisymm_chartColumn E c)).mono fun t ht =>
    columnSpectatorAntisymm_angCoeff ⟨k, a⟩ (E.chartColumn c) t ht

/-- Almost everywhere on `PartialWaveSpace k`, `oneHoleLiftedProfile E c Z k a` is signed
antisymmetric in the spectators. -/
theorem ae_columnSpectatorAntisymm_oneHoleLiftedProfile {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (Z : ℝ) (k : ℕ)
    (a : Fin (2 * k + 1)) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
      Transport.ColumnSpectatorAntisymm (Λ.supercell l hl)
        (oneHoleLiftedProfile E c Z k a X) := by
  let S := Λ.supercell l hl
  have hae_r_univ : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioi (0 : ℝ) →
      Transport.ColumnSpectatorAntisymm S (oneHoleRadialMoment E c k a t) :=
    (ae_restrict_iff' measurableSet_Ioi).mp
      (ae_columnSpectatorAntisymm_oneHoleRadialMoment E c k a)
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_r_univ)
  let M_set : Set (PartialWaveSpace k) := (fun X : PartialWaveSpace k => ‖X‖) ⁻¹' N
  have hM_meas : MeasurableSet M_set := measurable_norm hN_meas
  have hG_meas : Measurable (N.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hN_meas
  have hM_zero : (volume : Measure (PartialWaveSpace k)) M_set = 0 := by
    have hind : M_set.indicator (1 : PartialWaveSpace k → ℝ≥0∞) =
        fun X : PartialWaveSpace k => N.indicator (1 : ℝ → ℝ≥0∞) ‖X‖ := by
      funext X
      by_cases hX : ‖X‖ ∈ N <;> simp [M_set, hX]
    rw [← lintegral_indicator_one hM_meas, hind, partialWave_lintegral_radial k hG_meas]
    have hN_rest_zero : (volume.restrict (Ioi (0 : ℝ))) N = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ N).trans_eq hN_zero) zero_le
    have hinner0 : ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2 * k + 2)) * N.indicator (1 : ℝ → ℝ≥0∞) r = 0 := by
      have hNr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ∉ N := by
        rw [ae_iff]
        simpa using hN_rest_zero
      have hzero_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
          ENNReal.ofReal (r ^ (2 * k + 2)) * N.indicator (1 : ℝ → ℝ≥0∞) r = 0 :=
        hNr.mono fun r hr => by rw [indicator_of_notMem hr, mul_zero]
      rw [lintegral_congr_ae hzero_ae, lintegral_zero]
    rw [hinner0, mul_zero]
  have hae_X : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), ‖X‖ ∉ N := by
    rw [ae_iff]
    exact measure_mono_null (fun X hX => by simpa [M_set] using hX) hM_zero
  have h0_null : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : PartialWaveSpace k))
  filter_upwards [hae_X, h0_null] with X hXN hX0
  have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  have hrad : Transport.ColumnSpectatorAntisymm S (oneHoleRadialMoment E c k a ‖X‖) := by
    by_contra hnot
    exact hXN (hN_sub fun h => hnot (h hpos))
  unfold oneHoleLiftedProfile
  exact Transport.columnSpectatorAntisymm_smul _ hrad

/-- `oneHoleFreeCoeff` is unconditionally signed antisymmetric in the spectators. -/
theorem columnSpectatorAntisymm_oneHoleFreeCoeff {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (k : ℕ)
    (a : Fin (2 * k + 1)) :
    Transport.ColumnSpectatorAntisymm (Λ.supercell l hl) (oneHoleFreeCoeff E c Z δ k a) := by
  classical
  let S := Λ.supercell l hl
  unfold oneHoleFreeCoeff
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    unfold hilbertRep
    rw [hv.limUnder_eq]
    have hae_inner : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
        Transport.ColumnSpectatorAntisymm S (oneHoleInnerLiftedProfile E c Z δ k a X) :=
      (ae_columnSpectatorAntisymm_oneHoleLiftedProfile E c Z k a).mono fun X hX =>
        Transport.columnSpectatorAntisymm_oneHoleMask _ _ hX
    refine Transport.columnSpectatorAntisymm_of_tendsto hv ?_
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with r (_hr : 0 < r)
    rw [average_eq]
    exact Transport.columnSpectatorAntisymm_smul _
      (Transport.columnSpectatorAntisymm_integral (ae_restrict_of_ae hae_inner))
  · exact Transport.columnSpectatorAntisymm_zero

/-- `oneHoleMaskedTrace` is unconditionally signed antisymmetric in the spectators. -/
theorem columnSpectatorAntisymm_oneHoleMaskedTrace {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (k : ℕ)
    (a : Fin (2 * k + 1)) :
    Transport.ColumnSpectatorAntisymm (Λ.supercell l hl) (oneHoleMaskedTrace E c Z δ k a) :=
  columnSpectatorAntisymm_oneHoleSmoothMask _ _ _
    (columnSpectatorAntisymm_oneHoleFreeCoeff E c Z δ k a)

/-- `oneHoleMaskedTrace` is unconditionally spectator-norm symmetric. -/
theorem columnSpectatorSymm_oneHoleMaskedTrace {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (k : ℕ)
    (a : Fin (2 * k + 1)) :
    Transport.ColumnSpectatorSymm (Λ.supercell l hl) (oneHoleMaskedTrace E c Z δ k a) :=
  (columnSpectatorAntisymm_oneHoleMaskedTrace E c Z δ k a).spectatorSymm

/-- `oneHoleMaskedTrace` unconditionally has a physical `c`-hole of radius `oneHolePhysRadius Λ δ`
for every `δ > 0`. -/
theorem hasHole_oneHoleMaskedTrace {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (Z : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (a : Fin (2 * k + 1)) :
    Transport.HasHole (Λ.supercell l hl) c (oneHolePhysRadius Λ δ)
      (oneHoleMaskedTrace E c Z δ k a) :=
  hasHole_oneHoleSmoothMask hl (spectators M l) c hδ (oneHoleFreeCoeff E c Z δ k a)

/-! ## 4. Hole residual relation and exact `_statement` propositions for `1H = S1c.3a` -/

/-- Global `L²` hole-spectator residual relation `R_res = (K_spec + holeCoulomb(c) - E₀) z` on
`ColumnSpace S n`. Using `Transport.holeCoulomb` drops the tag-nucleus constant so `R_res` is
well-defined at both nuclear (`Z > 0`) and interstitial (`Z = 0`) centres `c`. -/
structure IsOneHoleSpectatorResidual {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys)
    (z R_res : ColumnSpace (Λ.supercell l hl) (spectators M l)) : Prop where
  opDomain : SpectatorOperatorDomain E (Transport.cellPoint (Λ.supercell l hl) c) z
  slice_residual :
    ∀ (k_lvl : ℕ) (σ : Fin 2),
      ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
        columnSlice R_res k_lvl σ q =
          sectorKinOp (Λ.supercell l hl) (columnSlice z k_lvl σ) (opDomain.memH2 k_lvl σ) q +
            ((Transport.holeCoulomb M l hl E.cell.green
                (Transport.cellPoint (Λ.supercell l hl) c) q -
              E.groundEnergy : ℝ) : ℂ) * columnSlice z k_lvl σ q

/-- **`1H` Statement (1): uniform weighted exterior angular Hardy tail.**
Fix `(M, c, ρ_c, Z)` (`OneHoleCentre M c ρ_c Z`), physical mask scale `δ > 0`, angular degree
`k : ℕ`, and gap `0 < ε < 1 / 4` (`a_k = k + 1 / 2 - ε`). There exist a physical chart plateau
radius `0 < r_cut ≤ ρ_c`, constants `C, C_H ≥ 0`, size threshold `L₀ : ℕ`, and a smooth radial
cutoff `χ : ℝ → ℝ` (`1` on `[0, r_cut]`, `0` on `[2 * r_cut, ∞)`) such that uniformly for all
`l ≥ L₀`, `E : GroundCell M l hl`, and regularization parameter `η_reg > 0`, the weighted
localized angular tail of `E.chartColumn c` behind `oneHoleSmoothMask` satisfies both the sharp
angular Hardy inequality `(14)` and the uniform 3-term weighted gradient / inverse-square /
hole-form bound `(13)`, together with the singular `r^{-2 a_k - 2}` exterior integral on
`ball 0 r_cut`. -/
def oneHole_weighted_angular_tail_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ) {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      ∃ (r_cut C C_H : ℝ) (L₀ : ℕ) (χ : ℝ → ℝ),
        0 < r_cut ∧ r_cut ≤ ρ_c ∧ 0 ≤ C ∧ 0 ≤ C_H ∧
        ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) ∧
        HasCompactSupport (fun x : Phys => χ ‖x‖) ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
        (∀ r, r ≤ r_cut → χ r = 1) ∧
        (∀ r, 2 * r_cut ≤ r → χ r = 0) ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl),
          let S := Λ.supercell l hl
          let n := spectators M l
          let a_exp := ColumnEngine.angularExponent k ε
          let b := oneHoleSmoothMask S n (Transport.cellPoint S c) (δ / (l : ℝ))
          ∃ hu : MemLp (fun x : Phys => (χ ‖x‖ : ℂ) • E.chartColumn c x) 2 (volume : Measure Phys),
            let u_Lp := hu.toLp (fun x : Phys => (χ ‖x‖ : ℂ) • E.chartColumn c x)
            (∫⁻ x in ball (0 : Phys) r_cut,
              ENNReal.ofReal (‖x‖ ^ (-2 * a_exp - 2) * ‖b (angularTail k u_Lp x)‖ ^ 2) ≤
                ENNReal.ofReal C) ∧
            ∀ {η_reg : ℝ}, 0 < η_reg →
              let w_tail := ColumnEngine.localizedTail k u_Lp b
                (fun r => ColumnEngine.angularWeight a_exp η_reg r * χ r)
              ∃ dx : Fin 3 → Phys → ColumnSpace S n,
                MemLp w_tail 2 (volume : Measure Phys) ∧
                (∀ j : Fin 3, MemLp (dx j) 2 (volume : Measure Phys)) ∧
                HasHilbertWeakGradient w_tail dx ∧
                (∀ᵐ x ∂(volume : Measure Phys),
                  SpectatorFormDomain E (Transport.cellPoint S c) (w_tail x)) ∧
                (((k : ℝ) + 1 / 2) ^ 2 * (∫ x : Phys, ‖w_tail x‖ ^ 2 / ‖x‖ ^ 2) ≤
                  ∫ x : Phys, ∑ j : Fin 3, ‖dx j x‖ ^ 2) ∧
                ((∫ x : Phys, ∑ j : Fin 3, ‖dx j x‖ ^ 2) +
                  (∫ x : Phys, ‖w_tail x‖ ^ 2 / ‖x‖ ^ 2) +
                  (∫ x : Phys,
                    (Transport.holeForm E (Transport.cellPoint S c) (w_tail x) +
                      C_H * ‖w_tail x‖ ^ 2)) ≤ C)

/-- **`1H` Statement (2) (lifted regularity + global hole residual + count & field moments):**
Fix `(M, c, ρ_c, Z)` (`OneHoleCentre M c ρ_c Z`), physical mask scale `δ > 0`, and degree `k : ℕ`.
There exist a lifted chart plateau radius `r_lift > 0`, a restored-field patch radius `r_fld > 0`
with an admissible smear `(η_smear, r_η)`, uniform constants `C_K4, C_Q, C_H, C_res, C_fld ≥ 0`,
and a threshold `L₀ : ℕ` (plus uniform translated count-moment constants `C_cnt m_cnt` for every
`m_cnt : ℕ` and patch radius `r_patch > 0`) such that for all `l ≥ L₀`, `E : GroundCell M l hl`,
and `a : Fin (2 * k + 1)`:
1. A radial `C^∞` cutoff of `oneHoleMaskedLiftedProfile E c Z δ k a` equal to it a.e. on
   `ball (0 : PartialWaveSpace k) r_lift` admits a global `IsHilbertSobolevJet (k + 4) J` on
   `PartialWaveSpace k` with `hilbertJetNormSq J (k + 4) ≤ C_K4`, radial base `J []`, and
   `hilbertRep (J []) 0 = oneHoleMaskedTrace E c Z δ k a`;
2. Every derivative `J w` of order `w.length ≤ k + 3` lies in `SpectatorFormDomain` a.e. with
   shifted hole-form `L²(PartialWaveSpace k)` integral `≤ C_Q`;
3. `z = oneHoleMaskedTrace E c Z δ k a` satisfies `IsOneHoleSpectatorResidual E c z R_z` with
   `‖R_z‖ ≤ C_res`, `‖z‖ ^ 2 ≤ C_K4`, `|Transport.holeForm E (cellPoint S c) z| ≤ C_Q`,
   patch restored-field energy on `closedBall 0 r_fld` around `c` at most `C_fld`, and uniform
   translated count moments `∫ (1 + N_{B(y, r_patch)})^{2 m_cnt} |z|² ≤ C_cnt` over all `y : Phys`. -/
def oneHole_lifted_regularity_and_residual_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ),
      ∃ (r_lift r_fld r_η C_K4 C_Q C_H C_res C_fld : ℝ) (η_smear : NeutralSmear) (L₀ : ℕ),
        0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 < r_fld ∧ 0 < r_η ∧
        GreenSmear r_η η_smear.profile ∧
        ‖toCoordCLM Λ‖ * (r_fld + 2 * r_η) < 2 * δ ∧
        0 ≤ C_K4 ∧ 0 ≤ C_Q ∧ 0 ≤ C_H ∧ 0 ≤ C_res ∧ 0 ≤ C_fld ∧
        (∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
          let S := Λ.supercell l hl
          let n := spectators M l
          let z := oneHoleMaskedTrace E c Z δ k a
          (∃ J : List (Fin (2 * k + 3)) → PartialWaveSpace k → ColumnSpace S n,
            IsHilbertSobolevJet (k + 4) J ∧
            (∃ V : ℝ → ColumnSpace S n,
              J [] =ᵐ[(volume : Measure (PartialWaveSpace k))] fun X => V ‖X‖) ∧
            (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
              X ∈ ball (0 : PartialWaveSpace k) r_lift →
                J [] X = oneHoleMaskedLiftedProfile E c Z δ k a X) ∧
            hilbertRep (J []) 0 = z ∧
            hilbertJetNormSq J (k + 4) ≤ C_K4 ∧
            (∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
              (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
                SpectatorFormDomain E (Transport.cellPoint S c) (J w X)) ∧
              ∫ X : PartialWaveSpace k,
                (Transport.holeForm E (Transport.cellPoint S c) (J w X) +
                  C_H * ‖J w X‖ ^ 2) ≤ C_Q)) ∧
          (∃ R_z : ColumnSpace S n,
            IsOneHoleSpectatorResidual E c z R_z ∧
            ‖R_z‖ ≤ C_res) ∧
          ‖z‖ ^ 2 ≤ C_K4 ∧
          |Transport.holeForm E (Transport.cellPoint S c) z| ≤ C_Q ∧
          (∀ y_fld : Phys,
            ∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 r_fld)
                  (smearChart S E.cell.green η_smear (chargeList M hl x) (toCoord S y_fld)))
                ∂Transport.tagConfigLaw S (particles_succ M hl) (Transport.cellPoint S c) z ≤
              ENNReal.ofReal C_fld)) ∧
        ∀ (r_patch : ℝ), 0 < r_patch → ∀ (m_cnt : ℕ),
          ∃ (C_cnt : ℝ) (L_cnt : ℕ), 0 ≤ C_cnt ∧ L₀ ≤ L_cnt ∧
            ∀ (l : ℕ) (hl : 1 ≤ l), L_cnt ≤ l →
              ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)) (y : Phys),
                let S := Λ.supercell l hl
                let n := spectators M l
                let z := oneHoleMaskedTrace E c Z δ k a
                ∫ p, (1 + taggedCount (radialCoreBall S y r_patch) p.2.2) ^ (2 * m_cnt) *
                    ‖z p‖ ^ 2 ∂columnMeasure S n ≤ C_cnt

/-- **`1H` Statement (3): uniform masked harmonic trace asymptotics.**
Fix `(M, c, ρ_c, Z)` (`OneHoleCentre M c ρ_c Z`), physical mask scale `δ > 0`, and degree `k : ℕ`.
There exist `t₀ > 0`, `C, C_Q, C_H ≥ 0`, and `L₀ : ℕ` such that uniformly for all `l ≥ L₀`,
`E : GroundCell M l hl`, and `a : Fin (2 * k + 1)`, with `z = oneHoleMaskedTrace E c Z δ k a`,
`b = oneHoleSmoothMask S n (cellPoint S c) (δ / l)`, and
`b_sharp = oneHoleMask S n (cellPoint S c) (2 * (δ / l))`:
1. `‖z‖ ≤ C`, `SpectatorFormDomain E (cellPoint S c) z`, and `|holeForm E (cellPoint S c) z| ≤ C_Q`;
2. On the continuous Sobolev representative `hilbertRep (oneHoleMaskedLiftedProfile E c Z δ k a)`,
   `∀ X ∈ closedBall 0 t₀`, `‖rep X - z‖ ≤ C * ‖X‖ ^ (3 / 2 : ℝ)`;
3. For Lebesgue-almost-every `t ∈ Ioc 0 t₀` (since `E.cell.ψ` is an `Lp` equivalence class, single
   2D spheres `{‖x‖ = t}` are 3D null sets), both `b` and `b_sharp` satisfy the `O(t^{k + 3/2})`
   `K`-norm trace asymptotics, and the gauged radial profile satisfies the `O(√t)` form-energy
   (`Q`-norm) trace asymptotics (`holeForm + C_H ‖·‖² ≤ C_Q * t`). -/
def oneHole_harmonic_trace_asymptotics_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ),
      ∃ (t₀ C C_Q C_H : ℝ) (L₀ : ℕ),
        0 < t₀ ∧ t₀ ≤ ρ_c ∧ 0 ≤ C ∧ 0 ≤ C_Q ∧ 0 ≤ C_H ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
          let S := Λ.supercell l hl
          let n := spectators M l
          let κ := oneHoleCuspRate Z k
          let z := oneHoleMaskedTrace E c Z δ k a
          let b := oneHoleSmoothMask S n (Transport.cellPoint S c) (δ / (l : ℝ))
          let b_sharp := oneHoleMask S n (Transport.cellPoint S c) (2 * (δ / (l : ℝ)))
          ‖z‖ ≤ C ∧
          SpectatorFormDomain E (Transport.cellPoint S c) z ∧
          |Transport.holeForm E (Transport.cellPoint S c) z| ≤ C_Q ∧
          (∀ X ∈ closedBall (0 : PartialWaveSpace k) t₀,
            ‖hilbertRep (oneHoleMaskedLiftedProfile E c Z δ k a) X - z‖ ≤
              C * ‖X‖ ^ (3 / 2 : ℝ)) ∧
          (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc 0 t₀ →
            ‖b (oneHoleRadialMoment E c k a t) -
                (t ^ k * Real.exp (-κ * t)) • z‖ ≤
              C * t ^ ((k : ℝ) + 3 / 2) ∧
            ‖b_sharp (oneHoleRadialMoment E c k a t) -
                (t ^ k * Real.exp (-κ * t)) • b_sharp z‖ ≤
              C * t ^ ((k : ℝ) + 3 / 2) ∧
            (let d_t := ((t ^ k)⁻¹ * Real.exp (κ * t)) • b (oneHoleRadialMoment E c k a t) - z
             SpectatorFormDomain E (Transport.cellPoint S c) d_t ∧
             0 ≤ Transport.holeForm E (Transport.cellPoint S c) d_t + C_H * ‖d_t‖ ^ 2 ∧
             Transport.holeForm E (Transport.cellPoint S c) d_t + C_H * ‖d_t‖ ^ 2 ≤
               C_Q * t))

/-- **`1H` Direct `S1c.3c` Annular-Moment Corollary Statement:**
for any smooth compactly supported annular profile `OneHoleAnnularProfile η r₁ r₂` (`0 < r₁`,
`r₂ ≤ 1`, including any `CrossRadiusProfile`), uniformly for all `l ≥ L₀`,
`E : GroundCell M l hl`, `a : Fin (2 * k + 1)`, and **every** `r ∈ Ioc 0 r₀`:
`‖b (oneHoleAnnularMoment E c k η a r) - I • z‖ ≤ C_η * r` and
`‖b_sharp (oneHoleAnnularMoment E c k η a r) - I • (b_sharp z)‖ ≤ C_η * r`,
where `I = oneHoleAnnularI k η = ∫_{t > 0} t^{k + 2} η(t) dt`. -/
def oneHole_annular_moment_asymptotics_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ) (η : ℝ → ℝ) (r₁ r₂ : ℝ),
      OneHoleAnnularProfile η r₁ r₂ →
      ∃ (r₀ C C_η : ℝ) (L₀ : ℕ),
        0 < r₀ ∧ r₀ ≤ ρ_c ∧ 0 ≤ C ∧ 0 ≤ C_η ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
          let S := Λ.supercell l hl
          let n := spectators M l
          let z := oneHoleMaskedTrace E c Z δ k a
          let b := oneHoleSmoothMask S n (Transport.cellPoint S c) (δ / (l : ℝ))
          let b_sharp := oneHoleMask S n (Transport.cellPoint S c) (2 * (δ / (l : ℝ)))
          let I := oneHoleAnnularI k η
          ‖z‖ ≤ C ∧
          ‖b_sharp z‖ ≤ C ∧
          ∀ r ∈ Ioc 0 r₀,
            ‖b (oneHoleAnnularMoment E c k η a r) - I • z‖ ≤ C_η * r ∧
            ‖b_sharp (oneHoleAnnularMoment E c k η a r) - I • b_sharp z‖ ≤ C_η * r

private theorem abs_exp_neg_mul_sub_one_le (κ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.exp (-κ * t) - 1| ≤ (|κ| * Real.exp |κ|) * t := by
  by_cases hκ : 0 ≤ κ
  · have hnn : 0 ≤ κ * t := mul_nonneg hκ ht0
    have h1 : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - κ * t ≤ Real.exp (-κ * t) := by
      have := Real.add_one_le_exp (-κ * t)
      linarith
    have habs : |Real.exp (-κ * t) - 1| ≤ κ * t := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hexp : (1 : ℝ) ≤ Real.exp κ := Real.one_le_exp hκ
    rw [abs_of_nonneg hκ]
    calc
      |Real.exp (-κ * t) - 1| ≤ 1 * (κ * t) := by linarith
      _ ≤ Real.exp κ * (κ * t) := mul_le_mul_of_nonneg_right hexp hnn
      _ = (κ * Real.exp κ) * t := by ring
  · push Not at hκ
    let s := -κ * t
    have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
    have hs_le : s ≤ |κ| := by
      dsimp [s]
      rw [abs_of_neg hκ]
      nlinarith
    -- Convexity / MVT bound `exp s - 1 ≤ s * exp s` for `s ≥ 0`:
    -- `1 - s * exp (-s) ≤ exp (-s)`? Wait: `1 + (-s) ≤ exp (-s)`, multiply by `exp s > 0`:
    -- `(1 - s) * exp s ≤ 1`, i.e., `exp s - 1 ≤ s * exp s`!
    have hmv : Real.exp s - 1 ≤ s * Real.exp s := by
      have hle := Real.add_one_le_exp (-s)
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos s).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hexp_ge : (1 : ℝ) ≤ Real.exp s := Real.one_le_exp hs0
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge)]
    have hexp_mono : Real.exp s ≤ Real.exp |κ| := Real.exp_le_exp.mpr hs_le
    calc
      Real.exp s - 1 ≤ s * Real.exp s := hmv
      _ ≤ s * Real.exp |κ| := mul_le_mul_of_nonneg_left hexp_mono hs0
      _ = (|κ| * Real.exp |κ|) * t := by
        dsimp [s]
        rw [abs_of_neg hκ]
        ring

/-- **Proved `1H` → `S1c.3c` Reduction:** `oneHole_harmonic_trace_asymptotics_statement`
unconditionally implies `oneHole_annular_moment_asymptotics_statement` via the exact Polar-Fubini
identity `oneHoleAnnularMoment_eq_radialIntegral`. -/
theorem oneHole_annular_moment_asymptotics_of_trace_asymptotics
    (htrace : oneHole_harmonic_trace_asymptotics_statement) :
    oneHole_annular_moment_asymptotics_statement := by
  intro Λ M c ρ_c Z δ hc hδ k η r₁ r₂ hη
  obtain ⟨t₀, C, C_Q, C_H, L₀, ht₀, ht₀_le, hC, _, _, hmain⟩ := htrace M c ρ_c Z δ hc hδ k
  let r₀ := min t₀ 1
  have hr₀_pos : 0 < r₀ := lt_min ht₀ zero_lt_one
  have hr₀_le_ρ : r₀ ≤ ρ_c := (min_le_left t₀ 1).trans ht₀_le
  let κ := oneHoleCuspRate Z k
  have hweight_cont : Continuous (fun u : ℝ => u ^ (k + 2) * η u) :=
    (continuous_pow (k + 2)).mul hη.continuous
  have hweight_cs : HasCompactSupport (fun u : ℝ => u ^ (k + 2) * η u) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := r₁) (b := r₂)) fun u hu => ?_
    have h0 : η u = 0 := image_eq_zero_of_notMem_tsupport fun hm => hu (hη.support hm)
    simp [h0]
  have hweight_int : IntegrableOn (fun u : ℝ => u ^ (k + 2) * η u) (Ioi (0 : ℝ)) volume :=
    (hweight_cont.integrable_of_hasCompactSupport hweight_cs).integrableOn
  let M_η : ℝ := ∫ u in Ioi (0 : ℝ), |u ^ (k + 2) * η u|
  have hM_η_nonneg : 0 ≤ M_η := integral_nonneg fun _ => abs_nonneg _
  let K_err : ℝ := C + (|κ| * Real.exp |κ|) * C
  have hK_err_nonneg : 0 ≤ K_err := by positivity
  let C_η : ℝ := M_η * K_err
  refine ⟨r₀, C, C_η, L₀, hr₀_pos, hr₀_le_ρ, hC, mul_nonneg hM_η_nonneg hK_err_nonneg, ?_⟩
  intro l hl hL E a
  obtain ⟨hz_norm, _, _, _, hae_t⟩ := hmain l hl hL E a
  let S := Λ.supercell l hl
  let n := spectators M l
  let z := oneHoleMaskedTrace E c Z δ k a
  let b := oneHoleSmoothMask S n (Transport.cellPoint S c) (δ / (l : ℝ))
  let b_sharp := oneHoleMask S n (Transport.cellPoint S c) (2 * (δ / (l : ℝ)))
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hδ_red : 0 < δ / (l : ℝ) := div_pos hδ hl_pos
  have hb_sharp_norm : ‖b_sharp z‖ ≤ C := by
    calc
      ‖b_sharp z‖ ≤ ‖b_sharp‖ * ‖z‖ := b_sharp.le_opNorm z
      _ ≤ 1 * C := mul_le_mul (norm_oneHoleMask_le S n _ _) hz_norm (norm_nonneg z) zero_le_one
      _ = C := one_mul C
  refine ⟨hz_norm, hb_sharp_norm, ?_⟩
  intro r hr
  have hr_pos : 0 < r := hr.1
  have hr_le_t₀ : r ≤ t₀ := hr.2.trans (min_le_left t₀ 1)
  have hr_le_one : r ≤ 1 := hr.2.trans (min_le_right t₀ 1)
  obtain ⟨hfub_int, hfub_eq⟩ := oneHoleAnnularMoment_eq_radialIntegral E c k hη a hr_pos
  -- Commute `b : ColumnSpace S n →L[ℂ] ColumnSpace S n` (as real CLM) inside the radial integral.
  let bR : ColumnSpace S n →L[ℝ] ColumnSpace S n := b.restrictScalars ℝ
  have hb_ann :
      b (oneHoleAnnularMoment E c k η a r) - (oneHoleAnnularI k η) • z =
        ∫ u in Ioi (0 : ℝ),
          (u ^ (k + 2) * η u) •
            ((((r * u) ^ k)⁻¹ • b (oneHoleRadialMoment E c k a (r * u))) - z) := by
    change bR (oneHoleAnnularMoment E c k η a r) - (oneHoleAnnularI k η) • z = _
    rw [hfub_eq, ← bR.integral_comp_comm hfub_int]
    have hI_eq : (oneHoleAnnularI k η) • z =
        ∫ u in Ioi (0 : ℝ), (u ^ (k + 2) * η u) • z := by
      unfold oneHoleAnnularI
      exact (integral_smul_const (f := fun u : ℝ => u ^ (k + 2) * η u) z).symm
    rw [hI_eq, ← integral_sub (bR.integrable_comp hfub_int) (hweight_int.smul_const z)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [map_smul, smul_sub]
    rfl
  -- Transfer `∀ᵐ t` to `∀ᵐ u` via `u ↦ r * u` (`r > 0`).
  have hqmp : QuasiMeasurePreserving (fun u : ℝ => r * u) volume volume := by
    refine ⟨(measurable_const_mul r).aemeasurable, ?_⟩
    change Measure.map (fun u : ℝ => r • u) volume ≪ volume
    rw [Measure.map_addHaar_smul volume hr_pos.ne']
    exact Measure.absolutelyContinuous_of_le_smul le_rfl
  have hae_u : ∀ᵐ u ∂(volume : Measure ℝ), r * u ∈ Ioc 0 t₀ →
      ‖b (oneHoleRadialMoment E c k a (r * u)) -
          ((r * u) ^ k * Real.exp (-κ * (r * u))) • z‖ ≤
        C * (r * u) ^ ((k : ℝ) + 3 / 2) :=
    (hqmp.ae hae_t).mono fun u hu hmem => (hu hmem).1
  have hbound_smooth :
      ‖b (oneHoleAnnularMoment E c k η a r) - (oneHoleAnnularI k η) • z‖ ≤ C_η * r := by
    rw [hb_ann]
    have hdom_int : IntegrableOn
        (fun u : ℝ => |u ^ (k + 2) * η u| * (K_err * r)) (Ioi (0 : ℝ)) volume :=
      hweight_int.norm.mul_const (K_err * r)
    refine (norm_integral_le_of_norm_le hdom_int ?_).trans_eq ?_
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae_u] with u hu hu_pos
      by_cases hsupp : u ∈ Icc r₁ r₂
      · have hu_le_one : u ≤ 1 := hsupp.2.trans hη.outer_le_one
        have hru_pos : 0 < r * u := mul_pos hr_pos hu_pos
        have hru_le_t₀ : r * u ≤ t₀ :=
          (mul_le_of_le_one_right hr_pos.le hu_le_one).trans hr_le_t₀
        have hru_le_one : r * u ≤ 1 :=
          (mul_le_of_le_one_right hr_pos.le hu_le_one).trans hr_le_one
        have h1 := hu ⟨hru_pos, hru_le_t₀⟩
        let t := r * u
        have ht_pos : 0 < t := hru_pos
        have ht_pow_pos : 0 < t ^ k := pow_pos ht_pos k
        have hsplit : ((t ^ k)⁻¹ • b (oneHoleRadialMoment E c k a t) - z) =
            (t ^ k)⁻¹ • (b (oneHoleRadialMoment E c k a t) -
              (t ^ k * Real.exp (-κ * t)) • z) +
            (Real.exp (-κ * t) - 1) • z := by
          rw [smul_sub, smul_smul, inv_mul_cancel_left₀ ht_pow_pos.ne', sub_smul, one_smul]
          abel
        have hrpow_eq : (t ^ k)⁻¹ * t ^ ((k : ℝ) + 3 / 2) = t * Real.sqrt t := by
          rw [Real.rpow_add ht_pos, Real.rpow_natCast, ← mul_assoc,
            inv_mul_cancel₀ ht_pow_pos.ne', one_mul,
            show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
            Real.rpow_add ht_pos, Real.rpow_one, Real.sqrt_eq_rpow]
        have hsqrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr hru_le_one
        have ht_le_r : t ≤ r := mul_le_of_le_one_right hr_pos.le hu_le_one
        have herr1 :
            ‖(t ^ k)⁻¹ • (b (oneHoleRadialMoment E c k a t) -
                (t ^ k * Real.exp (-κ * t)) • z)‖ ≤ C * r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pow_pos)]
          calc
            (t ^ k)⁻¹ * ‖b (oneHoleRadialMoment E c k a t) -
                (t ^ k * Real.exp (-κ * t)) • z‖
              ≤ (t ^ k)⁻¹ * (C * t ^ ((k : ℝ) + 3 / 2)) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pow_pos.le)
            _ = C * (t * Real.sqrt t) := by
                rw [← mul_assoc, mul_comm (t ^ k)⁻¹ C, mul_assoc, hrpow_eq]
            _ ≤ C * (r * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul ht_le_r hsqrt_le (Real.sqrt_nonneg t) hr_pos.le) hC
            _ = C * r := by ring
        have herr2 : ‖(Real.exp (-κ * t) - 1) • z‖ ≤ ((|κ| * Real.exp |κ|) * C) * r := by
          rw [norm_smul, Real.norm_eq_abs]
          calc
            |Real.exp (-κ * t) - 1| * ‖z‖
              ≤ ((|κ| * Real.exp |κ|) * t) * C :=
                mul_le_mul (abs_exp_neg_mul_sub_one_le κ ht_pos.le hru_le_one) hz_norm
                  (norm_nonneg z) (by positivity)
            _ ≤ ((|κ| * Real.exp |κ|) * r) * C :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ht_le_r (by positivity)) hC
            _ = ((|κ| * Real.exp |κ|) * C) * r := by ring
        have htot : ‖(t ^ k)⁻¹ • b (oneHoleRadialMoment E c k a t) - z‖ ≤ K_err * r := by
          rw [hsplit]
          refine (norm_add_le _ _).trans ?_
          dsimp [K_err]
          linarith
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left htot (abs_nonneg _)
      · have h0 : η u = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hsupp (hη.support hm)
        simp [h0]
    · dsimp [C_η, M_η]
      rw [integral_mul_const]
      ring
  refine ⟨hbound_smooth, ?_⟩
  -- Sharp companion follows in one step from `b_sharp ∘ b = b_sharp` and `‖b_sharp‖ ≤ 1`!
  let b_sharpR : ColumnSpace S n →L[ℝ] ColumnSpace S n := b_sharp.restrictScalars ℝ
  have hsharp_eq :
      b_sharp (oneHoleAnnularMoment E c k η a r) - (oneHoleAnnularI k η) • b_sharp z =
        b_sharp (b (oneHoleAnnularMoment E c k η a r) - (oneHoleAnnularI k η) • z) := by
    change b_sharpR (oneHoleAnnularMoment E c k η a r) - (oneHoleAnnularI k η) • b_sharpR z =
      b_sharpR (b (oneHoleAnnularMoment E c k η a r) - (oneHoleAnnularI k η) • z)
    rw [map_sub, map_smul]
    congr 1
    exact (oneHoleMask_two_comp_oneHoleSmoothMask S n _ hδ_red _).symm
  rw [hsharp_eq]
  calc
    ‖b_sharp (b (oneHoleAnnularMoment E c k η a r) - (oneHoleAnnularI k η) • z)‖
      ≤ ‖b_sharp‖ * ‖b (oneHoleAnnularMoment E c k η a r) - (oneHoleAnnularI k η) • z‖ :=
        b_sharp.le_opNorm _
    _ ≤ 1 * (C_η * r) :=
        mul_le_mul (norm_oneHoleMask_le S n _ _) hbound_smooth (norm_nonneg _) zero_le_one
    _ = C_η * r := one_mul _

/-- **`1H` Statement (4): `D`-independent uniform per-nucleus nuclear-chart regularity.**
Fix `(M, c, ρ_c, Z)` (`OneHoleCentre M c ρ_c Z`), physical mask scale `δ > 0`, nuclear-chart
radius `0 < r₀` with `2 * r₀ ≤ ρ_c` and `2 * r₀ ≤ oneHolePhysRadius Λ δ`, and degree `k : ℕ`.
There exist `K ≥ 0` and `L₀ : ℕ` (**chosen completely independently of any transport scale `D`
and of the crystal nucleus index `p`**) such that for all `l ≥ L₀`, `E : GroundCell M l hl`,
`hn : spectators M l = (spectators M l - 1) + 1`, `a : Fin (2 * k + 1)`, and every crystal
nucleus `p : (_ : M.Site) × (Fin 3 → ℤ)`, `z = oneHoleMaskedTrace E c Z δ k a` satisfies:
* **(4a) Physical fractional Fourier `H^{7/4}` bound** (discharging the `AuxiliaryHoleRemoval`
  Fourier tail);
* **(4b) Count-weighted order-`1` local Hilbert Sobolev jet bound**
  `OneHoleNuclearSliceJetBound S hn 1 (crystalNucleus M p) r₀ K z` (discharging the `AuxiliaryHoleRemoval` 3D Hardy
  loss on `B(R_p, ρ)`);
* **(4c) Spectator antisymmetry, spectator norm symmetry, and physical `c`-hole support** at both
  `oneHolePhysRadius Λ δ` and `2 * r₀`. -/
def oneHole_nuclear_chart_regularity_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (hr₀ : 0 < r₀),
      2 * r₀ ≤ ρ_c → 2 * r₀ ≤ oneHolePhysRadius Λ δ → ∀ (k : ℕ),
        ∃ (K : ℝ) (L₀ : ℕ), 0 ≤ K ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
            ∀ (E : GroundCell M l hl)
              (hn : spectators M l = (spectators M l - 1) + 1)
              (a : Fin (2 * k + 1))
              (p : (_ : M.Site) × (Fin 3 → ℤ)),
              let S := Λ.supercell l hl
              let z := oneHoleMaskedTrace E c Z δ k a
              Summable (fun m_freq =>
                physicalFourierWeight S m_freq ^ (7 / 4 : ℝ) *
                  ‖Transport.columnSpectatorCoeff S hn
                    (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) z m_freq‖ ^ 2) ∧
              (spectators M l : ℝ) *
                  physicalSpectatorSobolevNormSq S (7 / 4 : ℝ)
                    (Transport.columnSpectatorCoeff S hn
                      (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) z) ≤ K ∧
              OneHoleNuclearSliceJetBound S hn 1 (crystalNucleus M p) r₀ K z ∧
              Transport.ColumnSpectatorAntisymm S z ∧
              Transport.ColumnSpectatorSymm S z ∧
              Transport.HasHole S c (oneHolePhysRadius Λ δ) z ∧
              Transport.HasHole S c (2 * r₀) z

end ThermalCrystals.Ground
