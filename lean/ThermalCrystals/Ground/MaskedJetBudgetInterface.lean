import ThermalCrystals.Ground.TransportObjects
import ThermalCrystals.Ground.TransportChart
import ThermalCrystals.Ground.SmearEnergyField
import ThermalCrystals.Ground.EmptyShellGreen
import ThermalCrystals.Ground.SpectatorForm
import ThermalCrystals.Ground.SpectatorPointTrace
import ThermalCrystals.Ground.GroundLocalBudgetField
import ThermalCrystals.LatticeSums
import ThermalCrystals.SupercellGeometry
import ThermalCrystals.PhysicalSpectatorRemovalLocal
import ThermalCrystals.SharedCountCalibratedPoleCore

/-!
# Masked-jet budget interface

Early interface layer inside `ThermalCrystals.Ground.FieldWeightedJets`:

1. **`rfl`-exact mirrors:** `physFourierWeight`,
   `jetColumnLaw`, `jetTagConfigLaw`, `jetColumnKineticBudget`, `JetHasHole`,
   `jetHoleCoulomb`, `jetHoleForm`, `jetLocalBudget`, `JetTransportBudgets`, and
   `JetUnnormalizedBudgets`.
2. **Column normalization and scaling:** `normalizeColumn z := (‖z‖⁻¹ : ℝ) • z` with
   `norm_normalizeColumn`, `spectatorFormDomain_normalizeColumn`, `jetHasHole_normalizeColumn`,
   `jetHoleForm_normalizeColumn_le`, `jetTransportBudgets_normalizeColumn`, and
   `jetUnnormalizedBudgets_to_transportBudgets`.
3. **Polynomial cover and field-superposition helpers:** `(1 + D)³ ≤ 4 (1 + D³)` for `0 ≤ D`, plus
   pointwise and `L²(O)` comparisons between spectator `electronCharges` `fieldBudget` and the
   restored tagged neutral field energy of `chargeList M hl (tagJoin ...)`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open PhysicalBoundary GateKinetic Transport

/-! ## 1. `rfl`-exact mirrors -/

/-- Physical inhomogeneous Fourier weight `1 + 2 S.kin 0 m = 1 + |2π (S.A⁻¹)ᵀ m|²` on `S`. -/
def physFourierWeight (S : Lattice) (m : Fin 3 → ℤ) : ℝ :=
  1 + 2 * S.kin 0 m

section Column

variable {n : ℕ}

/-- The spectator configuration law `|v|² d(columnMeasure)` pushed to the spectators. -/
def jetColumnLaw (S : Lattice) (v : ColumnSpace S n) : Measure (Fin n → Cell × Fin 2) :=
  ((columnMeasure S n).withDensity fun p => ‖v p‖ₑ ^ 2).map fun p => p.2.2

/-- The `N`-electron configuration law of the column with the tag reinserted at `z`. -/
def jetTagConfigLaw {N : ℕ} (S : Lattice) (hN : N = n + 1) (z : Cell) (v : ColumnSpace S n) :
    Measure (Fin N → Cell × Fin 2) :=
  ((columnMeasure S n).withDensity fun p => ‖v p‖ₑ ^ 2).map
    fun p => tagJoin hN ((z, p.2.1), p.2.2)

/-- The kinetic budget `T_U` of a column: the sum of the slice budgets. -/
def jetColumnKineticBudget (S : Lattice) (U : Set Cell) (v : ColumnSpace S n) : ℝ≥0∞ :=
  ∑' k, ∑ σ : Fin 2, kineticBudget S U (columnSlice v k σ)

/-- The column has no spectator in the projected closed ball of radius `r` about `c`. -/
def JetHasHole (S : Lattice) (c : Phys) (r : ℝ) (v : ColumnSpace S n) : Prop :=
  ∀ᵐ p ∂columnMeasure S n, v p ≠ 0 → taggedCount (radialCoreBall S c r) p.2.2 = 0

/-- The three configuration budgets of `(P1)`: electron field energy and squared counts on
`closedBall 0 (R + a)` (count radius `5 * a`), plus short pairs touching `radialCoreBall S c R`. -/
def jetLocalBudget (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (R a : ℝ)
    (q : Fin n → Cell × Fin 2) : ℝ :=
  fieldBudget S G η c (closedBall 0 (R + a)) q +
    countBudget S c (closedBall 0 (R + a)) (5 * a) q +
    pairBudget S η (radialCoreBall S c R) q

end Column

section FormAndPremises

variable {Λ : Lattice}

section InnerForm

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- Coulomb energy of the spectators with the tag at `z`, without the tag–nucleus constant. -/
def jetHoleCoulomb (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) : ℝ :=
  spectatorCoulomb M l hl G q + ∑ k, G ((q k).1 - z)

/-- The hole energy `⟨H⟩`: `spectatorForm` without the tag–nucleus constant. -/
def jetHoleForm (E : GroundCell M l hl) (z : Cell)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : ℝ :=
  columnKinForm v +
    (∫ p, jetHoleCoulomb M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
    E.groundEnergy * ‖v‖ ^ 2

/-- `(P1)` and the `(C3)` restored-field / tagged-count budgets at scale `D`, each bounded by
`CP * (1 + D ^ 3)`. -/
def JetTransportBudgets (M : NeutralMotif Λ) (η : NeutralSmear) (a : ℝ) (E : GroundCell M l hl)
    (c : Phys) (D CP : ℝ) (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : Prop :=
  jetColumnKineticBudget (Λ.supercell l hl) (radialCoreBall (Λ.supercell l hl) c (2 * D)) v ≤
      ENNReal.ofReal (CP * (1 + D ^ 3)) ∧
    (∫⁻ q, ENNReal.ofReal (jetLocalBudget (Λ.supercell l hl) E.cell.green η c (2 * D) a q)
        ∂jetColumnLaw (Λ.supercell l hl) v) ≤ ENNReal.ofReal (CP * (1 + D ^ 3)) ∧
    (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 (2 * D + a))
          (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl x)
            (toCoord (Λ.supercell l hl) c)))
        ∂jetTagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
          (cellPoint (Λ.supercell l hl) c) v) ≤ ENNReal.ofReal (CP * (1 + D ^ 3)) ∧
    (∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall (Λ.supercell l hl) c (2 * D + a)) x)
        ∂jetTagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
          (cellPoint (Λ.supercell l hl) c) v) ≤ ENNReal.ofReal (CP * (1 + D ^ 3))

/-- Unnormalized masked-jet budgets (Layer A): the combined `(P1)`
expectation `⟨z, (T_O + F_O + Q_O + P_O) z⟩ ≤ C_bud * (1 + D ^ 3)`, together with the restored
tagged neutral-field energy and expected tagged count on `B_{2D + a}(c)`. -/
structure JetUnnormalizedBudgets (M : NeutralMotif Λ) (η : NeutralSmear) (a : ℝ)
    (E : GroundCell M l hl) (c : Phys) (D C_bud : ℝ)
    (z : ColumnSpace (Λ.supercell l hl) (spectators M l)) : Prop where
  combined_p1_le :
    jetColumnKineticBudget (Λ.supercell l hl) (radialCoreBall (Λ.supercell l hl) c (2 * D)) z +
      (∫⁻ q, ENNReal.ofReal (jetLocalBudget (Λ.supercell l hl) E.cell.green η c (2 * D) a q)
        ∂jetColumnLaw (Λ.supercell l hl) z) ≤ ENNReal.ofReal (C_bud * (1 + D ^ 3))
  restoredField_le :
    (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 (2 * D + a))
          (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl x)
            (toCoord (Λ.supercell l hl) c)))
        ∂jetTagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
          (cellPoint (Λ.supercell l hl) c) z) ≤ ENNReal.ofReal (C_bud * (1 + D ^ 3))
  taggedCount_le :
    (∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall (Λ.supercell l hl) c (2 * D + a)) x)
        ∂jetTagConfigLaw (Λ.supercell l hl) (particles_succ M hl)
          (cellPoint (Λ.supercell l hl) c) z) ≤ ENNReal.ofReal (C_bud * (1 + D ^ 3))

/-- `JetUnnormalizedBudgets` directly implies the four individual `JetTransportBudgets` bounds at
the same constant `C_bud`. -/
theorem JetUnnormalizedBudgets.toJetTransportBudgets {M : NeutralMotif Λ} {η : NeutralSmear}
    {a : ℝ} {E : GroundCell M l hl} {c : Phys} {D C_bud : ℝ}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (h : JetUnnormalizedBudgets M η a E c D C_bud z) :
    JetTransportBudgets M η a E c D C_bud z :=
  ⟨le_self_add.trans h.combined_p1_le,
   le_add_self.trans h.combined_p1_le,
   h.restoredField_le,
   h.taggedCount_le⟩

end InnerForm

end FormAndPremises

/-! ## 2. Polynomial cover and electron ↔ restored field superposition helpers -/

/-- Polynomial cover inequality `(1 + D)³ ≤ 4 (1 + D³)` valid for all `0 ≤ D`, avoiding any
`1 ≤ D` restriction when covering balls of radius `2D + r_η` by fixed-size patches. -/
theorem one_add_cube_le_four_mul_one_add_cube {D : ℝ} (hD : 0 ≤ D) :
    (1 + D) ^ 3 ≤ 4 * (1 + D ^ 3) := by
  have hfac : 4 * (1 + D ^ 3) - (1 + D) ^ 3 = 3 * (D - 1) ^ 2 * (D + 1) := by ring
  have hnn : 0 ≤ 3 * (D - 1) ^ 2 * (D + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (D - 1))) (by linarith)
  linarith

private theorem electronCharges_tagJoin_eq {N n : ℕ} (hN : N = n + 1)
    (z₀ : Cell) (σ : Fin 2) (q : Fin n → Cell × Fin 2) :
    electronCharges (tagJoin hN ((z₀, σ), q)) = ((-1 : ℝ), z₀) :: electronCharges q := by
  subst hN
  unfold electronCharges
  rw [List.ofFn_succ]
  rfl

/-- Exact field superposition for a tagged configuration `tagJoin hN ((z₀, σ), q)`: the restored
neutral smeared field of `chargeList` decomposes into the clamped nuclear field, the single-tag
self-field `[(-1, z₀)]`, and the spectator electron field `electronCharges q`. -/
theorem neutralField_chargeList_tagJoin {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (z₀ : Cell) (σ : Fin 2) (q : Fin (spectators M l) → Cell × Fin 2) (θ : Cell) :
    neutralField (Λ.supercell l hl) G η
        (chargeList M hl (tagJoin (particles_succ M hl) ((z₀, σ), q))) θ =
      neutralField (Λ.supercell l hl) G η (clampedCharges M l hl) θ +
        neutralField (Λ.supercell l hl) G η [((-1 : ℝ), z₀)] θ +
        neutralField (Λ.supercell l hl) G η (electronCharges q) θ := by
  let S := Λ.supercell l hl
  have hcl : chargeList M hl (tagJoin (particles_succ M hl) ((z₀, σ), q)) =
      clampedCharges M l hl ++ electronCharges (tagJoin (particles_succ M hl) ((z₀, σ), q)) := rfl
  have hcons : ((-1 : ℝ), z₀) :: electronCharges q =
      [((-1 : ℝ), z₀)] ++ electronCharges q := rfl
  rw [hcl, congrFun (neutralField_superpose S hG η _ _) θ, Pi.add_apply,
    electronCharges_tagJoin_eq (particles_succ M hl) z₀ σ q, hcons,
    congrFun (neutralField_superpose S hG η _ _) θ, Pi.add_apply, add_assoc]

private theorem continuous_chart_cell (S : Lattice) (p : Fin 3 → ℝ) :
    Continuous fun v : Phys => toCell (p + toCoord S v) := by
  have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  exact (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
    (continuous_const.add red)

private theorem norm_sub_sub_sq_le {V : Type*} [SeminormedAddCommGroup V] (x y z : V) {B : ℝ}
    (hy : ‖y‖ ≤ B) :
    ‖x - y - z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖z‖ ^ 2 + 3 * B ^ 2 := by
  have h1 := norm_sub_le (x - y) z
  have h2 := norm_sub_le x y
  have htri : ‖x - y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hB : ‖y‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]

/-- Deterministic comparison on any compact displacement set `O`: the spectator `fieldBudget` is at
most `3` times the restored tagged `WardShell.fieldEnergy` plus `3` times the single-tag self-field
energy and `3 B² vol(O)` from the uniform clamped nuclear field bound `B`. -/
theorem fieldBudget_le_restoredField_tagJoin {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) {B : ℝ}
    (hB : ∀ θ : Cell,
      ‖neutralField (Λ.supercell l hl) E.cell.green η (clampedCharges M l hl) θ‖ ≤ B)
    (c : Phys) {O : Set Phys} (hO : IsCompact O) (z₀ : Cell) (σ : Fin 2)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    fieldBudget (Λ.supercell l hl) E.cell.green η c O q ≤
      3 * WardShell.fieldEnergy O
          (smearChart (Λ.supercell l hl) E.cell.green η
            (chargeList M hl (tagJoin (particles_succ M hl) ((z₀, σ), q)))
            (toCoord (Λ.supercell l hl) c)) +
        3 * WardShell.fieldEnergy O
          (smearChart (Λ.supercell l hl) E.cell.green η [((-1 : ℝ), z₀)]
            (toCoord (Λ.supercell l hl) c)) +
        3 * B ^ 2 * volume.real O := by
  let S := Λ.supercell l hl
  let G := E.cell.green
  have hG : IsPeriodicGreen S G := E.cell.green_eq
  let p := toCoord S c
  let γ := fun v : Phys => toCell (p + toCoord S v)
  have hγ : Continuous γ := continuous_chart_cell S p
  let x := tagJoin (particles_succ M hl) ((z₀, σ), q)
  let f_full := fun v : Phys => ‖gradient (smearChart S G η (chargeList M hl x) p) v‖ ^ 2
  let f_self := fun v : Phys => ‖gradient (smearChart S G η [((-1 : ℝ), z₀)] p) v‖ ^ 2
  have hfull_eq : ∀ v, f_full v = ‖neutralField S G η (chargeList M hl x) (γ v)‖ ^ 2 := by
    intro v
    dsimp only [f_full]
    change ‖gradient (fun r => smearedPotential S G η (chargeList M hl x)
      (toCell (p + toCoord S r))) v‖ ^ 2 = _
    rw [smeared_chart_gradient S hG η (chargeList M hl x) p v, norm_neg]
  have hself_eq : ∀ v, f_self v = ‖neutralField S G η [((-1 : ℝ), z₀)] (γ v)‖ ^ 2 := by
    intro v
    dsimp only [f_self]
    change ‖gradient (fun r => smearedPotential S G η [((-1 : ℝ), z₀)]
      (toCell (p + toCoord S r))) v‖ ^ 2 = _
    rw [smeared_chart_gradient S hG η [((-1 : ℝ), z₀)] p v, norm_neg]
  have hfull_cont : Continuous f_full := by
    rw [funext hfull_eq]
    exact ((neutralField_continuous S hG η _).comp hγ).norm.pow 2
  have hself_cont : Continuous f_self := by
    rw [funext hself_eq]
    exact ((neutralField_continuous S hG η _).comp hγ).norm.pow 2
  have hpt : ∀ v : Phys,
      ‖gradient (smearChart S G η (electronCharges q) p) v‖ ^ 2 ≤
        3 * f_full v + 3 * f_self v + 3 * B ^ 2 := by
    intro v
    have hgrad : gradient (smearChart S G η (electronCharges q) p) v =
        -neutralField S G η (electronCharges q) (γ v) :=
      smeared_chart_gradient S hG η (electronCharges q) p v
    have hsup := neutralField_chargeList_tagJoin M η hl hG z₀ σ q (γ v)
    have hel : neutralField S G η (electronCharges q) (γ v) =
        neutralField S G η (chargeList M hl x) (γ v) -
          neutralField S G η (clampedCharges M l hl) (γ v) -
          neutralField S G η [((-1 : ℝ), z₀)] (γ v) := by
      rw [hsup]
      abel
    rw [hgrad, norm_neg, hel, hfull_eq v, hself_eq v]
    exact norm_sub_sub_sq_le _ _ _ (hB (γ v))
  have hi_full : IntegrableOn f_full O volume := hfull_cont.continuousOn.integrableOn_compact hO
  have hi_self : IntegrableOn f_self O volume := hself_cont.continuousOn.integrableOn_compact hO
  have hi_const : IntegrableOn (fun _ : Phys => 3 * B ^ 2) O volume :=
    integrableOn_const hO.measure_lt_top.ne
  have hi_sum : IntegrableOn (fun v => 3 * f_full v + 3 * f_self v) O volume :=
    Integrable.add (hi_full.const_mul 3) (hi_self.const_mul 3)
  have hi_tot : IntegrableOn (fun v => 3 * f_full v + 3 * f_self v + 3 * B ^ 2) O volume :=
    Integrable.add hi_sum hi_const
  calc
    fieldBudget S G η c O q =
        ∫ v in O, ‖gradient (smearChart S G η (electronCharges q) p) v‖ ^ 2 := rfl
    _ ≤ ∫ v in O, (3 * f_full v + 3 * f_self v + 3 * B ^ 2) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi_tot (ae_of_all _ hpt)
    _ = 3 * (∫ v in O, f_full v) + 3 * (∫ v in O, f_self v) + 3 * B ^ 2 * volume.real O := by
      rw [integral_add hi_sum hi_const,
        integral_add (hi_full.const_mul 3) (hi_self.const_mul 3),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
        mul_comm (volume.real O)]
    _ = _ := rfl

/-! ## 3. Normalization & scaling theorems for `normalizeColumn` -/

/-- Normalize a column vector in `ColumnSpace S n` by `(‖z‖⁻¹ : ℝ) • z`. -/
def normalizeColumn {S : Lattice} {n : ℕ} (z : ColumnSpace S n) : ColumnSpace S n :=
  (‖z‖⁻¹ : ℝ) • z

/-- Any nonzero column vector normalizes to unit `L²` norm. -/
theorem norm_normalizeColumn {S : Lattice} {n : ℕ} {z : ColumnSpace S n} (hz : z ≠ 0) :
    ‖normalizeColumn z‖ = 1 := by
  rw [normalizeColumn, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem columnSlice_smul_complex {S : Lattice} {n : ℕ} (a : ℂ) (v : ColumnSpace S n)
    (k : ℕ) (σ : Fin 2) :
    columnSlice (a • v) k σ = a • columnSlice v k σ := by
  apply Lp.ext
  have h1 := columnSlice_congr (Lp.coeFn_smul a v) k σ
  filter_upwards [h1, Lp.coeFn_smul a (columnSlice v k σ), columnSlice_ae v k σ]
    with q hq1 hq2 hq3
  rw [hq1, hq2, Pi.smul_apply, Pi.smul_apply, hq3]

private theorem columnSlice_smul_real {S : Lattice} {n : ℕ} (r : ℝ) (v : ColumnSpace S n)
    (k : ℕ) (σ : Fin 2) :
    columnSlice (r • v) k σ = (r : ℂ) • columnSlice v k σ := by
  rw [show (r • v : ColumnSpace S n) = (r : ℂ) • v from (Complex.coe_smul r v).symm]
  exact columnSlice_smul_complex (r : ℂ) v k σ

private theorem sectorKin_re_smul_complex {S : Lattice} {n : ℕ} (a : ℂ) (w : SpaceSpinL2 S n) :
    (sectorKin S (a • w) (a • w)).re = ‖a‖ ^ 2 * (sectorKin S w w).re := by
  have h1 : sectorKin S (a • w) (a • w) = a * sectorKin S (a • w) w :=
    sectorKin_smul_right S (a • w) w a
  have h2 : sectorKin S (a • w) w = conj a * conj (sectorKin S w w) := by
    rw [← sectorKin_conj S w (a • w), sectorKin_smul_right S w w a, map_mul]
  have h3 : conj (sectorKin S w w) = sectorKin S w w := sectorKin_conj S w w
  have hmul : a * (conj a * sectorKin S w w) = ((‖a‖ ^ 2 : ℝ) : ℂ) * sectorKin S w w := by
    rw [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [h1, h2, h3, hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem columnKinForm_smul_real {S : Lattice} {n : ℕ} (r : ℝ) (v : ColumnSpace S n) :
    columnKinForm (r • v) = r ^ 2 * columnKinForm v := by
  unfold columnKinForm
  have hpt : ∀ k, (∑ σ : Fin 2, (sectorKin S (columnSlice (r • v) k σ)
      (columnSlice (r • v) k σ)).re) =
      r ^ 2 * ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [columnSlice_smul_real, sectorKin_re_smul_complex, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp_rw [hpt]
  exact tsum_mul_left

private theorem norm_sq_smul_real_ae {S : Lattice} {n : ℕ} (r : ℝ) (v : ColumnSpace S n) :
    (fun p => ‖(r • v) p‖ ^ 2) =ᵐ[columnMeasure S n] fun p => r ^ 2 * ‖v p‖ ^ 2 := by
  filter_upwards [Lp.coeFn_smul r v] with p hp
  rw [hp, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `SpectatorFormDomain` is preserved under real scalar multiplication. -/
theorem spectatorFormDomain_smul_real {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {z₀ : Cell}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)} (r : ℝ)
    (hz : SpectatorFormDomain E z₀ z) :
    SpectatorFormDomain E z₀ (r • z) where
  fermion k σ := by
    rw [columnSlice_smul_real]
    exact (FermionSpace (Λ.supercell l hl) (spectators M l)).smul_mem (r : ℂ) (hz.fermion k σ)
  memH1 k σ := by
    rw [columnSlice_smul_real]
    exact PhysicalSpectator.sectorMemH1_smul (r : ℂ) (hz.memH1 k σ)
  kin_summable := by
    refine (hz.kin_summable.mul_left (r ^ 2)).congr fun k => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [columnSlice_smul_real, sectorKin_re_smul_complex, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  coulomb_integrable := by
    refine (hz.coulomb_integrable.const_mul (r ^ 2)).congr ?_
    filter_upwards [norm_sq_smul_real_ae r z] with p hp
    rw [hp]
    ring

/-- `SpectatorFormDomain` is preserved by `normalizeColumn`. -/
theorem spectatorFormDomain_normalizeColumn {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {z₀ : Cell}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hz : SpectatorFormDomain E z₀ z) :
    SpectatorFormDomain E z₀ (normalizeColumn z) :=
  spectatorFormDomain_smul_real ‖z‖⁻¹ hz

/-- `JetHasHole` is preserved by `normalizeColumn`. -/
theorem jetHasHole_normalizeColumn {S : Lattice} {n : ℕ} {c : Phys} {r : ℝ}
    {z : ColumnSpace S n} (hz : JetHasHole S c r z) :
    JetHasHole S c r (normalizeColumn z) := by
  filter_upwards [hz, Lp.coeFn_smul (‖z‖⁻¹ : ℝ) z] with p hp hsm hne
  apply hp
  intro hz0
  apply hne
  rw [normalizeColumn, hsm, Pi.smul_apply, hz0, smul_zero]

/-- Exact quadratic scaling of `jetHoleForm` under real scalar multiplication. -/
theorem jetHoleForm_smul_real {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (z₀ : Cell)
    (z : ColumnSpace (Λ.supercell l hl) (spectators M l)) (r : ℝ) :
    jetHoleForm E z₀ (r • z) = r ^ 2 * jetHoleForm E z₀ z := by
  have hcoul :
      (∫ p, jetHoleCoulomb M l hl E.cell.green z₀ p.2.2 * ‖(r • z) p‖ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l)) =
      r ^ 2 * ∫ p, jetHoleCoulomb M l hl E.cell.green z₀ p.2.2 * ‖z p‖ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [norm_sq_smul_real_ae r z] with p hp
    rw [hp]
    ring
  have hnorm : ‖r • z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold jetHoleForm
  rw [columnKinForm_smul_real, hcoul, hnorm]
  ring

/-- Upper bound on `jetHoleForm` for `normalizeColumn z` when `0 < κ ≤ ‖z‖` and `0 ≤ CH₀`. -/
theorem jetHoleForm_normalizeColumn_le {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {z₀ : Cell}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)} {CH₀ κ : ℝ}
    (hCH₀ : 0 ≤ CH₀) (hκ0 : 0 < κ) (hκ : κ ≤ ‖z‖)
    (hH : jetHoleForm E z₀ z ≤ CH₀) :
    jetHoleForm E z₀ (normalizeColumn z) ≤ CH₀ / κ ^ 2 := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hκ0 hκ
  have hκ_sq : κ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hκ0.le hκ 2
  have hinv_le : (‖z‖⁻¹) ^ 2 ≤ (κ ^ 2)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hκ0) hκ_sq
  rw [normalizeColumn, jetHoleForm_smul_real]
  calc
    (‖z‖⁻¹) ^ 2 * jetHoleForm E z₀ z ≤ (‖z‖⁻¹) ^ 2 * CH₀ :=
      mul_le_mul_of_nonneg_left hH (sq_nonneg _)
    _ ≤ (κ ^ 2)⁻¹ * CH₀ := mul_le_mul_of_nonneg_right hinv_le hCH₀
    _ = CH₀ / κ ^ 2 := by rw [div_eq_inv_mul]

private theorem withDensity_norm_sq_smul_real {S : Lattice} {n : ℕ} (r : ℝ)
    (z : ColumnSpace S n) :
    (columnMeasure S n).withDensity (fun p => ‖(r • z) p‖ₑ ^ 2) =
      ENNReal.ofReal (r ^ 2) • (columnMeasure S n).withDensity (fun p => ‖z p‖ₑ ^ 2) := by
  have hae : (fun p => ‖(r • z) p‖ₑ ^ 2) =ᵐ[columnMeasure S n]
      fun p => ENNReal.ofReal (r ^ 2) * ‖z p‖ₑ ^ 2 := by
    filter_upwards [Lp.coeFn_smul r z] with p hp
    rw [hp, Pi.smul_apply, eNorm_smul, mul_pow, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]
  rw [withDensity_congr_ae hae]
  ext s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem jetColumnLaw_smul_real {S : Lattice} {n : ℕ} (r : ℝ) (z : ColumnSpace S n) :
    jetColumnLaw S (r • z) = ENNReal.ofReal (r ^ 2) • jetColumnLaw S z := by
  have hm : Measurable fun p : ColumnIndex n => p.2.2 :=
    measurable_snd.comp measurable_snd
  unfold jetColumnLaw
  rw [withDensity_norm_sq_smul_real]
  ext s hs
  rw [Measure.map_apply hm hs, smul_apply, smul_apply,
    Measure.map_apply hm hs]

private theorem jetTagConfigLaw_smul_real {S : Lattice} {n N : ℕ} (hN : N = n + 1)
    (z₀ : Cell) (r : ℝ) (z : ColumnSpace S n) :
    jetTagConfigLaw S hN z₀ (r • z) = ENNReal.ofReal (r ^ 2) • jetTagConfigLaw S hN z₀ z := by
  have hm : Measurable fun p : ColumnIndex n => tagJoin hN ((z₀, p.2.1), p.2.2) :=
    (tagJoin hN).measurable.comp
      ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  unfold jetTagConfigLaw
  rw [withDensity_norm_sq_smul_real]
  ext s hs
  rw [Measure.map_apply hm hs, smul_apply, smul_apply,
    Measure.map_apply hm hs]

private theorem kineticBudget_smul_complex {S : Lattice} {n : ℕ} (U : Set Cell) (a : ℂ)
    {w : SpaceSpinL2 S n} (hw : sectorMemH1 S w) :
    kineticBudget S U (a • w) = ENNReal.ofReal (‖a‖ ^ 2) * kineticBudget S U w := by
  unfold kineticBudget
  have hae_grad : ∀ (i : Fin n) (k : Fin 3),
      ∀ᵐ q ∂fermionConfigMeasure S n,
        ‖hardySectorGradient S (a • w) i k q‖ ^ 2 =
          ‖a‖ ^ 2 * ‖hardySectorGradient S w i k q‖ ^ 2 := by
    intro i k
    rw [PhysicalSpectator.hardySectorGradient_smul a hw i k]
    filter_upwards [Lp.coeFn_smul a (hardySectorGradient S w i k)] with q hq
    rw [hq, Pi.smul_apply, norm_smul, mul_pow]
  have hae_all : ∀ᵐ q ∂fermionConfigMeasure S n,
      ∀ (i : Fin n) (k : Fin 3),
        ‖hardySectorGradient S (a • w) i k q‖ ^ 2 =
          ‖a‖ ^ 2 * ‖hardySectorGradient S w i k q‖ ^ 2 :=
    eventually_all.mpr fun i => eventually_all.mpr (hae_grad i)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_all] with q hq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum_k :
      (∑ k : Fin 3, ENNReal.ofReal (‖hardySectorGradient S (a • w) i k q‖ ^ 2)) =
        ENNReal.ofReal (‖a‖ ^ 2) *
          ∑ k : Fin 3, ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq i k, ENNReal.ofReal_mul (sq_nonneg ‖a‖)]
  rw [hsum_k, ← mul_assoc, mul_comm _ (ENNReal.ofReal (‖a‖ ^ 2)), mul_assoc]

private theorem jetColumnKineticBudget_smul_real {S : Lattice} {n : ℕ} (U : Set Cell) (r : ℝ)
    {z : ColumnSpace S n} (hH1 : ∀ k σ, sectorMemH1 S (columnSlice z k σ)) :
    jetColumnKineticBudget S U (r • z) =
      ENNReal.ofReal (r ^ 2) * jetColumnKineticBudget S U z := by
  unfold jetColumnKineticBudget
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [columnSlice_smul_real, kineticBudget_smul_complex U (r : ℂ) (hH1 k σ),
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem ennreal_scale_ofReal_le {A r R X : ℝ≥0∞} {r₀ R₀ X₀ : ℝ}
    (hr_eq : r = ENNReal.ofReal r₀) (_hR_eq : R = ENNReal.ofReal R₀)
    (hX_eq : X = ENNReal.ofReal X₀)
    (hr0 : 0 ≤ r₀) (hrR : r₀ ≤ R₀) (hAX : A ≤ X) :
    r * A ≤ ENNReal.ofReal (R₀ * X₀) := by
  subst hr_eq hX_eq
  rcases le_or_gt X₀ 0 with hX0 | hX0
  · have hA0 : A = 0 := nonpos_iff_eq_zero.mp (hAX.trans (ENNReal.ofReal_eq_zero.mpr hX0).le)
    rw [hA0, mul_zero]
    exact bot_le
  · calc
      ENNReal.ofReal r₀ * A ≤ ENNReal.ofReal r₀ * ENNReal.ofReal X₀ :=
        mul_le_mul_of_nonneg_left hAX bot_le
      _ = ENNReal.ofReal (r₀ * X₀) := (ENNReal.ofReal_mul hr0).symm
      _ ≤ ENNReal.ofReal (R₀ * X₀) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrR hX0.le)

/-- Normalization of `JetTransportBudgets`: if `z` lies in `SpectatorFormDomain`, satisfies
`0 < κ ≤ ‖z‖`, and has unnormalized `JetTransportBudgets` with constant `CP₀`, then
`normalizeColumn z` satisfies `JetTransportBudgets` with constant `CP₀ / κ²`. -/
theorem jetTransportBudgets_normalizeColumn {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {η : NeutralSmear} {a : ℝ} {E : GroundCell M l hl}
    {c : Phys} {D CP₀ κ : ℝ} {z₀ : Cell}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hdom : SpectatorFormDomain E z₀ z)
    (hκ0 : 0 < κ) (hκ : κ ≤ ‖z‖)
    (hbud : JetTransportBudgets M η a E c D CP₀ z) :
    JetTransportBudgets M η a E c D (CP₀ / κ ^ 2) (normalizeColumn z) := by
  let S := Λ.supercell l hl
  have hκ_sq : κ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hκ0.le hκ 2
  have hrR : (‖z‖⁻¹) ^ 2 ≤ (κ ^ 2)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hκ0) hκ_sq
  have hr0 : 0 ≤ (‖z‖⁻¹) ^ 2 := sq_nonneg _
  have hrw_const : (κ ^ 2)⁻¹ * (CP₀ * (1 + D ^ 3)) = (CP₀ / κ ^ 2) * (1 + D ^ 3) := by ring
  obtain ⟨hT, hL, hF, hN⟩ := hbud
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normalizeColumn, jetColumnKineticBudget_smul_real _ _ hdom.memH1, ← hrw_const]
    exact ennreal_scale_ofReal_le rfl rfl rfl hr0 hrR hT
  · rw [normalizeColumn, jetColumnLaw_smul_real, lintegral_smul_measure, ← hrw_const]
    exact ennreal_scale_ofReal_le rfl rfl rfl hr0 hrR hL
  · rw [normalizeColumn, jetTagConfigLaw_smul_real, lintegral_smul_measure, ← hrw_const]
    exact ennreal_scale_ofReal_le rfl rfl rfl hr0 hrR hF
  · rw [normalizeColumn, jetTagConfigLaw_smul_real, lintegral_smul_measure, ← hrw_const]
    exact ennreal_scale_ofReal_le rfl rfl rfl hr0 hrR hN

/-- Normalization of `JetUnnormalizedBudgets` into `JetTransportBudgets` on `normalizeColumn z`. -/
theorem jetUnnormalizedBudgets_to_transportBudgets {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {η : NeutralSmear} {a : ℝ} {E : GroundCell M l hl}
    {c : Phys} {D C_bud κ : ℝ} {z₀ : Cell}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hdom : SpectatorFormDomain E z₀ z)
    (hκ0 : 0 < κ) (hκ : κ ≤ ‖z‖)
    (hbud : JetUnnormalizedBudgets M η a E c D C_bud z) :
    JetTransportBudgets M η a E c D (C_bud / κ ^ 2) (normalizeColumn z) :=
  jetTransportBudgets_normalizeColumn hdom hκ0 hκ hbud.toJetTransportBudgets

/-! ## 4. Explicit named `1H` hypothesis structures -/

end ThermalCrystals.Ground.FieldWeightedJets
