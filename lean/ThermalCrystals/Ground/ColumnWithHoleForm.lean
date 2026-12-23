module

public import ThermalCrystals.Ground.LocalFlowEnergies
public import ThermalCrystals.Ground.TransportChart
public import ThermalCrystals.Ground.SmearEnergyField
public import ThermalCrystals.Ground.EmptyShellPotential
public import ThermalCrystals.Ground.SpectatorForm
public import ThermalCrystals.Ground.SpectatorPointTrace
public import ThermalCrystals.Ground.NuclearFieldBound
public import ThermalCrystals.LatticeSums
public import ThermalCrystals.SupercellGeometry
public import ThermalCrystals.SpectatorRemovalLocal
public import ThermalCrystals.CountCalibratedNuclearField

/-!
# Energies of a column with one hole

A column `v`, a vector-valued function of the spectators, has the measure of the spectators with
density `|v|²`, a kinetic energy in every set, the Coulomb energy of the spectators in the
presence of the tag, and the energy form, their sum minus the ground-state energy. These
quantities scale quadratically in `v`. The field energy of the spectators is compared with
the field energy of the neutral system with the tag restored.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier Transport

section Column

variable {n : ℕ}

/-- The law of the spectators under the density `|v|²` of a column. -/
def jetColumnLaw (S : Lattice) (v : ColumnSpace S n) : Measure (Fin n → Cell × Fin 2) :=
  ((columnMeasure S n).withDensity fun p => ‖v p‖ₑ ^ 2).map fun p => p.2.2

/-- The kinetic energy of a column in a set `U`: the sum over its slices. -/
def jetColumnKinetic (S : Lattice) (U : Set Cell) (v : ColumnSpace S n) : ℝ≥0∞ :=
  ∑' k, ∑ σ : Fin 2, localKinetic S U (columnSlice v k σ)

end Column

section FormAndPremises

variable {Λ : Lattice}

section InnerForm

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The Coulomb energy of the spectators with the tag at `z`, without the interaction of the tag
with the nuclei. -/
def jetHoleCoulomb (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) : ℝ :=
  spectatorCoulomb M l hl G q + ∑ k, G ((q k).1 - z)

/-- The energy form of the spectators with the tag at `z`: kinetic energy plus Coulomb energy
minus the ground-state energy, without the interaction of the tag with the nuclei. -/
def jetHoleForm (E : GroundCell M l hl) (z : Cell)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : ℝ :=
  columnKinForm v +
    (∫ p, jetHoleCoulomb M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
    E.groundEnergy * ‖v‖ ^ 2

end InnerForm

end FormAndPremises

/-! ## The field of the spectators and the field of the restored system -/

/-- `(1 + D)³ ≤ 4 (1 + D³)` for every `D ≥ 0`. -/
theorem one_add_cube_le_four_mul_one_add_cube {D : ℝ} (hD : 0 ≤ D) :
    (1 + D) ^ 3 ≤ 4 * (1 + D ^ 3) := by
  have hfac : 4 * (1 + D ^ 3) - (1 + D) ^ 3 = 3 * (D - 1) ^ 2 * (D + 1) := by ring
  have hnn : 0 ≤ 3 * (D - 1) ^ 2 * (D + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (D - 1))) (by linarith)
  linarith

theorem electronCharges_tagJoin_eq {N n : ℕ} (hN : N = n + 1)
    (z₀ : Cell) (σ : Fin 2) (q : Fin n → Cell × Fin 2) :
    electronCharges (tagJoin hN ((z₀, σ), q)) = ((-1 : ℝ), z₀) :: electronCharges q := by
  subst hN
  unfold electronCharges
  rw [List.ofFn_succ]
  rfl

/-- The neutral field of the configuration with the tag restored is the sum of the fields of the
nuclei, of the tag and of the spectators. -/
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

theorem norm_sub_sub_sq_le {V : Type*} [SeminormedAddCommGroup V] (x y z : V) {B : ℝ}
    (hy : ‖y‖ ≤ B) :
    ‖x - y - z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖z‖ ^ 2 + 3 * B ^ 2 := by
  have h1 := norm_sub_le (x - y) z
  have h2 := norm_sub_le x y
  have htri : ‖x - y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hB : ‖y‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]

/-- On a compact set `O` of displacements the field energy of the spectators is at most three
times the field energy of the restored system, plus three times the field energy of the tag alone,
plus `3 B² vol(O)`, where `B` bounds the field of the nuclei. -/
theorem localFieldEnergy_le_restoredField_tagJoin {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) {B : ℝ}
    (hB : ∀ θ : Cell,
      ‖neutralField (Λ.supercell l hl) E.cell.green η (clampedCharges M l hl) θ‖ ≤ B)
    (c : Phys) {O : Set Phys} (hO : IsCompact O) (z₀ : Cell) (σ : Fin 2)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    localFieldEnergy (Λ.supercell l hl) E.cell.green η c O q ≤
      3 * CubePartition.fieldEnergy O
          (smearChart (Λ.supercell l hl) E.cell.green η
            (chargeList M hl (tagJoin (particles_succ M hl) ((z₀, σ), q)))
            (toCoord (Λ.supercell l hl) c)) +
        3 * CubePartition.fieldEnergy O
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
    localFieldEnergy S G η c O q =
        ∫ v in O, ‖gradient (smearChart S G η (electronCharges q) p) v‖ ^ 2 := rfl
    _ ≤ ∫ v in O, (3 * f_full v + 3 * f_self v + 3 * B ^ 2) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi_tot (ae_of_all _ hpt)
    _ = 3 * (∫ v in O, f_full v) + 3 * (∫ v in O, f_self v) + 3 * B ^ 2 * volume.real O := by
      rw [integral_add hi_sum hi_const,
        integral_add (hi_full.const_mul 3) (hi_self.const_mul 3),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
        mul_comm (volume.real O)]
    _ = _ := rfl

/-! ## Normalized columns -/

/-- A column divided by its norm. -/
def normalizeColumn {S : Lattice} {n : ℕ} (z : ColumnSpace S n) : ColumnSpace S n :=
  (‖z‖⁻¹ : ℝ) • z

/-- A nonzero column divided by its norm has norm one. -/
theorem norm_normalizeColumn {S : Lattice} {n : ℕ} {z : ColumnSpace S n} (hz : z ≠ 0) :
    ‖normalizeColumn z‖ = 1 := by
  rw [normalizeColumn, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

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

/-- The form domain is closed under real multiples. -/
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
    exact Spectator.sectorMemH1_smul (r : ℂ) (hz.memH1 k σ)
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

/-- The normalized column of a vector in the form domain is in the form domain. -/
theorem spectatorFormDomain_normalizeColumn {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {z₀ : Cell}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hz : SpectatorFormDomain E z₀ z) :
    SpectatorFormDomain E z₀ (normalizeColumn z) :=
  spectatorFormDomain_smul_real ‖z‖⁻¹ hz

/-- The energy form is quadratic in the column. -/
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

theorem jetColumnLaw_smul_real {S : Lattice} {n : ℕ} (r : ℝ) (z : ColumnSpace S n) :
    jetColumnLaw S (r • z) = ENNReal.ofReal (r ^ 2) • jetColumnLaw S z := by
  have hm : Measurable fun p : ColumnIndex n => p.2.2 :=
    measurable_snd.comp measurable_snd
  unfold jetColumnLaw
  rw [withDensity_norm_sq_smul_real]
  ext s hs
  rw [Measure.map_apply hm hs, smul_apply, smul_apply,
    Measure.map_apply hm hs]

private theorem localKinetic_smul_complex {S : Lattice} {n : ℕ} (U : Set Cell) (a : ℂ)
    {w : SpaceSpinL2 S n} (hw : sectorMemH1 S w) :
    localKinetic S U (a • w) = ENNReal.ofReal (‖a‖ ^ 2) * localKinetic S U w := by
  unfold localKinetic
  have hae_grad : ∀ (i : Fin n) (k : Fin 3),
      ∀ᵐ q ∂fermionConfigMeasure S n,
        ‖hardySectorGradient S (a • w) i k q‖ ^ 2 =
          ‖a‖ ^ 2 * ‖hardySectorGradient S w i k q‖ ^ 2 := by
    intro i k
    rw [Spectator.hardySectorGradient_smul a hw i k]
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

theorem jetColumnKinetic_smul_real {S : Lattice} {n : ℕ} (U : Set Cell) (r : ℝ)
    {z : ColumnSpace S n} (hH1 : ∀ k σ, sectorMemH1 S (columnSlice z k σ)) :
    jetColumnKinetic S U (r • z) =
      ENNReal.ofReal (r ^ 2) * jetColumnKinetic S U z := by
  unfold jetColumnKinetic
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [columnSlice_smul_real, localKinetic_smul_complex U (r : ℂ) (hH1 k σ),
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end ThermalCrystals.Ground.FieldWeightedJets
