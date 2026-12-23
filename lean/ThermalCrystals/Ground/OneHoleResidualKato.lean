module

public import ThermalCrystals.Ground.ColumnTransport
public import ThermalCrystals.GibbsNonvacuity.KatoResolvent
public import ThermalCrystals.GibbsNonvacuity.TagEstimate

/-! # Relative bound for the potential with one electron held -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport GibbsNonvacuity

/-- Infinitesimal relative boundedness of potential multiplication with respect to the sector
kinetic operator. -/
private def SmallKineticBound (S : Lattice) {n : ℕ} (V : ConfigPot n) : Prop :=
  ∀ η > (0 : ℝ), ∃ B ≥ (0 : ℝ),
    ∀ (u : SpaceSpinL2 S n) (hu : sectorMemH2 S u),
    ∃ h : MemLp (fun x => (V x : ℂ) * u x) 2 (fermionConfigMeasure S n),
      ‖potMul V u h‖ ≤ η * ‖sectorKinOp S u hu‖ + B * ‖u‖

private theorem SmallKineticBound.congr {S : Lattice} {n : ℕ} {V W : ConfigPot n}
    (hV : SmallKineticBound S V) (h : V =ᵐ[fermionConfigMeasure S n] W) :
    SmallKineticBound S W := by
  intro η hη
  obtain ⟨B, hB, hbound⟩ := hV η hη
  refine ⟨B, hB, fun u hu => ?_⟩
  obtain ⟨hmem, hle⟩ := hbound u hu
  have hW := hmem.ae_eq (h.mono fun q hq => by rw [hq])
  have he : potMul V u hmem = potMul W u hW := by
    apply Lp.ext
    filter_upwards [potMul_ae u hmem, potMul_ae u hW, h] with q hv hw hq
    rw [hv, hw, hq]
  exact ⟨hW, he ▸ hle⟩

private theorem SmallKineticBound.zero (S : Lattice) (n : ℕ) :
    SmallKineticBound S (0 : ConfigPot n) := by
  intro η hη
  refine ⟨0, le_rfl, fun u hu => ?_⟩
  have h : MemLp (fun q => (((0 : ConfigPot n) q : ℝ) : ℂ) * u q) 2
      (fermionConfigMeasure S n) := by simpa only [Pi.zero_apply, Complex.ofReal_zero, zero_mul] using MemLp.zero'
  have he : potMul 0 u h = 0 := by
    apply Lp.ext
    filter_upwards [potMul_ae u h, Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞))
      (μ := fermionConfigMeasure S n)] with q hq hz
    rw [hq, hz, Pi.zero_apply, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
  exact ⟨h, by rw [he, norm_zero]; positivity⟩

private theorem SmallKineticBound.add {S : Lattice} {n : ℕ} {V W : ConfigPot n}
    (hV : SmallKineticBound S V) (hW : SmallKineticBound S W) :
    SmallKineticBound S (V + W) := by
  intro η hη
  obtain ⟨B, hB, hbound⟩ := hV (η / 2) (half_pos hη)
  obtain ⟨D, hD, dbound⟩ := hW (η / 2) (half_pos hη)
  refine ⟨B + D, add_nonneg hB hD, fun u hu => ?_⟩
  obtain ⟨hvm, hv⟩ := hbound u hu
  obtain ⟨hwm, hw⟩ := dbound u hu
  have hmem : MemLp (fun q => ((V + W) q : ℂ) * u q) 2 (fermionConfigMeasure S n) := by
    simpa only [Pi.add_apply, Complex.ofReal_add, add_mul] using (show MemLp (fun q => (V q : ℂ) * u q + (W q : ℂ) * u q) 2
      (fermionConfigMeasure S n) from hvm.add hwm)
  have he : potMul (V + W) u hmem = potMul V u hvm + potMul W u hwm := by
    apply Lp.ext
    filter_upwards [potMul_ae u hmem, potMul_ae u hvm, potMul_ae u hwm,
      Lp.coeFn_add (potMul V u hvm) (potMul W u hwm)] with q ha hb hd hadd
    rw [ha, hadd, Pi.add_apply, Pi.add_apply, hb, hd, Complex.ofReal_add, add_mul]
  refine ⟨hmem, ?_⟩
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hv hw).trans_eq (by ring))

private theorem SmallKineticBound.smul {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (hV : SmallKineticBound S V) (a : ℝ) : SmallKineticBound S (a • V) := by
  intro η hη
  let t := η / (|a| + 1)
  have ht : 0 < t := div_pos hη (by positivity)
  have hta : |a| * t ≤ η := by
    dsimp only [t]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg a]
  obtain ⟨B, hB, hbound⟩ := hV t ht
  refine ⟨|a| * B, by positivity, fun u hu => ?_⟩
  obtain ⟨hvm, hv⟩ := hbound u hu
  have hmem : MemLp (fun q => ((a • V) q : ℂ) * u q) 2 (fermionConfigMeasure S n) := by
    simpa only [Pi.smul_apply, Pi.smul_def, smul_eq_mul, Complex.ofReal_mul, mul_assoc] using
      hvm.const_smul (a : ℂ)
  have he : potMul (a • V) u hmem = (a : ℂ) • potMul V u hvm := by
    apply Lp.ext
    filter_upwards [potMul_ae u hmem, potMul_ae u hvm,
      Lp.coeFn_smul (a : ℂ) (potMul V u hvm)] with q ha hb hs
    rw [ha, hs, Pi.smul_apply, Pi.smul_apply, hb, smul_eq_mul, smul_eq_mul,
      Complex.ofReal_mul, mul_assoc]
  refine ⟨hmem, ?_⟩
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |a| * (t * ‖sectorKinOp S u hu‖ + B * ‖u‖) := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    _ = (|a| * t) * ‖sectorKinOp S u hu‖ + |a| * B * ‖u‖ := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hta (norm_nonneg _)) le_rfl

private theorem SmallKineticBound.sum {S : Lattice} {n : ℕ} {ι : Type*} (s : Finset ι)
    (V : ι → ConfigPot n) (hV : ∀ i ∈ s, SmallKineticBound S (V i)) :
    SmallKineticBound S (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SmallKineticBound.zero S n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hV i (Finset.mem_insert_self _ _)).add (ih fun j hj => hV j (Finset.mem_insert_of_mem hj))

private theorem smallKineticBound_tag {S : Lattice} {n : ℕ} (i : Fin n)
    (τ : SectorConfig n → Cell) (hτm : Measurable τ)
    (hτ : ∀ q θ, τ (Function.update q i (θ, (q i).2)) = τ q)
    {G : Cell → ℝ} (hGm : Measurable G) (hG2 : MemLp G 2 μcell) :
    SmallKineticBound S (fun q => G ((q i).1 - τ q)) := by
  intro η hη
  let s := Real.sqrt (tagConst S)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  let ε := η / (2 * (s + 1))
  have hε : 0 < ε := div_pos hη (by positivity)
  have hεs : 2 * (ε * s) ≤ η := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨R, hR⟩ := hG2.eLpNorm_indicator_norm_ge_le (ENNReal.ofReal_pos.mpr hε)
  let Gt := {θ | R ≤ ‖G θ‖₊}.indicator G
  let Gd := G - Gt
  let M := max R 0
  have hM : 0 ≤ M := le_max_right _ _
  have ht : Measurable Gt := hGm.indicator (measurableSet_le measurable_const hGm.nnNorm.coe_nnreal_real)
  have hd : Measurable Gd := hGm.sub ht
  have hdc (z : Cell) : |Gd z| ≤ M := by
    rw [show Gd z = G z - Gt z from rfl, show Gt z = {x | R ≤ ‖G x‖₊}.indicator G z from rfl,
      Set.indicator_apply]
    split_ifs with h
    · simpa using hM
    · rw [sub_zero]
      exact (by simpa only [Real.norm_eq_abs, coe_nnNorm] using (lt_of_not_ge h).le :
        |G z| ≤ R).trans (le_max_left _ _)
  have htc : Measurable fun z => (Gt z : ℂ) := Complex.measurable_ofReal.comp ht
  have htn : eLpNorm (fun z => (Gt z : ℂ)) 2 μcell ≤ ENNReal.ofReal ε := by
    rw [eLpNorm_congr_norm_ae htc.aestronglyMeasurable ht.aestronglyMeasurable
      (Eventually.of_forall fun z => by simp)]
    exact hR
  let μ := fermionConfigMeasure S n
  have ha : Measurable fun q : SectorConfig n => (q i).1 - τ q :=
    (measurable_fst.comp (measurable_pi_apply i)).sub hτm
  refine ⟨M + ε * s, by positivity, fun u hu => ?_⟩
  have hun : eLpNorm (⇑u) 2 μ = ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
  have hbd : eLpNorm (fun q => (Gd ((q i).1 - τ q) : ℂ) * u q) 2 μ ≤
      ENNReal.ofReal M * ENNReal.ofReal ‖u‖ := by
    rw [← hun]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((Complex.measurable_ofReal.comp (hd.comp ha)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable u))
    exact Eventually.of_forall fun q => by
      change ‖(Gd ((q i).1 - τ q) : ℂ) * u q‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hdc _) (norm_nonneg _)
  have hbt : eLpNorm (fun q => (Gt ((q i).1 - τ q) : ℂ) * u q) 2 μ ≤
      ENNReal.ofReal ε * ENNReal.ofReal (s * (‖u‖ + 2 * ‖sectorKinOp S u hu‖)) := by
    refine (tag_bound S i τ hτm hτ _ htc u hu).trans ?_
    gcongr
  have hsplit : (fun q => (G ((q i).1 - τ q) : ℂ) * u q) =
      (fun q => (Gd ((q i).1 - τ q) : ℂ) * u q) + (fun q => (Gt ((q i).1 - τ q) : ℂ) * u q) := by
    funext q
    rw [Pi.add_apply, ← add_mul, ← Complex.ofReal_add]
    exact congrArg (fun z : ℝ => (z : ℂ) * u q) (sub_add_cancel _ _).symm
  have hkey : eLpNorm (fun q => (G ((q i).1 - τ q) : ℂ) * u q) 2 μ ≤
      ENNReal.ofReal (η * ‖sectorKinOp S u hu‖ + (M + ε * s) * ‖u‖) := by
    rw [hsplit]
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add hbd hbt).trans ?_)
    rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_right hεs (norm_nonneg (sectorKinOp S u hu))]
  have hmem : MemLp (fun q => (G ((q i).1 - τ q) : ℂ) * u q) 2 μ :=
    memLp_iff.mpr (hkey.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hmem, by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hkey⟩

private theorem smallKineticBound_site {S : Lattice} {n : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (i : Fin n) (a : Cell) :
    SmallKineticBound S (fun q => G ((q i).1 - a)) := by
  have hG'2 := (periodicGreen_memLp_two hG).ae_eq (evenGreen_ae hG).symm
  exact (smallKineticBound_tag i (fun _ => a) measurable_const (fun _ _ => rfl)
    (evenGreen_measurable hG) hG'2).congr ((qmp_eval_sub S i a).ae_eq_comp (evenGreen_ae hG))

private theorem smallKineticBound_pair {S : Lattice} {n : ℕ} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (i j : Fin n) (hj : j < i) :
    SmallKineticBound S (fun q => G ((q i).1 - (q j).1)) := by
  have hG'2 := (periodicGreen_memLp_two hG).ae_eq (evenGreen_ae hG).symm
  exact (smallKineticBound_tag i (fun q => (q j).1)
    (measurable_fst.comp (measurable_pi_apply j))
    (fun q θ => by rw [Function.update_of_ne hj.ne]) (evenGreen_measurable hG) hG'2).congr
      ((quasiMeasurePreserving_pair_difference S i j hj.ne).ae_eq_comp (evenGreen_ae hG))

private theorem smallKineticBound_holeCoulomb {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (z : Cell) :
    SmallKineticBound (Λ.supercell l hl) (holeCoulomb M l hl G z) := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let n := spectators M l
  let P : Fin n → Fin n → ConfigPot n := fun i j q => G ((q i).1 - (q j).1)
  let N : Fin n → (Fin 3 → Fin l) → M.Site → ConfigPot n :=
    fun i j a q => M.charge a * G ((q i).1 - nucleusCell M l hl j a)
  let T : Fin n → ConfigPot n := fun i q => G ((q i).1 - z)
  have hp : SmallKineticBound S (∑ i, ∑ j ∈ Finset.Iio i, P i j) :=
    SmallKineticBound.sum Finset.univ _ fun i _ =>
      SmallKineticBound.sum (Finset.Iio i) (P i) fun j hj => smallKineticBound_pair hG i j (Finset.mem_Iio.mp hj)
  have hn : SmallKineticBound S (∑ i, ∑ j, ∑ a, N i j a) :=
    SmallKineticBound.sum Finset.univ _ fun i _ =>
      SmallKineticBound.sum Finset.univ _ fun j _ =>
        SmallKineticBound.sum Finset.univ (N i j) fun a _ =>
          (smallKineticBound_site hG i (nucleusCell M l hl j a)).smul (M.charge a)
  have ht : SmallKineticBound S (∑ i, T i) :=
    SmallKineticBound.sum Finset.univ T fun i _ => smallKineticBound_site hG i z
  refine (hp.add ((hn.smul (-1)).add ht)).congr (ae_of_all _ fun q => ?_)
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul,
    holeCoulomb, spectatorCoulomb, P, N, T]
  ring

/-- In a fixed cell the potential with one electron held is relatively bounded with respect to the
kinetic operator with coefficient one quarter. -/
theorem oneHoleHeldPotential_kato {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (z : Cell) :
    Nonempty (KatoQuarter (Λ.supercell l hl) (spectators M l) (holeCoulomb M l hl E.cell.green z)) := by
  have hV := smallKineticBound_holeCoulomb (M := M) E.cell.green_eq z
  obtain ⟨B, hB, h⟩ := hV (1 / 4) (by norm_num)
  exact ⟨⟨B, hB, fun u hu => (h u hu).choose, fun u hu => (h u hu).choose_spec⟩⟩

end ThermalCrystals.Ground
