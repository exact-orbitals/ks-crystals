import ThermalCrystals.Ground.AuxiliaryHoleRemoval
import ThermalCrystals.Ground.SpectatorForm
import ThermalCrystals.SharedTaggedHessianFourier
import ThermalCrystals.SharedTaggedHessianRemoval
import ThermalCrystals.PhysicalSpectatorRelocationSplit
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Normalization of the selected nuclear occupation

The selected column carries the square root of the spectator number.
Its Fourier transform uses Haar probability. The adjoint insertion uses
physical space and spin, with one normalized plane wave. Work with a
general continuous real cutoff to keep the identity independent of the
count gate, graph estimates, symmetry, and the choice of chart.
-/

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator
open private spinWave from ThermalCrystals.SectorKinetic

private theorem test_integral_mem {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [SFinite ν]
    {f : X → Y → ℂ} (hf : MemLp (uncurry f) 2 (μ.prod ν))
    {φ : X → ℂ} (hm : Measurable φ) {B : ℝ} (bd : ∀ x, ‖φ x‖ ≤ B) :
    MemLp (fun y => ∫ x, φ x * f x y ∂μ) 2 ν := by
  let g := fun y => ∫ x, φ x * f x y ∂μ
  have hcm : AEStronglyMeasurable (fun x => conj (φ x)) μ := hm.aestronglyMeasurable.star
  have hφ : MemLp (fun x => conj (φ x)) 2 μ :=
    MemLp.of_bound hcm B (.of_forall fun x => by simpa only [Complex.norm_conj] using bd x)
  have hg : AEStronglyMeasurable g ν :=
    ((hm.comp measurable_fst).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).prod_swap.integral_prod_right'
  have hs := hf.norm.integrable_sq
  refine (memLp_two_iff_integrable_sq_norm hg).mpr ?_
  refine (hs.integral_prod_right.const_mul (‖hφ.toLp _‖^2)).mono' (hg.norm.pow 2) ?_
  filter_upwards [hf.aestronglyMeasurable.prodMk_right, hs.prod_left_ae] with y hy hi
  have h : MemLp (fun x => f x y) 2 μ := (memLp_two_iff_integrable_sq_norm hy).mpr hi
  have eq : g y = ∫ x, inner ℂ (hφ.toLp _ x) (f x y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp] with x hx
    rw [hx]
    simp [RCLike.inner_apply, mul_comm]
  change ‖‖g y‖^2‖ ≤ ‖hφ.toLp _‖^2 * ∫ x, ‖f x y‖^2 ∂μ
  rw [Real.norm_of_nonneg (sq_nonneg _), eq]
  exact inner_test_square _ _ h

/-- Fubini for a bounded scalar test against an L²-valued column.
Only almost-everywhere representatives are evaluated. -/
private theorem test_integral_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [SFinite ν] {f : X → Y → ℂ}
    (hs : StronglyMeasurable (uncurry f)) (hf : MemLp (uncurry f) 2 (μ.prod ν))
    {φ : X → ℂ} (hm : Measurable φ) {B : ℝ} (bd : ∀ x, ‖φ x‖ ≤ B) :
    ⇑(∫ x, φ x • curryL2 ν f x ∂μ) =ᵐ[ν] fun y => ∫ x, φ x * f x y ∂μ := by
  have hfin := (memLp_two_iff_lintegral hs.aestronglyMeasurable).mp hf
  have hi : Integrable (fun x => φ x • curryL2 ν f x) μ :=
    ((memLp_curryL2 hs hfin).integrable one_le_two).bdd_smul B hm.aestronglyMeasurable
      (.of_forall bd)
  have hg := test_integral_mem hf hm bd
  suffices eq : (∫ x, φ x • curryL2 ν f x ∂μ) = hg.toLp _ by
    rw [eq]
    exact hg.coeFn_toLp
  apply ext_inner_left ℂ
  intro z
  let H (p : X × Y) := φ p.1 * (conj (z p.2) * f p.1 p.2)
  have hH : Integrable H (μ.prod ν) :=
    (((Lp.memLp z).comp_snd μ).star.integrable_mul hf).bdd_mul
      (hm.comp measurable_fst).aestronglyMeasurable (.of_forall fun p => bd p.1)
  rw [← integral_inner hi z]
  refine Eq.trans (b := ∫ p, H p ∂μ.prod ν) ?_ ?_
  · rw [integral_prod _ hH]
    refine integral_congr_ae ?_
    filter_upwards [ae_memLp_slice hs hfin] with x hx
    rw [inner_smul_right, inner_curryL2 z hx, ← integral_const_mul]
  · rw [integral_prod_symm _ hH, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => by dsimp only [H]; ring)

variable {S : Lattice} {m n : ℕ}

private def waveTest (θ : C(Cell,ℝ)) (i : Fin 3 → ℤ) (x : Cell) : ℂ :=
  UnitAddTorus.mFourier (-i) x * (θ x : ℂ)

private theorem physical_entry (hn : n = m + 1) (v : ColumnSpace S n)
    (θ : C(Cell,ℝ)) (i : Fin 3 → ℤ) :
    let g := UnitAddTorus.mFourierCoeff (fun x => (θ x : ℂ) • singleSelection S hn v x) i
    ∀ᵐ p ∂columnMeasure' S m, (S.vol : ℂ) * g p =
      (Real.sqrt n : ℂ) * ∫ x, waveTest θ i x * v (singleSelectionMap hn (x,p)) ∂cellMeasure S := by
  intro g
  have hs : StronglyMeasurable (uncurry (singleSelectionFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_singleSelectionMap hn))
  have hf : MemLp (uncurry (singleSelectionFun S hn v)) 2
      ((cellMeasure S).prod (columnMeasure' S m)) := by
    apply (memLp_two_iff_lintegral hs.aestronglyMeasurable).mpr
    rw [lintegral_eNorm_sq_singleSelectionFun S hn v]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
      (ENNReal.pow_lt_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top))
  have hc : Continuous (waveTest θ i) :=
    (UnitAddTorus.mFourier (-i)).continuous.mul (Complex.continuous_ofReal.comp θ.continuous)
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have h := test_integral_ae hs hf hc.measurable (fun x => hb x (mem_univ _))
  have eq : (∫ x, waveTest θ i x • curryL2 (columnMeasure' S m) (singleSelectionFun S hn v) x
        ∂cellMeasure S) = (S.vol : ℂ) • g := by
    rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le]
    refine Eq.trans ?_ (RCLike.real_smul_eq_coe_smul (K := ℂ) S.vol g)
    refine congrArg (fun v : ColumnSpace' S m => S.vol • v) ?_
    change (∫ x, waveTest θ i x • singleSelection S hn v x ∂μcell) =
      ∫ x, UnitAddTorus.mFourier (-i) x • ((θ x : ℂ) • singleSelection S hn v x) ∂μcell
    exact integral_congr_ae (.of_forall fun x =>
      mul_smul (UnitAddTorus.mFourier (-i) x) (θ x : ℂ) (singleSelection S hn v x))
  rw [eq] at h
  filter_upwards [h, Lp.coeFn_smul (S.vol : ℂ) g] with p hp ha
  change ((S.vol : ℂ) • g) p = (S.vol : ℂ) * g p at ha
  rw [← ha, hp, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by unfold singleSelectionFun; ring)

private theorem wave_entry (θ : C(Cell,ℝ)) (s : Fin 2) (i : Fin 3 → ℤ)
    (v : ColumnSpace S (m+1)) (k : ℕ) (σ : Fin 2) :
    let f := cutoffPlaneWave S θ s i
    ∀ᵐ q ∂fermionConfigMeasure S m,
      ((insertMode S m f).adjoint (columnSlice v k σ)) q =
        constantOrbitalValue S * ∫ x, waveTest θ i x *
          v (singleSelectionMap (show m+1 = m+1 from rfl) (x,k,σ,s,q)) ∂cellMeasure S := by
  intro f
  let u := columnSlice v k σ
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S m
  have hp := frozenTag_preserving S m
  have entries := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
      (hp.quasiMeasurePreserving.ae (columnSlice_ae v k σ)))
  let H (p : (Cell × Fin 2) × SectorConfig m) := inner ℂ (f p.1) (u (frozenTag 0 p.2 p.1))
  have hi : Integrable H (μ.prod ν) := by
    have h := ((Lp.memLp u).comp_measurePreserving hp).integrable_mul
      ((Lp.memLp f).comp_fst ν).star
    simp only [H, RCLike.inner_apply]
    exact h
  filter_upwards [removeMode_ae S f u, entries, hi.prod_left_ae] with q hq hv hI
  change ((insertMode S m f).adjoint u) q = ∫ t, H (t,q) ∂μ at hq
  rw [hq]
  have he (t : Cell × Fin 2) :
      frozenTag 0 q t = tagJoin (show m+1 = m+1 from rfl) (t,q) := by
    rw [frozenTag_zero_eq_cons]
    funext a
    simp [tagJoin_apply]
  let G (t : Cell × Fin 2) := if t.2 = s then
    constantOrbitalValue S * (waveTest θ i t.1 * v (singleSelectionMap
      (show m+1 = m+1 from rfl) (t.1,k,σ,s,q))) else 0
  have eq : (fun t => H (t,q)) =ᵐ[μ] G := by
    filter_upwards [hv, cutoffPlaneWave_ae S θ s i, planeWaveMode_ae S s i] with t h1 h2 h3
    change u (frozenTag 0 q t) = v (k,σ,frozenTag 0 q t) at h1
    change f t = (θ t.1 : ℂ) * planeWaveMode S s i t at h2
    change inner ℂ (f t) (u (frozenTag 0 q t)) = _
    rw [h1, h2, h3, he]
    obtain ⟨x,a⟩ := t
    by_cases ha : a = s
    · subst a
      simp [G, RCLike.inner_apply, sectorModeValue, spinWave, waveTest, singleSelectionMap,
        UnitAddTorus.mFourier_neg, constantOrbitalValue, mul_comm, mul_assoc, mul_left_comm]
    · simp [G, RCLike.inner_apply, sectorModeValue, spinWave, ha]
  have hG : Integrable G ((cellMeasure S).prod (Measure.count : Measure (Fin 2))) := hI.congr eq
  rw [integral_congr_ae eq, integral_prod _ hG, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by simp [G, integral_count])

private theorem occupation_slice (θ : C(Cell,ℝ)) (s : Fin 2) (i : Fin 3 → ℤ)
    (v : ColumnSpace S (m+1)) (k : ℕ) (σ : Fin 2) :
    let g := UnitAddTorus.mFourierCoeff
      (fun x => (θ x : ℂ) • singleSelection S (show m+1 = m+1 from rfl) v x) i
    annihilatorSquare S (cutoffPlaneWave S θ s i) (columnSlice v k σ) =
      S.vol * ∫ q, ‖g (k,σ,s,q)‖^2 ∂fermionConfigMeasure S m := by
  intro g
  let f := cutoffPlaneWave S θ s i
  let w := (insertMode S m f).adjoint (columnSlice v k σ)
  have hp := physical_entry (show m+1 = m+1 from rfl) v θ i
  have hk := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hp) k
  have hσ := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hk) σ
  have hs := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hσ) s
  change ((m:ℝ)+1) * ‖w‖^2 = _
  rw [← PhysicalSpectator.squared_norm_integral w, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [wave_entry θ s i v k σ, hs] with q hq h
  have eq : (Real.sqrt ((m+1 : ℕ) : ℝ) : ℂ) * w q =
      (Real.sqrt S.vol : ℂ) * g (k,σ,s,q) := by
    have scale : constantOrbitalValue S * (S.vol : ℂ) = (Real.sqrt S.vol : ℂ) := by
      have hpos := Real.sqrt_pos.mpr (vol_pos S)
      rw [constantOrbitalValue, ← Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      calc
        (Real.sqrt S.vol)⁻¹ * S.vol =
            (Real.sqrt S.vol)⁻¹ * (Real.sqrt S.vol * Real.sqrt S.vol) := by
          rw [← sq, Real.sq_sqrt (vol_pos S).le]
        _ = _ := inv_mul_cancel_left₀ hpos.ne' _
    change w q = _ at hq
    change (S.vol : ℂ) * g (k,σ,s,q) = _ at h
    rw [hq, ← scale, mul_assoc (constantOrbitalValue S) (S.vol : ℂ), h, mul_left_comm]
  have normeq := congrArg (fun z : ℂ => ‖z‖^2) eq
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (vol_pos S).le, Real.sq_sqrt (Nat.cast_nonneg (m+1) : (0:ℝ) ≤ _)] at normeq
  simpa only [Nat.cast_add, Nat.cast_one] using normeq

private theorem two_spin_norm (g : ColumnSpace' S m) :
    HasSum (fun k => ∑ σ : Fin 2, ∑ s : Fin 2,
      ∫ q, ‖g (k,σ,s,q)‖^2 ∂fermionConfigMeasure S m) (‖g‖^2) := by
  let ν := (Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S m)
  let τ := (Measure.count : Measure (Fin 2)).prod ν
  let F (p : ColumnIndex' m) := ‖g p‖^2
  have hi : Integrable F ((Measure.count : Measure ℕ).prod τ) := (Lp.memLp g).norm.integrable_sq
  have hm := hi.integral_prod_left
  have sm : Summable (fun k : ℕ => ∫ p, F (k,p) ∂τ) := (integrable_count_iff.mp hm).of_norm
  have total : ‖g‖^2 = ∑' k : ℕ, ∫ p, F (k,p) ∂τ := by
    rw [← PhysicalSpectator.squared_norm_integral g]
    change (∫ p, F p ∂(Measure.count : Measure ℕ).prod τ) = _
    rw [integral_prod _ hi, integral_countable hm]
    exact tsum_congr fun k => by simp [measureReal_def]
  rw [total]
  refine sm.hasSum.congr_fun fun k => ?_
  have hk := Measure.ae_count_iff.mp hi.prod_right_ae k
  rw [integral_prod _ hk, integral_count]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hσ := Measure.ae_count_iff.mp hk.prod_right_ae σ
  rw [integral_prod _ hσ, integral_count]

/-- Haar-normalized selected Fourier coefficients and actual labelled
occupations, with both spins and the full ensemble sum. This holds for
any column, in particular the very same gated column on each shell. -/
theorem oneHoleNuclear_selected_occupation (hn : n = m + 1)
    (θ : C(Cell,ℝ)) (v : ColumnSpace S n) (i : Fin 3 → ℤ) :
    let g := UnitAddTorus.mFourierCoeff (fun x => (θ x : ℂ) • singleSelection S hn v x) i
    HasSum (fun k => ∑ σ : Fin 2, ∑ s : Fin 2,
      annihilatorSquare S (cutoffPlaneWave S θ s i) (columnSlice v k σ)) (S.vol * ‖g‖^2) := by
  subst n
  intro g
  refine ((two_spin_norm g).mul_left S.vol).congr_fun fun k => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun s _ => ?_
  exact occupation_slice θ s i v k σ

end ThermalCrystals.Ground
