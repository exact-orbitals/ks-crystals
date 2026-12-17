import ThermalCrystals.Ground.OneHoleNuclearJetProp
import ThermalCrystals.Ground.ContactModulus
import ThermalCrystals.Ground.ColumnHardy
import ThermalCrystals.Ground.TransportColumnBase

/-!
# Auxiliary-hole removal with hole-tail modulus: definitions and statements

Concrete objects, proved basic properties, and exact statement definitions for
removal (with modulus, with the hole-tail Fourier split):

* `s3aChartBump` and `s3aNuclearCutoff`: the concrete `C^∞` nuclear chart bump (`rIn = 3 r₀ / 2`,
  `rOut = 2 r₀`) and its pullback along `Transport.chartPoint S R`.
* `auxHoleSmooth` and `auxHoleMask`: the pure `R`-centre smooth auxiliary-hole multiplier on
  `ColumnSpace' S m`, together with contraction bounds and exact identification with
  `twoHoleSmoothMask` (`twoHoleSmoothMask_eq_auxHoleMask_of_hasHole`).
* `oneHolePromotedContact`, `auxHoleRetainedTrace`, and `twoHoleRetainedTrace`: the localized
  one-hole promoted nuclear contact `κ(R)` and retained auxiliary-hole / two-hole point traces
  `τ(R, ρ)`, with nonnegativity and scalar homogeneity.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-! ## 1. Nuclear chart bump and supercell cutoff -/

/-- Concrete `C^∞` Euclidean bump at the origin with plateau `3 r₀ / 2` and outer radius `2 r₀`. -/
def s3aChartBump {r₀ : ℝ} (hr₀ : 0 < r₀) : ContDiffBump (0 : Phys) :=
  ⟨3 * r₀ / 2, 2 * r₀, by positivity, by linarith⟩

/-- Supercell nuclear chart cutoff around physical nucleus `R : Phys` at chart radius `r₀ > 0`. -/
def s3aNuclearCutoff (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (θ : Cell) : ℝ :=
  s3aChartBump hr₀ (Transport.chartPoint S R θ - R)

theorem s3aNuclearCutoff_nonneg (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (θ : Cell) :
    0 ≤ s3aNuclearCutoff S hr₀ R θ :=
  (s3aChartBump hr₀).nonneg

theorem s3aNuclearCutoff_le_one (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (θ : Cell) :
    s3aNuclearCutoff S hr₀ R θ ≤ 1 :=
  (s3aChartBump hr₀).le_one

theorem abs_s3aNuclearCutoff_le_one (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (θ : Cell) :
    |s3aNuclearCutoff S hr₀ R θ| ≤ 1 := by
  rw [abs_of_nonneg (s3aNuclearCutoff_nonneg S hr₀ R θ)]
  exact s3aNuclearCutoff_le_one S hr₀ R θ

theorem measurable_s3aNuclearCutoff (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) :
    Measurable (s3aNuclearCutoff S hr₀ R) :=
  (s3aChartBump hr₀).continuous.measurable.comp
    ((Transport.measurable_chartPoint S R).sub measurable_const)

theorem s3aNuclearCutoff_cellPoint_of_mem_closedBall (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (R : Phys) (hfit : Transport.ChartFits S r₀) {x : Phys}
    (hx : x ∈ closedBall R (3 * r₀ / 2)) :
    s3aNuclearCutoff S hr₀ R (Transport.cellPoint S x) = 1 := by
  have hnorm : ‖x - R‖ ≤ 3 * r₀ / 2 := mem_closedBall_iff_norm.mp hx
  have hcp : Transport.chartPoint S R (Transport.cellPoint S x) = x :=
    Transport.chartPoint_cellPoint_of_le_two_mul hfit (by linarith)
  unfold s3aNuclearCutoff
  rw [hcp]
  exact (s3aChartBump hr₀).one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr hnorm)

theorem s3aNuclearCutoff_eq_zero_of_notMem (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys)
    {θ : Cell} (hθ : θ ∉ radialCoreBall S R (2 * r₀)) :
    s3aNuclearCutoff S hr₀ R θ = 0 := by
  have hgt : 2 * r₀ < ‖Transport.chartPoint S R θ - R‖ := by
    by_contra hle
    exact hθ ⟨Transport.chartPoint S R θ,
      mem_closedBall_iff_norm.mpr (not_lt.mp hle),
      Transport.cellPoint_chartPoint S R θ⟩
  unfold s3aNuclearCutoff
  exact (s3aChartBump hr₀).zero_of_le_dist (by rw [dist_zero_right]; exact hgt.le)

/-- Under `Transport.ChartFits S (2 * r₀)`, the nuclear cutoff read in reduced coordinates is `C^∞`. -/
theorem s3aNuclearCutoff_toCell_contDiff (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys)
    (hfit : Transport.ChartFits S (2 * r₀)) :
    ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => s3aNuclearCutoff S hr₀ R (toCell y)) := by
  have hshift : ∀ y : Fin 3 → ℝ, ∃ m : Fin 3 → ℤ,
      ∀ d, y d + (m d : ℝ) ∈
        Ioc (Transport.centredChart S R d) (Transport.centredChart S R d + 1) := by
    intro y
    refine ⟨fun d => -toIocDiv (zero_lt_one' ℝ) (Transport.centredChart S R d) (y d), fun d => ?_⟩
    have h := toIocMod_mem_Ioc (zero_lt_one' ℝ) (Transport.centredChart S R d) (y d)
    rw [← self_sub_toIocDiv_zsmul] at h
    have e : y d +
        ((-toIocDiv (zero_lt_one' ℝ) (Transport.centredChart S R d) (y d) : ℤ) : ℝ) =
        y d - toIocDiv (zero_lt_one' ℝ) (Transport.centredChart S R d) (y d) • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one]
      push_cast
      ring
    rwa [e]
  have hchart_toCell : ∀ (y : Fin 3 → ℝ) (m : Fin 3 → ℤ),
      (∀ d, y d + (m d : ℝ) ∈
        Ioc (Transport.centredChart S R d) (Transport.centredChart S R d + 1)) →
      Transport.chartPoint S R (toCell y) = fromCoord S (fun d => y d + (m d : ℝ)) := by
    intro y m hm
    have hmem : fromCoord S (fun d => y d + (m d : ℝ)) ∈
        hardyChartRegion S (Transport.centredChart S R) :=
      ⟨fun d => y d + (m d : ℝ), hm, rfl⟩
    have h1 := Transport.chartPoint_cellPoint_of_mem S R hmem
    have hcell : Transport.cellPoint S (fromCoord S (fun d => y d + (m d : ℝ))) = toCell y := by
      unfold Transport.cellPoint
      rw [toCoord_fromCoord]
      funext d
      have h0 : (((m d : ℤ) : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m d, by simp⟩
      change (((y d + (m d : ℝ)) : ℝ) : UnitAddCircle) = (y d : UnitAddCircle)
      rw [AddCircle.coe_add, h0, add_zero]
    rwa [hcell] at h1
  rw [contDiff_iff_contDiffAt]
  intro y₀
  obtain ⟨m, hm⟩ := hshift y₀
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin S.A).toContinuousLinearMap
  let toL : (Fin 3 → ℝ) ≃L[ℝ] Phys :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hlin : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => fromCoord S (fun d => y d + (m d : ℝ)) - R) :=
    ((toL.contDiff.comp A.contDiff).comp
      (contDiff_id.add (contDiff_const (c := fun d => (m d : ℝ))))).sub contDiff_const
  have hloc : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ =>
      s3aChartBump hr₀ (fromCoord S (fun d => y d + (m d : ℝ)) - R)) :=
    (s3aChartBump hr₀).contDiff.comp hlin
  refine hloc.contDiffAt.congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : Fin 3 → ℝ | ∀ d, |y d - y₀ d| < 1 / 4} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun d =>
      isOpen_lt (((continuous_apply d).sub continuous_const).abs) continuous_const
  filter_upwards [hopen.mem_nhds (by simp)] with y hy
  dsimp only [s3aNuclearCutoff]
  obtain ⟨m', hm'⟩ := hshift y
  rw [hchart_toCell y m' hm']
  by_cases hmm : m = m'
  · rw [hmm]
  · have hzero : ∀ k : Fin 3 → ℤ, (∃ d, 1 / 4 ≤ |y d + (k d : ℝ) - toCoord S R d|) →
        s3aChartBump hr₀ (fromCoord S (fun d => y d + (k d : ℝ)) - R) = 0 := by
      rintro k ⟨d, hd⟩
      apply (s3aChartBump hr₀).zero_of_le_dist
      rw [dist_zero_right]
      by_contra hcon
      rw [not_le] at hcon
      have h1 := hfit (fromCoord S (fun d => y d + (k d : ℝ)) - R) hcon.le d
      have hsub : toCoord S (fromCoord S (fun d => y d + (k d : ℝ)) - R) =
          toCoord S (fromCoord S (fun d => y d + (k d : ℝ))) - toCoord S R := by
        unfold toCoord
        exact Matrix.mulVec_sub _ _ _
      rw [hsub, toCoord_fromCoord, Pi.sub_apply] at h1
      linarith
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hmm
    have h1 : (1 : ℝ) ≤ |(m d : ℝ) - (m' d : ℝ)| := by
      have h2 : (1 : ℤ) ≤ |m d - m' d| := Int.one_le_abs (sub_ne_zero.mpr hd)
      exact_mod_cast h2
    have h3 : |(m d : ℝ) - (m' d : ℝ)| ≤
        |y d + (m d : ℝ) - toCoord S R d| + |y d + (m' d : ℝ) - toCoord S R d| := by
      have h4 := abs_sub (y d + (m d : ℝ) - toCoord S R d) (y d + (m' d : ℝ) - toCoord S R d)
      rwa [show y d + (m d : ℝ) - toCoord S R d - (y d + (m' d : ℝ) - toCoord S R d) =
        (m d : ℝ) - (m' d : ℝ) by ring] at h4
    have h5 : |y d + (m' d : ℝ) - toCoord S R d| ≤ 1 / 2 := by
      have h6 := hm' d
      simp only [Transport.centredChart, mem_Ioc] at h6
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have h7 : |y d + (m d : ℝ) - toCoord S R d| < 3 / 4 := by
      have h8 := hm d
      have h9 := hy d
      simp only [Transport.centredChart, mem_Ioc] at h8
      rw [abs_lt] at h9 ⊢
      exact ⟨by linarith, by linarith⟩
    rw [hzero m' ⟨d, by linarith⟩, hzero m ⟨d, by linarith⟩]

/-! ## 2. Pure `R`-centre smooth auxiliary-hole multiplier and one-hole comparison -/

/-- Pure `R`-centre smooth auxiliary-hole symbol on `ColumnIndex' m`. -/
def auxHoleSmooth (R_cell : Cell) (δ : ℝ) (m : ℕ) (p : ColumnIndex' m) : ℝ :=
  ∏ i : Fin m, holeFactor R_cell δ (p.2.2.2 i).1

/-- Pure `R`-centre smooth auxiliary-hole mask on `ColumnSpace' S m`. -/
def auxHoleMask (S : Lattice) (m : ℕ) (R_cell : Cell) (δ : ℝ) :
    ColumnSpace' S m →L[ℂ] ColumnSpace' S m :=
  spectatorMul' S m (auxHoleSmooth R_cell δ m)

theorem auxHoleSmooth_nonneg (R_cell : Cell) (δ : ℝ) (m : ℕ) (p : ColumnIndex' m) :
    0 ≤ auxHoleSmooth R_cell δ m p :=
  Finset.prod_nonneg fun _ _ => (holeFactor_mem R_cell δ _).1

theorem auxHoleSmooth_le_one (R_cell : Cell) (δ : ℝ) (m : ℕ) (p : ColumnIndex' m) :
    auxHoleSmooth R_cell δ m p ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (holeFactor_mem R_cell δ _).1)
    fun _ _ => (holeFactor_mem R_cell δ _).2

theorem abs_auxHoleSmooth_le (R_cell : Cell) (δ : ℝ) (m : ℕ) (p : ColumnIndex' m) :
    |auxHoleSmooth R_cell δ m p| ≤ 1 := by
  rw [abs_of_nonneg (auxHoleSmooth_nonneg R_cell δ m p)]
  exact auxHoleSmooth_le_one R_cell δ m p

theorem measurable_auxHoleSmooth (R_cell : Cell) (δ : ℝ) (m : ℕ) :
    Measurable (auxHoleSmooth R_cell δ m) := by
  unfold auxHoleSmooth
  have hcont : Continuous (holeFactor R_cell δ) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_holeBox R_cell δ))
  exact Finset.measurable_prod _ fun i _ =>
    hcont.measurable.comp (measurable_fst.comp
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

theorem auxHoleMask_coe (S : Lattice) (m : ℕ) (R_cell : Cell) (δ : ℝ) (u : ColumnSpace' S m) :
    auxHoleMask S m R_cell δ u =ᵐ[columnMeasure' S m]
      fun p => (auxHoleSmooth R_cell δ m p : ℂ) * u p :=
  spectatorMul'_coe (measurable_auxHoleSmooth R_cell δ m) (abs_auxHoleSmooth_le R_cell δ m) u

theorem norm_auxHoleMask_le (S : Lattice) (m : ℕ) (R_cell : Cell) (δ : ℝ) :
    ‖auxHoleMask S m R_cell δ‖ ≤ 1 :=
  norm_spectatorMul'_le (measurable_auxHoleSmooth R_cell δ m) zero_le_one
    (abs_auxHoleSmooth_le R_cell δ m)

theorem norm_auxHoleMask_apply_le (S : Lattice) (m : ℕ) (R_cell : Cell) (δ : ℝ)
    (u : ColumnSpace' S m) :
    ‖auxHoleMask S m R_cell δ u‖ ≤ ‖u‖ :=
  ((auxHoleMask S m R_cell δ).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right (norm_auxHoleMask_le S m R_cell δ) (norm_nonneg u)).trans_eq
      (one_mul _))

theorem norm_id_sub_auxHoleMask_apply_le (S : Lattice) (m : ℕ) (R_cell : Cell) (δ : ℝ)
    (u : ColumnSpace' S m) :
    ‖(ContinuousLinearMap.id ℂ (ColumnSpace' S m) - auxHoleMask S m R_cell δ) u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub u (auxHoleMask S m R_cell δ u),
    auxHoleMask_coe S m R_cell δ u] with p hsub hcoe
  change ‖(u - auxHoleMask S m R_cell δ u) p‖ ≤ ‖u p‖
  rw [hsub, Pi.sub_apply, hcoe, show u p - (auxHoleSmooth R_cell δ m p : ℂ) * u p =
    ((1 - auxHoleSmooth R_cell δ m p : ℝ) : ℂ) * u p by push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (auxHoleSmooth_le_one R_cell δ m p))]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self 1 (auxHoleSmooth_nonneg R_cell δ m p))

/-- General comparison: whenever `v ∈ ColumnSpace S n` vanishes a.e. on configurations with any
spectator strictly closer than `4 * δ` to `c_cell`, `twoHoleSmoothMask` and `auxHoleMask` agree on
`singleSelection S hn v θ` for almost every `θ`. -/
theorem twoHoleSmoothMask_eq_auxHoleMask_of_ae_dist (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (c_cell R_cell : Cell) {δ : ℝ} (hδ : 0 < δ) (v : ColumnSpace S n)
    (hv : ∀ᵐ q ∂columnMeasure S n, v q ≠ 0 → ∀ j : Fin n, 4 * δ ≤ dist c_cell (q.2.2 j).1) :
    ∀ᵐ θ ∂cellMeasure S,
      twoHoleSmoothMask S m c_cell R_cell δ (singleSelection S hn v θ) =
        auxHoleMask S m R_cell δ (singleSelection S hn v θ) := by
  filter_upwards [ae_singleSelectionMap (S := S) hn hv] with θ hθ
  by_cases hm : MemLp (singleSelectionFun S hn v θ) 2 (columnMeasure' S m)
  · apply Lp.ext
    filter_upwards [twoHoleSmoothMask_coe S m c_cell R_cell δ (singleSelection S hn v θ),
      auxHoleMask_coe S m R_cell δ (singleSelection S hn v θ),
      coeFn_curryL2 hm, hθ] with p htwo haux hsel hp
    rw [htwo, haux]
    by_cases hvz : v (singleSelectionMap hn (θ, p)) = 0
    · have hzero : (singleSelection S hn v θ) p = 0 :=
        hsel.trans (by simp [singleSelectionFun, hvz])
      rw [hzero, mul_zero, mul_zero]
    · have hdist := hp hvz
      have hsym_eq : twoHoleSmooth c_cell R_cell δ m p = auxHoleSmooth R_cell δ m p := by
        unfold twoHoleSmooth auxHoleSmooth
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : 4 * δ ≤ dist c_cell (p.2.2.2 i).1 := by
          have hj := hdist (Fin.cast hn.symm i.succ)
          dsimp only [singleSelectionMap] at hj
          rw [tagJoin_apply] at hj
          simpa using hj
        rw [twoHoleFactor, holeFactor_eq_one hδ hi, one_mul]
      rw [hsym_eq]
  · have h0 : singleSelection S hn v θ = 0 := curryL2_of_not_memLp hm
    rw [h0, map_zero, map_zero]

/-- Under `Transport.HasHole S c r_c v`, whenever the torus `4 * δ`-ball around `cellPoint S c`
lies inside `radialCoreBall S c r_c`, `twoHoleSmoothMask` and `auxHoleMask` agree on
`singleSelection S hn v θ` for almost every `θ`. -/
theorem twoHoleSmoothMask_eq_auxHoleMask_of_hasHole (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (c : Phys) (R_cell : Cell) {δ r_c : ℝ} (hδ : 0 < δ)
    (hball : ∀ θ' : Cell, dist (Transport.cellPoint S c) θ' < 4 * δ →
      θ' ∈ radialCoreBall S c r_c)
    (v : ColumnSpace S n) (hhole : Transport.HasHole S c r_c v) :
    ∀ᵐ θ ∂cellMeasure S,
      twoHoleSmoothMask S m (Transport.cellPoint S c) R_cell δ (singleSelection S hn v θ) =
        auxHoleMask S m R_cell δ (singleSelection S hn v θ) := by
  refine twoHoleSmoothMask_eq_auxHoleMask_of_ae_dist S hn (Transport.cellPoint S c) R_cell hδ v ?_
  filter_upwards [hhole] with q hq hnz j
  by_contra hlt
  have hmem : (q.2.2 j).1 ∈ radialCoreBall S c r_c := hball _ (not_le.mp hlt)
  have hpos : (0 : ℝ) < taggedCount (radialCoreBall S c r_c) q.2.2 := by
    classical
    unfold taggedCount regionTagCount
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, by simpa using hmem⟩)
  linarith [hq hnz]

/-! ## 3. Promoted one-hole nuclear contact `κ` and retained auxiliary/two-hole traces `τ` -/

/-- Localized one-hole promoted nuclear contact `κ(R)` of `v ∈ ColumnSpace S n` (`n = m + 1`). -/
def oneHolePromotedContact (S : Lattice) {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (R : Phys) (v : ColumnSpace S n) : ℝ :=
  spectatorPointTrace
    (UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ))
    (Transport.cellPoint S R)

/-- Retained nuclear point trace `τ_aux(R, ρ)` under the pure `R`-centre smooth auxiliary hole of
reduced radius `ρ / l`. -/
def auxHoleRetainedTrace (S : Lattice) {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (R : Phys) (ρ : ℝ) (l : ℕ) (v : ColumnSpace S n) : ℝ :=
  spectatorPointTrace
    (UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) •
        auxHoleMask S m (Transport.cellPoint S R) (ρ / (l : ℝ)) (singleSelection S hn v θ)))
    (Transport.cellPoint S R)

/-- Retained nuclear point trace `τ_two(c, R, ρ)` under `twoHoleSmoothMask` at centres `(c, R)` and
reduced radius `ρ / l`. -/
def twoHoleRetainedTrace (S : Lattice) {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (c R : Phys) (ρ : ℝ) (l : ℕ) (v : ColumnSpace S n) : ℝ :=
  spectatorPointTrace
    (UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) •
        twoHoleSmoothMask S m (Transport.cellPoint S c) (Transport.cellPoint S R) (ρ / (l : ℝ))
          (singleSelection S hn v θ)))
    (Transport.cellPoint S R)

theorem oneHolePromotedContact_nonneg (S : Lattice) {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (R : Phys) (v : ColumnSpace S n) :
    0 ≤ oneHolePromotedContact S hn hr₀ R v :=
  sq_nonneg _

theorem auxHoleRetainedTrace_nonneg (S : Lattice) {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (R : Phys) (ρ : ℝ) (l : ℕ) (v : ColumnSpace S n) :
    0 ≤ auxHoleRetainedTrace S hn hr₀ R ρ l v :=
  sq_nonneg _

theorem twoHoleRetainedTrace_nonneg (S : Lattice) {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (c R : Phys) (ρ : ℝ) (l : ℕ) (v : ColumnSpace S n) :
    0 ≤ twoHoleRetainedTrace S hn hr₀ c R ρ l v :=
  sq_nonneg _

private lemma mFourierCoeff_congr_ae_cellMeasure {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (S : Lattice) {f g : Cell → H} (hfg : f =ᵐ[cellMeasure S] g) :
    UnitAddTorus.mFourierCoeff f = UnitAddTorus.mFourierCoeff g := by
  have hvol : f =ᵐ[μcell] g := (ae_cellMeasure_iff S).mp hfg
  funext k
  unfold UnitAddTorus.mFourierCoeff
  refine integral_congr_ae ?_
  filter_upwards [hvol] with θ hθ
  rw [hθ]

private lemma mFourierCoeff_const_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (a : ℂ) (f : Cell → H) :
    UnitAddTorus.mFourierCoeff (fun θ => a • f θ) = fun k => a • UnitAddTorus.mFourierCoeff f k := by
  funext k
  unfold UnitAddTorus.mFourierCoeff
  have hcomm : (fun t => UnitAddTorus.mFourier (-k) t • (a • f t)) =
      fun t => a • (UnitAddTorus.mFourier (-k) t • f t) := by
    funext t
    exact smul_comm _ _ _
  rw [hcomm, integral_smul]

private lemma spectatorPointTrace_const_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (a : ℂ) (z : (Fin 3 → ℤ) → H) (θ : Cell) :
    spectatorPointTrace (fun k => a • z k) θ = ‖a‖ ^ 2 * spectatorPointTrace z θ := by
  have hval : spectatorPointValue (fun k => a • z k) θ = a • spectatorPointValue z θ := by
    unfold spectatorPointValue
    have hcomm : (fun k => UnitAddTorus.mFourier k θ • (a • z k)) =
        fun k => a • (UnitAddTorus.mFourier k θ • z k) := by
      funext k
      exact smul_comm _ _ _
    rw [hcomm]
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hs : Summable fun k => UnitAddTorus.mFourier k θ • z k
      · exact (hs.hasSum.const_smul a).tsum_eq
      · have hns : ¬ Summable fun k => a • (UnitAddTorus.mFourier k θ • z k) := by
          intro h
          apply hs
          simpa [inv_smul_smul₀ ha] using h.const_smul a⁻¹
        rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, smul_zero]
  unfold spectatorPointTrace
  rw [hval, norm_smul, mul_pow]

theorem oneHolePromotedContact_smul (S : Lattice) {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (R : Phys) (a : ℂ) (v : ColumnSpace S n) :
    oneHolePromotedContact S hn hr₀ R (a • v) =
      ‖a‖ ^ 2 * oneHolePromotedContact S hn hr₀ R v := by
  unfold oneHolePromotedContact
  have hcoeff : UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn (a • v) θ) =
      fun k => a • UnitAddTorus.mFourierCoeff
        (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) k := by
    rw [mFourierCoeff_congr_ae_cellMeasure S (g := fun θ =>
      a • ((s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ))]
    · exact mFourierCoeff_const_smul a _
    · filter_upwards [ae_singleSelection_smul S hn a v] with θ hθ
      rw [hθ, smul_comm]
  rw [hcoeff, spectatorPointTrace_const_smul]

theorem oneHolePromotedContact_real_smul (S : Lattice) {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (R : Phys) (a : ℝ) (v : ColumnSpace S n) :
    oneHolePromotedContact S hn hr₀ R (a • v) =
      a ^ 2 * oneHolePromotedContact S hn hr₀ R v := by
  have hsmul : (a • v) = ((a : ℂ) • v) := (Complex.coe_smul a v).symm
  rw [hsmul, oneHolePromotedContact_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end ThermalCrystals.Ground
