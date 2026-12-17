import ThermalCrystals.SharedSectorExteriorSectionH1
import ThermalCrystals.SharedCountOccupiedKinetic
import ThermalCrystals.SharedCountCalibratedPlacement

/-!
# Exterior cut geometry, inside Slater product rule, and wedge kinetic readout

This module supplies the three differentiation and norm layers between the
partial-Fourier exterior section regularity of `SharedSectorExteriorSectionH1`
and the ket-weighted kinetic readout of `CalibratedWindow`:

1. **Exterior cut geometry and two-sided collar vanishing.** `exteriorCutWeight U`
   names the exterior chamber indicator `1_{chamberPositions Uᶜ}`. Using the
   two-sided collar vanishing of `w.D.gate` (`w.gate_eq_zero_of_collar`), small
   axis translations `|r| < w.D.ℓ` cannot move an exterior electron of a
   nonzero displaced slice across the boundary of `radialCoreBall` in either
   direction, without any injectivity-radius hypothesis. Combining with
   `hasDerivAt_translate_weight` differentiates the cut exterior ket
   `preparedKet S (chamberColumn S e U (w.D.level k) y)` at `r = 0`.
2. **Inside `fixedSpinTrial` / `boxSlater` product rule and gradient norm sum.**
   For continuously differentiable spatial rows on `Cell`, the fixed-spin Slater
   determinant has an explicit `HasSectorPhysicalGradient`, hence `H¹`
   regularity and `L²` axis translation derivatives at `0`. When the rows are
   orthonormal on `cellMeasure S`, the squared `L²` norms of the electron
   gradients sum over the inside slots to the sum of the one-body row gradient
   energies.
3. **Tensor join, differentiation through `chamberWedge`, and per-ket
   `sectorKinENN` readout.** Pulling back `φ(z) · col(b)` along
   `(chamberJoin e).symm` and extending by `chamberWedge` differentiates term by
   term via `hasDerivAt_translate_perm`. Equivariance of the translation
   derivatives follows from `HasDerivAt.unique`, yielding the exact
   `windowMultiplicity e` norm identity for the wedge gradients and the
   per-ket `TraceForm.sectorKinENN` formula for every chart ket of a
   `CalibratedWindow`.
-/

noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.PhysicalBoundary

/-! ### Part A: Named exterior cut weight, two-sided collar vanishing, and cut derivative -/

section ExteriorCut

/-- Indicator weight `1_{chamberPositions Uᶜ}` cutting an `m`-electron exterior
configuration to positions outside `U`. -/
def exteriorCutWeight {m : ℕ} (U : Set Cell) : SectorConfig m → ℝ :=
  (chamberPositions Uᶜ).indicator (fun _ => (1 : ℝ))

theorem measurable_exteriorCutWeight {m : ℕ} {U : Set Cell} (hU : MeasurableSet U) :
    Measurable (exteriorCutWeight (m := m) U) :=
  measurable_const.indicator (measurableSet_chamberPositions Uᶜ hU.compl)

theorem abs_exteriorCutWeight_le {m : ℕ} (U : Set Cell) (b : SectorConfig m) :
    |exteriorCutWeight U b| ≤ 1 := by
  classical
  by_cases hb : b ∈ chamberPositions Uᶜ <;> simp [exteriorCutWeight, hb]

open Classical in
/-- `preparedKet_chamberColumn_eq` expressed with the named `exteriorCutWeight`. -/
theorem preparedKet_chamberColumn_eq_exteriorCutWeight {N n m : ℕ} (S : Lattice)
    (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell) (hU : MeasurableSet U) (u : SpaceSpinL2 S N) :
    ∀ᵐ y ∂fermionConfigMeasure S n,
      preparedKet S (chamberColumn S e U u y) =
        if y ∈ chamberPositions U then
          weightMul S (exteriorCutWeight U) (measurable_exteriorCutWeight hU) 1
            (abs_exteriorCutWeight_le U) (exteriorSection S e u y)
        else 0 :=
  preparedKet_chamberColumn_eq S e U hU u

/-- Almost-everywhere representative, support, and squared-norm identity for the
exterior cut ket `preparedKet S (chamberColumn S e U u y)`. -/
theorem preparedKet_chamberColumn_ae {N n m : ℕ} (S : Lattice)
    (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell) (hU : MeasurableSet U) (u : SpaceSpinL2 S N) :
    let μ := fermionConfigMeasure S n
    let ν := fermionConfigMeasure S m
    ∀ᵐ y ∂μ,
      MemLp (chamberColumn S e U u y) 2 ν ∧
      (⇑(preparedKet S (chamberColumn S e U u y)) =ᵐ[ν] chamberColumn S e U u y) ∧
      (∀ᵐ b ∂ν, b ∉ chamberPositions Uᶜ → preparedKet S (chamberColumn S e U u y) b = 0) ∧
      ‖preparedKet S (chamberColumn S e U u y)‖ ^ 2 =
        ∫ b, ‖chamberColumn S e U u y b‖ ^ 2 ∂ν := by
  intro μ ν
  have hm : Measurable (fun q : SectorConfig n × SectorConfig m => chamberColumn S e U u q.1 q.2) :=
    ((Lp.stronglyMeasurable u).measurable.comp (chamberJoin e).measurable).indicator
      ((measurableSet_chamberPositions U hU).prod (measurableSet_chamberPositions Uᶜ hU.compl))
  have hsq : Integrable (fun q : SectorConfig n × SectorConfig m =>
      ‖chamberColumn S e U u q.1 q.2‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 (chamberColumn_memLp S e U hU u)
  filter_upwards [hsq.prod_right_ae] with y hy
  have hmy : Measurable (chamberColumn S e U u y) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hLp : MemLp (chamberColumn S e U u y) 2 ν :=
    (memLp_two_iff_integrable_sq_norm hmy.aestronglyMeasurable).2 hy
  have hket : preparedKet S (chamberColumn S e U u y) = hLp.toLp (chamberColumn S e U u y) :=
    preparedKet_eq_of_ae S hLp.coeFn_toLp
  have hrep : ⇑(preparedKet S (chamberColumn S e U u y)) =ᵐ[ν] chamberColumn S e U u y := by
    rw [hket]
    exact hLp.coeFn_toLp
  have hsupp : ∀ᵐ b ∂ν, b ∉ chamberPositions Uᶜ →
      preparedKet S (chamberColumn S e U u y) b = 0 := by
    filter_upwards [hrep] with b hb hnot
    rw [hb]
    have hmem : (y, b) ∉ (chamberPositions U) ×ˢ (chamberPositions Uᶜ) := fun h => hnot h.2
    simp [chamberColumn, hmem]
  refine ⟨hLp, hrep, hsupp, ?_⟩
  rw [← PhysicalBoundary.squared_norm_L2 (preparedKet S (chamberColumn S e U u y))]
  exact integral_congr_ae (hrep.mono fun b hb => by dsimp only; rw [hb])

/-- If `u ∈ FermionSpace S N`, then for almost every interior list `y`, the exterior
cut ket `preparedKet S (chamberColumn S e U u y)` belongs to `FermionSpace S m`. -/
theorem preparedKet_chamberColumn_fermionic_ae {N n m : ℕ} (S : Lattice)
    (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell) (hU : MeasurableSet U)
    (u : SpaceSpinL2 S N) (hu : u ∈ FermionSpace S N) :
    ∀ᵐ y ∂fermionConfigMeasure S n,
      preparedKet S (chamberColumn S e U u y) ∈ FermionSpace S m := by
  let ν := fermionConfigMeasure S m
  have perm (τ : Equiv.Perm (Fin m)) : MeasurePreserving (fun b : SectorConfig m => b ∘ τ) ν ν :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      τ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  filter_upwards [preparedKet_chamberColumn_ae S e U hU u,
    chamberColumn_exterior_antisymmetric S e U u hu] with y ⟨_, hrep, _, _⟩ hanti
  rw [mem_fermionSpace]
  intro τ
  let col := preparedKet S (chamberColumn S e U u y)
  let c : ℂ := ((Equiv.Perm.sign τ : ℤ) : ℂ)
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae τ col, (perm τ).quasiMeasurePreserving.ae hrep,
    Lp.coeFn_smul c col, hrep, hanti τ] with b h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5]

private lemma toCell_toCoord_zero (S : Lattice) : toCell (toCoord S (0 : Phys)) = 0 := by
  have h0 : toCoord S 0 = 0 := by
    simp only [toCoord]
    exact Matrix.mulVec_zero _
  rw [h0]
  funext k
  simp [toCell]

/-- **Deterministic two-sided collar invariance of the exterior cut weight.**
If the displaced `i`-th electron position `(sectorDisplace S (sectorAxis i a r) b i).1`
never lifts to a physical point in the two-sided collar `|‖pos - z‖ - t| ≤ ℓ`
and `|r| ≤ ℓ`, then `exteriorCutWeight (radialCoreBall S z t)` is unchanged by
the displacement `sectorAxis i a r`, with no injectivity-radius hypothesis. -/
theorem exteriorCutWeight_sectorDisplace_eq {m : ℕ} (S : Lattice) (z : Phys) (t ℓ : ℝ)
    (i : Fin m) (a : Fin 3) {r : ℝ} (hr : |r| ≤ ℓ) (b : SectorConfig m)
    (hcollar : ∀ pos : Phys,
      S.lift id pos = (sectorDisplace S (sectorAxis i a r) b i).1 →
      |‖pos - z‖ - t| ≤ ℓ → False) :
    exteriorCutWeight (radialCoreBall S z t) (sectorDisplace S (sectorAxis i a r) b) =
      exteriorCutWeight (radialCoreBall S z t) b := by
  classical
  let U := radialCoreBall S z t
  let b' := sectorDisplace S (sectorAxis i a r) b
  let v : Phys := r • EuclideanSpace.single a (1 : ℝ)
  have hv_norm : ‖v‖ = |r| := by
    simp only [v, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs]
  have hℓ0 : 0 ≤ ℓ := (abs_nonneg r).trans hr
  have hb'_i : (b' i).1 = greenProjection S v + (b i).1 := by
    change toCell (toCoord S (sectorAxis i a r i)) + (b i).1 = toCell (toCoord S v) + (b i).1
    simp [sectorAxis, v]
  have hslot (l : Fin m) : (b' l).1 ∈ Uᶜ ↔ (b l).1 ∈ Uᶜ := by
    by_cases hli : l = i
    · subst hli
      apply not_iff_not.2
      constructor
      · rintro ⟨pos', hpos'_ball, hpos'_proj⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hpos'_ball
        have hnot_strip : ¬ (|‖pos' - z‖ - t| ≤ ℓ) :=
          fun hc => hcollar pos' hpos'_proj hc
        have hlt_inner : ‖pos' - z‖ < t - ℓ := by
          by_contra hge
          push Not at hge
          apply hnot_strip
          rw [abs_le]
          constructor <;> linarith
        let q : Phys := -v + pos'
        have hq_ball : q ∈ Metric.closedBall z t := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : q - z = -v + (pos' - z) := by simp only [q]; abel
          rw [hsub]
          have htri := norm_add_le (-v) (pos' - z)
          rw [norm_neg, hv_norm] at htri
          linarith
        have hq_proj : toCell (toCoord S q) = (b l).1 := by
          have hsum := projection_sum S v q
          have hvq : v + q = pos' := by simp only [q]; abel
          rw [hvq] at hsum
          have hp' : greenProjection S pos' = (b' l).1 := hpos'_proj
          rw [hp', hb'_i] at hsum
          exact add_left_cancel hsum.symm
        exact ⟨q, hq_ball, hq_proj⟩
      · rintro ⟨q, hq_ball, hq_proj⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hq_ball
        let pos' : Phys := v + q
        have hpos'_proj : S.lift id pos' = (b' l).1 := by
          change greenProjection S (v + q) = (b' l).1
          rw [projection_sum, hb'_i]
          congr 1
        have hpos'_le : ‖pos' - z‖ ≤ t + ℓ := by
          have hsub : pos' - z = v + (q - z) := by simp only [pos']; abel
          rw [hsub]
          have htri := norm_add_le v (q - z)
          rw [hv_norm] at htri
          linarith
        have hpos'_lt : ‖pos' - z‖ < t := by
          by_contra hge
          push Not at hge
          apply hcollar pos' hpos'_proj
          rw [abs_le]
          constructor <;> linarith
        refine ⟨pos', ?_, hpos'_proj⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hpos'_lt.le
    · have hzero : (b' l).1 = (b l).1 := by
        simp only [b', sectorDisplace, sectorAxis, Pi.single_eq_of_ne hli,
          toCell_toCoord_zero, zero_add]
      rw [hzero]
  have hmem : b' ∈ chamberPositions Uᶜ ↔ b ∈ chamberPositions Uᶜ :=
    forall_congr' hslot
  by_cases hb : b ∈ chamberPositions Uᶜ
  · have hb' : b' ∈ chamberPositions Uᶜ := hmem.2 hb
    simp [exteriorCutWeight, U, b', hb, hb']
  · have hb' : b' ∉ chamberPositions Uᶜ := fun h => hb (hmem.1 h)
    simp [exteriorCutWeight, U, b', hb, hb']

end ExteriorCut

section CalibratedCollar

namespace CalibratedWindow

variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

private lemma chamberJoin_slot_inr {N n m : ℕ} (e : Fin n ⊕ Fin m ≃ Fin N)
    (y : SectorConfig n) (b : SectorConfig m) (i : Fin m) :
    chamberJoin e (y, b) (e (Sum.inr i)) = b i := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e (Sum.inr i)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- **Two-sided collar vanishing on exterior sections.** For almost every old
interior list `y`, every exterior slot `i : Fin m_ext`, and almost every
exterior configuration `b`, `exteriorSection w.D.S e (w.D.level k) y b = 0`
whenever `(b i).1` lifts a physical point in the full two-sided collar
`|‖pos - w.D.z‖ - w.D.t| ≤ w.D.ℓ`. -/
theorem level_exteriorSection_collar {n_in m_ext : ℕ}
    (e : Fin n_in ⊕ Fin m_ext ≃ Fin w.D.N) (k : ℕ) :
    ∀ᵐ y ∂fermionConfigMeasure w.D.S n_in, ∀ (i : Fin m_ext),
      ∀ᵐ b ∂fermionConfigMeasure w.D.S m_ext, ∀ pos : Phys,
        w.D.S.lift id pos = (b i).1 →
        |‖pos - w.D.z‖ - w.D.t| ≤ w.D.ℓ →
        exteriorSection w.D.S e (w.D.level k) y b = 0 := by
  let S := w.D.S
  let μ := fermionConfigMeasure S n_in
  let ν := fermionConfigMeasure S m_ext
  have mp := chamberJoin_preserving S e
  have hmult : ⇑(w.D.level k) =ᵐ[fermionConfigMeasure S w.D.N]
      fun x => (w.D.gate x : ℂ) * w.D.B.ψ k x := by
    unfold CountWindow.level
    rw [w.gatedKet_eq_mult k]
    exact GateKinetic.mult_ae S w.D.gate (w.D.B.ψ k)
  have hcol_full : ∀ᵐ x ∂fermionConfigMeasure S w.D.N,
      ∀ (l : Fin w.D.N) (pos : Phys),
        S.lift id pos = (x l).1 → |‖pos - w.D.z‖ - w.D.t| ≤ w.D.ℓ →
        w.D.level k x = 0 := by
    filter_upwards [hmult] with x hx l pos hpos hc
    rw [hx, w.gate_eq_zero_of_collar x l pos hpos hc]
    simp
  have hpull := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae hcol_full)
  filter_upwards [exteriorSection_memLp_ae S e (w.D.level k), hpull] with y ⟨_, hrep, _⟩ hy
  intro i
  filter_upwards [hrep, hy] with b hb hcol pos hpos hc
  have hslot : (chamberJoin e (y, b) (e (Sum.inr i))).1 = (b i).1 := by
    rw [chamberJoin_slot_inr]
  exact hb.trans (hcol (e (Sum.inr i)) pos (hpos.trans hslot.symm) hc)

/-- **Axis translation derivative of the exterior cut ket.** For almost every
interior configuration `y` and every exterior slot `i : Fin m_ext` and Cartesian
axis `a : Fin 3`, translating electron `i` of the cut exterior ket
`preparedKet w.D.S (chamberColumn w.D.S e (radialCoreBall w.D.S w.D.z w.D.t) (w.D.level k) y)`
is differentiable in `L²` at `r = 0`, with derivative equal to the cut exterior
ket of `hardySectorGradient w.D.S (w.D.level k) (e (Sum.inr i)) a`. -/
theorem hasDerivAt_chamberColumn_level {n_in m_ext : ℕ}
    (e : Fin n_in ⊕ Fin m_ext ≃ Fin w.D.N) (k : ℕ) :
    ∀ᵐ y ∂fermionConfigMeasure w.D.S n_in, ∀ (i : Fin m_ext) (a : Fin 3),
      HasDerivAt
        (fun r => sectorTranslate w.D.S (sectorAxis i a r)
          (preparedKet w.D.S (chamberColumn w.D.S e (radialCoreBall w.D.S w.D.z w.D.t)
            (w.D.level k) y)))
        (preparedKet w.D.S (chamberColumn w.D.S e (radialCoreBall w.D.S w.D.z w.D.t)
          (hardySectorGradient w.D.S (w.D.level k) (e (Sum.inr i)) a) y)) 0 := by
  classical
  let S := w.D.S
  let U := radialCoreBall S w.D.z w.D.t
  have hU : MeasurableSet U := measurableSet_radialCoreBall S w.D.z w.D.t
  have hcol_grad : ∀ᵐ y ∂fermionConfigMeasure S n_in, ∀ (i : Fin m_ext) (a : Fin 3),
      preparedKet S (chamberColumn S e U
        (hardySectorGradient S (w.D.level k) (e (Sum.inr i)) a) y) =
        if y ∈ chamberPositions U then
          weightMul S (exteriorCutWeight U) (measurable_exteriorCutWeight hU) 1
            (abs_exteriorCutWeight_le U)
            (exteriorSection S e (hardySectorGradient S (w.D.level k) (e (Sum.inr i)) a) y)
        else 0 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun a =>
      preparedKet_chamberColumn_eq_exteriorCutWeight S e U hU
        (hardySectorGradient S (w.D.level k) (e (Sum.inr i)) a)
  filter_upwards [preparedKet_chamberColumn_eq_exteriorCutWeight S e U hU (w.D.level k),
    hcol_grad, w.level_exteriorSection_H1 e k, w.level_exteriorSection_collar e k]
    with y hcol_u hcol_d ⟨_, hdata⟩ hcollar i a
  rw [hcol_u, hcol_d i a]
  by_cases hy : y ∈ chamberPositions U
  · simp only [hy, ↓reduceIte]
    refine hasDerivAt_translate_weight S
      (exteriorSection S e (w.D.level k) y)
      (exteriorSection S e (hardySectorGradient S (w.D.level k) (e (Sum.inr i)) a) y)
      i a ((hdata i a).2.2.2)
      (exteriorCutWeight U) (measurable_exteriorCutWeight hU) 1 (abs_exteriorCutWeight_le U) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) w.ell_pos] with r hr
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    have pres := sectorDisplace_preserving (N := m_ext) S (sectorAxis i a r)
    filter_upwards [pres.quasiMeasurePreserving.ae (hcollar i)] with b hb hne
    exact exteriorCutWeight_sectorDisplace_eq S w.D.z w.D.t w.D.ℓ i a hr.le b
      (fun pos hpos hc => hne (hb pos hpos hc))
  · simp only [hy, ↓reduceIte, map_zero]
    exact hasDerivAt_const (0 : ℝ) (0 : SpaceSpinL2 S m_ext)

end CalibratedWindow

end CalibratedCollar

/-! ### Part B: Inside `fixedSpinTrial` / `boxSlater` product rule and gradient norm sum -/

section InsideSlater

/-- The continuous fixed-spin spatial Slater determinant
`z ↦ (fixedSpinTrial old (boxSlater f) z : ℂ)` used in `weightedWindowExtension`. -/
def fixedSpinSlater {n : ℕ} (old : Fin n → Fin 2) (f : Fin n → C(Cell, ℝ)) :
    C(SectorConfig n, ℂ) where
  toFun z := (fixedSpinTrial old (boxSlater (fun r => f r)) z : ℂ)
  continuous_toFun := by
    have spin : Continuous (fun z : SectorConfig n => fun i => (z i).2) :=
      continuous_pi fun i => continuous_snd.comp (continuous_apply i)
    have discrete : Continuous (symmetricSpin old) := continuous_of_discreteTopology
    apply Complex.continuous_ofReal.comp
    apply (discrete.comp spin).mul
    unfold boxSlater
    apply continuous_const.mul
    apply Continuous.matrix_det
    exact continuous_matrix fun i j =>
      (f i).continuous.comp (continuous_fst.comp (continuous_apply j))

/-- Real spatial partial derivative of `boxSlater` at particle `i` along Cartesian
axis `a`, formed by replacing the `i`-th factor in the Leibniz expansion by `df (σ i) a`. -/
def boxSlaterGrad {n : ℕ} (f : Fin n → C(Cell, ℝ)) (df : Fin n → Fin 3 → C(Cell, ℝ))
    (i : Fin n) (a : Fin 3) (x : Fin n → Cell) : ℝ :=
  (Real.sqrt (n.factorial : ℝ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
      ∏ l : Fin n, (if l = i then df (σ l) a (x l) else f (σ l) (x l))

/-- Continuous periodic representative of the `(i, a)` physical partial derivative
of `fixedSpinSlater old f`. -/
def fixedSpinSlaterGrad {n : ℕ} (old : Fin n → Fin 2) (f : Fin n → C(Cell, ℝ))
    (df : Fin n → Fin 3 → C(Cell, ℝ)) (i : Fin n) (a : Fin 3) :
    C(SectorConfig n, ℂ) where
  toFun z := (fixedSpinTrial old (boxSlaterGrad f df i a) z : ℂ)
  continuous_toFun := by
    have spin : Continuous (fun z : SectorConfig n => fun l => (z l).2) :=
      continuous_pi fun l => continuous_snd.comp (continuous_apply l)
    have discrete : Continuous (symmetricSpin old) := continuous_of_discreteTopology
    apply Complex.continuous_ofReal.comp
    have hprod_cont (σ : Equiv.Perm (Fin n)) :
        Continuous (fun z : SectorConfig n =>
          ∏ l : Fin n, (if l = i then df (σ l) a (z l).1 else f (σ l) (z l).1)) := by
      refine continuous_finsetProd Finset.univ fun l _ => ?_
      by_cases hli : l = i
      · simp only [hli, ↓reduceIte]
        exact (df (σ i) a).continuous.comp (continuous_fst.comp (continuous_apply i))
      · simp only [hli, ↓reduceIte]
        exact (f (σ l)).continuous.comp (continuous_fst.comp (continuous_apply l))
    have hbox_cont : Continuous (fun z : SectorConfig n =>
        boxSlaterGrad f df i a (fun l => (z l).1)) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun σ _ =>
        continuous_const.mul (hprod_cont σ))
    exact (discrete.comp spin).mul hbox_cont

/-- If every row `f r` vanishes outside `U`, then `fixedSpinSlater old f` vanishes
outside `chamberPositions U`. -/
theorem fixedSpinSlater_eq_zero_outside {n : ℕ} (old : Fin n → Fin 2)
    (f : Fin n → C(Cell, ℝ)) {U : Set Cell} (hsupp : ∀ r θ, θ ∉ U → f r θ = 0)
    {z : SectorConfig n} (hz : z ∉ chamberPositions U) :
    fixedSpinSlater old f z = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, (z l).1 ∉ U := by simpa [chamberPositions] using hz
  have h0 := boxSlater_eq_zero_outside (fun r => (f r : Cell → ℝ)) U hsupp (fun k => (z k).1) l hl
  simp [fixedSpinSlater, fixedSpinTrial, h0]

/-- If both `f r` and `df r a` vanish outside `U`, then `fixedSpinSlaterGrad old f df i a`
vanishes outside `chamberPositions U`. -/
theorem fixedSpinSlaterGrad_eq_zero_outside {n : ℕ} (old : Fin n → Fin 2)
    (f : Fin n → C(Cell, ℝ)) (df : Fin n → Fin 3 → C(Cell, ℝ))
    (i : Fin n) (a : Fin 3) {U : Set Cell}
    (hsupp : ∀ r θ, θ ∉ U → f r θ = 0)
    (hdsupp : ∀ r θ, θ ∉ U → df r a θ = 0)
    {z : SectorConfig n} (hz : z ∉ chamberPositions U) :
    fixedSpinSlaterGrad old f df i a z = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, (z l).1 ∉ U := by simpa [chamberPositions] using hz
  have hprod (σ : Equiv.Perm (Fin n)) :
      (∏ k : Fin n, (if k = i then df (σ k) a (z k).1 else f (σ k) (z k).1)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    by_cases hli : l = i
    · simp only [hli, ↓reduceIte]
      exact hdsupp (σ i) (z i).1 (hli ▸ hl)
    · simp only [hli, ↓reduceIte]
      exact hsupp (σ l) (z l).1 hl
  simp only [fixedSpinSlaterGrad, ContinuousMap.coe_mk, fixedSpinTrial, boxSlaterGrad,
    hprod, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero]

/-- `continuousSectorLp S (fixedSpinSlater old f)` is antisymmetric under all
interior permutations. -/
theorem fixedSpinSlater_mem_fermionSpace (S : Lattice) {n : ℕ}
    (old : Fin n → Fin 2) (f : Fin n → C(Cell, ℝ)) :
    continuousSectorLp S (fixedSpinSlater old f) ∈ FermionSpace S n := by
  let μ := fermionConfigMeasure S n
  let φ := fixedSpinSlater old f
  let v := continuousSectorLp S φ
  have rep : ⇑v =ᵐ[μ] φ := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ φ
  rw [mem_fermionSpace]
  intro α
  have mp : MeasurePreserving (fun z : SectorConfig n => z ∘ α) μ μ :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      α.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  let c : ℂ := ((Equiv.Perm.sign α : ℤ) : ℂ)
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae α v, mp.quasiMeasurePreserving.ae rep,
    Lp.coeFn_smul c v, rep] with z h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
  change (fixedSpinTrial old (boxSlater (fun r => f r)) (z ∘ α) : ℂ) =
    c * (fixedSpinTrial old (boxSlater (fun r => f r)) z : ℂ)
  rw [fixedSpinTrial_antisymmetric]
  push_cast
  rfl

/-- Orthonormal spatial rows give `‖continuousSectorLp S (fixedSpinSlater old f)‖ ^ 2 = 1`. -/
theorem norm_fixedSpinSlater_sq (S : Lattice) {n : ℕ}
    (old : Fin n → Fin 2) (f : Fin n → C(Cell, ℝ))
    (horth : ∀ r r', (∫ θ, f r θ * f r' θ ∂cellMeasure S) = if r = r' then 1 else 0) :
    ‖continuousSectorLp S (fixedSpinSlater old f)‖ ^ 2 = 1 := by
  let μ := fermionConfigMeasure S n
  let φ := fixedSpinSlater old f
  let v := continuousSectorLp S φ
  have rep : ⇑v =ᵐ[μ] φ := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ φ
  rw [← PhysicalBoundary.squared_norm_L2 v]
  have hcongr : (∫ z, ‖v z‖ ^ 2 ∂μ) =
      ∫ z, (fixedSpinTrial old (boxSlater (fun r => f r)) z) ^ 2 ∂μ := by
    refine integral_congr_ae (rep.mono fun z hz => ?_)
    dsimp only
    rw [hz]
    change ‖(fixedSpinTrial old (boxSlater (fun r => f r)) z : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hcongr, fixedSpinTrial_mass]
  exact boxSlater_normalized (cellMeasure S) (fun r => f r)
    (fun r => (f r).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)) horth

/-- **Leibniz product rule for `fixedSpinSlater`.** Pointwise axis derivatives
`df` of the spatial rows `f` produce `HasSectorPhysicalGradient` for
`fixedSpinSlater old f` with gradient `fixedSpinSlaterGrad old f df`. -/
theorem hasSectorPhysicalGradient_fixedSpinSlater (S : Lattice) {n : ℕ}
    (old : Fin n → Fin 2) (f : Fin n → C(Cell, ℝ))
    (df : Fin n → Fin 3 → C(Cell, ℝ))
    (hdf : ∀ (r : Fin n) (a : Fin 3) (θ : Cell) (t : ℝ),
      HasDerivAt (fun τ : ℝ => f r (toCell (toCoord S (τ • EuclideanSpace.single a 1)) + θ))
        (df r a (toCell (toCoord S (t • EuclideanSpace.single a 1)) + θ)) t) :
    HasSectorPhysicalGradient S (fixedSpinSlater old f) (fixedSpinSlaterGrad old f df) := by
  classical
  intro i a z t
  let zt := fun τ : ℝ => sectorDisplace S (sectorAxis i a τ) z
  have hspin (τ : ℝ) : (fun l => (zt τ l).2) = fun l => (z l).2 := rfl
  have hpos_ne (τ : ℝ) {l : Fin n} (hli : l ≠ i) : (zt τ l).1 = (z l).1 := by
    simp only [zt, sectorDisplace, sectorAxis, Pi.single_eq_of_ne hli,
      toCell_toCoord_zero, zero_add]
  have hpos_eq (τ : ℝ) :
      (zt τ i).1 = toCell (toCoord S (τ • EuclideanSpace.single a 1)) + (z i).1 := by
    simp [zt, sectorDisplace, sectorAxis]
  have hterm (σ : Equiv.Perm (Fin n)) :
      HasDerivAt (fun τ : ℝ => ∏ l : Fin n, f (σ l) (zt τ l).1)
        (∏ l : Fin n, (if l = i then df (σ l) a (zt t l).1 else f (σ l) (zt t l).1)) t := by
    let rest : ℝ := ∏ l ∈ Finset.univ.erase i, f (σ l) (z l).1
    have hrewrite (τ : ℝ) :
        (∏ l : Fin n, f (σ l) (zt τ l).1) =
          f (σ i) (toCell (toCoord S (τ • EuclideanSpace.single a 1)) + (z i).1) * rest := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l => f (σ l) (zt τ l).1) (Finset.mem_univ i),
        hpos_eq τ]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [hpos_ne τ (Finset.ne_of_mem_erase hl)]
    have htarget :
        (∏ l : Fin n, (if l = i then df (σ l) a (zt t l).1 else f (σ l) (zt t l).1)) =
          df (σ i) a (toCell (toCoord S (t • EuclideanSpace.single a 1)) + (z i).1) * rest := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun l => if l = i then df (σ l) a (zt t l).1 else f (σ l) (zt t l).1) (Finset.mem_univ i)]
      simp only [↓reduceIte, hpos_eq t]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      have hne := Finset.ne_of_mem_erase hl
      simp only [hne, ↓reduceIte, hpos_ne t hne]
    simp_rw [hrewrite, htarget]
    exact (hdf (σ i) a (z i).1 t).mul_const rest
  have hsum : HasDerivAt
      (fun τ : ℝ => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) * ∏ l : Fin n, f (σ l) (zt τ l).1)
      (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) *
          ∏ l : Fin n, (if l = i then df (σ l) a (zt t l).1 else f (σ l) (zt t l).1)) t :=
    HasDerivAt.fun_sum fun σ _ => (hterm σ).const_mul _
  have hreal : HasDerivAt
      (fun τ : ℝ => fixedSpinTrial old (boxSlater (fun r => f r)) (zt τ))
      (fixedSpinTrial old (boxSlaterGrad f df i a) (zt t)) t := by
    have heq : (fun τ : ℝ => fixedSpinTrial old (boxSlater (fun r => f r)) (zt τ)) =
        fun τ : ℝ => symmetricSpin old (fun l => (z l).2) *
          ((Real.sqrt (n.factorial : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin n),
              (Equiv.Perm.sign σ : ℤ) * ∏ l : Fin n, f (σ l) (zt τ l).1) := by
      funext τ
      simp [fixedSpinTrial, hspin τ, boxSlater, Matrix.det_apply']
    have hteq : fixedSpinTrial old (boxSlaterGrad f df i a) (zt t) =
        symmetricSpin old (fun l => (z l).2) *
          ((Real.sqrt (n.factorial : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin n),
              (Equiv.Perm.sign σ : ℤ) *
                ∏ l : Fin n, (if l = i then df (σ l) a (zt t l).1 else f (σ l) (zt t l).1)) := by
      simp [fixedSpinTrial, hspin t, boxSlaterGrad]
    rw [heq, hteq]
    exact (hsum.const_mul _).const_mul _
  exact hreal.ofReal_comp

private lemma axis_phase_deriv_local {N : ℕ} (S : Lattice) (n : SectorFreq N)
    (i : Fin N) (j : Fin 3) :
    HasDerivAt (fun t => sectorPhase S n (sectorAxis i j t))
      (I * (S.momentum 0 (n i) j : ℂ)) 0 := by
  simp_rw [sectorPhase_axis]
  let v := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hmode := ((Uniqueness.contDiff_lift_mFourier S (n i)).differentiable (by simp)
    ((0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline
  change HasDerivAt (fun t : ℝ => S.lift _ (t • v)) _ 0 at hmode
  simpa only [v, zero_smul, Uniqueness.fderiv_lift_mFourier,
    Uniqueness.lift_mFourier_exp S (n i) 0, PiLp.zero_apply, Complex.ofReal_zero, mul_zero,
    Finset.sum_const_zero, Complex.exp_zero, mul_one] using hmode

private lemma sectorCoeff_of_physicalGradient {N : ℕ} (S : Lattice)
    (u : C(SectorConfig N, ℂ)) (d : Fin N → Fin 3 → C(SectorConfig N, ℂ))
    (hd : HasSectorPhysicalGradient S u d)
    (i : Fin N) (j : Fin 3) (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (continuousSectorLp S (d i j)) s n =
      sectorGradFactor S i j n * sectorCoeff S (continuousSectorLp S u) s n := by
  let χ := sectorModeContinuous S s n
  let shift := fun t => sectorDisplace S (sectorAxis i j t)
  let F (t : ℝ) (q : SectorConfig N) := conj (χ q) * u (shift t q)
  let D (t : ℝ) (q : SectorConfig N) := conj (χ q) * d i j (shift t q)
  have hc_disp (t : ℝ) : Continuous (shift t) := by
    dsimp only [shift]
    unfold sectorDisplace
    fun_prop
  have hc (w : C(SectorConfig N, ℂ)) (t : ℝ) :
      Continuous (fun q => conj (χ q) * w (shift t q)) :=
    (Complex.continuous_conj.comp χ.continuous).mul (w.continuous.comp (hc_disp t))
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := fermionConfigMeasure S N)
    (F := F) (F' := D) (bound := fun _ => ‖χ‖ * ‖d i j‖) (x₀ := (0 : ℝ)) (s := Set.univ)
    Filter.univ_mem
    (Eventually.of_forall fun t => (hc u t).aestronglyMeasurable)
    ((hc u 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc (d i j) 0).aestronglyMeasurable)
    (ae_of_all _ fun q t _ => by
      dsimp only [D]
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (χ.norm_coe_le_norm q) ((d i j).norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _))
    (integrable_const _) (ae_of_all _ fun q t _ => (hd i j q t).const_mul _)
  have hv (t : ℝ) : (∫ q, F t q ∂fermionConfigMeasure S N) =
      sectorPhase S n (sectorAxis i j t) * sectorCoeff S (continuousSectorLp S u) s n := by
    rw [ ← sectorCoeff_translate]
    rw [sectorCoeff, L2.inner_def]
    apply integral_congr_ae
    have ht := Lp.coeFn_compMeasurePreserving (continuousSectorLp S u)
      (sectorDisplace_preserving S (sectorAxis i j t))
    filter_upwards [sectorMode_apply_ae S s n, ht,
      (sectorDisplace_preserving S (sectorAxis i j t)).quasiMeasurePreserving.ae
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N) u)]
      with q h₁ h₂ h₃
    change F t q = inner ℂ (sectorMode S s n q) ((Lp.compMeasurePreserving _ _ _) q)
    simp only [F, shift, RCLike.inner_apply, h₁, h₂, Function.comp_apply, h₃]
    exact mul_comm _ _
  have hh := hi.2
  rw [show (fun t => ∫ q, F t q ∂fermionConfigMeasure S N) = _ from funext hv] at hh
  have hD : (∫ q, D 0 q ∂fermionConfigMeasure S N) =
      sectorCoeff S (continuousSectorLp S (d i j)) s n := by
    rw [sectorCoeff, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sectorMode_apply_ae S s n,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N) (d i j)]
      with q hx hy
    change conj (sectorModeValue S s n q) * d i j (sectorDisplace S (sectorAxis i j 0) q) =
      (continuousSectorLp S (d i j)) q * conj ((sectorMode S s n) q)
    rw [sectorDisplace_axis_zero, hx, hy, mul_comm]
  rw [hD] at hh
  exact hh.unique ((axis_phase_deriv_local S n i j).mul_const _)

/-- Any continuous periodic representative with `HasSectorPhysicalGradient S u d`
belongs to `sectorMemH1 S`, has Fourier gradient `continuousSectorLp S (d i j)`,
and differentiates in `L²` along every axis translation at `0`. -/
theorem hasDerivAt_sectorTranslate_of_physicalGradient {N : ℕ} (S : Lattice)
    (u : C(SectorConfig N, ℂ)) (d : Fin N → Fin 3 → C(SectorConfig N, ℂ))
    (hd : HasSectorPhysicalGradient S u d) :
    sectorMemH1 S (continuousSectorLp S u) ∧
    ∀ (i : Fin N) (j : Fin 3),
      hardySectorGradient S (continuousSectorLp S u) i j = continuousSectorLp S (d i j) ∧
      HasDerivAt (fun t => sectorTranslate S (sectorAxis i j t) (continuousSectorLp S u))
        (continuousSectorLp S (d i j)) 0 := by
  have hu : sectorMemH1 S (continuousSectorLp S u) := by
    intro s
    have h0 : Summable (fun k => ‖sectorCoeff S (continuousSectorLp S u) s k‖ ^ 2) :=
      (TraceForm.sector_parseval_norm S (continuousSectorLp S u)).summable.prod_factor s
    have hij (i : Fin N) (j : Fin 3) :
        Summable (fun k =>
          (S.momentum 0 (k i) j) ^ 2 * ‖sectorCoeff S (continuousSectorLp S u) s k‖ ^ 2) := by
      have hs : Summable (fun k => ‖sectorCoeff S (continuousSectorLp S (d i j)) s k‖ ^ 2) :=
        (TraceForm.sector_parseval_norm S (continuousSectorLp S (d i j))).summable.prod_factor s
      refine hs.congr fun k => ?_
      rw [sectorCoeff_of_physicalGradient S u d hd i j s k, sectorGradFactor,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    have hsum : Summable (fun k =>
        ∑ i : Fin N, ∑ j : Fin 3,
          (S.momentum 0 (k i) j) ^ 2 * ‖sectorCoeff S (continuousSectorLp S u) s k‖ ^ 2) :=
      summable_sum fun i _ => summable_sum fun j _ => hij i j
    refine (h0.add hsum).congr fun k => ?_
    have hsym : 2 * sectorSymbol S k =
        ∑ i : Fin N, ∑ j : Fin 3, (S.momentum 0 (k i) j) ^ 2 := by
      simp [sectorSymbol, Lattice.kin, Finset.mul_sum]
    rw [add_mul, one_mul, hsym, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  refine ⟨hu, fun i j => ?_⟩
  have hgrad : hardySectorGradient S (continuousSectorLp S u) i j =
      continuousSectorLp S (d i j) := by
    apply sector_ext_coeff
    intro s k
    rw [sectorCoeff_hardySectorGradient S (continuousSectorLp S u) hu i j s k,
      sectorCoeff_of_physicalGradient S u d hd i j s k]
  refine ⟨hgrad, ?_⟩
  rw [← hgrad]
  exact hasDerivAt_sectorTranslate S (continuousSectorLp S u) hu i j

/-- **`L²` axis translation derivative of `fixedSpinSlater`.** -/
theorem hasDerivAt_sectorTranslate_fixedSpinSlater (S : Lattice) {n : ℕ}
    (old : Fin n → Fin 2) (f : Fin n → C(Cell, ℝ))
    (df : Fin n → Fin 3 → C(Cell, ℝ))
    (hdf : ∀ (r : Fin n) (a : Fin 3) (θ : Cell) (t : ℝ),
      HasDerivAt (fun τ : ℝ => f r (toCell (toCoord S (τ • EuclideanSpace.single a 1)) + θ))
        (df r a (toCell (toCoord S (t • EuclideanSpace.single a 1)) + θ)) t) :
    sectorMemH1 S (continuousSectorLp S (fixedSpinSlater old f)) ∧
    ∀ (i : Fin n) (a : Fin 3),
      hardySectorGradient S (continuousSectorLp S (fixedSpinSlater old f)) i a =
        continuousSectorLp S (fixedSpinSlaterGrad old f df i a) ∧
      HasDerivAt
        (fun t => sectorTranslate S (sectorAxis i a t)
          (continuousSectorLp S (fixedSpinSlater old f)))
        (continuousSectorLp S (fixedSpinSlaterGrad old f df i a)) 0 :=
  hasDerivAt_sectorTranslate_of_physicalGradient S (fixedSpinSlater old f)
    (fixedSpinSlaterGrad old f df)
    (hasSectorPhysicalGradient_fixedSpinSlater S old f df hdf)

private theorem perm_other_diff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (h : σ ≠ τ) (i : Fin n) :
    ∃ l : Fin n, l ≠ i ∧ σ l ≠ τ l := by
  by_contra! agree
  have last : σ i = τ i := by
    obtain ⟨k, hk⟩ := τ.surjective (σ i)
    by_cases e : k = i
    · simpa [e] using hk.symm
    · exact (e (σ.injective ((agree k e).trans hk))).elim
  apply h
  ext l
  by_cases e : l = i <;> simp [e, last, agree l]

/-- **Orthonormal squared-norm sum for `fixedSpinSlaterGrad`.** When the spatial
rows `f` are orthonormal on `cellMeasure S`, the squared `L²` norms of the
inside electron gradients `fixedSpinSlaterGrad old f df i a` sum over
`i : Fin n` to `∑ r : Fin n, ∫ θ, (df r a θ) ^ 2 ∂cellMeasure S`. -/
theorem sum_norm_fixedSpinSlaterGrad_sq (S : Lattice) {n : ℕ}
    (old : Fin n → Fin 2) (f : Fin n → C(Cell, ℝ))
    (df : Fin n → Fin 3 → C(Cell, ℝ)) (a : Fin 3)
    (horth : ∀ r r', (∫ θ, f r θ * f r' θ ∂cellMeasure S) = if r = r' then 1 else 0) :
    (∑ i : Fin n, ‖continuousSectorLp S (fixedSpinSlaterGrad old f df i a)‖ ^ 2) =
      ∑ r : Fin n, ∫ θ, (df r a θ) ^ 2 ∂cellMeasure S := by
  classical
  let μ := cellMeasure S
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hsingle (i : Fin n) :
      ‖continuousSectorLp S (fixedSpinSlaterGrad old f df i a)‖ ^ 2 =
        ((n.factorial : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), ∫ θ, (df (σ i) a θ) ^ 2 ∂μ := by
    let g := fixedSpinSlaterGrad old f df i a
    let v := continuousSectorLp S g
    have rep : ⇑v =ᵐ[fermionConfigMeasure S n] g :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S n) g
    rw [← PhysicalBoundary.squared_norm_L2 v]
    have hcongr : (∫ z, ‖v z‖ ^ 2 ∂fermionConfigMeasure S n) =
        ∫ z, (fixedSpinTrial old (boxSlaterGrad f df i a) z) ^ 2 ∂fermionConfigMeasure S n := by
      refine integral_congr_ae (rep.mono fun z hz => ?_)
      dsimp only
      rw [hz]
      change ‖(fixedSpinTrial old (boxSlaterGrad f df i a) z : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcongr, fixedSpinTrial_mass]
    let factor (σ : Equiv.Perm (Fin n)) (l : Fin n) : C(Cell, ℝ) :=
      if l = i then df (σ l) a else f (σ l)
    have hLp (σ : Equiv.Perm (Fin n)) (l : Fin n) : MemLp (factor σ l) 2 μ :=
      (factor σ l).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
    let prodTerm (σ : Equiv.Perm (Fin n)) (x : Fin n → Cell) : ℝ :=
      ∏ l : Fin n, factor σ l (x l)
    have hfactor_apply (σ : Equiv.Perm (Fin n)) (l : Fin n) (θ : Cell) :
        factor σ l θ = if l = i then df (σ l) a θ else f (σ l) θ := by
      by_cases hli : l = i <;> simp [factor, hli]
    have hint (σ τ : Equiv.Perm (Fin n)) :
        Integrable (fun x => prodTerm σ x * prodTerm τ x) ν := by
      simp only [prodTerm, ← Finset.prod_mul_distrib]
      exact Integrable.fintype_prod (μ := fun _ : Fin n => μ)
        (f := fun l θ => factor σ l θ * factor τ l θ)
        (fun l => (hLp σ l).integrable_mul (hLp τ l))
    have hval (σ τ : Equiv.Perm (Fin n)) :
        (∫ x, prodTerm σ x * prodTerm τ x ∂ν) =
          if σ = τ then ∫ θ, (df (σ i) a θ) ^ 2 ∂μ else 0 := by
      simp only [prodTerm, ← Finset.prod_mul_distrib]
      dsimp only [ν]
      rw [integral_fintype_prod_eq_prod (fun l θ => factor σ l θ * factor τ l θ)]
      by_cases he : σ = τ
      · subst τ
        simp only [↓reduceIte]
        rw [Finset.prod_eq_single i]
        · simp only [hfactor_apply, ↓reduceIte, sq]
        · intro l _ hli
          dsimp only [μ]
          simp only [hfactor_apply, hli, ↓reduceIte, horth (σ l) (σ l), ↓reduceIte]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      · simp only [he, ↓reduceIte]
        obtain ⟨l, hli, hdiff⟩ := perm_other_diff σ τ he i
        refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
        dsimp only [μ]
        simp only [hfactor_apply, hli, ↓reduceIte, horth (σ l) (τ l), hdiff, ↓reduceIte]
    let c (σ : Equiv.Perm (Fin n)) : ℝ := (Equiv.Perm.sign σ : ℤ)
    have hc (σ : Equiv.Perm (Fin n)) : c σ * c σ = 1 := by
      obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [c, hs]
    have hit (σ τ : Equiv.Perm (Fin n)) :
        Integrable (fun x => c σ * c τ * (prodTerm σ x * prodTerm τ x)) ν :=
      (hint σ τ).const_mul _
    have hexp : (fun x : Fin n → Cell => (boxSlaterGrad f df i a x) ^ 2) =
        fun x => ((n.factorial : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
            c σ * c τ * (prodTerm σ x * prodTerm τ x) := by
      funext x
      have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
      simp only [boxSlaterGrad, mul_pow, inv_pow, Real.sq_sqrt hfac]
      congr 1
      simp only [sq, Finset.sum_mul, Finset.mul_sum, prodTerm, hfactor_apply, c]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      ring
    change (∫ x, (boxSlaterGrad f df i a x) ^ 2 ∂ν) = _
    rw [hexp, integral_const_mul]
    congr 1
    rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hit σ τ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finsetSum _ (fun τ _ => hit σ τ)]
    simp_rw [integral_const_mul, hval]
    rw [Finset.sum_eq_single σ]
    · simp [hc σ]
    · intro τ _ hne
      simp [hne.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ σ)).elim
  simp_rw [hsingle]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner (σ : Equiv.Perm (Fin n)) :
      (∑ i : Fin n, ∫ θ, (df (σ i) a θ) ^ 2 ∂μ) =
        ∑ r : Fin n, ∫ θ, (df r a θ) ^ 2 ∂μ :=
    Equiv.sum_comp σ (fun r => ∫ θ, (df r a θ) ^ 2 ∂μ)
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end InsideSlater

end ThermalCrystals.PhysicalBoundary

namespace ThermalCrystals.BlobBudget
open PhysicalBoundary CanonicalOccupations

/-- Shifting the base point upgrades `HasDerivAt` along `greenProjection S (t • e_j) + θ`
at `t = 0` (for all `θ : Cell`) to arbitrary `t₀ : ℝ`. -/
theorem hasDerivAt_greenProjection_shift (S : Lattice) {f df : Cell → ℝ} (j : Fin 3)
    (h0 : ∀ θ, HasDerivAt
      (fun t : ℝ => f (greenProjection S (t • EuclideanSpace.single j 1) + θ)) (df θ) 0)
    (θ : Cell) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => f (greenProjection S (t • EuclideanSpace.single j 1) + θ))
      (df (greenProjection S (t₀ • EuclideanSpace.single j 1) + θ)) t₀ := by
  let v : Phys := EuclideanSpace.single j 1
  let θ₀ : Cell := greenProjection S (t₀ • v) + θ
  let g : ℝ → ℝ := fun t => t - t₀
  have hsub : HasDerivAt g 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  have hbase : HasDerivAt (fun τ : ℝ => f (greenProjection S (τ • v) + θ₀)) (df θ₀) (g t₀) := by
    simpa only [g, sub_self] using h0 θ₀
  have hcomp := hbase.comp t₀ hsub
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_def, g, θ₀]
  rw [← add_assoc, ← projection_sum, sub_smul, sub_add_cancel]

/-- If `f : Cell → ℝ` vanishes outside a closed set `U ⊆ Cell`, then its directional
derivative `windowAxis S f j` also vanishes outside `U`. -/
theorem windowAxis_eq_zero_outside_isClosed (S : Lattice) {f : Cell → ℝ} {U : Set Cell}
    (hU : IsClosed U) (hsupp : ∀ θ, θ ∉ U → f θ = 0) (j : Fin 3) {θ : Cell} (hθ : θ ∉ U) :
    windowAxis S f j θ = 0 := by
  let v : Phys := EuclideanSpace.single j 1
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have hproj : Continuous (greenProjection S) :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
      T.continuous
  have hc : Continuous (fun t : ℝ => greenProjection S (t • v) + θ) :=
    (hproj.comp (continuous_id.smul continuous_const)).add continuous_const
  have h0 : greenProjection S ((0 : ℝ) • v) + θ = θ := by
    have hz : greenProjection S (0 : Phys) = 0 := by
      change toCell (S.A⁻¹.mulVec (0 : Fin 3 → ℝ)) = 0
      rw [Matrix.mulVec_zero]
      rfl
    rw [zero_smul, hz, zero_add]
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ => greenProjection S (t • v) + θ) ⁻¹' Uᶜ := by
    change greenProjection S ((0 : ℝ) • v) + θ ∉ U
    rwa [h0]
  have hnhds : {t : ℝ | greenProjection S (t • v) + θ ∈ Uᶜ} ∈ nhds (0 : ℝ) :=
    (hU.isOpen_compl.preimage hc).mem_nhds h0_mem
  have hev : (fun t : ℝ => f (greenProjection S (t • v) + θ)) =ᶠ[nhds (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hnhds] with t ht
    exact hsupp _ ht
  unfold windowAxis
  rw [hev.deriv_eq, deriv_const]

/-- All-time version of `GramMaskRotation.window_axis`: `windowAxis S (rows k) j`
is continuous and differentiates `t ↦ rows k (greenProjection S (t • e_j) + θ)`
at every `t₀ : ℝ`. -/
theorem GramMaskRotation.window_axis_at {n q : ℕ} (m : Fin n → ℕ) (S : Lattice)
    {u : Phys → ℝ} (hu : UnitBlob u) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys)
    {rows : WindowRowIndex m → Cell → ℝ} {p : Finset (WindowRowIndex m) → ℝ}
    (rot : GramMaskRotation q (blockColumn m S u a y) rows p)
    (j : Fin 3) (k : WindowRowIndex m) :
    Continuous (windowAxis S (rows k) j) ∧ ∀ θ t₀, HasDerivAt
      (fun t : ℝ => rows k (greenProjection S (t • EuclideanSpace.single j 1) + θ))
      (windowAxis S (rows k) j (greenProjection S (t₀ • EuclideanSpace.single j 1) + θ)) t₀ := by
  obtain ⟨hc, h0⟩ := rot.window_axis m S hu a ha y j k
  exact ⟨hc, hasDerivAt_greenProjection_shift S j h0⟩

/-- **Orthonormality, chamber support, and axis derivative controls for positive-weight
outcomes of `GibbsIntegratedWindowTrial`.** Whenever `0 < p j b`, the active mask
rows `f j b r` are orthonormal on `cellMeasure S`, vanish off `greenProjection S '' O`,
and have continuous Cartesian derivatives `windowAxis S (f j b r) a_axis` that also
vanish off `greenProjection S '' O` and differentiate `f j b r` along all axis shifts. -/
theorem GibbsIntegratedWindowTrial.row_deriv_controls
    {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
    {e : Fin (n + 2) ⊕ Fin m ≃ Fin (M.q * l ^ 3)}
    {O : Set Phys} {E : Set (SectorConfig (n + 2))}
    {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n + 2) → ℝ} {y : E → Fin (n + 2) → Phys}
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (hu : UnitBlob u) (apos : ∀ z i, 0 < a z i)
    (fit : ∀ z i, a z i ≤ greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (blobRoot u (a z i) (y z i)) ⊆ O) :
    let S := Λ.supercell l hl
    let p := Classical.choose h
    let F := Classical.choose (Classical.choose_spec h)
    let f := fun (j : WindowOutcome (n + 2)) b => maskRows j.2 (fun i => F j.1 i b)
    ∀ j b, 0 < p j b →
      (∀ r r', (∫ θ, f j b r θ * f j b r' θ ∂cellMeasure S) = if r = r' then 1 else 0) ∧
      (∀ r θ, θ ∉ greenProjection S '' O → f j b r θ = 0) ∧
      (∀ r a_axis, Continuous (windowAxis S (f j b r) a_axis)) ∧
      (∀ r a_axis θ t₀, HasDerivAt
        (fun τ : ℝ => f j b r (greenProjection S (τ • EuclideanSpace.single a_axis 1) + θ))
        (windowAxis S (f j b r) a_axis
          (greenProjection S (t₀ • EuclideanSpace.single a_axis 1) + θ)) t₀) ∧
      (∀ r a_axis θ, θ ∉ greenProjection S '' O → windowAxis S (f j b r) a_axis θ = 0) := by
  classical
  intro S p F f
  have hctl := h.row_controls hu apos fit support
  obtain ⟨_, _, range, prob, law, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  let alloc := fun z : E => blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have hproj_cont : Continuous (greenProjection S) :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
      T.continuous
  intro j b hp
  obtain ⟨horth, hsupp⟩ := hctl j b hp
  have inside : b ∈ E := by
    by_contra no
    have ub := (prob b).summable.le_tsum j (fun i _ => (range i b).1)
    rw [(prob b).tsum_eq, indicator_of_notMem no] at ub
    exact (not_le_of_gt hp) ub
  let z : E := ⟨b, inside⟩
  obtain ⟨_, P, eqn, _, orth, _⟩ := (law z).1
  have act : ∑ I, p ⟨alloc z, I⟩ b = 1 := by
    calc
      _ = ∑ I, P.prob I := Finset.sum_congr rfl fun I _ => (eqn I).symm
      _ = 1 := by simpa [CanonicalOccupations.moment] using P.mass
  have one : HasSum (fun i => p i b) 1 := by simpa only [indicator_of_mem inside] using prob b
  obtain ⟨t, I⟩ := j
  let hinc : Finset (WindowRowIndex (alloc z)) ↪ WindowOutcome (n + 2) :=
    ⟨fun J => ⟨alloc z, J⟩, fun J₁ J₂ hJ => by cases hJ; rfl⟩
  have heq_t : t = alloc z := by
    by_contra hne
    let s := Finset.univ.map hinc
    have htot : ∑ k ∈ s, p k b = 1 := by rw [Finset.sum_map]; exact act
    have hout : (⟨t, I⟩ : WindowOutcome (n + 2)) ∉ s := by
      intro hm
      obtain ⟨J, _, hJ⟩ := Finset.mem_map.mp hm
      exact hne (congrArg Sigma.fst hJ).symm
    have hub := one.summable.sum_le_tsum (insert ⟨t, I⟩ s) (fun i _ => (range i b).1)
    rw [Finset.sum_insert hout, htot, one.tsum_eq] at hub
    linarith
  subst t
  have positive : 0 < P.prob I := by rwa [eqn]
  obtain ⟨card, _⟩ := orth I positive
  let enum := (Fintype.equivFinOfCardEq
    (show Fintype.card (↥I) = n + 2 from (Fintype.card_coe I).trans card)).symm
  have read (r : Fin (n + 2)) : f ⟨alloc z, I⟩ b r = F (alloc z) (enum r).val b := by
    simp only [f, maskRows, card, ↓reduceDIte]
    rfl
  let K_z : Set Phys := ⋃ i : Fin (n + 2), tsupport (blobRoot u (a z i) (y z i))
  have hK_compact : IsCompact K_z := by
    refine isCompact_iUnion fun i => ?_
    have htest := CoulombSystems.testFns_translate
      (CoulombSystems.testFns_dilate hu.root_test (apos z i).ne') (y z i)
    exact htest.2.1.mul_left
  let U_z : Set Cell := greenProjection S '' K_z
  have hUz_closed : IsClosed U_z := (hK_compact.image hproj_cont).isClosed
  have hUz_sub : U_z ⊆ greenProjection S '' O :=
    Set.image_mono (iUnion_subset (support z))
  refine ⟨horth, hsupp, ?_, ?_, ?_⟩
  · intro r a_axis
    rw [read r]
    exact ((law z).rotation.window_axis_at (alloc z) S hu (a z) (apos z) (y z)
      a_axis (enum r).val).1
  · intro r a_axis θ t₀
    rw [read r]
    exact ((law z).rotation.window_axis_at (alloc z) S hu (a z) (apos z) (y z)
      a_axis (enum r).val).2 θ t₀
  · intro r a_axis θ hout
    rw [read r]
    have hsupp_Uz : ∀ θ', θ' ∉ U_z → F (alloc z) (enum r).val b θ' = 0 := fun θ' hθ' =>
      (law z).1.outside_physical_gate hu (a z) (apos z) (fit z) (y z) K_z
        (fun i => subset_iUnion (fun k : Fin (n + 2) => tsupport (blobRoot u (a z k) (y z k))) i)
        hp (enum r).property hθ'
    exact windowAxis_eq_zero_outside_isClosed S hUz_closed hsupp_Uz a_axis
      (fun hmem => hout (hUz_sub hmem))

private lemma sum_occupied_equiv {ι : Type} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (I : Finset ι) (enum : Fin q ≃ ↥I) (g : ι → ℝ) :
    (∑ r : Fin q, g (enum r).val) = ∑ k : ι, occupied I k * g k := by
  rw [enum.sum_comp (fun k : ↥I => g k.val)]
  simp [occupied, ite_mul, Finset.sum_attach]

open Classical in
/-- **Outcome-summed occupied-row gradient identity.** Summing the outcome-weighted
row gradient integrals `p j z * ∑ r, ∫ (windowAxis S (maskRows j.2 ...) a_axis)^2`
over all outcomes `j : WindowOutcome (n + 2)` yields `h.occupiedEnergy ⟨z, hz⟩ a_axis`
on `z ∈ E` and `0` outside `E`. -/
theorem GibbsIntegratedWindowTrial.hasSum_windowAxis_occupiedEnergy
    {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
    {e : Fin (n + 2) ⊕ Fin m ≃ Fin (M.q * l ^ 3)}
    {O : Set Phys} {E : Set (SectorConfig (n + 2))}
    {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n + 2) → ℝ} {y : E → Fin (n + 2) → Phys}
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (z : SectorConfig (n + 2)) (a_axis : Fin 3) :
    let S := Λ.supercell l hl
    let p := Classical.choose h
    let F := Classical.choose (Classical.choose_spec h)
    HasSum (fun j : WindowOutcome (n + 2) =>
        p j z * ∑ r : Fin (n + 2),
          ∫ θ, (windowAxis S (maskRows j.2 (fun k => F j.1 k z) r) a_axis θ) ^ 2
            ∂cellMeasure S)
      (if hz : z ∈ E then h.occupiedEnergy ⟨z, hz⟩ a_axis else 0) := by
  classical
  intro S p F
  obtain ⟨_, _, range, prob, law, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  by_cases hz : z ∈ E
  · simp only [hz, ↓reduceDIte]
    let zE : E := ⟨z, hz⟩
    let alloc := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a zE i) ^ (-(6 / 5) : ℝ))
    obtain ⟨_, P, eqn, _, orth, _⟩ := (law zE).1
    let hinc : Finset (WindowRowIndex alloc) ↪ WindowOutcome (n + 2) :=
      ⟨fun I => ⟨alloc, I⟩, fun I₁ I₂ hI => by cases hI; rfl⟩
    let s := Finset.univ.map hinc
    have act : ∑ I, p ⟨alloc, I⟩ z = 1 := by
      calc
        _ = ∑ I, P.prob I := Finset.sum_congr rfl fun I _ => (eqn I).symm
        _ = 1 := by simpa [CanonicalOccupations.moment] using P.mass
    have one : HasSum (fun j => p j z) 1 := by simpa only [indicator_of_mem hz] using prob z
    have hp_zero_off (j : WindowOutcome (n + 2)) (hj : j ∉ s) : p j z = 0 := by
      rcases (range j z).1.eq_or_lt with h0 | hpos
      · exact h0.symm
      · exfalso
        have htot : ∑ k ∈ s, p k z = 1 := by rw [Finset.sum_map]; exact act
        have hub := one.summable.sum_le_tsum (insert j s) (fun i _ => (range i z).1)
        rw [Finset.sum_insert hj, htot, one.tsum_eq] at hub
        linarith
    have hsum_eq :
        (∑ j ∈ s, p j z * ∑ r : Fin (n + 2),
          ∫ θ, (windowAxis S (maskRows j.2 (fun k => F j.1 k z) r) a_axis θ) ^ 2
            ∂cellMeasure S) =
        h.occupiedEnergy zE a_axis := by
      rw [Finset.sum_map]
      unfold GibbsIntegratedWindowTrial.occupiedEnergy CanonicalOccupations.moment
      refine Finset.sum_congr rfl fun I _ => ?_
      change p ⟨alloc, I⟩ z *
          (∑ r : Fin (n + 2),
            ∫ θ, (windowAxis S (maskRows I (fun k => F alloc k z) r) a_axis θ) ^ 2
              ∂cellMeasure S) =
        p ⟨alloc, I⟩ z *
          (∑ k : WindowRowIndex alloc,
            occupied I k * ∫ θ, (windowAxis S (F alloc k z) a_axis θ) ^ 2 ∂cellMeasure S)
      have hp_nonneg : 0 ≤ p ⟨alloc, I⟩ z := (range ⟨alloc, I⟩ z).1
      rcases hp_nonneg.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · congr 1
        have positive : 0 < P.prob I := by rwa [eqn]
        obtain ⟨card, _⟩ := orth I positive
        let enum := (Fintype.equivFinOfCardEq
          (show Fintype.card (↥I) = n + 2 from (Fintype.card_coe I).trans card)).symm
        have hread (r : Fin (n + 2)) :
            maskRows I (fun k => F alloc k z) r = F alloc (enum r).val z := by
          simp only [maskRows, card, ↓reduceDIte]
          rfl
        simp_rw [hread]
        exact sum_occupied_equiv I enum
          (fun k => ∫ θ, (windowAxis S (F alloc k z) a_axis θ) ^ 2 ∂cellMeasure S)
    rw [← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    rw [hp_zero_off j hj, zero_mul]
  · simp only [hz, ↓reduceDIte]
    have hzero : HasSum (fun j => p j z) 0 := by
      simpa only [indicator_of_notMem hz] using prob z
    have hp0 (j : WindowOutcome (n + 2)) : p j z = 0 := by
      have hle := hzero.summable.le_tsum j (fun i _ => (range i z).1)
      rw [hzero.tsum_eq] at hle
      exact le_antisymm hle (range j z).1
    simp_rw [hp0, zero_mul]
    exact hasSum_zero

end ThermalCrystals.BlobBudget

/-! ### Part C: Tensor join, differentiation through `chamberWedge`, and per-ket `sectorKinENN` -/

namespace ThermalCrystals.PhysicalBoundary

section ChamberTensor

variable {N n m : ℕ}

private lemma chamberJoin_slot_inl' (e : Fin n ⊕ Fin m ≃ Fin N)
    (q : SectorConfig n × SectorConfig m) (i : Fin n) :
    chamberJoin e q (e (Sum.inl i)) = q.1 i := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e (Sum.inl i)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private lemma chamberJoin_slot_inr' (e : Fin n ⊕ Fin m ≃ Fin N)
    (q : SectorConfig n × SectorConfig m) (i : Fin m) :
    chamberJoin e q (e (Sum.inr i)) = q.2 i := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e (Sum.inr i)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private lemma chamberJoin_symm_fst (e : Fin n ⊕ Fin m ≃ Fin N) (x : SectorConfig N) :
    ((chamberJoin e).symm x).1 = fun i => x (e (Sum.inl i)) := by
  funext i
  conv_rhs => rw [← (chamberJoin e).right_inv x]
  exact (chamberJoin_slot_inl' e ((chamberJoin e).symm x) i).symm

private lemma chamberJoin_symm_snd (e : Fin n ⊕ Fin m ≃ Fin N) (x : SectorConfig N) :
    ((chamberJoin e).symm x).2 = fun i => x (e (Sum.inr i)) := by
  funext i
  conv_rhs => rw [← (chamberJoin e).right_inv x]
  exact (chamberJoin_slot_inr' e ((chamberJoin e).symm x) i).symm

private lemma qmp_join_fst (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) :
    QuasiMeasurePreserving (fun x : SectorConfig N => ((chamberJoin e).symm x).1)
      (fermionConfigMeasure S N) (fermionConfigMeasure S n) :=
  Measure.quasiMeasurePreserving_fst.comp
    (chamberJoin_preserving S e).symm.quasiMeasurePreserving

private lemma qmp_join_snd (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) :
    QuasiMeasurePreserving (fun x : SectorConfig N => ((chamberJoin e).symm x).2)
      (fermionConfigMeasure S N) (fermionConfigMeasure S m) :=
  Measure.quasiMeasurePreserving_snd.comp
    (chamberJoin_preserving S e).symm.quasiMeasurePreserving

private lemma chamberTensor_memLp (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) :
    MemLp (fun x => φ ((chamberJoin e).symm x).1 * col ((chamberJoin e).symm x).2) 2
      (fermionConfigMeasure S N) := by
  let μ := fermionConfigMeasure S n
  let ν := fermionConfigMeasure S m
  let F : SectorConfig n × SectorConfig m → ℂ := fun q => φ q.1 * col q.2
  have hm : Measurable F :=
    ((Lp.stronglyMeasurable φ).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable col).measurable.comp measurable_snd)
  have hφ : Integrable (fun z => ‖φ z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).1 (Lp.memLp φ)
  have hcol : Integrable (fun b => ‖col b‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable col)).1 (Lp.memLp col)
  have hsq : Integrable (fun q => ‖F q‖ ^ 2) (μ.prod ν) :=
    (hφ.mul_prod hcol).congr (ae_of_all _ fun q => by simp [F, mul_pow])
  have hLp : MemLp F 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hsq
  exact hLp.comp_measurePreserving (chamberJoin_preserving S e).symm

/-- Product `L²` amplitude `(z, b) ↦ φ(z) · col(b)` pulled back to `SpaceSpinL2 S N`
along `(chamberJoin e).symm`. -/
def chamberTensor (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) : SpaceSpinL2 S N :=
  (chamberTensor_memLp S e φ col).toLp
    (fun x => φ ((chamberJoin e).symm x).1 * col ((chamberJoin e).symm x).2)

theorem chamberTensor_ae (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) :
    ⇑(chamberTensor S e φ col) =ᵐ[fermionConfigMeasure S N]
      fun x => φ ((chamberJoin e).symm x).1 * col ((chamberJoin e).symm x).2 :=
  MemLp.coeFn_toLp _

theorem norm_chamberTensor_sq (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) :
    ‖chamberTensor S e φ col‖ ^ 2 = ‖φ‖ ^ 2 * ‖col‖ ^ 2 := by
  let F : SectorConfig n × SectorConfig m → ℂ := fun q => φ q.1 * col q.2
  calc
    ‖chamberTensor S e φ col‖ ^ 2
        = ∫ x, ‖chamberTensor S e φ col x‖ ^ 2 ∂fermionConfigMeasure S N :=
          (PhysicalBoundary.squared_norm_L2 (chamberTensor S e φ col)).symm
    _ = ∫ x, ‖F ((chamberJoin e).symm x)‖ ^ 2 ∂fermionConfigMeasure S N :=
          integral_congr_ae ((chamberTensor_ae S e φ col).mono fun x hx => by
            dsimp only [F]
            rw [hx])
    _ = ∫ q, ‖F q‖ ^ 2 ∂(fermionConfigMeasure S n).prod (fermionConfigMeasure S m) :=
          (chamberJoin_preserving S e).symm.integral_comp' (fun q => ‖F q‖ ^ 2)
    _ = ∫ q, ‖φ q.1‖ ^ 2 * ‖col q.2‖ ^ 2
          ∂(fermionConfigMeasure S n).prod (fermionConfigMeasure S m) := by
          simp_rw [F, norm_mul, mul_pow]
    _ = ‖φ‖ ^ 2 * ‖col‖ ^ 2 := by
          rw [integral_prod_mul (fun z => ‖φ z‖ ^ 2) (fun b => ‖col b‖ ^ 2),
            PhysicalBoundary.squared_norm_L2 φ, PhysicalBoundary.squared_norm_L2 col]

theorem norm_chamberTensor (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) :
    ‖chamberTensor S e φ col‖ = ‖φ‖ * ‖col‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
    (by rw [norm_chamberTensor_sq, mul_pow])

private lemma chamberTensor_add_left (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ₁ φ₂ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) :
    chamberTensor S e (φ₁ + φ₂) col =
      chamberTensor S e φ₁ col + chamberTensor S e φ₂ col := by
  have hφ_add : ∀ᵐ x ∂fermionConfigMeasure S N,
      (φ₁ + φ₂) (((chamberJoin e).symm x).1) =
        φ₁ (((chamberJoin e).symm x).1) + φ₂ (((chamberJoin e).symm x).1) :=
    (qmp_join_fst S e).ae (Lp.coeFn_add φ₁ φ₂)
  apply Lp.ext
  filter_upwards [chamberTensor_ae S e (φ₁ + φ₂) col,
    Lp.coeFn_add (chamberTensor S e φ₁ col) (chamberTensor S e φ₂ col),
    chamberTensor_ae S e φ₁ col, chamberTensor_ae S e φ₂ col, hφ_add]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, add_mul]

private lemma chamberTensor_smul_left (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (c : ℂ) (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) :
    chamberTensor S e (c • φ) col = c • chamberTensor S e φ col := by
  have hφ_smul : ∀ᵐ x ∂fermionConfigMeasure S N,
      (c • φ) (((chamberJoin e).symm x).1) = c * φ (((chamberJoin e).symm x).1) :=
    (qmp_join_fst S e).ae (Lp.coeFn_smul c φ)
  apply Lp.ext
  filter_upwards [chamberTensor_ae S e (c • φ) col,
    Lp.coeFn_smul c (chamberTensor S e φ col),
    chamberTensor_ae S e φ col, hφ_smul] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, mul_assoc]

private lemma chamberTensor_add_right (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col₁ col₂ : SpaceSpinL2 S m) :
    chamberTensor S e φ (col₁ + col₂) =
      chamberTensor S e φ col₁ + chamberTensor S e φ col₂ := by
  have hcol_add : ∀ᵐ x ∂fermionConfigMeasure S N,
      (col₁ + col₂) (((chamberJoin e).symm x).2) =
        col₁ (((chamberJoin e).symm x).2) + col₂ (((chamberJoin e).symm x).2) :=
    (qmp_join_snd S e).ae (Lp.coeFn_add col₁ col₂)
  apply Lp.ext
  filter_upwards [chamberTensor_ae S e φ (col₁ + col₂),
    Lp.coeFn_add (chamberTensor S e φ col₁) (chamberTensor S e φ col₂),
    chamberTensor_ae S e φ col₁, chamberTensor_ae S e φ col₂, hcol_add]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, mul_add]

private lemma chamberTensor_smul_right (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (c : ℂ) (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) :
    chamberTensor S e φ (c • col) = c • chamberTensor S e φ col := by
  have hcol_smul : ∀ᵐ x ∂fermionConfigMeasure S N,
      (c • col) (((chamberJoin e).symm x).2) = c * col (((chamberJoin e).symm x).2) :=
    (qmp_join_snd S e).ae (Lp.coeFn_smul c col)
  apply Lp.ext
  filter_upwards [chamberTensor_ae S e φ (c • col),
    Lp.coeFn_smul c (chamberTensor S e φ col),
    chamberTensor_ae S e φ col, hcol_smul] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  ring

/-- `chamberTensor S e · col` as a continuous `ℂ`-linear map in the interior slot. -/
def chamberTensorLeftCLM (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (col : SpaceSpinL2 S m) : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S N :=
  LinearMap.mkContinuous
    { toFun := fun φ => chamberTensor S e φ col
      map_add' := fun φ₁ φ₂ => chamberTensor_add_left S e φ₁ φ₂ col
      map_smul' := fun c φ => chamberTensor_smul_left S e c φ col }
    ‖col‖
    (fun φ => by
      change ‖chamberTensor S e φ col‖ ≤ ‖col‖ * ‖φ‖
      rw [norm_chamberTensor, mul_comm])

/-- `chamberTensor S e φ ·` as a continuous `ℂ`-linear map in the exterior slot. -/
def chamberTensorRightCLM (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) : SpaceSpinL2 S m →L[ℂ] SpaceSpinL2 S N :=
  LinearMap.mkContinuous
    { toFun := fun col => chamberTensor S e φ col
      map_add' := fun col₁ col₂ => chamberTensor_add_right S e φ col₁ col₂
      map_smul' := fun c col => chamberTensor_smul_right S e c φ col }
    ‖φ‖
    (fun col => by
      change ‖chamberTensor S e φ col‖ ≤ ‖φ‖ * ‖col‖
      rw [norm_chamberTensor])

private lemma join_symm_displace_inl (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (i : Fin n) (a : Fin 3) (t : ℝ) (x : SectorConfig N) :
    ((chamberJoin e).symm (sectorDisplace S (sectorAxis (e (Sum.inl i)) a t) x)).1 =
      sectorDisplace S (sectorAxis i a t) ((chamberJoin e).symm x).1 ∧
    ((chamberJoin e).symm (sectorDisplace S (sectorAxis (e (Sum.inl i)) a t) x)).2 =
      ((chamberJoin e).symm x).2 := by
  classical
  rw [chamberJoin_symm_fst, chamberJoin_symm_fst, chamberJoin_symm_snd, chamberJoin_symm_snd]
  constructor
  · funext i'
    simp only [sectorDisplace, sectorAxis]
    by_cases h : i' = i
    · subst h
      simp
    · have he : e (Sum.inl i') ≠ e (Sum.inl i) :=
        fun hEq => h (Sum.inl_injective (e.injective hEq))
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne he]
  · funext j'
    have he : e (Sum.inr j') ≠ e (Sum.inl i) := fun hEq => by
      have := e.injective hEq
      cases this
    simp [sectorDisplace, sectorAxis, toCell_toCoord_zero]

private lemma join_symm_displace_inr (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (i : Fin m) (a : Fin 3) (t : ℝ) (x : SectorConfig N) :
    ((chamberJoin e).symm (sectorDisplace S (sectorAxis (e (Sum.inr i)) a t) x)).1 =
      ((chamberJoin e).symm x).1 ∧
    ((chamberJoin e).symm (sectorDisplace S (sectorAxis (e (Sum.inr i)) a t) x)).2 =
      sectorDisplace S (sectorAxis i a t) ((chamberJoin e).symm x).2 := by
  classical
  rw [chamberJoin_symm_fst, chamberJoin_symm_fst, chamberJoin_symm_snd, chamberJoin_symm_snd]
  constructor
  · funext i'
    have he : e (Sum.inl i') ≠ e (Sum.inr i) := fun hEq => by
      have := e.injective hEq
      cases this
    simp [sectorDisplace, sectorAxis, toCell_toCoord_zero]
  · funext j'
    simp only [sectorDisplace, sectorAxis]
    by_cases h : j' = i
    · subst h
      simp
    · have he : e (Sum.inr j') ≠ e (Sum.inr i) :=
        fun hEq => h (Sum.inr_injective (e.injective hEq))
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne he]

/-- Translating an interior label `e (Sum.inl i)` translates the interior factor `φ`. -/
theorem sectorTranslate_chamberTensor_inl (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) (i : Fin n) (a : Fin 3) (t : ℝ) :
    sectorTranslate S (sectorAxis (e (Sum.inl i)) a t) (chamberTensor S e φ col) =
      chamberTensor S e (sectorTranslate S (sectorAxis i a t) φ) col := by
  have presN := sectorDisplace_preserving (N := N) S (sectorAxis (e (Sum.inl i)) a t)
  have presn := sectorDisplace_preserving (N := n) S (sectorAxis i a t)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (chamberTensor S e φ col) presN,
    presN.quasiMeasurePreserving.ae (chamberTensor_ae S e φ col),
    chamberTensor_ae S e (sectorTranslate S (sectorAxis i a t) φ) col,
    (qmp_join_fst S e).ae (Lp.coeFn_compMeasurePreserving φ presn)] with x h1 h2 h3 h4
  change (Lp.compMeasurePreserving _ _ _ : SpaceSpinL2 S N) x = _
  change (sectorTranslate S (sectorAxis i a t) φ) (((chamberJoin e).symm x).1) =
    φ (sectorDisplace S (sectorAxis i a t) (((chamberJoin e).symm x).1)) at h4
  rw [h1, Function.comp_apply, h2, h3, h4,
    (join_symm_displace_inl S e i a t x).1, (join_symm_displace_inl S e i a t x).2]

/-- Translating an exterior label `e (Sum.inr i)` translates the exterior factor `col`. -/
theorem sectorTranslate_chamberTensor_inr (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m) (i : Fin m) (a : Fin 3) (t : ℝ) :
    sectorTranslate S (sectorAxis (e (Sum.inr i)) a t) (chamberTensor S e φ col) =
      chamberTensor S e φ (sectorTranslate S (sectorAxis i a t) col) := by
  have presN := sectorDisplace_preserving (N := N) S (sectorAxis (e (Sum.inr i)) a t)
  have presm := sectorDisplace_preserving (N := m) S (sectorAxis i a t)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (chamberTensor S e φ col) presN,
    presN.quasiMeasurePreserving.ae (chamberTensor_ae S e φ col),
    chamberTensor_ae S e φ (sectorTranslate S (sectorAxis i a t) col),
    (qmp_join_snd S e).ae (Lp.coeFn_compMeasurePreserving col presm)] with x h1 h2 h3 h4
  change (Lp.compMeasurePreserving _ _ _ : SpaceSpinL2 S N) x = _
  change (sectorTranslate S (sectorAxis i a t) col) (((chamberJoin e).symm x).2) =
    col (sectorDisplace S (sectorAxis i a t) (((chamberJoin e).symm x).2)) at h4
  rw [h1, Function.comp_apply, h2, h3, h4,
    (join_symm_displace_inr S e i a t x).1, (join_symm_displace_inr S e i a t x).2]

/-- The `(l, a)` axis translation derivative of `chamberTensor S e φ col`, dispatching
between the interior derivatives `D_in` and exterior derivatives `D_ext` via `e.symm l`. -/
def chamberTensorGrad (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m)
    (D_in : Fin n → Fin 3 → SpaceSpinL2 S n)
    (D_ext : Fin m → Fin 3 → SpaceSpinL2 S m)
    (l : Fin N) (a : Fin 3) : SpaceSpinL2 S N :=
  match e.symm l with
  | Sum.inl i => chamberTensor S e (D_in i a) col
  | Sum.inr i => chamberTensor S e φ (D_ext i a)

@[simp]
theorem chamberTensorGrad_inl (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m)
    (D_in : Fin n → Fin 3 → SpaceSpinL2 S n)
    (D_ext : Fin m → Fin 3 → SpaceSpinL2 S m)
    (i : Fin n) (a : Fin 3) :
    chamberTensorGrad S e φ col D_in D_ext (e (Sum.inl i)) a =
      chamberTensor S e (D_in i a) col := by
  simp [chamberTensorGrad]

@[simp]
theorem chamberTensorGrad_inr (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m)
    (D_in : Fin n → Fin 3 → SpaceSpinL2 S n)
    (D_ext : Fin m → Fin 3 → SpaceSpinL2 S m)
    (i : Fin m) (a : Fin 3) :
    chamberTensorGrad S e φ col D_in D_ext (e (Sum.inr i)) a =
      chamberTensor S e φ (D_ext i a) := by
  simp [chamberTensorGrad]

/-- **Axis translation derivatives of `chamberTensor S e φ col`.** -/
theorem hasDerivAt_chamberTensor (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m)
    (D_in : Fin n → Fin 3 → SpaceSpinL2 S n)
    (D_ext : Fin m → Fin 3 → SpaceSpinL2 S m)
    (hDin : ∀ i a, HasDerivAt (fun t => sectorTranslate S (sectorAxis i a t) φ) (D_in i a) 0)
    (hDext : ∀ i a, HasDerivAt (fun t => sectorTranslate S (sectorAxis i a t) col) (D_ext i a) 0)
    (l : Fin N) (a : Fin 3) :
    HasDerivAt (fun t => sectorTranslate S (sectorAxis l a t) (chamberTensor S e φ col))
      (chamberTensorGrad S e φ col D_in D_ext l a) 0 := by
  obtain ⟨r, rfl⟩ := e.surjective l
  cases r with
  | inl i =>
    rw [chamberTensorGrad_inl]
    have hbase := ((chamberTensorLeftCLM S e col).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hDin i a)
    refine hbase.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact sectorTranslate_chamberTensor_inl S e φ col i a t
  | inr i =>
    rw [chamberTensorGrad_inr]
    have hbase := ((chamberTensorRightCLM S e φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hDext i a)
    refine hbase.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact sectorTranslate_chamberTensor_inr S e φ col i a t

private lemma split_stab_local (e : Fin n ⊕ Fin m ≃ Fin N) (σ : Equiv.Perm (Fin N))
    (hs : σ ∈ chamberStabilizer (insideLabels e)) :
    ∃ (α : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      σ = e.permCongr (Equiv.sumCongr α τ) := by
  classical
  have isIn (j : Fin n ⊕ Fin m) : e j ∈ insideLabels e ↔ j ∈ Set.range Sum.inl := by
    simp [insideLabels, Set.mem_range]
  let p := e.symm.permCongr σ
  have maps : Set.MapsTo p (Set.range Sum.inl) (Set.range Sum.inl) := by
    intro j hj
    apply (isIn (p j)).mp
    have h := (Finset.mem_filter.mp hs).2 (e j)
    simpa [p, Equiv.permCongr_apply] using h.mpr ((isIn j).2 hj)
  obtain ⟨⟨α, τ⟩, ht⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl maps
  refine ⟨α, τ, ?_⟩
  change Equiv.sumCongr α τ = p at ht
  rw [ht]
  ext k
  simp [p, Equiv.permCongr_apply]

/-- If `φ ∈ FermionSpace S n` and `col ∈ FermionSpace S m`, then `chamberTensor S e φ col`
alternates under every permutation in `chamberStabilizer (insideLabels e)`. -/
theorem chamberTensor_stabilizer_alt (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m)
    (hφ : φ ∈ FermionSpace S n) (hcol : col ∈ FermionSpace S m) :
    ∀ σ ∈ chamberStabilizer (insideLabels e),
      fermionPerm S σ (chamberTensor S e φ col) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • chamberTensor S e φ col := by
  intro σ hσ
  obtain ⟨α, τ, rfl⟩ := split_stab_local e σ hσ
  let π := e.permCongr (Equiv.sumCongr α τ)
  have hsign : ((Equiv.Perm.sign π : ℤ) : ℂ) =
      ((Equiv.Perm.sign α : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
    simp [π, Equiv.Perm.sign_sumCongr]
  have permN : MeasurePreserving (fun x : SectorConfig N => x ∘ π)
      (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      π.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have hα_ae : ∀ᵐ z ∂fermionConfigMeasure S n,
      φ (z ∘ α) = ((Equiv.Perm.sign α : ℤ) : ℂ) * φ z := by
    have h1 := fermionPerm_apply_ae α φ
    rw [(mem_fermionSpace φ).1 hφ α] at h1
    filter_upwards [h1, Lp.coeFn_smul (((Equiv.Perm.sign α : ℤ) : ℂ)) φ] with z hz hs
    exact hz.symm.trans hs
  have hτ_ae : ∀ᵐ b ∂fermionConfigMeasure S m,
      col (b ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * col b := by
    have h1 := fermionPerm_apply_ae τ col
    rw [(mem_fermionSpace col).1 hcol τ] at h1
    filter_upwards [h1, Lp.coeFn_smul (((Equiv.Perm.sign τ : ℤ) : ℂ)) col] with b hb hs
    exact hb.symm.trans hs
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae π (chamberTensor S e φ col),
    Lp.coeFn_smul (((Equiv.Perm.sign π : ℤ) : ℂ)) (chamberTensor S e φ col),
    chamberTensor_ae S e φ col,
    permN.quasiMeasurePreserving.ae (chamberTensor_ae S e φ col),
    (qmp_join_fst S e).ae hα_ae, (qmp_join_snd S e).ae hτ_ae]
    with x h1 h2 h3 h4 h5 h6
  change φ ((((chamberJoin e).symm x).1) ∘ α) = _ at h5
  change col ((((chamberJoin e).symm x).2) ∘ τ) = _ at h6
  have hfst_π : ((chamberJoin e).symm (x ∘ π)).1 = (((chamberJoin e).symm x).1) ∘ α := by
    rw [chamberJoin_symm_fst, chamberJoin_symm_fst]
    funext i
    simp [π, Equiv.permCongr_apply]
  have hsnd_π : ((chamberJoin e).symm (x ∘ π)).2 = (((chamberJoin e).symm x).2) ∘ τ := by
    rw [chamberJoin_symm_snd, chamberJoin_symm_snd]
    funext i
    simp [π, Equiv.permCongr_apply]
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h4, h3, hfst_π, hsnd_π, h5, h6, hsign]
  ring

/-- If `φ` vanishes a.e. outside `chamberPositions U` and `col` vanishes a.e.
outside `chamberPositions Uᶜ`, then `chamberTensor S e φ col` vanishes a.e.
outside `labelChamber (insideLabels e) U`. -/
theorem chamberTensor_eq_zero_outside_ae (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m)
    (hφ : ∀ᵐ z ∂fermionConfigMeasure S n, z ∉ chamberPositions U → φ z = 0)
    (hcol : ∀ᵐ b ∂fermionConfigMeasure S m, b ∉ chamberPositions Uᶜ → col b = 0) :
    ∀ᵐ x ∂fermionConfigMeasure S N,
      x ∉ labelChamber (insideLabels e) U → chamberTensor S e φ col x = 0 := by
  filter_upwards [chamberTensor_ae S e φ col,
    (qmp_join_fst S e).ae hφ, (qmp_join_snd S e).ae hcol] with x hx h1 h2 hout
  change (((chamberJoin e).symm x).1 ∉ chamberPositions U → φ ((chamberJoin e).symm x).1 = 0) at h1
  change (((chamberJoin e).symm x).2 ∉ chamberPositions Uᶜ → col ((chamberJoin e).symm x).2 = 0) at h2
  have hnot : ¬ (((chamberJoin e).symm x).1 ∈ chamberPositions U ∧
      ((chamberJoin e).symm x).2 ∈ chamberPositions Uᶜ) := by
    intro hmem
    apply hout
    rw [← (chamberJoin e).right_inv x]
    exact (chamberJoin_mem_labelChamber e U ((chamberJoin e).symm x)).2 hmem
  rw [hx]
  by_cases hz : ((chamberJoin e).symm x).1 ∈ chamberPositions U
  · have hb : ((chamberJoin e).symm x).2 ∉ chamberPositions Uᶜ := fun hb => hnot ⟨hz, hb⟩
    rw [h2 hb, mul_zero]
  · rw [h1 hz, zero_mul]

/-- Chamber support of all components of `chamberTensorGrad`. -/
theorem chamberTensorGrad_eq_zero_outside_ae (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m)
    (D_in : Fin n → Fin 3 → SpaceSpinL2 S n)
    (D_ext : Fin m → Fin 3 → SpaceSpinL2 S m)
    (hφ : ∀ᵐ z ∂fermionConfigMeasure S n, z ∉ chamberPositions U → φ z = 0)
    (hcol : ∀ᵐ b ∂fermionConfigMeasure S m, b ∉ chamberPositions Uᶜ → col b = 0)
    (hDin : ∀ i a, ∀ᵐ z ∂fermionConfigMeasure S n, z ∉ chamberPositions U → D_in i a z = 0)
    (hDext : ∀ i a, ∀ᵐ b ∂fermionConfigMeasure S m, b ∉ chamberPositions Uᶜ → D_ext i a b = 0)
    (l : Fin N) (a : Fin 3) :
    ∀ᵐ x ∂fermionConfigMeasure S N,
      x ∉ labelChamber (insideLabels e) U →
      chamberTensorGrad S e φ col D_in D_ext l a x = 0 := by
  obtain ⟨r, rfl⟩ := e.surjective l
  cases r with
  | inl i =>
    rw [chamberTensorGrad_inl]
    exact chamberTensor_eq_zero_outside_ae S e U (D_in i a) col (hDin i a) hcol
  | inr i =>
    rw [chamberTensorGrad_inr]
    exact chamberTensor_eq_zero_outside_ae S e U φ (D_ext i a) hφ (hDext i a)

end ChamberTensor

section WedgeKinetic

variable {N n m : ℕ}

private abbrev permSignC (σ : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)

private lemma permSignC_sq (σ : Equiv.Perm (Fin N)) :
    permSignC σ * permSignC σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSignC, h]

/-- **Automatic permutation equivariance of `L²` axis translation derivatives.**
If `fermionPerm S σ f = c • f`, then differentiating both sides along `sectorAxis k a t`
at `0` equates `fermionPerm S σ D_{σ⁻¹ k, a}` with `c • D_{k, a}`. -/
theorem fermionPerm_deriv_eq (S : Lattice) (σ : Equiv.Perm (Fin N))
    (f : SpaceSpinL2 S N) {c : ℂ} (hf : fermionPerm S σ f = c • f)
    (k : Fin N) (a : Fin 3) {D_symm D_k : SpaceSpinL2 S N}
    (h1 : HasDerivAt (fun t => sectorTranslate S (sectorAxis (σ.symm k) a t) f) D_symm 0)
    (h2 : HasDerivAt (fun t => sectorTranslate S (sectorAxis k a t) f) D_k 0) :
    fermionPerm S σ D_symm = c • D_k := by
  have hp := hasDerivAt_translate_perm S σ k a f D_symm h1
  rw [hf] at hp
  let L : SpaceSpinL2 S N →L[ℝ] SpaceSpinL2 S N :=
    (ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ
  have hsmul : HasDerivAt (fun t => sectorTranslate S (sectorAxis k a t) (c • f)) (c • D_k) 0 := by
    have hbase := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    refine hbase.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact (sectorTranslate S (sectorAxis k a t)).map_smul c f
  exact hp.unique hsmul

/-- The `(k, a)` axis translation derivative of `chamberWedge S I u`, obtained by
differentiating each signed permutation term `sign σ • fermionPerm S σ u`. -/
def chamberWedgeGrad (S : Lattice) (I : Finset (Fin N))
    (D_u : Fin N → Fin 3 → SpaceSpinL2 S N) (k : Fin N) (a : Fin 3) : SpaceSpinL2 S N :=
  (((chamberStabilizer I).card : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin N), permSignC σ • fermionPerm S σ (D_u (σ.symm k) a)

/-- **Differentiation through `chamberWedge`.** -/
theorem hasDerivAt_chamberWedge (S : Lattice) (I : Finset (Fin N))
    (u : SpaceSpinL2 S N) (D_u : Fin N → Fin 3 → SpaceSpinL2 S N)
    (hDu : ∀ l a, HasDerivAt (fun t => sectorTranslate S (sectorAxis l a t) u) (D_u l a) 0)
    (k : Fin N) (a : Fin 3) :
    HasDerivAt (fun t => sectorTranslate S (sectorAxis k a t) (chamberWedge S I u))
      (chamberWedgeGrad S I D_u k a) 0 := by
  let smulR (c : ℂ) : SpaceSpinL2 S N →L[ℝ] SpaceSpinL2 S N :=
    (ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ
  have hterm (σ : Equiv.Perm (Fin N)) :
      HasDerivAt
        (fun t => permSignC σ • sectorTranslate S (sectorAxis k a t) (fermionPerm S σ u))
        (permSignC σ • fermionPerm S σ (D_u (σ.symm k) a)) 0 :=
    (smulR (permSignC σ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_translate_perm S σ k a u (D_u (σ.symm k) a) (hDu (σ.symm k) a))
  have hsum := (smulR (((chamberStabilizer I).card : ℂ)⁻¹)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) => hterm σ)
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_def, smulR]
  unfold chamberWedge
  rw [(sectorTranslate S (sectorAxis k a t)).map_smul,
    map_sum (sectorTranslate S (sectorAxis k a t))]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact (sectorTranslate S (sectorAxis k a t)).map_smul (permSignC σ) (fermionPerm S σ u)

private lemma chamberWedgeGrad_apply_ae (S : Lattice) (I : Finset (Fin N))
    (D_u : Fin N → Fin 3 → SpaceSpinL2 S N) (k : Fin N) (a : Fin 3) :
    ⇑(chamberWedgeGrad S I D_u k a) =ᵐ[fermionConfigMeasure S N] fun x =>
      ((chamberStabilizer I).card : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin N), permSignC σ * D_u (σ.symm k) a (x ∘ σ) := by
  let term := fun σ : Equiv.Perm (Fin N) => permSignC σ • fermionPerm S σ (D_u (σ.symm k) a)
  let c : ℂ := ((chamberStabilizer I).card : ℂ)⁻¹
  have single (σ : Equiv.Perm (Fin N)) :
      ⇑(term σ) =ᵐ[fermionConfigMeasure S N] fun x => permSignC σ * D_u (σ.symm k) a (x ∘ σ) := by
    filter_upwards [Lp.coeFn_smul (permSignC σ) (fermionPerm S σ (D_u (σ.symm k) a)),
      fermionPerm_apply_ae σ (D_u (σ.symm k) a)] with x hx hy
    change term σ x = permSignC σ * (fermionPerm S σ (D_u (σ.symm k) a)) x at hx
    rw [hx, hy]
  filter_upwards [Lp.coeFn_smul c (∑ σ, term σ), Lp.coeFn_finsetSum Finset.univ term,
    ae_all_iff.2 single] with x hx hs ha
  change chamberWedgeGrad S I D_u k a x = c * (∑ σ, term σ) x at hx
  rw [hx, hs, Finset.sum_apply]
  simp only [ha]
  rfl

/-- **Restriction of `chamberWedgeGrad` to the reference chamber `labelChamber I U`.**
If `u` alternates on `chamberStabilizer I` and every `D_u l a` vanishes a.e.
outside `labelChamber I U`, then `chamberWedgeGrad S I D_u k a` agrees a.e.
with `D_u k a` on `labelChamber I U`. -/
theorem chamberWedgeGrad_restrict (S : Lattice) (I : Finset (Fin N)) (U : Set Cell)
    (u : SpaceSpinL2 S N) (D_u : Fin N → Fin 3 → SpaceSpinL2 S N)
    (hDu : ∀ l a, HasDerivAt (fun t => sectorTranslate S (sectorAxis l a t) u) (D_u l a) 0)
    (hsupp_Du : ∀ l a, ∀ᵐ x ∂fermionConfigMeasure S N,
      x ∉ labelChamber I U → D_u l a x = 0)
    (halt_u : ∀ σ ∈ chamberStabilizer I,
      fermionPerm S σ u = ((Equiv.Perm.sign σ : ℤ) : ℂ) • u)
    (k : Fin N) (a : Fin 3) :
    ∀ᵐ x ∂fermionConfigMeasure S N,
      x ∈ labelChamber I U → chamberWedgeGrad S I D_u k a x = D_u k a x := by
  classical
  let H := chamberStabilizer I
  have perm_mp (σ : Equiv.Perm (Fin N)) :
      MeasurePreserving (fun x : SectorConfig N => x ∘ σ)
        (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have terms (σ : Equiv.Perm (Fin N)) :
      ∀ᵐ x ∂fermionConfigMeasure S N, x ∈ labelChamber I U →
        permSignC σ * D_u (σ.symm k) a (x ∘ σ) = if σ ∈ H then D_u k a x else 0 := by
    by_cases hs : σ ∈ H
    · have heq := fermionPerm_deriv_eq S σ u (halt_u σ hs) k a (hDu (σ.symm k) a) (hDu k a)
      filter_upwards [fermionPerm_apply_ae σ (D_u (σ.symm k) a),
        Lp.coeFn_smul (permSignC σ) (D_u k a)] with x hx hu _
      change (permSignC σ • D_u k a) x = permSignC σ * D_u k a x at hu
      simp only [hs, ↓reduceIte]
      rw [← hx, heq, hu, ← mul_assoc, permSignC_sq, one_mul]
    · filter_upwards [(perm_mp σ).quasiMeasurePreserving.ae (hsupp_Du (σ.symm k) a)]
        with x hx hpos
      have miss : x ∘ σ ∉ labelChamber I U := by
        intro hbad
        apply hs
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun l => (hpos (σ l)).symm.trans (hbad l)⟩
      simp only [hs, ↓reduceIte]
      rw [hx miss, mul_zero]
  have hstab_pos : 0 < H.card :=
    Finset.card_pos.mpr ⟨1, by simp [H, chamberStabilizer]⟩
  filter_upwards [chamberWedgeGrad_apply_ae S I D_u k a, ae_all_iff.2 terms] with x hw ht hx
  rw [hw]
  simp only [fun σ => ht σ hx]
  have card_ne : (H.card : ℂ) ≠ 0 := by exact_mod_cast hstab_pos.ne'
  change (H.card : ℂ)⁻¹ * (∑ σ, if σ ∈ H then D_u k a x else 0) = D_u k a x
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ card_ne, one_mul]

/-- **Exact squared-norm sum of `chamberWedgeGrad` over all particles `k : Fin N`.**
Extending a stabilizer-alternating amplitude `u` whose translation derivatives
`D_u l a` are supported in `labelChamber I U` multiplies the total directional
gradient norm sum `∑ l, ‖D_u l a‖ ^ 2` by `N! / |chamberStabilizer I|`. -/
theorem sum_norm_chamberWedgeGrad_sq (S : Lattice) (I : Finset (Fin N)) (U : Set Cell)
    (u : SpaceSpinL2 S N) (D_u : Fin N → Fin 3 → SpaceSpinL2 S N)
    (hDu : ∀ l a, HasDerivAt (fun t => sectorTranslate S (sectorAxis l a t) u) (D_u l a) 0)
    (hsupp_Du : ∀ l a, ∀ᵐ x ∂fermionConfigMeasure S N,
      x ∉ labelChamber I U → D_u l a x = 0)
    (halt_u : ∀ σ ∈ chamberStabilizer I,
      fermionPerm S σ u = ((Equiv.Perm.sign σ : ℤ) : ℂ) • u)
    (a : Fin 3) :
    (∑ k : Fin N, ‖chamberWedgeGrad S I D_u k a‖ ^ 2) =
      ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) / (chamberStabilizer I).card) *
        ∑ l : Fin N, ‖D_u l a‖ ^ 2 := by
  classical
  let W := chamberWedge S I u
  let D_w := chamberWedgeGrad S I D_u
  have hDw : ∀ k a', HasDerivAt (fun t => sectorTranslate S (sectorAxis k a' t) W) (D_w k a') 0 :=
    hasDerivAt_chamberWedge S I u D_u hDu
  have halt_W : ∀ σ : Equiv.Perm (Fin N), fermionPerm S σ W = permSignC σ • W :=
    (mem_fermionSpace W).1 (chamberWedge_fermionic S I u)
  have hequiv_W (σ : Equiv.Perm (Fin N)) (k : Fin N) :
      D_w k a = permSignC σ • fermionPerm S σ (D_w (σ.symm k) a) := by
    have h := fermionPerm_deriv_eq S σ W (halt_W σ) k a (hDw (σ.symm k) a) (hDw k a)
    calc
      D_w k a = (permSignC σ * permSignC σ) • D_w k a := by rw [permSignC_sq, one_smul]
      _ = permSignC σ • (permSignC σ • D_w k a) := (smul_smul _ _ _).symm
      _ = permSignC σ • fermionPerm S σ (D_w (σ.symm k) a) := by rw [h]
  have hoverlap (l : Fin N) :
      inner ℂ (D_w l a) (D_u l a) = inner ℂ (D_u l a) (D_u l a) := by
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hsupp_Du l a,
      chamberWedgeGrad_restrict S I U u D_u hDu hsupp_Du halt_u l a] with x hx hr
    by_cases h : x ∈ labelChamber I U
    · rw [show D_w l a x = D_u l a x from hr h]
    · simp [hx h]
  have hterm (k : Fin N) (σ : Equiv.Perm (Fin N)) :
      inner ℂ (D_w k a) (permSignC σ • fermionPerm S σ (D_u (σ.symm k) a)) =
        inner ℂ (D_u (σ.symm k) a) (D_u (σ.symm k) a) := by
    conv_lhs => rw [hequiv_W σ k]
    rw [inner_smul_left, inner_smul_right, fermionPerm_unitary, hoverlap (σ.symm k)]
    have hconj : conj (permSignC σ) = permSignC σ := by simp [permSignC]
    rw [hconj, ← mul_assoc, permSignC_sq, one_mul]
  have hsum_inner :
      (∑ k : Fin N, inner ℂ (D_w k a) (D_w k a)) =
        (((chamberStabilizer I).card : ℂ)⁻¹ * (Fintype.card (Equiv.Perm (Fin N)) : ℂ)) *
          ∑ l : Fin N, inner ℂ (D_u l a) (D_u l a) := by
    have heach (k : Fin N) :
        inner ℂ (D_w k a) (D_w k a) =
          (((chamberStabilizer I).card : ℂ)⁻¹) *
            ∑ σ : Equiv.Perm (Fin N), inner ℂ (D_u (σ.symm k) a) (D_u (σ.symm k) a) := by
      change inner ℂ (D_w k a)
        ((((chamberStabilizer I).card : ℂ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin N), permSignC σ • fermionPerm S σ (D_u (σ.symm k) a)) = _
      rw [inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => hterm k σ
    simp_rw [heach]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hreindex (σ : Equiv.Perm (Fin N)) :
        (∑ k : Fin N, inner ℂ (D_u (σ.symm k) a) (D_u (σ.symm k) a)) =
          ∑ l : Fin N, inner ℂ (D_u l a) (D_u l a) :=
      Equiv.sum_comp σ.symm (fun l => inner ℂ (D_u l a) (D_u l a))
    simp_rw [hreindex]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hre := congrArg Complex.re hsum_inner
  have hlhs : (∑ k : Fin N, inner ℂ (D_w k a) (D_w k a)).re =
      ∑ k : Fin N, ‖D_w k a‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => inner_self_eq_norm_sq (𝕜 := ℂ) (D_w k a)
  have hrhs_sum : (∑ l : Fin N, inner ℂ (D_u l a) (D_u l a)) =
      ((∑ l : Fin N, ‖D_u l a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hmult_cast : (((chamberStabilizer I).card : ℂ)⁻¹ *
      (Fintype.card (Equiv.Perm (Fin N)) : ℂ)) =
      (((Fintype.card (Equiv.Perm (Fin N)) : ℝ) / (chamberStabilizer I).card : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hlhs, hrhs_sum, hmult_cast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

/-- **Directional gradient norm sum for `chamberWedge` of `chamberTensor`.** -/
theorem sum_norm_chamberWedge_tensor_grad_sq (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m)
    (D_in : Fin n → Fin 3 → SpaceSpinL2 S n)
    (D_ext : Fin m → Fin 3 → SpaceSpinL2 S m)
    (hφ_ferm : φ ∈ FermionSpace S n) (hcol_ferm : col ∈ FermionSpace S m)
    (hφ_supp : ∀ᵐ z ∂fermionConfigMeasure S n, z ∉ chamberPositions U → φ z = 0)
    (hcol_supp : ∀ᵐ b ∂fermionConfigMeasure S m, b ∉ chamberPositions Uᶜ → col b = 0)
    (hDin : ∀ i a, HasDerivAt (fun t => sectorTranslate S (sectorAxis i a t) φ) (D_in i a) 0)
    (hDext : ∀ i a, HasDerivAt (fun t => sectorTranslate S (sectorAxis i a t) col) (D_ext i a) 0)
    (hDin_supp : ∀ i a, ∀ᵐ z ∂fermionConfigMeasure S n, z ∉ chamberPositions U → D_in i a z = 0)
    (hDext_supp : ∀ i a, ∀ᵐ b ∂fermionConfigMeasure S m, b ∉ chamberPositions Uᶜ → D_ext i a b = 0)
    (a : Fin 3) :
    (∑ k : Fin N,
      ‖chamberWedgeGrad S (insideLabels e) (chamberTensorGrad S e φ col D_in D_ext) k a‖ ^ 2) =
      BlobBudget.windowMultiplicity e *
        (‖col‖ ^ 2 * (∑ i : Fin n, ‖D_in i a‖ ^ 2) +
         ‖φ‖ ^ 2 * (∑ i : Fin m, ‖D_ext i a‖ ^ 2)) := by
  rw [sum_norm_chamberWedgeGrad_sq S (insideLabels e) U
    (chamberTensor S e φ col) (chamberTensorGrad S e φ col D_in D_ext)
    (hasDerivAt_chamberTensor S e φ col D_in D_ext hDin hDext)
    (chamberTensorGrad_eq_zero_outside_ae S e U φ col D_in D_ext
      hφ_supp hcol_supp hDin_supp hDext_supp)
    (chamberTensor_stabilizer_alt S e φ col hφ_ferm hcol_ferm) a]
  unfold BlobBudget.windowMultiplicity
  congr 1
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [chamberTensorGrad_inl, chamberTensorGrad_inr, norm_chamberTensor_sq]
  simp_rw [mul_comm (‖D_in _ a‖ ^ 2) (‖col‖ ^ 2)]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- **Kinetic energy in `[0, ∞]` of `chamberWedge S (insideLabels e) (chamberTensor S e φ col)`.** -/
theorem sectorKinENN_chamberWedge_tensor (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (φ : SpaceSpinL2 S n) (col : SpaceSpinL2 S m)
    (D_in : Fin n → Fin 3 → SpaceSpinL2 S n)
    (D_ext : Fin m → Fin 3 → SpaceSpinL2 S m)
    (hφ_ferm : φ ∈ FermionSpace S n) (hcol_ferm : col ∈ FermionSpace S m)
    (hφ_supp : ∀ᵐ z ∂fermionConfigMeasure S n, z ∉ chamberPositions U → φ z = 0)
    (hcol_supp : ∀ᵐ b ∂fermionConfigMeasure S m, b ∉ chamberPositions Uᶜ → col b = 0)
    (hDin : ∀ i a, HasDerivAt (fun t => sectorTranslate S (sectorAxis i a t) φ) (D_in i a) 0)
    (hDext : ∀ i a, HasDerivAt (fun t => sectorTranslate S (sectorAxis i a t) col) (D_ext i a) 0)
    (hDin_supp : ∀ i a, ∀ᵐ z ∂fermionConfigMeasure S n, z ∉ chamberPositions U → D_in i a z = 0)
    (hDext_supp : ∀ i a, ∀ᵐ b ∂fermionConfigMeasure S m, b ∉ chamberPositions Uᶜ → D_ext i a b = 0) :
    TraceForm.sectorKinENN S (chamberWedge S (insideLabels e) (chamberTensor S e φ col)) =
      ENNReal.ofReal ((1 / 2) * (BlobBudget.windowMultiplicity e *
        (‖col‖ ^ 2 * (∑ i : Fin n, ∑ a : Fin 3, ‖D_in i a‖ ^ 2) +
         ‖φ‖ ^ 2 * (∑ i : Fin m, ∑ a : Fin 3, ‖D_ext i a‖ ^ 2)))) := by
  rw [sectorKinENN_of_hasDerivAt S
    (chamberWedge S (insideLabels e) (chamberTensor S e φ col))
    (chamberWedgeGrad S (insideLabels e) (chamberTensorGrad S e φ col D_in D_ext))
    (hasDerivAt_chamberWedge S (insideLabels e) (chamberTensor S e φ col)
      (chamberTensorGrad S e φ col D_in D_ext)
      (hasDerivAt_chamberTensor S e φ col D_in D_ext hDin hDext))]
  congr 2
  rw [Finset.sum_comm]
  simp_rw [sum_norm_chamberWedge_tensor_grad_sq S e U φ col D_in D_ext
    hφ_ferm hcol_ferm hφ_supp hcol_supp hDin hDext hDin_supp hDext_supp]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

/-- Scaling a physical vector by `c : ℂ` scales `TraceForm.sectorKinENN` by `‖c‖ ^ 2`. -/
theorem sectorKinENN_smul (S : Lattice) (c : ℂ) (u : SpaceSpinL2 S N) :
    TraceForm.sectorKinENN S (c • u) =
      ENNReal.ofReal (‖c‖ ^ 2) * TraceForm.sectorKinENN S u := by
  unfold TraceForm.sectorKinENN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hcoeff : sectorCoeff S (c • u) s k = c * sectorCoeff S u s k :=
    inner_smul_right _ _ _
  rw [hcoeff, norm_mul, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg ‖c‖)]
  ring_nf

/-- Expresses `preparedKet S (weightedWindowExtension S e U v p_fn f_fn z)` directly
as `(Real.sqrt (p_fn z) : ℂ) • chamberWedge S (insideLabels e) (chamberTensor S e φ col)`. -/
theorem preparedKet_weightedWindowExtension_eq (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (v : SpaceSpinL2 S N)
    (p_fn : SectorConfig n → ℝ) (f_fn : SectorConfig n → Fin n → C(Cell, ℝ))
    (z : SectorConfig n)
    (hcol_rep : ⇑(preparedKet S (chamberColumn S e U v z)) =ᵐ[fermionConfigMeasure S m]
      chamberColumn S e U v z) :
    preparedKet S (weightedWindowExtension S e U v p_fn f_fn z) =
      (Real.sqrt (p_fn z) : ℂ) •
        chamberWedge S (insideLabels e)
          (chamberTensor S e
            (continuousSectorLp S (fixedSpinSlater (fun i => (z i).2) (f_fn z)))
            (preparedKet S (chamberColumn S e U v z))) := by
  let φ_cont := fixedSpinSlater (fun i => (z i).2) (f_fn z)
  let φ : SpaceSpinL2 S n := continuousSectorLp S φ_cont
  let col : SpaceSpinL2 S m := preparedKet S (chamberColumn S e U v z)
  let W_ket : SpaceSpinL2 S N := chamberWedge S (insideLabels e) (chamberTensor S e φ col)
  have perm_mp (σ : Equiv.Perm (Fin N)) :
      MeasurePreserving (fun x : SectorConfig N => x ∘ σ)
        (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  apply preparedKet_eq_of_ae
  have hφ_rep : ⇑φ =ᵐ[fermionConfigMeasure S n] φ_cont :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S n) φ_cont
  have hten_rep : ⇑(chamberTensor S e φ col) =ᵐ[fermionConfigMeasure S N]
      fun x => φ_cont ((chamberJoin e).symm x).1 *
        chamberColumn S e U v z ((chamberJoin e).symm x).2 := by
    filter_upwards [chamberTensor_ae S e φ col,
      (qmp_join_fst S e).ae hφ_rep, (qmp_join_snd S e).ae hcol_rep]
      with x hx h1 h2
    change φ (((chamberJoin e).symm x).1) = φ_cont (((chamberJoin e).symm x).1) at h1
    change col (((chamberJoin e).symm x).2) =
      chamberColumn S e U v z (((chamberJoin e).symm x).2) at h2
    rw [hx, h1, h2]
  have hperm_reps := ae_all_iff.2 fun σ : Equiv.Perm (Fin N) =>
    (perm_mp σ).quasiMeasurePreserving.ae hten_rep
  have hwedge_rep : ⇑W_ket =ᵐ[fermionConfigMeasure S N]
      chamberWaveExtension S e U v z φ_cont := by
    filter_upwards [chamberWedge_apply_ae S (insideLabels e) (chamberTensor S e φ col),
      hperm_reps] with x hx hr
    rw [hx]
    change _ * _ = _ * _
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact congrArg (((Equiv.Perm.sign σ : ℤ) : ℂ) * ·) (hr σ)
  filter_upwards [Lp.coeFn_smul (Real.sqrt (p_fn z) : ℂ) W_ket, hwedge_rep] with x hs hw
  rw [hs, Pi.smul_apply, smul_eq_mul, hw]
  rfl

end WedgeKinetic

section CalibratedPerKet
open BlobBudget RadialCountGate

namespace CalibratedWindow

variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

/-- **Per-ket `sectorKinENN` readout for `CalibratedWindow`.**
For every Gibbs level `level` and every chart splitting `e : Fin (n + 2) ⊕ Fin m ≃ Fin w.D.N`
(including `e = placementChart I` for every `I : CrowdedPlacement (M.q * w.D.l ^ 3) 2`),
for almost every old interior configuration `z` and simultaneously for every
outcome `j : WindowOutcome (n + 2)`, the kinetic energy in `[0, ∞]`
of the prepared ket `(w.banks e d.hu d.ub).ket w.D.gate w.D.gate_le level j z`
splits exactly into `windowMultiplicity e` times the outcome-weighted occupied
inside row gradient cost plus the exterior cut gradient energy of `w.D.level level`. -/
theorem sectorKinENN_ket_ae {n m : ℕ}
    (e : Fin (n + 2) ⊕ Fin m ≃ Fin w.D.N) (level : ℕ) :
    let S := w.D.S
    let U := radialCoreBall S w.D.z w.D.t
    let tr := w.banks e d.hu d.ub
    let p := Classical.choose tr
    let F := Classical.choose (Classical.choose_spec tr)
    ∀ᵐ z ∂fermionConfigMeasure S (n + 2), ∀ j : WindowOutcome (n + 2),
      TraceForm.sectorKinENN S (tr.ket w.D.gate w.D.gate_le level j z) =
        ENNReal.ofReal ((1 / 2) * p j z * windowMultiplicity e *
          ((∫ b, ‖chamberColumn S e U (w.D.level level) z b‖ ^ 2
              ∂fermionConfigMeasure S m) *
            (∑ a : Fin 3, ∑ r : Fin (n + 2),
              ∫ θ, (windowAxis S
                (maskRows j.2 (fun k => F j.1 k z) r) a θ) ^ 2
                ∂cellMeasure S) +
           ∑ i : Fin m, ∑ a : Fin 3,
             ∫ b, ‖chamberColumn S e U
               (hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a) z b‖ ^ 2
               ∂fermionConfigMeasure S m)) := by
  classical
  intro S U tr p F
  have hU : MeasurableSet U := measurableSet_radialCoreBall S w.D.z w.D.t
  have lh : 0 < w.D.ℓ := w.ell_pos
  let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  let y_fn := fun (v : E) (i : Fin (n + 2)) => w.L (v.val i).1
  let a_fn := fun (v : E) i => clippedRadius w.D.z w.D.t W w.D.r (y_fn v i)
  have hpos (v : E) (i : Fin (n + 2)) : 0 < a_fn v i :=
    (half_pos lh).trans_le (v.property.2.1 i)
  have hsmall (v : E) (i : Fin (n + 2)) : a_fn v i ≤ greenInjectivityRadius S := by
    have bound : a_fn v i ≤ (w.D.t - ‖y_fn v i - w.D.z‖) / 2 := min_le_left _ _
    have hfit : 2 * ((2 * W + 2) * w.D.r + 3 * w.D.r) < greenInjectivityRadius S :=
      w.D.fit
    have ht2 : w.D.t ≤ (2 * W + 2) * w.D.r + w.D.r := w.D.ht.2
    have ha : 0 < (2 * W + 2) * w.D.r + 3 * w.D.r := w.D.ha
    linarith [w.D.hr, norm_nonneg (y_fn v i - w.D.z)]
  have hsupp_blob (v : E) (i : Fin (n + 2)) :
      tsupport (blobRoot d.u (a_fn v i) (y_fn v i)) ⊆
        Metric.closedBall w.D.z w.D.t :=
    (clippedRoot_support d.hu (hpos v i)).trans
      (Metric.closedBall_subset_closedBall (sub_le_self _ (hpos v i).le))
  have hctl := tr.row_deriv_controls d.hu hpos hsmall hsupp_blob
  obtain ⟨_, _, range, _, _, _⟩ := Classical.choose_spec (Classical.choose_spec tr)
  have hv_mem := w.D.B.radialGatedKet_member w.D.gate w.D.gate.continuous.measurable
    w.D.gate_le w.sym level
  have hv_ferm : w.D.level level ∈ FermionSpace S w.D.N := by
    unfold CountWindow.level
    cases ht : w.D.B.trace with
    | full => rw [ht] at hv_mem; exact hv_mem
    | fixed k => rw [ht] at hv_mem; exact ((mem_spinSector _ _).mp hv_mem).1
  have hgrad_col_ae : ∀ᵐ z ∂fermionConfigMeasure S (n + 2), ∀ (i : Fin m) (a : Fin 3),
      let D := hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a
      (∀ᵐ b ∂fermionConfigMeasure S m,
        b ∉ chamberPositions Uᶜ → preparedKet S (chamberColumn S e U D z) b = 0) ∧
      ‖preparedKet S (chamberColumn S e U D z)‖ ^ 2 =
        ∫ b, ‖chamberColumn S e U D z b‖ ^ 2 ∂fermionConfigMeasure S m :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun a =>
      (preparedKet_chamberColumn_ae S e U hU
        (hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a)).mono
        fun _ ⟨_, _, hs, hn⟩ => ⟨hs, hn⟩
  filter_upwards [preparedKet_chamberColumn_ae S e U hU (w.D.level level),
    preparedKet_chamberColumn_fermionic_ae S e U hU (w.D.level level) hv_ferm,
    hgrad_col_ae, w.hasDerivAt_chamberColumn_level e level]
    with z ⟨_, hcol_rep, hcol_supp, hcol_norm⟩ hcol_ferm hgrad_col hDext j
  let rows := maskRows j.2 (fun k => F j.1 k z)
  let old := fun i : Fin (n + 2) => (z i).2
  let φ_cont := fixedSpinSlater old rows
  let φ : SpaceSpinL2 S (n + 2) := continuousSectorLp S φ_cont
  let col : SpaceSpinL2 S m := preparedKet S (chamberColumn S e U (w.D.level level) z)
  let W_ket : SpaceSpinL2 S w.D.N :=
    chamberWedge S (insideLabels e) (chamberTensor S e φ col)
  have hket_eq :
      tr.ket w.D.gate w.D.gate_le level j z = (Real.sqrt (p j z) : ℂ) • W_ket :=
    preparedKet_weightedWindowExtension_eq S e U (w.D.level level) (p j)
      (fun x => maskRows j.2 (fun k => F j.1 k x)) z hcol_rep
  rw [hket_eq, sectorKinENN_smul]
  have hp_nn : 0 ≤ p j z := (range j z).1
  have hnorm_c : ‖(Real.sqrt (p j z) : ℂ)‖ ^ 2 = p j z := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp_nn]
  rw [hnorm_c]
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · simp [← hp0]
  · obtain ⟨horth, hsupp_rows, hc_df, hdf_rows, hsupp_df⟩ := hctl j z hp_pos
    let df : Fin (n + 2) → Fin 3 → C(Cell, ℝ) :=
      fun r a => ⟨BlobBudget.windowAxis S (rows r) a, hc_df r a⟩
    let D_in : Fin (n + 2) → Fin 3 → SpaceSpinL2 S (n + 2) :=
      fun i a => continuousSectorLp S (fixedSpinSlaterGrad old rows df i a)
    let D_ext : Fin m → Fin 3 → SpaceSpinL2 S m :=
      fun i a => preparedKet S (chamberColumn S e U
        (hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a) z)
    have hφ_supp : ∀ᵐ z' ∂fermionConfigMeasure S (n + 2),
        z' ∉ chamberPositions U → φ z' = 0 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (fermionConfigMeasure S (n + 2)) φ_cont] with z' hz' hout
      exact hz'.trans (fixedSpinSlater_eq_zero_outside old rows hsupp_rows hout)
    have hDin_supp (i : Fin (n + 2)) (a : Fin 3) :
        ∀ᵐ z' ∂fermionConfigMeasure S (n + 2),
          z' ∉ chamberPositions U → D_in i a z' = 0 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (fermionConfigMeasure S (n + 2)) (fixedSpinSlaterGrad old rows df i a)]
        with z' hz' hout
      exact hz'.trans (fixedSpinSlaterGrad_eq_zero_outside old rows df i a
        hsupp_rows (fun r θ hθ => hsupp_df r a θ hθ) hout)
    have hDin_deriv : ∀ i a,
        HasDerivAt (fun t => sectorTranslate S (sectorAxis i a t) φ) (D_in i a) 0 :=
      fun i a => (hasDerivAt_sectorTranslate_fixedSpinSlater S old rows df hdf_rows).2 i a |>.2
    have hW_kin := sectorKinENN_chamberWedge_tensor S e U φ col D_in D_ext
      (fixedSpinSlater_mem_fermionSpace S old rows) hcol_ferm
      hφ_supp hcol_supp hDin_deriv hDext
      hDin_supp (fun i a => (hgrad_col i a).1)
    change ENNReal.ofReal (p j z) * TraceForm.sectorKinENN S W_ket = _
    rw [hW_kin, ← ENNReal.ofReal_mul hp_nn]
    congr 1
    have hφ_norm : ‖φ‖ ^ 2 = 1 := norm_fixedSpinSlater_sq S old rows horth
    have hDin_sum :
        (∑ i : Fin (n + 2), ∑ a : Fin 3, ‖D_in i a‖ ^ 2) =
          ∑ a : Fin 3, ∑ r : Fin (n + 2),
            ∫ θ, (BlobBudget.windowAxis S (rows r) a θ) ^ 2 ∂cellMeasure S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact sum_norm_fixedSpinSlaterGrad_sq S old rows df a horth
    have hDext_sum :
        (∑ i : Fin m, ∑ a : Fin 3, ‖D_ext i a‖ ^ 2) =
          ∑ i : Fin m, ∑ a : Fin 3,
            ∫ b, ‖chamberColumn S e U
              (hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a) z b‖ ^ 2
              ∂fermionConfigMeasure S m := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      exact (hgrad_col i a).2
    rw [hφ_norm, one_mul, hcol_norm, hDin_sum, hDext_sum]
    ring

open Classical in
/-- Outcome-summed occupied-row gradient identity specialized to a `CalibratedWindow`
chart `w.banks e d.hu d.ub`. -/
theorem hasSum_windowAxis_occupiedEnergy {n m : ℕ}
    (e : Fin (n + 2) ⊕ Fin m ≃ Fin w.D.N)
    (z : SectorConfig (n + 2)) (a_axis : Fin 3) :
    let S := w.D.S
    let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
    let tr := w.banks e d.hu d.ub
    let p := Classical.choose tr
    let F := Classical.choose (Classical.choose_spec tr)
    HasSum (fun j : WindowOutcome (n + 2) =>
        p j z * ∑ r : Fin (n + 2),
          ∫ θ, (windowAxis S
            (maskRows j.2 (fun k => F j.1 k z) r) a_axis θ) ^ 2
            ∂cellMeasure S)
      (if hz : z ∈ E then tr.occupiedEnergy ⟨z, hz⟩ a_axis else 0) :=
  (w.banks e d.hu d.ub).hasSum_windowAxis_occupiedEnergy z a_axis

end CalibratedWindow

end CalibratedPerKet

end ThermalCrystals.PhysicalBoundary
