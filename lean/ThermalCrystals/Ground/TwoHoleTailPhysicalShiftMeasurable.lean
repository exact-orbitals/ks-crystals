import ThermalCrystals.Ground.PhysicalConormalJointJets
import ThermalCrystals.Ground.TwoHoleTailYShiftKernel

/-!
# Measurability of the physical reference pair under y-shifts

The continuous degree-zero spectator operator gives a measurable representative on
the whole transverse space. It agrees with the physical kernel wherever both columns
can be nonzero. In particular, the translated kernel needs no assertion about the
regularity of the physical reference form outside its certified chart.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine.TransverseDomain
open private referenceChartPair_I from ThermalCrystals.Ground.PhysicalConormalJointJets

attribute [local instance] InnerProductSpace.complexToReal

local notation "volY" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C b : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

/-- A joint chart path may leave the certified chart only where one column vanishes. -/
theorem FullSpectatorFields.reference_pair_aestronglyMeasurable
    (G : FullSpectatorFields Q b K) (z : Phys → Phys × Phys) (hz : Continuous z)
    (u v : Lp Q.Carrier 2 volY)
    (cap : ∀ᵐ y ∂volY, ‖z y‖ ≤ b ∨ u y = 0 ∨ v y = 0) :
    AEStronglyMeasurable (fun y => referenceChartPair Q (u y) (v y) (z y)) volY := by
  let op (y : Phys) := G.op 0 Fin.elim0 (z y)
  have hop : Continuous op := (G.continuous 0 Fin.elim0).comp hz
  have eval (w : Lp Q.Carrier 2 volY) :
      AEStronglyMeasurable (fun y => inner ℝ (op y (w y)) (v y)) volY := by
    have h : Continuous (fun p : (Q.Carrier →L[ℝ] Q.Carrier) × Q.Carrier => p.1 p.2) := by fun_prop
    exact (h.comp_aestronglyMeasurable (hop.aestronglyMeasurable.prodMk
      (Lp.stronglyMeasurable w).aestronglyMeasurable)).inner (Lp.stronglyMeasurable v).aestronglyMeasurable
  let w := Complex.I • u
  have em := (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (eval u)).add
    ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (eval w)).mul_const Complex.I)
  have zeroL (p : Phys × Phys) (v' : Q.Carrier) : referenceChartPair Q 0 v' p = 0 := by
    simpa using referenceChartPair_smul_real Q p 0 1 (0 : Q.Carrier) v'
  have zeroR (p : Phys × Phys) (u' : Q.Carrier) : referenceChartPair Q u' 0 p = 0 := by
    simpa using referenceChartPair_smul_real Q p 1 0 u' (0 : Q.Carrier)
  apply em.congr
  filter_upwards [cap, Lp.coeFn_smul Complex.I u] with y hy wy
  change w y = Complex.I • u y at wy
  change ((inner ℝ (op y (u y)) (v y) : ℝ) : ℂ) +
    ((inner ℝ (op y (w y)) (v y) : ℝ) : ℂ) * Complex.I = _
  rcases hy with hy | hy | hy
  · have re := G.patch 0 Fin.elim0 (z y) hy (u y) (v y)
    have im := G.patch 0 Fin.elim0 (z y) hy (w y) (v y)
    change inner ℝ (op y (u y)) (v y) = _ at re
    change inner ℝ (op y (w y)) (v y) = _ at im
    rw [re, im]
    simp only [jointPhysicalJet, iteratedFDeriv_zero_apply, wy, referenceChartPair_I,
      Pi.smul_apply, smul_eq_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg,
      Complex.re_add_im]
  · simp [hy, wy, zeroL]
  · simp [hy, zeroR]

/-- Both full-measure kernel hypotheses of `referenceChartPair_cutShift` follow from
the support of the original columns and the clipped continuous operator. -/
theorem FullSpectatorFields.reference_pair_cutShift_measurable
    (G : FullSpectatorFields Q b K) {Y₀ : Set Phys}
    (cap : ∀ y ∈ Y₀, ‖y‖ ≤ b) {x : Phys} (hx : ‖x‖ ≤ b) (h : Phys)
    (η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ∞ volY) (u v : Lp Q.Carrier 2 volY)
    (hu : ∀ᵐ y ∂volY, y ∉ Y₀ → u y = 0) (hv : ∀ᵐ y ∂volY, y ∉ Y₀ → v y = 0) :
    AEStronglyMeasurable (fun y => referenceChartPair Q (u y) (cutShift _ mη h v y) (x, y)) volY ∧
      AEStronglyMeasurable (fun y => referenceChartPair Q (u y) (cutShift _ mη h v y) (x, y + h)) volY := by
  let w := cutShift _ mη h v
  have zbound (y : Phys) (hy : y ∈ Y₀) : ‖((x, y) : Phys × Phys)‖ ≤ b := by
    simp only [Prod.norm_def, max_le_iff]
    exact ⟨hx, cap y hy⟩
  refine ⟨G.reference_pair_aestronglyMeasurable (fun y => (x, y))
    (continuous_const.prodMk continuous_id) u w ?_,
    G.reference_pair_aestronglyMeasurable (fun y => (x, y + h))
      (continuous_const.prodMk (continuous_id.add continuous_const)) u w ?_⟩
  · filter_upwards [hu] with y hzero
    by_cases hy : y ∈ Y₀
    · exact Or.inl (zbound y hy)
    · exact Or.inr (Or.inl (hzero hy))
  · have tr := measurePreserving_add_right volY h
    have hv' : ∀ᵐ y ∂volY, y + h ∉ Y₀ → v (y + h) = 0 :=
      tr.quasiMeasurePreserving.tendsto_ae.eventually hv
    filter_upwards [hv', cutShift_ae _ mη h v] with y hzero hy'
    by_cases hy : y + h ∈ Y₀
    · exact Or.inl (zbound _ hy)
    · exact Or.inr (Or.inr (by change cutShift _ mη h v y = 0; rw [hy', hzero hy, smul_zero]))

/-- The physical reference-pair shift identity and error estimate, with its
measurability discharged for supported columns. -/
theorem PhysicalSecondTagFields.reference_pair_cutShift
    {a D : ℝ} (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
    (ba : b ≤ a) (hK : 0 ≤ K 1) {Y₀ : Set Phys}
    (cap : ∀ y ∈ Y₀, ‖y‖ ≤ b) {x : Phys} (hx : ‖x‖ ≤ b) (h : Phys)
    (η : Phys → ℝ) {Cη : ℝ} (hη : ∀ y, |η y| ≤ Cη) (mη : MemLp (fun y => (η y : ℂ)) ∞ volY)
    (mη' : MemLp (fun y => (η (y - h) : ℂ)) ∞ volY) (u v : Lp Q.Carrier 2 volY)
    (hu : ∀ᵐ y ∂volY, y ∉ Y₀ → u y = 0) (hv : ∀ᵐ y ∂volY, y ∉ Y₀ → v y = 0) :
    (∫ y, referenceChartPair Q (u y) (cutShift _ mη h v y) (x, y)) =
        (∫ y, referenceChartPair Q (cutShift _ mη' (-h) u y) (v y) (x, y)) +
          ∫ y, (referenceChartPair Q (u y) (cutShift _ mη h v y) (x, y) -
            referenceChartPair Q (u y) (cutShift _ mη h v y) (x, y + h)) ∧
      ‖∫ y, (referenceChartPair Q (u y) (cutShift _ mη h v y) (x, y) -
            referenceChartPair Q (u y) (cutShift _ mη h v y) (x, y + h))‖ ≤
        K 1 * ‖h‖ * Cη * (‖u‖ * ‖v‖) := by
  have m := G.reference_pair_cutShift_measurable cap hx h η mη u v hu hv
  exact referenceChartPair_cutShift F.chart hK (fun y hy => (cap y hy).trans ba) (hx.trans ba) h
    η hη mη mη' u v hu hv m.1 m.2

end ThermalCrystals.Ground.GroundCell
