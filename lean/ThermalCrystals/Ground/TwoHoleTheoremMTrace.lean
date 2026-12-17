import ThermalCrystals.Ground.TheoremJSecondTraceCore
import ThermalCrystals.Ground.TwoHoleMixedPointValue

/-! # Theorem M: the fixed product-ball trace and its exterior-form lift

A deeper mask supplies a continuous version of the field averaged by the
frozen trace. A bounded spectator operator can then be passed to the trace,
provided it absorbs the mask in the average. The second lemma uses the same
argument to lift the trace to the exterior-form carrier at every receiver
point, rather than only almost everywhere.
-/

noncomputable section

open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "K" => ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)

/-- Read the exact product-ball trace behind any spectator operator absorbing
the outer trace mask. Both jet bases need only agree on the same open chart. -/
theorem twoHoleSecondTrace_map_of_inner_jets (E : GroundCell M l hl)
    (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ : ℝ) {δ δ' : ℝ}
    (hδ' : 0 < δ') (hδδ' : 2 * δ' ≤ δ) (d : ℕ) (a : Fin (2 * d + 1))
    (T : K →L[ℂ] K) (hT : ∀ v, T (E.twoHolePhysicalSmoothMask c R δ v) = T v)
    {p q p' q' : ℕ} (hp : 2 * d + 3 < 2 * p) (hq : 3 < 2 * q)
    (hp' : 2 * d + 3 < 2 * p') (hq' : 3 < 2 * q')
    {J J' : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K}
    (hJ : IsMixedSobolevJet p q J) (hJ' : IsMixedSobolevJet p' q' J')
    {r s : ℝ} (hr : 0 < r)
    (hbase : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → J [] [] z =
        E.twoHolePhysicalSmoothMask c R δ' (E.twoHoleLiftedMode hN c R Z ζ d a z))
    (hbase' : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → J' [] [] z =
        T (E.twoHoleLiftedMode hN c R Z ζ d a z))
    {y : Phys} (hy : ‖y‖ < s) :
    T (E.twoHoleSecondTrace hN c R Z ζ δ d a y) =
      Real.exp (-ζ * ‖y‖) • mixedPointValue J' 0 y := by
  let A := E.twoHolePhysicalSmoothMask c R δ
  let U := ball (0 : PartialWaveSpace d) r ×ˢ ball (0 : Phys) s
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hmem : ((0 : PartialWaveSpace d), y) ∈ U :=
    ⟨mem_ball_self hr, mem_ball_zero_iff.2 hy⟩
  obtain ⟨_, _, hD⟩ := mixed_pointValue.{0} (2 * d + 3) 3 p q hp hq
  obtain ⟨hc, hae, -⟩ := hD _ J hJ
  have hV := E.twoHoleSecondTrace_eq_of_continuous hN c R Z ζ δ d a
    (g := fun z => A (mixedPointValue J z.1 z.2)) (A.continuous.comp hc) hr
    (by
      filter_upwards [hbase, hae] with z hz he hx hy
      have hpoint : mixedPointValue J z.1 z.2 = J [] [] z := he
      have hmask : J [] [] z =
          E.twoHolePhysicalSmoothMask c R δ' (E.twoHoleLiftedMode hN c R Z ζ d a z) := hz hx hy
      exact ((congrArg A (hpoint.trans hmask)).trans
        (E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ' hδδ' _)).symm) hy
  have hcmp := mixedPointValue_map_on.{0, 0} hp hq hp' hq' _ _
    ((T.comp A).restrictScalars ℝ) J J' hJ hJ' U hU (by
      rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
      filter_upwards [hbase, hbase'] with z hz hz' hzU
      change T (A (J [] [] z)) = J' [] [] z
      have hm := E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ' hδδ'
        (E.twoHoleLiftedMode hN c R Z ζ d a z)
      exact (congrArg (fun v : K => T (A v)) (hz hzU.1 hzU.2)).trans
        ((congrArg T hm).trans ((hT _).trans (hz' hzU.1 hzU.2).symm))) hmem
  exact (congrArg T hV).trans ((T.map_smul_of_tower _ _).trans
    (congrArg (fun v : K => Real.exp (-ζ * ‖y‖) • v) hcmp))

/-- Read the exterior-form carrier value from the `Q` jet of the broad mask.
The `Q`-valued trace maps to the frozen trace of the second-trace equation and the trace-moment bound at every `y` in the chart. -/
theorem twoHoleSecondTrace_evaluation_of_inner_jets (E : GroundCell M l hl)
    (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ : ℝ) {δ δ' : ℝ}
    (hδ' : 0 < δ') (hδδ' : 2 * δ' ≤ δ) (d : ℕ) (a : Fin (2 * d + 1))
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2} {C_shift : ℝ}
    (Q : E.NormingExteriorForm hN' g (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) ((δ / 2) / (l : ℝ)) C_shift)
    {p q p₀ q₀ pQ qQ : ℕ}
    (hp : 2 * d + 3 < 2 * p) (hq : 3 < 2 * q)
    (hp₀ : 2 * d + 3 < 2 * p₀) (hq₀ : 3 < 2 * q₀)
    (hpQ : 2 * d + 3 < 2 * pQ) (hqQ : 3 < 2 * qQ)
    {J J₀ : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K}
    {JQ : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → Q.Carrier}
    (hJ : IsMixedSobolevJet p q J) (hJ₀ : IsMixedSobolevJet p₀ q₀ J₀)
    (hJQ : IsMixedSobolevJet pQ qQ JQ) {r s : ℝ} (hr : 0 < r)
    (hbase : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → J [] [] z =
        E.twoHolePhysicalSmoothMask c R δ' (E.twoHoleLiftedMode hN c R Z ζ d a z))
    (hbase₀ : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → J₀ [] [] z =
        E.twoHolePhysicalSmoothMask c R (8 * δ) (E.twoHoleLiftedMode hN c R Z ζ d a z))
    (hcompat : (fun z => Q.evaluation (JQ [] [] z)) =ᵐ[volume] J₀ [] [])
    {y : Phys} (hy : ‖y‖ < s) :
    Q.evaluation (Real.exp (-ζ * ‖y‖) • mixedPointValue JQ 0 y) =
      E.twoHolePhysicalSmoothMask c R (8 * δ) (E.twoHoleSecondTrace hN c R Z ζ δ d a y) := by
  have hv := E.twoHoleSecondTrace_eq_of_inner_jets hN c R Z ζ hδ' hδδ' d a
    hp hq hp₀ hq₀ hJ hJ₀ hr hbase hbase₀ hy
  have hpoint := mixedPointValue_map_on.{0, 0} hpQ hqQ hp₀ hq₀ _ _
    (Q.evaluation.restrictScalars ℝ) JQ J₀ hJQ hJ₀ Set.univ isOpen_univ
    (ae_restrict_of_ae hcompat) (Set.mem_univ ((0 : PartialWaveSpace d), y))
  exact (Q.evaluation.map_smul_of_tower _ _).trans
    ((congrArg (fun v : K => Real.exp (-ζ * ‖y‖) • v) hpoint).trans hv.symm)

end ThermalCrystals.Ground.GroundCell
