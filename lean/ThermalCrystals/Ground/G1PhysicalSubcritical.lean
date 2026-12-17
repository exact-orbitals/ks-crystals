import ThermalCrystals.Ground.G1PhysicalSubcriticalStatements

/-! # Removing the subcritical Taylor part of the physical two-hole source -/

noncomputable section
open MeasureTheory Metric Set
open scoped Topology

namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "K" => ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)

/-- A subcritical homogeneous polynomial cannot lift the actual gauged
2B (`twoHole_conormal_tail_2B_statement`) degree band to the output harmonic. The operator is fixed in the
first-tag coordinate; it may include the spectator mask and field weight. -/
private theorem g1_subcritical_gaugedBand (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ)
    {j d : ℕ} (P : Poly3) (hP : P.IsHomogeneous j) (A : K →L[ℂ] K)
    (e : SphIdx) (he : j + d < e.1) (y : Phys) {r : ℝ} (hr : 0 < r) :
    angCoeff e (fun x => peval P x • A (E.g1GaugedBand hN c R ζ d (x, y))) r = 0 := by
  let U : Phys → K := fun x => E.twoHoleChartColumn hN c R (x, y)
  let C := Real.exp (ζ * ‖y‖)
  let a := fun ω : sphere (0 : Phys) 1 =>
    (Yk e ω * peval P (r • (ω : Phys))) • A (partialWave d U (r • (ω : Phys)))
  have hzero : (∫ ω, a ω ∂sphMeasure) = 0 := polynomial_operator_partialWave P hP A U e he hr
  calc
    _ = ∫ ω : sphere (0 : Phys) 1, C • a ω ∂sphMeasure := by
      unfold angCoeff
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        change _ • peval P (r • (ω : Phys)) • A (C • partialWave d U (r • (ω : Phys))) = _
        rw [A.map_smul_of_tower]
        change (Yk e ω) • (peval P (r • (ω : Phys)) •
          (C • A (partialWave d U (r • (ω : Phys))))) = C • a ω
        simp only [a, smul_smul]
        rw [show Yk e ω * (peval P (r • (ω : Phys)) * C) =
          C * (Yk e ω * peval P (r • (ω : Phys))) by ring]
    _ = 0 := by rw [integral_smul, hzero, smul_zero]

private theorem g1_sphere_gaugedBand_continuous (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ)
    (d : ℕ) (y : Phys) {r : ℝ} (hr : 0 < r) :
    Continuous (fun ω : sphere (0 : Phys) 1 => E.g1GaugedBand hN c R ζ d (r • (ω : Phys), y)) := by
  unfold g1GaugedBand
  simp_rw [partialWave_smul_sphere _ _ hr]
  let a (i : Fin (2 * d + 1)) : K :=
    angCoeff ⟨d, i⟩ (fun x => E.twoHoleChartColumn hN c R (x, y)) r
  have hSum : Continuous (fun ω : sphere (0 : Phys) 1 => ∑ i, Yk ⟨d, i⟩ ω • a i) := by
    apply continuous_finsetSum
    intro i _
    have hY : Continuous (fun ω : sphere (0 : Phys) 1 => Yk ⟨d, i⟩ ω) :=
      (continuous_Yk ⟨d, i⟩).comp continuous_subtype_val
    exact hY.smul continuous_const
  exact hSum.const_smul (Real.exp (ζ * ‖y‖))

/-- Remove all subcritical Taylor terms from the coefficient of the actual
weighted G1 source. The supplied sphere decomposition can be a.e.; each
finite Taylor summand is integrable without any arbitrary sphere
representative of the low band. This step neither constructs the scalar
Taylor expansions nor assumes the weak Leibniz step. -/
private theorem g1_weightedSource_angCoeff_eq_remainder {ι : Type*} (f : Finset ι)
    (hN : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (w : TwoHoleWeightW1) (i : ℕ)
    (e : SphIdx) (y : Phys) {r : ℝ} (hr : 0 < r)
    (j d : ι → ℕ) (P : ι → Poly3) (A : ι → K →L[ℂ] K)
    (hP : ∀ f' ∈ f, (P f').IsHomogeneous (j f')) (hsmall : ∀ f' ∈ f, j f' + d f' < e.1)
    (rem : Phys → K)
    (hrm : Integrable (fun ω : sphere (0 : Phys) 1 => Yk e ω • rem (r • (ω : Phys))) sphMeasure) :
    let B := fun x : Phys => E.twoHoleDepthSmoothMask c R δ i
      (E.twoHoleWeightW1Mul η c R Z ζ o w
        (E.twoHoleBMultiplier hN g c R (δ / 2) x y (E.twoHoleGaugedColumn hN c R ζ (x, y))))
    (∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      B (r • (ω : Phys)) = rem (r • (ω : Phys)) +
        ∑ i' ∈ f, peval (P i') (r • (ω : Phys)) •
          A i' (E.g1GaugedBand hN c R ζ (d i') (r • (ω : Phys), y))) →
    angCoeff e B r = angCoeff e rem r := by
  intro B hSplit
  let R₀ : sphere (0 : Phys) 1 → K := fun ω => Yk e ω • rem (r • (ω : Phys))
  let T (α : ι) : sphere (0 : Phys) 1 → K := fun ω => Yk e ω •
    peval (P α) (r • (ω : Phys)) • A α (E.g1GaugedBand hN c R ζ (d α) (r • (ω : Phys), y))
  have hI (α : ι) : Integrable (T α) sphMeasure := by
    let ray : sphere (0 : Phys) 1 → Phys := fun s => r • (s : Phys)
    have hxray : Continuous ray := continuous_subtype_val.const_smul r
    have hY : Continuous (fun s : sphere (0 : Phys) 1 => Yk e s) :=
      (continuous_Yk e).comp continuous_subtype_val
    have hPα : Continuous (fun s => peval (P α) (ray s)) :=
      (continuous_peval (P α)).comp hxray
    have hAα := (A α).continuous.comp (E.g1_sphere_gaugedBand_continuous hN c R ζ (d α) y hr)
    have hc : Continuous (T α) := hY.smul (hPα.smul hAα)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz (α : ι) (ha : α ∈ f) : ∫ ω, T α ω ∂sphMeasure = 0 :=
    E.g1_subcritical_gaugedBand hN c R ζ (P α) (hP α ha) (A α) e (hsmall α ha) y hr
  calc
    _ = ∫ ω, R₀ ω + ∑ α ∈ f, T α ω ∂sphMeasure := by
      unfold angCoeff
      apply integral_congr_ae
      filter_upwards [hSplit] with ω hω
      rw [hω]
      have hs (v : K) (F₀ : ι → K) :
          Yk e ω • (v + ∑ α ∈ f, F₀ α) = Yk e ω • v + ∑ α ∈ f, Yk e ω • F₀ α := by
        rw [smul_add (Yk e ω) v, Finset.smul_sum]
      exact hs _ _
    _ = _ := by
      have hzero : (∑ α ∈ f, ∫ ω, T α ω ∂sphMeasure) = 0 :=
        Finset.sum_eq_zero fun α hα => hz α hα
      rw [integral_add hrm (integrable_finsetSum f fun α _ => hI α)]
      rw [integral_finsetSum f (fun α _ => hI α), hzero, add_zero]
      rfl

/-- The physical angular coefficient is unchanged by removing the subcritical part. -/
theorem g1_weightedSource_angCoeff_eq_remainder_holds :
    E.g1_weightedSource_angCoeff_eq_remainder_statement := by
  intro ι f hN g η c R Z ζ o δ w i e y r hr j d P A hP hsmall rem hrm
  exact E.g1_weightedSource_angCoeff_eq_remainder f hN g η c R Z ζ o δ w i
    e y hr j d P A hP hsmall rem hrm

end ThermalCrystals.Ground.GroundCell
