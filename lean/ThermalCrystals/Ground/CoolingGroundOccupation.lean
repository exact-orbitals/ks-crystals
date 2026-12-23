module

public import ThermalCrystals.Ground.CoolingLimit

/-!
# A ground occupation from a field of density matrices

`groundOccupation_of_limit`: let `γ(κ)` be a measurable field of density matrices with a common
bound for `Tr (Sκ γ(κ) Sκ)` and with density `n`. If density matrices `D(κ)` with the same
operators have measurable orbitals and occupations and obey the filling rule at level zero for an
eigenbasis of the potential `w`, then they form a `GroundOccupation` of `w` with density `n`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

private theorem complex_pairing {f : Cell → ℂ} {r : Cell → ℝ}
    (h : Integrable (fun x => f x * (r x : ℂ)) μcell) : ∫ x, f x * (r x : ℂ) ∂μcell =
      ((∫ x, (f x).re * r x ∂μcell : ℝ) : ℂ) + ((∫ x, (f x).im * r x ∂μcell : ℝ) : ℂ) *
        Complex.I := by
  simpa using (integral_re_add_im h).symm

private theorem integral_complex {X : Type*} [MeasurableSpace X] {ν : Measure X} {r i : X → ℝ}
    (hr : Integrable r ν) (hi : Integrable i ν) {F : X → ℂ}
    (h : ∀ x, F x = (r x : ℂ) + (i x : ℂ) * Complex.I) :
    ∫ x, F x ∂ν = ((∫ x, r x ∂ν : ℝ) : ℂ) + ((∫ x, i x ∂ν : ℝ) : ℂ) * Complex.I := by
  have h1 : Integrable (fun x => (r x : ℂ)) ν := hr.ofReal
  have h2 : Integrable (fun x => (i x : ℂ) * Complex.I) ν := hi.ofReal.mul_const _
  rw [funext h, integral_add h1 h2, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]

/-- Pairings with real functions in `L²` determine the density of a ground occupation. -/
theorem density_eq_of_pairing {L : Lattice} {v : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)
    {n : Cell → ℝ} (hn : MemLp n 2 μcell) (h : ∀ u : Cell → ℝ, MemLp u 2 μcell →
      Integrable (fun κ => ∫ x, u x * (G.matrix κ).density x ∂μcell) zoneMeasure ∧
      ∫ κ, (∫ x, u x * (G.matrix κ).density x ∂μcell) ∂zoneMeasure =
        L.vol * ∫ x, u x * n x ∂μcell) :
    G.density =ᵐ[μcell] n := by
  have hvol := vol_pos L
  have hd := G.density_unique ((hn.integrable one_le_two).smul_measure ENNReal.ofReal_ne_top)
    fun f => ?_
  · rwa [cellMeasure, Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hvol).ne'] at hd
  have hf : MemLp f 2 μcell := (Lp.memLp f).mono_exponent le_top
  obtain ⟨r1, r2⟩ := h (fun x => (f x).re) hf.re
  obtain ⟨i1, i2⟩ := h (fun x => (f x).im) hf.im
  have hκ (κ : K) : 2 * G.pair κ (DensityMatrix.multiplication f) =
      ((∫ x, (f x).re * (G.matrix κ).density x ∂μcell : ℝ) : ℂ) +
        ((∫ x, (f x).im * (G.matrix κ).density x ∂μcell : ℝ) : ℂ) * Complex.I := by
    rw [← complex_pairing (r := (G.matrix κ).density)
      ((G.matrix κ).density_integrable.ofReal.bdd_mul (Lp.aestronglyMeasurable f)
      (DensityMatrix.bounded_function_ae_norm f)), ← DensityMatrix.traceFunctional_multiplication,
      GroundOccupation.pair]
    ring
  have hi : Integrable (fun x => f x * (n x : ℂ)) μcell := hf.integrable_mul hn.ofReal
  have hl : 2 * ∫ κ, G.pair κ (DensityMatrix.multiplication f) ∂zoneMeasure =
      ((L.vol * ∫ x, (f x).re * n x ∂μcell : ℝ) : ℂ) +
        ((L.vol * ∫ x, (f x).im * n x ∂μcell : ℝ) : ℂ) * Complex.I := by
    rw [← integral_const_mul, integral_complex r1 i1 hκ, r2, i2]
  rw [hl, cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal hvol.le, complex_pairing hi,
    Complex.real_smul]
  push_cast
  ring

/-- Let `γ κ` be a measurable field of density matrices with a common bound for `Tr (Sκ γ(κ) Sκ)`
and with density `n`. If density matrices `D κ` with the same operators have measurable orbitals
and occupations and obey the filling rule at level zero, then they form a `GroundOccupation` of
`w` with density `n`. -/
theorem groundOccupation_of_limit (A : Lattice) {n w : Cell → ℝ} (hn : MemLp n 2 μcell)
    (hpos : 0 < ∫ x, n x ∂μcell) {γ D : K → DensityMatrix}
    (hγ : ∀ a b, AEStronglyMeasurable (occupationField γ a b) zoneMeasure) {C : ℝ}
    (hC : ∀ᵐ κ ∂zoneMeasure, Summable (fun a => symbol A κ a ^ 2 * (γ κ).modeOccupation a) ∧
      (∑' a, symbol A κ a ^ 2 * (γ κ).modeOccupation a) ≤ C)
    (hdens : ∀ u : Cell → ℝ, MemLp u 2 μcell →
      ∫ κ, (∫ x, u x * (γ κ).density x ∂μcell) ∂zoneMeasure = A.vol * ∫ x, u x * n x ∂μcell)
    (hop : ∀ᵐ κ ∂zoneMeasure, (D κ).operator = (γ κ).operator)
    (hspec : ∀ᵐ κ ∂zoneMeasure, ∃ E : Eigenbasis A w κ, (D κ).φ = E.φ ∧
      ∀ i, (E.ε i < 0 → (D κ).n i = 2) ∧ (0 < E.ε i → (D κ).n i = 0))
    (mo : ∀ i, AEStronglyMeasurable (fun κ => (D κ).n i) zoneMeasure)
    (mv : ∀ i, AEStronglyMeasurable (fun κ => (D κ).vector i) zoneMeasure)
    (md : AEStronglyMeasurable (fun p : K × Cell => (D p.1).density p.2)
      (zoneMeasure.prod μcell)) :
    ∃ G : GroundOccupation A w 0 (A.vol * ∫ x, n x ∂μcell), G.density =ᵐ[μcell] n := by
  have hentry : ∀ᵐ κ ∂zoneMeasure, ∀ a b, fourierEntry (γ κ) a b = fourierEntry (D κ) a b :=
    hop.mono fun κ h a b => by rw [fourierEntry, fourierEntry, h]
  have hDm (a b : Z) : AEStronglyMeasurable (occupationField D a b) zoneMeasure :=
    (hγ a b).congr (hentry.mono fun κ h => h a b)
  have hDC : ∀ᵐ κ ∂zoneMeasure, Summable (fun a => symbol A κ a ^ 2 * (D κ).modeOccupation a) ∧
      (∑' a, symbol A κ a ^ 2 * (D κ).modeOccupation a) ≤ C := by
    filter_upwards [hC, hentry] with κ h he
    simpa only [← fourierEntry_diag, he] using h
  have hD {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
      ∫ κ, (∫ x, u x * (D κ).density x ∂μcell) ∂zoneMeasure = A.vol * ∫ x, u x * n x ∂μcell := by
    rw [← hdens u hu]
    refine integral_congr_ae ?_
    filter_upwards [hC, hDC, hentry, zone_ae_mem_BZ] with κ h1 h2 he hκ
    have h := hasSum_potential (γ κ) h1.1 hκ hu
    simp only [he] at h
    exact Complex.ofReal_injective ((hasSum_potential (D κ) h2.1 hκ hu).unique h)
  have one : MemLp (fun _ : Cell => (1 : ℝ)) 2 μcell := memLp_const 1
  have h1 := (integral_potential A hDm hDC one).1
  have h2 := hD one
  simp only [one_mul, DensityMatrix.integral_density] at h1 h2
  let G : GroundOccupation A w 0 (A.vol * ∫ x, n x ∂μcell) :=
    { matrix := D
      measurable_occupation := mo
      measurable_vector := mv
      measurable_diagonal := md
      integrable_trace := h1
      spectral := hspec
      filling_pos := mul_pos (vol_pos A) hpos
      filling := h2 }
  exact ⟨G, density_eq_of_pairing G hn fun u hu =>
    ⟨(integral_potential A hDm hDC hu).1, hD hu⟩⟩

end ThermalCrystals.Ground
