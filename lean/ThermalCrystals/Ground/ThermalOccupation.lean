module

public import ThermalCrystals.FermiDirac
public import ThermalCrystals.PrescribedDensityKinetic
public import ThermalCrystals.PrescribedDensitySpectralMomentEstimate
public import ThermalCrystals.PrescribedDensitySpectralOrbitals
public import ThermalCrystals.PrescribedDensityFibreContinuity
public import ThermalCrystals.Ground.FourierEnergy
public import ThermalCrystals.DensityMatrixEntropy

/-!
# Thermal occupations

`thermalOccupation B κ` is the Fermi–Dirac occupation `f_β(h_v(κ))` of a Bloch representation.

* `thermal_moment`: `Tr (Sκ f_β(h_v(κ)) Sκ)` with `Sκ = 1 - ½ D²` is bounded uniformly in the
  fibre, in `β ≥ 1` and in an `L²` ball of potentials.
* `thermal_potential`: the potential energy of a Bloch representation is the pairing of the
  potential with the represented density.
* `thermal_energy_le`: the energy of the thermal occupation exceeds the energy of any density
  matrix that takes only the occupations zero and two by at most `C / β`.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open Uniqueness PrescribedDensity ForwardRegularity

local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

private theorem fd_le_two_mul {β ε : ℝ} (hβ : 1 ≤ β) : fd β 0 ε ≤ 2 * fd 1 0 ε := by
  rcases le_total ε 0 with h | h
  · linarith [fd_ge_one_of_nonpos one_pos h, (fd_lt_two β 0 ε).le]
  · have h1 : fd β 0 ε ≤ fd 1 0 ε := by
      unfold fd
      gcongr
    linarith [(fd_pos 1 0 ε).le]

private theorem hasSum_swap {α β : Type*} {f : α × β → ℝ} {g : α → ℝ} {h : β → ℝ}
    (h0 : ∀ p, 0 ≤ f p) (h1 : ∀ i, HasSum (fun a => f (i, a)) (g i))
    (h2 : ∀ a, HasSum (fun i => f (i, a)) (h a)) (hg : Summable g) : HasSum h (∑' i, g i) := by
  have hf : Summable f := (summable_prod_of_nonneg h0).mpr
    ⟨fun i => (h1 i).summable, hg.congr fun i => (h1 i).tsum_eq.symm⟩
  have h3 : HasSum f (∑' i, g i) := (hf.hasSum.prod_fiberwise h1).tsum_eq ▸ hf.hasSum
  exact ((Equiv.prodComm _ _).hasSum_iff.mpr h3).prod_fiberwise h2

/-- Graph bounds of the orbitals bound the trace of `Sκ γ Sκ`. -/
private theorem moment_of_graph {L : Lattice} {κ : K} (γ : DensityMatrix) {g : ℕ → ℝ}
    (hg : ∀ i, HasSum (fun a => symbol L κ a ^ 2 * ‖coeff (γ.φ i) a‖ ^ 2) (g i))
    (hs : Summable fun i => γ.n i * g i) :
    HasSum (fun a => symbol L κ a ^ 2 * γ.modeOccupation a) (∑' i, γ.n i * g i) := by
  let f : ℕ × Z → ℝ := fun p => γ.n p.1 * (symbol L κ p.2 ^ 2 * ‖coeff (γ.φ p.1) p.2‖ ^ 2)
  have h0 (p : ℕ × Z) : 0 ≤ f p :=
    mul_nonneg (γ.occ_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h1 (i : ℕ) : HasSum (fun a => f (i, a)) (γ.n i * g i) := (hg i).mul_left (γ.n i)
  refine hasSum_swap h0 h1 (fun a => ?_) hs
  rw [γ.modeOccupation_eq]
  exact ((γ.mode_summable a).hasSum.mul_left (symbol L κ a ^ 2)).congr_fun fun i => by ring

/-- The second moments of the Fermi–Dirac occupation, in the energy and in the kinetic energy, are
bounded uniformly in the quasi-momentum, in `β ≥ 1` and in the potentials with a bounded `L²`
norm. -/
theorem thermal_moment (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ C : ℝ, ∀ {β : ℝ}, 1 ≤ β → ∀ {v : Cell → ℝ}, MemLp v 2 μcell → lpNorm v 2 μcell ≤ W →
      ∀ κ ∈ BZ, ∀ (E : Eigenbasis L v κ) (hs : Summable fun i => fd β 0 (E.ε i)),
        (∑' i, fd β 0 (E.ε i) * (1 + |E.ε i|) ^ 2) ≤ C ∧
        Summable (fun a => symbol L κ a ^ 2 * (SpectralLimit.fdMatrix β 0 E hs).modeOccupation a) ∧
        (∑' a, symbol L κ a ^ 2 * (SpectralLimit.fdMatrix β 0 E hs).modeOccupation a) ≤ C := by
  obtain ⟨B, hB, graph⟩ := eigenbasis_graph_ball L hW
  obtain ⟨M, hM⟩ := fd_polynomial_moment_ball L one_pos 0 hW 2
  refine ⟨max (2 * M) (B ^ 2 * (2 * M)), fun {β} hβ {v} hv hvW κ hκ E hs => ?_⟩
  have hβ0 := one_pos.trans_le hβ
  have s1 := fd_polynomial_moment one_pos 0 hv hκ E 2
  have sβ := fd_polynomial_moment hβ0 0 hv hκ E 2
  have hle : (∑' i, fd β 0 (E.ε i) * (1 + |E.ε i|) ^ 2) ≤ 2 * M := by
    refine (sβ.tsum_le_tsum (fun i => ?_) (s1.mul_left 2)).trans ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (fd_le_two_mul hβ) (by positivity)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hM v hv hvW ⟨κ, hκ⟩ E) two_pos.le
  choose z hz hzb using graph hv hvW ⟨κ, hκ⟩ E
  let γ := SpectralLimit.fdMatrix β 0 E hs
  have hg (i : ℕ) : HasSum (fun a => symbol L κ a ^ 2 * ‖coeff (γ.φ i) a‖ ^ 2) (‖z i‖ ^ 2) := by
    refine (hasSum_fourier_norm_sq (z i)).congr_fun fun a => ?_
    have h : inner ℂ (fourierVector a) (z i) = symbol L κ a * coeff (E.φ i) a :=
      (fourierBasis.repr_apply_apply _ _).symm.trans
        ((coeff_coeFn_eq_repr (z i) a).symm.trans (hz i a))
    rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  have hb (i : ℕ) : γ.n i * ‖z i‖ ^ 2 ≤ B ^ 2 * (fd β 0 (E.ε i) * (1 + |E.ε i|) ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hzb i) 2)
      (γ.occ_nonneg i)).trans_eq ?_
    change fd β 0 (E.ε i) * _ = _
    ring
  have hsum : Summable fun i => γ.n i * ‖z i‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) hb
      (sβ.mul_left _)
  have h := moment_of_graph γ hg hsum
  refine ⟨hle.trans (le_max_left _ _), h.summable, ?_⟩
  rw [h.tsum_eq]
  refine (hsum.tsum_le_tsum hb (sβ.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans (le_max_right _ _)

/-- The energy of a thermal occupation in its own potential. -/
theorem thermal_grandEnergy {L : Lattice} {β : ℝ} {v : Cell → ℝ} (hβ : 0 < β)
    (hv : MemLp v 2 μcell) {κ : K} (hκ : κ ∈ BZ) (E : Eigenbasis L v κ)
    (hs : Summable fun i => fd β 0 (E.ε i)) :
    HasSum (fun i => fd β 0 (E.ε i) * E.ε i) ((SpectralLimit.fdMatrix β 0 E hs).grandEnergy L v κ 0) := by
  have hK : (SpectralLimit.fdMatrix β 0 E hs).FiniteKinetic L κ :=
    (finite_fibre_kinetic (μ := 0) hβ hv hκ E).choose_spec
  convert (SpectralLimit.fdMatrix β 0 E hs).hasSum_form (zoneFormBound_of_memLp_two L hv) hκ hK using 1
  · funext i
    change _ = fd β 0 (E.ε i) * (form L v κ (E.φ i) (E.φ i)).re
    rw [(E.eigen i).2 _ (E.eigen i).1, E.orthonormal i i, ite_eq_left rfl, mul_one,
      Complex.ofReal_re]
  · simp [DensityMatrix.grandEnergy]

/-- **Thermal comparison.** The entropy is bounded uniformly in the fibre, in `β ≥ 1` and in an
`L²` ball of potentials, and it vanishes for the occupations zero and two. So the variational
principle for the thermal occupation compares the energies with an error `C / β`. -/
theorem thermal_energy_le (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ C : ℝ, ∀ {β : ℝ}, 1 ≤ β → ∀ {v : Cell → ℝ}, MemLp v 2 μcell → lpNorm v 2 μcell ≤ W →
      ∀ κ ∈ BZ, ∀ (E : Eigenbasis L v κ) (hs : Summable fun i => fd β 0 (E.ε i))
        {w : Cell → ℝ} (F : Eigenbasis L w κ) (σ : DensityMatrix), σ.φ = F.φ →
        (∀ i, σ.n i = 0 ∨ σ.n i = 2) → σ.FiniteKinetic L κ →
        (SpectralLimit.fdMatrix β 0 E hs).grandEnergy L v κ 0 ≤ σ.grandEnergy L v κ 0 + C / β := by
  obtain ⟨C, hC⟩ := thermal_moment L hW
  obtain ⟨D, hD⟩ := OperatorLayerEntropy.entropy_bound L one_pos
  refine ⟨C + D, fun {β} hβ {v} hv hvW κ hκ E hs {w} F σ hσ hn hK => ?_⟩
  have hβ0 := one_pos.trans_le hβ
  have hB := zoneFormBound_of_memLp_two L hv
  set γ := SpectralLimit.fdMatrix β 0 E hs
  obtain ⟨-, hm, hmC⟩ := hC hβ hv hvW κ hκ E hs
  have hKγ : γ.FiniteKinetic L κ := finiteKinetic_of_moment γ hm
  have occ := (GibbsFormBounds.of_memLp_two (L := L) hv).occupation hκ E hβ0 0
  -- the entropy
  have hent : (∑' i, fdEntropy (fd β 0 (E.ε i))) ≤ C + D := by
    have h := hD κ hκ γ hKγ
    have hk : γ.kineticEnergy L κ hKγ ≤ C := by
      refine (hasSum_le (fun a => ?_) (hasSum_kinetic γ hm) hm.hasSum).trans hmC
      have := one_le_symbol L κ a
      exact mul_le_mul_of_nonneg_right
        (by rw [show L.kin κ a = symbol L κ a - 1 by simp [symbol]]; nlinarith)
        (γ.modeOccupation_nonneg a)
    have he : -(γ.entropy (OperatorLayerEntropy.entropy_summable γ L hκ hKγ)) =
        ∑' i, fdEntropy (fd β 0 (E.ε i)) := by
      simp only [DensityMatrix.entropy, DensityMatrix.occupationEntropy, tsum_neg, neg_neg]
      rfl
    rw [he, one_mul] at h
    linarith
  -- the variational principle
  obtain ⟨b, hb⟩ := hB.lower
  have hσn (i : ℕ) : fdEntropy (σ.n i) = 0 := by
    rcases hn i with h | h <;> simp [h, fdEntropy]
  have hE := σ.hasSum_form hB hκ hK
  rw [hσ] at hE
  have h := canonical_gibbs_form_le hv.aestronglyMeasurable E F hβ0 b 0 (hb κ hκ)
    (fun j => hB.formDom (F.eigen j).1.1) σ.n (fun j => ⟨σ.occ_nonneg j, σ.occ_le_two j⟩)
    σ.trace_summable hE.summable (by simpa only [hσn] using summable_zero) occ.2.2.2
  simp only [hσn, tsum_zero, zero_div, zero_mul, sub_zero, hE.tsum_eq] at h
  rw [occ.2.1.tsum_sub (occ.2.2.1.div_const β), tsum_div_const] at h
  have hγ := (thermal_grandEnergy hβ0 hv hκ E hs).tsum_eq
  simp only [mul_comm (fd β 0 _)] at hγ
  rw [hγ] at h
  have := div_le_div_of_nonneg_right hent hβ0.le
  have hs0 : σ.grandEnergy L v κ 0 =
      (σ.kineticENN L κ).toReal + ∫ x, v x * σ.density x ∂μcell := by
    simp [DensityMatrix.grandEnergy]
  linarith

/-- The empty occupation on a given orthonormal family. -/
def vacuumOccupation {L : Lattice} {v : Cell → ℝ} {κ : K} (E : Eigenbasis L v κ) :
    DensityMatrix where
  φ := E.φ
  n := fun _ => 0
  memL2 := E.memL2
  orthonormal := E.orthonormal
  occ_nonneg := fun _ => le_rfl
  occ_le_two := fun _ => by norm_num
  trace_summable := summable_zero

open Classical in
/-- The Fermi–Dirac occupation of a continuum Bloch representation on each fibre of
the reduced zone (and the empty occupation outside the zone). -/
def thermalOccupation {L : Lattice} {β : ℝ} {v d : Cell → ℝ} (B : BlochFDRep L β 0 v d)
    (hβ : 0 < β) (hv : MemLp v 2 μcell) (κ : K) : DensityMatrix :=
  if h : κ ∈ BZ then
    SpectralLimit.fdMatrix β 0 (B.E κ) (PrescribedDensity.finite_fibre_kinetic hβ hv h (B.E κ)).choose
  else vacuumOccupation (B.E κ)

variable {L : Lattice} {β : ℝ} {v d : Cell → ℝ} (B : BlochFDRep L β 0 v d)
  (hβ : 0 < β) (hv : MemLp v 2 μcell)

theorem thermalOccupation_of_mem {κ : K} (h : κ ∈ BZ) :
    thermalOccupation B hβ hv κ = SpectralLimit.fdMatrix β 0 (B.E κ)
      (PrescribedDensity.finite_fibre_kinetic hβ hv h (B.E κ)).choose := by
  simp [thermalOccupation, h]

/-- The Fourier matrix entries of the thermal occupation are continuous on the zone. -/
theorem thermalOccupation_entry_measurable (a b : Z) :
    AEStronglyMeasurable (fun κ => fourierEntry (thermalOccupation B hβ hv κ) a b) zoneMeasure := by
  let sum : ∀ k : BZ, Summable fun i => fd β 0 ((B.E k.val).ε i) := fun k =>
    (PrescribedDensity.finite_fibre_kinetic hβ hv k.2 (B.E k.val)).choose
  have hc := PrescribedDensity.continuous_fibre_fd hβ hv (fun k : BZ => B.E k.val) sum
  have hon : ContinuousOn (fun κ => fourierEntry (thermalOccupation B hβ hv κ) a b) BZ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (fun k : BZ => fourierEntry (thermalOccupation B hβ hv k.val) a b) =
        fun k : BZ => inner ℂ (fourierVector a)
          ((SpectralLimit.fdMatrix β 0 (B.E k.val) (sum k)).operator (fourierVector b)) := by
      funext k
      rw [fourierEntry, thermalOccupation_of_mem B hβ hv k.2]
    show Continuous (fun k : BZ => fourierEntry (thermalOccupation B hβ hv k.val) a b)
    rw [he]
    exact continuous_const.inner (hc.clm_apply continuous_const)
  exact hon.aestronglyMeasurable measurableSet_BZ

/-- The potential energies of the thermal occupations add up to the pairing with the density. -/
theorem thermal_potential {u : Cell → ℝ} (hu : AEStronglyMeasurable u μcell)
    (hi : Integrable (fun x => u x * d x) μcell) :
    Integrable (fun κ => ∫ x, u x * (thermalOccupation B hβ hv κ).density x ∂μcell) zoneMeasure ∧
      ∫ κ, (∫ x, u x * (thermalOccupation B hβ hv κ).density x ∂μcell) ∂zoneMeasure =
        L.vol * ∫ x, u x * d x ∂μcell := by
  let ρ : K × Cell → ℝ := fun p => fibreDensity β 0 (B.E p.1) p.2
  have hρ (p : K × Cell) : 0 ≤ ρ p :=
    tsum_nonneg fun i => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)
  have hB : Integrable ρ (zoneMeasure.prod μcell) := B.integrable
  have hd : ∀ᵐ x ∂μcell, ∫ κ, ρ (κ, x) ∂zoneMeasure = L.vol * d x :=
    B.density.mono fun x hx => hx.symm
  have hP : Integrable (fun p : K × Cell => u p.2 * ρ p) (zoneMeasure.prod μcell) := by
    refine (integrable_prod_iff' ((hu.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul hB.aestronglyMeasurable)).mpr
      ⟨hB.prod_left_ae.mono fun x hx => hx.const_mul (u x), ?_⟩
    refine (hi.norm.const_mul L.vol).congr ?_
    filter_upwards [hd] with x hx
    have h0 : 0 ≤ L.vol * d x := hx ▸ integral_nonneg fun κ => hρ (κ, x)
    have hn (κ : K) : ‖u x * ρ (κ, x)‖ = ‖u x‖ * ρ (κ, x) := by
      rw [norm_mul, Real.norm_of_nonneg (hρ _)]
    refine Eq.trans ?_ (integral_congr_ae (.of_forall fun κ => (hn κ).symm))
    rw [integral_const_mul, hx, norm_mul,
      Real.norm_of_nonneg (nonneg_of_mul_nonneg_right h0 (vol_pos L))]
    ring
  have he : (fun κ => ∫ x, u x * (thermalOccupation B hβ hv κ).density x ∂μcell) =ᵐ[zoneMeasure]
      fun κ => ∫ x, u x * ρ (κ, x) ∂μcell := by
    filter_upwards [zone_ae_mem_BZ] with κ hκ
    simp only [thermalOccupation_of_mem B hβ hv hκ, SpectralLimit.fdMatrix_density, ρ]
  refine ⟨hP.integral_prod_left.congr he.symm, (integral_congr_ae he).trans ?_⟩
  rw [integral_integral_swap hP, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hd] with x hx
  rw [integral_const_mul, hx]
  ring

end ThermalCrystals.Ground
