import ThermalCrystals.Ground.OccupationLimit
import ThermalCrystals.Ground.CoolingExtraction
import ThermalCrystals.FixedTargetCoolingCutoff
import ThermalCrystals.ContinuumTargetSpectralPassage
import ThermalCrystals.ContinuumTargetKinetic
import ThermalCrystals.ContinuumTargetExactEnergy

/-!
# Fixed-target cooling: the limit occupation field and its density

* `thermalOccupation B`: the actual spin-summed Fermi–Dirac occupation of a continuum Bloch
  representation, on every fibre of the reduced zone.
* `thermalOccupation_entry_measurable`, `thermal_density_pairing`, `thermal_trace`,
  `thermal_kinetic`: its Fourier matrix entries are continuous on the zone; its integrated
  trace pairing with a bounded multiplier is the physical density pairing of the target.
* `exists_zone_fourier_cutoff`: a finite set of modes outside which the kinetic symbol exceeds any
  prescribed level on the whole zone.
* `cooling_ground_limit`: for the fixed positive H² target, from the β-uniform cooling bound,
  one cooling subsequence gives the weak L² limit potential with its cubic residual, and a
  limit Fourier matrix field that is cap-two positive semidefinite almost everywhere, has
  integrated trace at most the filling and bounded kinetic energy, and reproduces every
  bounded density test of the target up to the Fourier compression error.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground

local instance coolOccOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance coolOccOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

local notation "Z" => Fin 3 → ℤ
local notation "Kz" => Fin 3 → ℝ

/-- The empty occupation on a given orthonormal family. -/
def vacuumOccupation {L : Lattice} {v : Cell → ℝ} {κ : Kz} (E : Eigenbasis L v κ) :
    DensityMatrix where
  φ := E.φ
  n := fun _ => 0
  memL2 := E.memL2
  orthonormal := E.orthonormal
  occ_nonneg := fun _ => le_rfl
  occ_le_two := fun _ => by norm_num
  trace_summable := summable_zero

open Classical in
/-- The actual Fermi–Dirac occupation of a continuum Bloch representation on each fibre of
the reduced zone (and the empty occupation outside the zone). -/
def thermalOccupation {L : Lattice} {β : ℝ} {v d : Cell → ℝ} (B : BlochFDRep L β 0 v d)
    (hβ : 0 < β) (hv : MemLp v 2 μcell) (κ : Kz) : DensityMatrix :=
  if h : κ ∈ BZ then
    Passage.fdMatrix β 0 (B.E κ) (ContinuumTarget.finite_fibre_kinetic hβ hv h (B.E κ)).choose
  else vacuumOccupation (B.E κ)

variable {L : Lattice} {β : ℝ} {v d : Cell → ℝ} (B : BlochFDRep L β 0 v d)
  (hβ : 0 < β) (hv : MemLp v 2 μcell)

theorem thermalOccupation_of_mem {κ : Kz} (h : κ ∈ BZ) :
    thermalOccupation B hβ hv κ = Passage.fdMatrix β 0 (B.E κ)
      (ContinuumTarget.finite_fibre_kinetic hβ hv h (B.E κ)).choose := by
  simp [thermalOccupation, h]

theorem thermalOccupation_finiteKinetic {κ : Kz} (h : κ ∈ BZ) :
    (thermalOccupation B hβ hv κ).FiniteKinetic L κ := by
  rw [thermalOccupation_of_mem B hβ hv h]
  exact (ContinuumTarget.finite_fibre_kinetic hβ hv h (B.E κ)).choose_spec

theorem thermalOccupation_kinetic {κ : Kz} (h : κ ∈ BZ) :
    ((thermalOccupation B hβ hv κ).kineticENN L κ).toReal = ContinuumTarget.kineticTrace β 0 (B.E κ) := by
  rw [thermalOccupation_of_mem B hβ hv h]
  rfl

/-- The Fourier matrix entries of the thermal occupation are continuous on the zone. -/
theorem thermalOccupation_entry_measurable (a b : Z) :
    AEStronglyMeasurable (fun κ => fourierEntry (thermalOccupation B hβ hv κ) a b) zoneMeasure := by
  let sum : ∀ k : BZ, Summable fun i => fd β 0 ((B.E k.val).ε i) := fun k =>
    (ContinuumTarget.finite_fibre_kinetic hβ hv k.2 (B.E k.val)).choose
  have hc := ContinuumTarget.continuous_fibre_fd hβ hv (fun k : BZ => B.E k.val) sum
  have hon : ContinuousOn (fun κ => fourierEntry (thermalOccupation B hβ hv κ) a b) BZ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (fun k : BZ => fourierEntry (thermalOccupation B hβ hv k.val) a b) =
        fun k : BZ => inner ℂ (fourierVector a)
          ((Passage.fdMatrix β 0 (B.E k.val) (sum k)).operator (fourierVector b)) := by
      funext k
      rw [fourierEntry, thermalOccupation_of_mem B hβ hv k.2]
    show Continuous (fun k : BZ => fourierEntry (thermalOccupation B hβ hv k.val) a b)
    rw [he]
    exact continuous_const.inner (hc.clm_apply continuous_const)
  exact hon.aestronglyMeasurable measurableSet_BZ

/-- The integrated trace pairing of the thermal occupation with a bounded multiplier is the
physical density pairing of the represented target. -/
theorem thermal_density_pairing (f : Lp ℂ ∞ μcell) :
    Integrable (fun κ => (thermalOccupation B hβ hv κ).traceFunctional
      (DensityMatrix.multiplication f)) zoneMeasure ∧
    ∫ κ, (thermalOccupation B hβ hv κ).traceFunctional (DensityMatrix.multiplication f)
      ∂zoneMeasure = (L.vol : ℂ) * ∫ x, f x * (d x : ℂ) ∂μcell := by
  let ρ : Kz × Cell → ℝ := fun p => fibreDensity β 0 (B.E p.1) p.2
  let D : Kz × Cell → ℂ := fun p => f p.2 * (ρ p : ℂ)
  have hD : Integrable D (zoneMeasure.prod μcell) := by
    apply B.integrable.ofReal.bdd_mul
    · exact (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    · exact Measure.quasiMeasurePreserving_snd.ae (DensityMatrix.bounded_function_ae_norm f)
  have heq : (fun κ => (thermalOccupation B hβ hv κ).traceFunctional
      (DensityMatrix.multiplication f)) =ᵐ[zoneMeasure] fun κ => ∫ x, D (κ, x) ∂μcell := by
    filter_upwards [ae_restrict_mem measurableSet_BZ] with κ hκ
    rw [thermalOccupation_of_mem B hβ hv hκ, DensityMatrix.traceFunctional_multiplication]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [D, ρ, Passage.fdMatrix_density]
  refine ⟨hD.integral_prod_left.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_integral_swap hD]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [B.density] with x hx
  simp only [D, ρ]
  rw [integral_const_mul, integral_complex_ofReal]
  change f x * ((∫ κ in BZ, fibreDensity β 0 (B.E κ) x : ℝ) : ℂ) = _
  rw [← hx]
  push_cast
  ring

/-- The integrated trace of the thermal occupation is the physical mass of the target. -/
theorem thermal_trace :
    Integrable (fun κ => (thermalOccupation B hβ hv κ).trace) zoneMeasure ∧
    ∫ κ, (thermalOccupation B hβ hv κ).trace ∂zoneMeasure = L.vol * ∫ x, d x ∂μcell := by
  let h : MemLp (fun _ : Cell => (1 : ℂ)) ∞ μcell := memLp_const 1
  let f := h.toLp (fun _ => (1 : ℂ))
  have hf : (f : Cell → ℂ) =ᵐ[μcell] fun _ => 1 := h.coeFn_toLp
  have hM : DensityMatrix.multiplication f = ContinuousLinearMap.id ℂ (Lp ℂ 2 μcell) := by
    ext u : 1
    apply Lp.ext
    filter_upwards [DensityMatrix.multiplication_coe f u, hf] with x hx hx'
    simpa only [ContinuousLinearMap.id_apply, hx', one_mul] using hx
  obtain ⟨hi, he⟩ := thermal_density_pairing B hβ hv f
  simp only [hM, DensityMatrix.traceFunctional_id] at hi he
  refine ⟨hi.re.congr (.of_forall fun κ => by simp), ?_⟩
  have h1 : ∫ x, f x * (d x : ℂ) ∂μcell = ∫ x, (d x : ℂ) ∂μcell :=
    integral_congr_ae (hf.mono fun x hx => by simp [hx])
  rw [h1, integral_complex_ofReal, integral_complex_ofReal] at he
  exact_mod_cast he

/-- For every level there is a finite set of Fourier modes outside which the kinetic symbol
exceeds the level on the whole reduced zone. -/
theorem exists_zone_fourier_cutoff (L : Lattice) (k₀ : ℝ) :
    ∃ S : Finset Z, ∀ κ ∈ BZ, ∀ a ∉ S, k₀ ≤ L.kin κ a := by
  set c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  obtain ⟨R, hR⟩ := exists_nat_ge (|k₀| / c + 6)
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R, fun κ hκ a ha => ?_⟩
  rw [Fintype.mem_piFinset] at ha
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  rw [Finset.mem_Icc] at hi
  have hai : (R : ℤ) + 1 ≤ |a i| := by
    by_contra h
    push Not at h
    apply hi
    constructor <;> [linarith [neg_abs_le (a i)]; linarith [le_abs_self (a i)]]
  have hai' : (R : ℝ) + 1 ≤ |((a i : ℤ) : ℝ)| := by exact_mod_cast hai
  have hsq : (R : ℝ) + 1 ≤ ((a i : ℤ) : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ((a i : ℤ) : ℝ), (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hsum : ((a i : ℤ) : ℝ) ^ 2 ≤ ∑ j : Fin 3, ((a j : ℤ) : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j => ((a j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hk := kin_ge_of_mem_BZ L hκ a
  have h1 : |k₀| + 6 * c ≤ c * (R + 1) := by
    have := (div_le_iff₀ hc).mp (by linarith : |k₀| / c ≤ (R : ℝ) - 6)
    nlinarith
  have h2 : c * ((R : ℝ) + 1) ≤ c * ∑ j : Fin 3, ((a j : ℤ) : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (hsq.trans hsum) hc.le
  linarith [le_abs_self k₀]

/-- Fixed-target cooling to a limit potential and a limit occupation field. From the
β-uniform cooling bound, one cooling subsequence of exact thermal representations of the
fixed positive H² target gives: a weak L² limit potential `w` with the cubic residual of the
same potential; a weak `L²(zone)` limit `Γ` of the Fourier matrices of the thermal
occupations, which is cap-two positive semidefinite on almost every fibre, has integrated
trace at most `A.vol * ∫ n` and integrated kinetic energy at most `T`; and `Γ` reproduces
every bounded density test of `n` up to the Fourier compression error. -/
theorem cooling_ground_limit (A : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g)
    (hg : MemLp g 2 μcell) (bound : FixedTargetCoolingBound A n g) :
    ∃ (β : ℕ → ℝ) (hβ : ∀ j, 0 < β j) (u : ℕ → Lp ℝ 2 μcell)
      (B : ∀ j, BlochFDRep A (β j) 0 (u j) n) (w : Cell → ℝ) (W T : ℝ) (Γ : FourierField),
      Tendsto β atTop atTop ∧
      (∀ j, eLpNorm (u j : Cell → ℝ) 2 μcell ≤ ENNReal.ofReal W) ∧
      MemLp w 2 μcell ∧ eLpNorm w 2 μcell ≤ ENNReal.ofReal W ∧
      MemLp (fun x => w x - g x / (4 * n x)) 3 μcell ∧
      (∀ f : Cell → ℝ, MemLp f 2 μcell →
        Tendsto (fun j => ∫ x, u j x * f x ∂μcell) atTop (𝓝 (∫ x, w x * f x ∂μcell))) ∧
      (∀ a b, MemLp (Γ a b) 2 zoneMeasure) ∧
      (∀ a b (ψ : Kz → ℂ), MemLp ψ 2 zoneMeasure →
        Tendsto (fun j => ∫ κ, fourierEntry (thermalOccupation (B j) (hβ j) (Lp.memLp (u j)) κ)
          a b * ψ κ ∂zoneMeasure) atTop (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure))) ∧
      (∀ᵐ κ ∂zoneMeasure, ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn (fun a b => Γ a b κ) S c) ∧
      (∀ S : Finset Z, ∫ κ, ∑ a ∈ S, (Γ a a κ).re ∂zoneMeasure ≤ A.vol * ∫ x, n x ∂μcell) ∧
      (∀ S : Finset Z, ∫ κ, ∑ a ∈ S, A.kin κ a * (Γ a a κ).re ∂zoneMeasure ≤ T) ∧
      ∀ (f : Lp ℂ ∞ μcell) (S : Finset Z) {k₀ : ℝ}, 0 < k₀ →
        (∀ κ ∈ BZ, ∀ a ∉ S, k₀ ≤ A.kin κ a) → ∀ {t : ℝ}, 0 < t →
        ‖(A.vol : ℂ) * (∫ x, f x * (n x : ℂ) ∂μcell) -
          ∫ κ, ∑ a ∈ S, ∑ b ∈ S, inner ℂ (fourierVector a)
            (DensityMatrix.multiplication f (fourierVector b)) * Γ b a κ ∂zoneMeasure‖ ≤
        ‖f‖ * (t * (A.vol * ∫ x, n x ∂μcell) + T / (k₀ * t)) := by
  obtain ⟨β, v, B, w, W, hβ, ⟨b, hb, hbβ⟩, hcold, hW, hw, hwW, hwr, hweak⟩ :=
    cooling_potential_limit A hn hm floor lap hg bound
  -- the β-uniform kinetic budget
  obtain ⟨x₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hn.continuousOn
  have box (x : Cell) : m ≤ n x ∧ n x ≤ n x₀ := ⟨floor x, hmax (mem_univ x)⟩
  have hK : eLpNorm g 2 μcell ≤ ENNReal.ofReal (eLpNorm g 2 μcell).toReal := by
    rw [ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
  obtain ⟨T, -, budget⟩ := ContinuumTarget.exact_target_energy_budget A
    (M := n x₀) (K := (eLpNorm g 2 μcell).toReal) hb hm
  -- the occupation fields and their limit
  let γ : ℕ → Kz → DensityMatrix := fun j => thermalOccupation (B j) (hβ j) (Lp.memLp (v j))
  have hmeas (j : ℕ) (a b : Z) :=
    thermalOccupation_entry_measurable (B j) (hβ j) (Lp.memLp (v j)) a b
  obtain ⟨ψ, hψ, Γ, hΓ, weak⟩ := occupation_field_limit γ hmeas
  let γ' : ℕ → Kz → DensityMatrix := fun j => γ (ψ j)
  have hmeas' (j : ℕ) (a b : Z) := hmeas (ψ j) a b
  have htr (j : ℕ) : Integrable (fun κ => (γ' j κ).trace) zoneMeasure ∧
      ∫ κ, (γ' j κ).trace ∂zoneMeasure ≤ A.vol * ∫ x, n x ∂μcell :=
    ⟨(thermal_trace (B (ψ j)) _ _).1, (thermal_trace (B (ψ j)) _ _).2.le⟩
  have hfin (j : ℕ) : ∀ᵐ κ ∂zoneMeasure, (γ' j κ).FiniteKinetic A κ :=
    (ae_restrict_mem measurableSet_BZ).mono fun κ hκ =>
      thermalOccupation_finiteKinetic (B (ψ j)) _ _ hκ
  have hkin (j : ℕ) : Integrable (fun κ => ((γ' j κ).kineticENN A κ).toReal) zoneMeasure ∧
      ∫ κ, ((γ' j κ).kineticENN A κ).toReal ∂zoneMeasure ≤ T := by
    obtain ⟨hi, hle, -⟩ := budget (hbβ (ψ j)) (Lp.memLp (v (ψ j))) lap box hK (B (ψ j))
    have heq : (fun κ => ((γ' j κ).kineticENN A κ).toReal) =ᵐ[zoneMeasure]
        fun κ => ContinuumTarget.kineticTrace (β (ψ j)) 0 ((B (ψ j)).E κ) :=
      (ae_restrict_mem measurableSet_BZ).mono fun κ hκ =>
        thermalOccupation_kinetic (B (ψ j)) _ _ hκ
    exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans_le hle⟩
  refine ⟨fun j => β (ψ j), fun j => hβ (ψ j), fun j => v (ψ j), fun j => B (ψ j), w, W, T, Γ,
    hcold.comp hψ.tendsto_atTop, fun j => hW (ψ j), hw, hwW, hwr,
    fun f hf => (hweak f hf).comp hψ.tendsto_atTop, hΓ, weak,
    occupation_limit_psd γ' hmeas' hΓ weak,
    occupation_limit_trace γ' hmeas' hΓ weak htr,
    occupation_limit_kinetic A γ' hmeas' hΓ weak hfin hkin,
    fun f S k₀ hk₀ hS t ht => ?_⟩
  exact occupation_limit_density A γ' hmeas' hΓ weak htr hfin hkin f
    (fun j => thermal_density_pairing (B (ψ j)) _ _ f) S hk₀
    ((ae_restrict_mem measurableSet_BZ).mono fun κ hκ => hS κ hκ) ht

end ThermalCrystals.Ground
