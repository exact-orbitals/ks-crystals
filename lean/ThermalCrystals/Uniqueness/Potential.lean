import ThermalCrystals.Uniqueness.Recovery
import ThermalCrystals.Uniqueness.Fourier
import ThermalCrystals.Uniqueness.KatoLocal
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Completeness recovers a scalar multiplier from its products with all basis
orbitals. The proof uses an L² indicator, not unsupported pointwise completeness. -/
theorem scalar_zero_of_basis_products {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {δ : Cell → ℝ} (hδ : AEStronglyMeasurable δ μcell)
    (hann : ∀ i, (fun x => (δ x : ℂ) * conj (E.φ i x)) =ᵐ[μcell] 0) :
    δ =ᵐ[μcell] 0 := by
  let δ₀ : Cell → ℝ := hδ.mk δ
  have hδm : Measurable δ₀ := hδ.stronglyMeasurable_mk.measurable
  let A : Set Cell := {x | δ₀ x ≠ 0}
  have hA : MeasurableSet A := (measurableSet_eq_fun hδm measurable_const).compl
  let χ : Cell → ℂ := A.indicator (fun _ => 1)
  have hχ : MemLp χ 2 μcell := (memLp_const (1 : ℂ)).indicator hA.nullMeasurableSet
  have horth (i) : inner2 (E.φ i) χ = 0 := by
    unfold inner2
    apply integral_eq_zero_of_ae
    filter_upwards [hann i, hδ.ae_eq_mk] with x hprod heq
    change (δ x : ℂ) * conj (E.φ i x) = 0 at hprod
    change conj (E.φ i x) * χ x = 0
    by_cases hx : x ∈ A
    · have hd : (δ x : ℂ) ≠ 0 := by
        have hreal : δ x ≠ 0 := by rw [heq]; exact hx
        exact_mod_cast hreal
      have hc := (mul_eq_zero.mp hprod).resolve_left hd
      simp only [χ, indicator_of_mem hx, hc, zero_mul]
    · simp only [χ, indicator_of_notMem hx, mul_zero]
  have hc := E.complete χ hχ horth
  filter_upwards [hc, hδ.ae_eq_mk] with x hχx heq
  change χ x = 0 at hχx
  have hz : δ₀ x = 0 := by
    by_contra hn
    have hx : x ∈ A := hn
    have : (1 : ℂ) = 0 := by simpa only [χ, indicator_of_mem hx] using hχx
    exact one_ne_zero this
  exact heq.trans hz

/-- In a single fibre, equal FD density operators determine the scalar potential
up to the chemical-potential shift. Integrable potentials suffice here; all
Kato-specific energy and zone facts are outside this spectral inversion lemma. -/
theorem potential_eq_of_fd_operator_eq {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    (hv : Integrable v μcell) (hw : Integrable w μcell) {β μ μ' : ℝ} (hβ : 0 < β)
    (hE : Summable fun i => fd β μ (E.ε i)) (hF : Summable fun j => fd β μ' (F.ε j))
    (heq : occupationOperator (hilbertBasis E) (fun i => fd β μ (E.ε i)) hE =
      occupationOperator (hilbertBasis F) (fun j => fd β μ' (F.ε j)) hF) :
    (fun x => v x - μ) =ᵐ[μcell] fun x => w x - μ' := by
  let δ : Cell → ℝ := fun x => v x - μ - w x + μ'
  have hδ : Integrable δ μcell :=
    ((hv.sub (integrable_const μ)).sub hw).add (integrable_const μ')
  have hann (i : ℕ) : (fun x => (δ x : ℂ) * conj (E.φ i x)) =ᵐ[μcell] 0 := by
    have honev := formDom_one_of_integrable hv
    have honew := formDom_one_of_integrable hw
    have hvi := potential_pair_integrable hv.1 (E.eigen i).1 honev
    have hwi := fd_cross_pair_integrable E F hw.1 hβ hE hF heq i honew
    have hci := inner2_pair_integrable (E.memL2 i) (memLp_const (1 : ℂ))
    simp only [mul_one] at hvi hwi hci
    have hfi : Integrable (fun x => (δ x : ℂ) * conj (E.φ i x)) μcell := by
      have ht := ((hvi.sub (hci.const_mul (μ : ℂ))).sub hwi).add (hci.const_mul (μ' : ℂ))
      convert ht using 1
      funext x
      simp only [δ, Pi.add_apply, Pi.sub_apply]
      push_cast
      ring
    apply ae_zero_of_coeff_zero hfi
    intro n
    let ψ : Cell → ℂ := UnitAddTorus.mFourier (-n)
    have hψv : FormDom v ψ := formDom_mFourier_of_integrable hv (-n)
    have hψw : FormDom w ψ := formDom_mFourier_of_integrable hw (-n)
    have hvp := potential_pair_integrable hv.1 (E.eigen i).1 hψv
    have hwp := fd_cross_pair_integrable E F hw.1 hβ hE hF heq i hψw
    have hip := inner2_pair_integrable (E.memL2 i) hψv.1.1
    have hweak := fd_operator_eq_shifted_pairing E F hw.1 hβ hE hF heq i hψv hψw
    have hfun : (fun x => UnitAddTorus.mFourier (-n) x * ((δ x : ℂ) * conj (E.φ i x))) =
        (fun x => (v x : ℂ) * (conj (E.φ i x) * ψ x) -
          (μ : ℂ) * (conj (E.φ i x) * ψ x) -
          (w x : ℂ) * (conj (E.φ i x) * ψ x) +
          (μ' : ℂ) * (conj (E.φ i x) * ψ x)) := by
      funext x
      dsimp [δ, ψ]
      push_cast
      ring
    have hsubv : Integrable (fun x => (v x : ℂ) * (conj (E.φ i x) * ψ x) -
        (μ : ℂ) * (conj (E.φ i x) * ψ x)) μcell := hvp.sub (hip.const_mul (μ : ℂ))
    have hsubw : Integrable (fun x => (v x : ℂ) * (conj (E.φ i x) * ψ x) -
        (μ : ℂ) * (conj (E.φ i x) * ψ x) - (w x : ℂ) * (conj (E.φ i x) * ψ x)) μcell :=
      hsubv.sub hwp
    unfold coeff
    rw [hfun, integral_add hsubw (hip.const_mul (μ' : ℂ)),
      integral_sub hsubv hwp, integral_sub hvp (hip.const_mul (μ : ℂ)),
      integral_const_mul, integral_const_mul]
    unfold form inner2 at hweak
    linear_combination hweak
  have hz := scalar_zero_of_basis_products E hδ.1 hann
  filter_upwards [hz] with x hx
  change v x - μ - w x + μ' = 0 at hx
  linarith

/-- The fibre inversion applies to the exact periodic Kato class without any
additional integrability input: cell integrability was proved directly above. -/
theorem kato_potential_eq_of_fd_operator_eq {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    (hv : ThermalCrystals.Kato L v) (hw : ThermalCrystals.Kato L w) {β μ μ' : ℝ} (hβ : 0 < β)
    (hE : Summable fun i => fd β μ (E.ε i)) (hF : Summable fun j => fd β μ' (F.ε j))
    (heq : occupationOperator (hilbertBasis E) (fun i => fd β μ (E.ε i)) hE =
      occupationOperator (hilbertBasis F) (fun j => fd β μ' (F.ε j)) hF) :
    (fun x => v x - μ) =ᵐ[μcell] fun x => w x - μ' :=
  potential_eq_of_fd_operator_eq E F (kato_integrable L hv) (kato_integrable L hw) hβ hE hF heq
end ThermalCrystals.Uniqueness
