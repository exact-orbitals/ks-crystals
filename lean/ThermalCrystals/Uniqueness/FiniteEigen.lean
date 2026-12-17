import ThermalCrystals.Uniqueness.Forms
import ThermalCrystals.Uniqueness.Inversion
import ThermalCrystals.Uniqueness.Basis
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- A finite L² basis expansion is an a.e. expansion of the original canonical
orbital representatives. -/
theorem finite_raw_expansion {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) (i : ℕ) (s : Finset ℕ) (z : ℕ → ℂ)
    (he : eigenvector E i = ∑ j ∈ s, z j • eigenvector F j) :
    E.φ i =ᵐ[μcell] fun x => ∑ j ∈ s, z j * F.φ j x := by
  have hsum := Lp.coeFn_finsetSum s (fun j => z j • eigenvector F j)
  have hsmul : ∀ᵐ x ∂μcell, ∀ j : ℕ,
      (z j • eigenvector F j) x = z j * eigenvector F j x :=
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (z j) (eigenvector F j))
  have hF : ∀ᵐ x ∂μcell, ∀ j : ℕ, eigenvector F j x = F.φ j x :=
    ae_all_iff.mpr (fun j => (F.memL2 j).coeFn_toLp)
  filter_upwards [(E.memL2 i).coeFn_toLp, hsum, hsmul, hF] with x hx hsumx hsmulx hFx
  rw [← hx]
  change eigenvector E i x = _
  rw [he, hsumx]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hsmulx j, hFx j]

/-- An actual finite combination of equal-energy canonical eigenfunctions has
the same weak form equation, with every cross integral justified. -/
theorem finite_eigen_pairing {L : Lattice} {w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (F : Eigenbasis L w κ) (hw : AEStronglyMeasurable w μcell)
    (s : Finset ℕ) (z : ℕ → ℂ) (level : ℝ) (hlevel : ∀ j ∈ s, F.ε j = level)
    {ψ : Cell → ℂ} (hψ : FormDom w ψ) :
    form L w κ (fun x => ∑ j ∈ s, z j * F.φ j x) ψ =
      (level : ℂ) * inner2 (fun x => ∑ j ∈ s, z j * F.φ j x) ψ := by
  let f : ℕ → Cell → ℂ := fun j => z j • F.φ j
  have hf (j) : MemH1 (f j) := memH1_smul (F.eigen j).1.1 (z j)
  have hp (j) : Integrable (fun x => (w x : ℂ) * (conj (f j x) * ψ x)) μcell := by
    have hh := (potential_pair_integrable hw (F.eigen j).1 hψ).const_mul (conj (z j))
    convert hh using 1
    funext x
    simp only [f, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  change form L w κ (fun x => ∑ j ∈ s, f j x) ψ =
    (level : ℂ) * inner2 (fun x => ∑ j ∈ s, f j x) ψ
  rw [form_finset_sum_left s L w κ f hψ.1 (fun j _ => hf j) (fun j _ => hp j),
    inner2_finset_sum_left s f hψ.1.1 (fun j _ => (hf j).1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change form L w κ (z j • F.φ j) ψ = (level : ℂ) * inner2 (z j • F.φ j) ψ
  rw [form_smul_left L w κ (F.eigen j).1.1 hψ.1, (F.eigen j).2 ψ hψ,
    hlevel j hj, inner2_smul_left]
  ring

/-- A.e. replacement of the first argument of the canonical raw L² pairing. -/
theorem inner2_ae_left {f f' : Cell → ℂ} (h : f =ᵐ[μcell] f') (g : Cell → ℂ) :
    inner2 f g = inner2 f' g := by
  unfold inner2
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- Equal FD density operators give equal shifted weak equations on all common
form-domain tests. Finite positive FD level sets justify the form transfer. -/
theorem fd_operator_eq_shifted_pairing {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) (hw : AEStronglyMeasurable w μcell)
    {β μ μ' : ℝ} (hβ : 0 < β)
    (hE : Summable fun i => fd β μ (E.ε i)) (hF : Summable fun j => fd β μ' (F.ε j))
    (heq : occupationOperator (hilbertBasis E) (fun i => fd β μ (E.ε i)) hE =
      occupationOperator (hilbertBasis F) (fun j => fd β μ' (F.ε j)) hF)
    (i : ℕ) {ψ : Cell → ℂ} (hψv : FormDom v ψ) (hψw : FormDom w ψ) :
    form L v κ (E.φ i) ψ - (μ : ℂ) * inner2 (E.φ i) ψ =
      form L w κ (E.φ i) ψ - (μ' : ℂ) * inner2 (E.φ i) ψ := by
  obtain ⟨s, hs, he⟩ := fd_finite_matching_expansion (hilbertBasis E) (hilbertBasis F)
    hβ E.ε F.ε hE hF heq i
  let z : ℕ → ℂ := fun j => inner ℂ (hilbertBasis F j) (hilbertBasis E i)
  have hevec : eigenvector E i = ∑ j ∈ s, z j • eigenvector F j := by
    calc
      eigenvector E i = hilbertBasis E i := (hilbertBasis_apply E i).symm
      _ = ∑ j ∈ s, z j • hilbertBasis F j := he
      _ = _ := Finset.sum_congr rfl (fun j _ => by rw [hilbertBasis_apply])
  have hraw := finite_raw_expansion E F i s z hevec
  have hlevel : ∀ j ∈ s, F.ε j = E.ε i - μ + μ' := by
    intro j hj
    linarith [hs j hj]
  have hweak := finite_eigen_pairing F hw s z (E.ε i - μ + μ') hlevel hψw
  rw [← form_ae_left L w κ hraw ψ, ← inner2_ae_left hraw ψ] at hweak
  rw [(E.eigen i).2 ψ hψv, hweak]
  push_cast
  ring
end ThermalCrystals.Uniqueness
