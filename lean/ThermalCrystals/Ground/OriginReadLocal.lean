import ThermalCrystals.Ground.DirectLimit
import ThermalCrystals.Ground.TheoremJPhysical
import ThermalCrystals.Ground.NormingApprox
import ThermalCrystals.Ground.RetainedDataLocal
import ThermalCrystals.Ground.PaddedApproxLocal

/-! Two sufficient origin readouts of a single retained test. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private GroundCell.approxBound from ThermalCrystals.Ground.NormingApprox

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

abbrev TestColumn (j : ℕ) := ColumnSpace' (Λ.supercell (T.seq.size j) (T.seq.size_pos j))
  (M.q * T.seq.size j ^ 3 - 2)

abbrev TestGreen := ∀ j, GreenLocalRepresentative (Λ.supercell (T.seq.size j) (T.seq.size_pos j))
  (T.seq.ensemble j).cell.green

def testRead (green : T.TestGreen) (s ε U : ℝ) (b : Fin (2*T.q+1)) (i : Fin 3)
    (φ : ℕ → ℕ) (Ξ : ∀ n, T.TestColumn (φ n)) : Prop :=
  ∀ᶠ n in atTop, ‖Ξ n‖ ≤ U ∧ ε^2/8 ≤ (inner ℂ (Ξ n)
    ((T.seq.ensemble (φ n)).twoHoleNormingVector (T.two (φ n)) (green (φ n))
      c R Z (M.charge T.p.1) s T.q b i)).re

/-- The ordinary three-coordinate version requires just the selected row
of the free Hessian. Its finite-volume convergence holds for this green. -/
theorem no_leading_origin (hW : theoremJ_pi1_weakPoisson_statement)
    (hI : theoremJ_pi1_locallyIntegrable_statement)
    {green : T.TestGreen} {s ε U : ℝ} {b : Fin (2*T.q+1)} {i : Fin 3}
    {φ : ℕ → ℕ} {Ξ : ∀ n, T.TestColumn (φ n)}
    (hε : 0 < ε) (mono : StrictMono φ) (read : T.testRead green s ε U b i φ Ξ)
    {L : ℝ} (D : TheoremJLimitData T.q Z (M.charge T.p.1) L)
    (row : D.H i = cfinalGDHessian (fun z => ‖z‖⁻¹) (c - R) i)
    (origin : ∀ j, Tendsto (fun n => inner ℂ (Ξ n)
      ((T.seq.ensemble (φ n)).twoHoleLeadingTrace (T.two (φ n)) c R Z (M.charge T.p.1) s T.q b j))
      atTop (𝓝 (D.ψ j 0))) : False := by
  obtain ⟨A,lim,agree⟩ := cfinalGD_pairHessian_limit Λ c R T.pair.ne_centre.symm
  let H := fun (n : ℕ) (a j : Fin 3) =>
    if a = i then A (T.seq.size (φ n)) i j else D.H a j
  have sizes : Tendsto (fun n => T.seq.size (φ n)) atTop atTop :=
    T.seq.size_tendsto.comp mono.tendsto_atTop
  have conv (a j : Fin 3) : Tendsto (fun n => H n a j) atTop (𝓝 (D.H a j)) := by
    by_cases e : a = i
    · subst a
      simp only [H, if_pos rfl, row]
      exact ((continuous_id.matrix_elem i j).continuousAt.tendsto.comp lim).comp sizes
    · simp only [H, if_neg e]
      exact tendsto_const_nhds
  refine D.no_detection hW hI (centreCharge_nonneg M c) (M.charge_pos T.p.1) hε i H
    (fun n j => inner ℂ (Ξ n) ((T.seq.ensemble (φ n)).twoHoleLeadingTrace
      (T.two (φ n)) c R Z (M.charge T.p.1) s T.q b j)) conv origin ?_
  filter_upwards [read, sizes.eventually agree] with n hn he
  have det := hn.2
  rw [GroundCell.inner_twoHoleNormingVector] at det
  have eq := he (T.seq.size_pos (φ n)) (T.seq.ensemble (φ n)) (green (φ n))
  simp only [H, if_pos rfl, eq]
  exact det

def smearedOrigin (green : T.TestGreen) (s : ℝ) (b : Fin (2*T.q+1)) (i : Fin 3)
    (φ : ℕ → ℕ) (Ξ : ∀ n, T.TestColumn (φ n)) (u h : ℝ) (n : ℕ) : ℝ :=
  let E := T.seq.ensemble (φ n)
  (inner ℂ (Ξ n) (E.approxNormingVector (green (φ n)) c R T.q b i
    (E.paddedSmear (T.two (φ n)) c R Z (M.charge T.p.1) s u h (T.q+1)))).re

/-- One fixed physical kernel suffices. For any outer cap, the selected
kernel only needs a one-sided comparison at a fixed positive tolerance
on arbitrarily late members of the very same subsequence. -/
theorem no_smeared_origin (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (hW : theoremJ_pi1_weakPoisson_statement) (hI : theoremJ_pi1_locallyIntegrable_statement)
    {green : T.TestGreen} {s ε U : ℝ} {b : Fin (2*T.q+1)} {i : Fin 3}
    {φ : ℕ → ℕ} {Ξ : ∀ n, T.TestColumn (φ n)}
    (hs : 0 < s) (hε : 0 < ε) (hU : 0 ≤ U) (mono : StrictMono φ)
    (read : T.testRead green s ε U b i φ Ξ) {cap : ℝ} (hcap : 0 < cap) :
    ∃ u h : ℝ, 0 < u ∧ 0 < h ∧ u ≤ h ∧ h ≤ cap ∧
      ∀ {L : ℝ} (D : TheoremJLimitData T.q Z (M.charge T.p.1) L),
      (∃ᶠ n in atTop, T.smearedOrigin green s b i φ Ξ u h n ≤ (D.u i).re + ε^2/16) → False := by
  obtain ⟨F,hF,cost⟩ := GroundCell.approxNormingCost_uniform Λ c R T.pair.ne_centre.symm T.q b i
  let η := (ε^2/32)/((U+1)*F)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨u,h,hu,hh,huh,hcap',close⟩ := paddedSmear_approx T.seq T.two c T.p T.centre T.pair
    h4 jet hs (T.q+1) hcap hη
  refine ⟨u,h,hu,hh,huh,hcap',?_⟩
  intro L D often
  have lower : (ε/2)^2/8 ≤ (D.u i).re := by
    by_contra! bad
    refine often ?_
    filter_upwards [read, mono.tendsto_atTop.eventually close,
      mono.tendsto_atTop.eventually (T.seq.size_tendsto.eventually cost)] with n hn near hd
    intro upper
    let E := T.seq.ensemble (φ n)
    let z := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s (T.q+1)
    let v := E.paddedSmear (T.two (φ n)) c R Z (M.charge T.p.1) s u h (T.q+1)
    let v' := E.approxNormingVector (green (φ n)) c R T.q b i v
    let w := E.twoHoleNormingVector (T.two (φ n)) (green (φ n)) c R Z (M.charge T.p.1) s T.q b i
    have diff : v' - w = E.approxNormingVector (green (φ n)) c R T.q b i
        (fun a => v a - z a 0) := by
      simp only [v',w,z,GroundCell.approxNormingVector,GroundCell.twoHoleNormingVector,
        GroundCell.twoHoleLeadingTrace,smul_sub,Finset.sum_sub_distrib]
    have small : ‖w-v'‖ ≤ F*η := by
      rw [norm_sub_rev,diff]
      exact GroundCell.approxBound E (green (φ n)) c R T.q b i
        (hd (T.seq.size_pos (φ n)) E (green (φ n))) hη.le near
    have size : (U+1)*(F*η) = ε^2/32 := by
      rw [← mul_assoc]
      exact mul_div_cancel₀ _ (by positivity : (U+1)*F ≠ 0)
    have loss := (Complex.re_le_norm (inner ℂ (Ξ n) (w-v'))).trans
      ((norm_inner_le_norm _ _).trans ((mul_le_mul (hn.1.trans (le_add_of_nonneg_right zero_le_one))
        small (norm_nonneg _) (by positivity)).trans_eq size))
    rw [inner_sub_right, Complex.sub_re] at loss
    change (inner ℂ (Ξ n) v').re ≤ _ at upper
    have det : ε^2/8 ≤ (inner ℂ (Ξ n) w).re := hn.2
    linarith only [upper,det,loss,bad]
  exact D.no_detection hW hI (centreCharge_nonneg M c) (M.charge_pos T.p.1) (half_pos hε)
    i (fun _ => D.H) (fun _ j => D.ψ j 0) (fun _ _ => tendsto_const_nhds)
    (fun _ => tendsto_const_nhds) (Eventually.of_forall fun _ => lower)

end CFinalGDRetained
end ThermalCrystals.Ground
