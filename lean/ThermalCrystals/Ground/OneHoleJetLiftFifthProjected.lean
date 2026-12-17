import ThermalCrystals.Ground.OneHoleJetLiftFifthRegular
import ThermalCrystals.Ground.OneHoleJetLiftRegaugeBudget
import ThermalCrystals.Ground.OneHoleJetLiftDoubleSigned

/-! # Fifth signed test reduced to the unregauged angular projection

Use the normalized angular coefficient of the full physical increment
before changing its gauge. All four derivatives of the change of gauge,
the shift, the drift and both chart commutators are charged here. The
outer constant precedes the cell-dependent spaces and all tests.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private gradient_add jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource

section Columns
variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The only projected norm used below. The physical input is
jetColumn (normalizedRealMode d a P) with P from the signed tag row. -/
def OneHoleProjectionFour (u : Column n H) (A : ℝ) : Prop :=
  ∃ J : List (Fin n) → Space n → H, IsHilbertSobolevJet 4 J ∧ jetColumn (J []) = u ∧
    ∀ w : List (Fin n), w.length ≤ 4 → ‖jetColumn (J w)‖ ≤ A

private theorem fourth_entry {f : Column n H} {A : ℝ} (src : OneHoleFourthSource f A)
    (p : Fin n → Fin n → Column n H) (hp : OneHoleHessianRows f p) (a b : Fin n) :
    OneHoleHessian (p a b) A := by
  obtain ⟨u,du,d⟩ := src
  obtain ⟨v,dv,e⟩ := hp
  have eq : v a = u a := tendsto_nhds_unique
    (difference_tendsto _ _ dv a) (difference_tendsto _ _ du a)
  have w := e a
  rw [eq] at w
  obtain ⟨z,dz,cap⟩ := d a
  have read : p a b = z b := tendsto_nhds_unique
    (difference_tendsto _ _ w b) (difference_tendsto _ _ dz b)
  rw [read]
  exact cap b

/-- Use the sum with its actual sign and the same test for both
components. The estimate works for every pair of positive or negative
steps and hence for the two nested punctured limits. -/
theorem oneHole_fifth_of_fourth_source (I : F →L[ℝ] H) (v : energyGraph n I)
    {P R : Column n H} {A : ℝ} (src : OneHoleFourthSource (P+R) A)
    (p r : Fin n → Fin n → Column n H) (hp : OneHoleHessianRows P p)
    (hr : OneHoleHessianRows R r) (a b c i k : Fin n) :
    OneHoleFifthSignedTest I v (p a b) (r a b) c i k (A^2) := by
  obtain ⟨u,w,d⟩ := hp
  obtain ⟨y,z,e⟩ := hr
  have rows : OneHoleHessianRows (P+R) (fun j l => p j l + r j l) :=
    ⟨fun j => u j + y j,gradient_add w z,fun j => gradient_add (d j) (e j)⟩
  have h := fourth_entry src _ rows a b
  exact oneHole_fifth_signed_of_double I v _ _ c i k
    (.of_forall fun s => .of_forall fun t => oneHole_double_le h c k t s)

private theorem fourth_regauged {u : Column n H} {κ D C : ℝ}
    (χ φ : Cutoff n) (plateau : ∀ X ∈ tsupport (⇑φ), ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (hφ : OneHoleRegularCut φ D)
    {J V : List (Fin n) → Space n → H}
    (jet : IsHilbertSobolevJet 4 J) (read : jetColumn (J []) = u)
    (gauged : IsHilbertSobolevJet 4 V) (root : V [] = fun x => cuspGauge κ x • J [] x)
    (cost : ∀ w : List (Fin n), w.length ≤ 4 → ‖jetColumn (V w)‖ ≤ C) :
    OneHoleFourthSource (cutColumn φ (cuspSourceColumn κ χ u)) (16*D*C) := by
  have val : cutColumn φ (cuspSourceColumn κ χ u) = cutColumn φ (jetColumn (V [])) := by
    apply Lp.ext
    have raw : ⇑u =ᵐ[volume] J [] := by rw [← read]; exact jetColumn_ae (jet.memLp [] (by simp))
    filter_upwards [cutColumn_ae φ (cuspSourceColumn κ χ u),cutColumn_ae φ (jetColumn (V [])),
      cuspSourceColumn_plateau κ χ u (tsupport (⇑φ)) plateau,raw,
      jetColumn_ae (gauged.memLp [] (by simp))] with X e b eq hu hv
    rw [e,b,hv,root]
    by_cases hx : X ∈ tsupport (⇑φ)
    · rw [eq hx,hu]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]
  rw [val]
  exact oneHole_fourth_cut φ hφ.cap hφ.first hφ.second
    (fun a => jetColumn (V a)) (jetColumn_gradient gauged) cost

end Columns

/-- Uniform reduction of the actual fifth test in all dimensions
2d+3 at least seven. The projection identity is exactly the conclusion
of oneHole_double_tag_projection, restricted to the same cutoff. -/
theorem oneHole_fifth_signed_of_projection (d : ℕ) (hd : 2 ≤ d)
    {Z A : ℝ} (hZ : 0 ≤ Z) (hA : 0 ≤ A) (B T D : ℝ) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ (F H : Type)
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (I : F →L[ℝ] H), (∀ y, ‖I y‖ ≤ ‖y‖) → ∀ (K : H →L[ℝ] H)
      (w : energyGraph (2*d+3) I) (χ ψ φ : Cutoff (2*d+3)),
      (∀ x ∈ tsupport (⇑φ), ⇑χ =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) →
      OneHoleRegularCut φ D → (∀ j, OneHoleRegularCut (cutDeriv j φ) D) →
      OneHoleEnergyRows 4 I K w ψ B →
      (d = 2 → ∃ b : ℝ → H,
        ⇑(cutColumn ψ (K.compLpL 2 volume (energyValue I w))) =ᵐ[volume] fun x => b ‖x‖) →
      ∀ (t : ℝ), |t| ≤ T → ∀ (f u : Column (2*d+3) H), OneHoleProjectionFour u A →
        let κ := oneHoleCuspRate Z d
        let P := tagMaskedColumn φ K (f - t • energyValue I w)
        let G := originalDriftForcing I κ (⇑f) w
        let U := K.compLpL 2 volume (cutColumn φ G - chartError I φ w)
        P = cutColumn φ (cuspSourceColumn (κ-Z) χ u) →
        ∀ (v : energyGraph (2*d+3) I) (p r : Fin (2*d+3) → Fin (2*d+3) → Column (2*d+3) H),
          OneHoleHessianRows P p → OneHoleHessianRows (U-P) r →
          ∀ a b c i k, OneHoleFifthSignedTest I v (p a b) (r a b) c i k X := by
  let κ := oneHoleCuspRate Z d
  have sign : κ-Z ≤ 0 := by
    apply sub_nonpos.mpr
    exact div_le_self hZ (le_add_of_nonneg_left (Nat.cast_nonneg d))
  obtain ⟨C,_,changeGauge⟩ := oneHole_regauge_budget (2*d+3) 4 (by omega) (by omega) sign hA
  let M := 16*D*C + oneHoleFifthRegularCost (2*d+3) κ T D B
  refine ⟨M^2,sq_nonneg _,?_⟩
  intro F H _ _ _ _ _ _ I hI K w χ ψ φ plat flat hφ h₆ rows radial t ht f u proj κ' P G U eq
  obtain ⟨J,jet,read,cost⟩ := proj
  obtain ⟨V,hV,root,pay⟩ := changeGauge H J jet cost
  have paid : OneHoleFourthSource P (16*D*C) := by
    rw [eq]
    exact fourth_regauged χ φ plat hφ jet read hV root pay
  have reg : OneHoleFourthSource (U-P) (oneHoleFifthRegularCost (2*d+3) κ T D B) :=
    oneHole_fifth_regular hd I hI K w ψ φ flat κ t f rows ht hφ h₆ radial
  intro v p r hp hr a b c i k
  exact oneHole_fifth_of_fourth_source I v (oneHole_fourth_source_add paid reg)
    p r hp hr a b c i k

end ThermalCrystals.Ground.LiftRegularity
