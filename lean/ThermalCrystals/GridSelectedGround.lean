import ThermalCrystals.GridThermalSelection
import ThermalCrystals.GridGammaMoments
import ThermalCrystals.GridIntegratedEnergy

/-! Canonical Γ bottom and all absolute thermal moments for the actual
selected finite-grid witness. Constants precede every mesh, target and
choice of representing potential. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer
open QuotientThermal BottomLower

/-- The ground is a nonnegative representative in the lowest Γ eigenspace
constructed by taking the modulus of a particular normalized basis vector. -/
def IsCanonicalGridGround {L : Lattice} {β : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (i₀ : ℕ) (u : Cell → ℝ) : Prop :=
  (∀ x, u x = ‖(R.E 0).φ i₀ x‖) ∧ (∀ x, 0 ≤ u x) ∧ (∫ x, (u x)^2 ∂μcell) = 1 ∧
    IsWeakEigen L v 0 (fun x => (u x : ℂ)) ((R.E 0).ε i₀) ∧
    (∀ n, (R.E 0).ε i₀ ≤ (R.E 0).ε n) ∧ ∀ j n, (R.E 0).ε i₀ ≤ energy R j n

/-- Lower spectral bound converts positive moments to absolute moments on
the same jointly weighted grid. Each fibre's mode series is summable. -/
theorem represented_absolute_moment {L : Lattice} {β B r : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hG : 0 < G) (hρ : Integrable ρ μcell) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hε : ∀ j n, -B ≤ energy R j n)
    (hp : ∀ j, Summable fun n => fd β 0 (energy R j n) * (max (energy R j n) 0)^r) :
    (∀ j, Summable fun n => fd β 0 (energy R j n) * |energy R j n|^r) ∧
      moment R (fun j n => |energy R j n|^r) ≤
        moment R (fun j n => (max (energy R j n) 0)^r) + B^r * (L.vol*(∫ x, ρ x ∂μcell)) := by
  have h j := absolute_moment_of_positive hr hB (fun n => fd β 0 (energy R j n)) (energy R j)
    (fun n => (fd_pos _ _ _).le) (hε j) (Passage.grid_fd_summable R hρ hG j) (hp j)
  refine ⟨fun j => (h j).1, ?_⟩
  have ha := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h j).2))
    (gridWeight_pos hG).le
  rw [← moment_one R hG hρ]
  dsimp only [moment]
  simp only [mul_one]
  simp only [gridWeight,Finset.sum_add_distrib,← Finset.mul_sum,mul_add] at ha
  convert ha using 1 <;> ring

/-- Canonical Γ energy bound and every absolute occupation moment. Only a
fixed-mesh semibound is required. Its constant is independent of the output
estimates in the sense that it can be chosen after the potential. -/
theorem selected_ground_and_absolute_moments (L : Lattice) {β m M K p : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hp : 1 < p) :
    ∃ B ≥ (0 : ℝ), ∃ Q ≥ (0 : ℝ), ∀ r : ℝ, 0 ≤ r → ∃ A ≥ (0 : ℝ),
      ∀ ρ g : Cell → ℝ, IsLaplacian L ρ g → (∀ x, m ≤ ρ x ∧ ρ x ≤ M) →
      eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K → ∀ {G}, 0 < G →
      ∀ v : Cell → ℝ, Integrable v μcell → ∀ R : GridFDRep L β 0 v ρ G, ∀ S : ℝ,
      (∀ κ ∈ BZ, ∀ f, FormDom v f → -S * (inner2 f f).re ≤ (form L v κ f f).re) →
      ∃ i₀ u, IsCanonicalGridGround R i₀ u ∧ |(R.E 0).ε i₀| ≤ B ∧
        ((∀ j, Summable fun n => fd β 0 (energy R j n)^(3/4 : ℝ)) ∧ occupationPower R (3/4) ≤ Q) ∧
        (∀ j, Summable fun n => fd β 0 (energy R j n) * |energy R j n|^r) ∧
        moment R (fun j n => |energy R j n|^r) ≤ A := by
  obtain ⟨C,hC,Q,hQ,H⟩ := uniform_selected_positive L (M := M) (K := K) hβ hm hp
  obtain ⟨P,hP,H₁⟩ := H 1 (by norm_num)
  let B := P+C+|GammaGround.zoneTrialCost L|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,Q,hQ,?_⟩
  intro r hr
  obtain ⟨D,hD,Hr⟩ := H r hr
  have hvol := vol_pos L
  refine ⟨D+B^r*(L.vol*|M|), add_nonneg hD (mul_nonneg (Real.rpow_nonneg hB _) (mul_nonneg hvol.le (abs_nonneg _))),?_⟩
  intro ρ g hlap hρ hK G hG v hv R S hs
  have f₁ := H₁ ρ g hlap hρ hK hG v hv R S hs
  have fr := Hr ρ g hlap hρ hK hG v hv R S hs
  have hV := (target_potential_integrable hv hlap.1 hm.le hρ).1
  let γ := representedGridState R hβ hG hlap.1 hV
  have hbalance := Hydrodynamic.grid_spectral_balance_of_finite_kinetic R hG hlap.1
    (Eventually.of_forall fun x => (hρ x).2) hv (fun j => (γ j).finite_kinetic)
  have heq : moment R (energy R) = gridKinetic hG γ + L.vol*∫ x, v x*ρ x ∂μcell := hbalance.2
  have hP₁ : moment R (fun j n => max (energy R j n) 0) ≤ P := by
    simpa only [Real.rpow_one] using f₁.2.2.2
  have hmean := abs_le.mp f₁.1.2.2
  have hpair := abs_le.mp f₁.1.2.1
  have hsigned : -C ≤ moment R (energy R) := by rw [heq]; linarith [gridKinetic_nonneg hG γ]
  obtain ⟨i₀,u,hu,hn,hunit,heig,hmin,_,hlo,hhi,hall⟩ :=
    GammaGround.grid_ground_bounds_of_moments R hβ hG hlap.1 hv hs hP₁ hbalance.1 hsigned hmean.2
  have hlow : -B ≤ (R.E 0).ε i₀ := by dsimp only [B]; linarith [le_abs_self (GammaGround.zoneTrialCost L)]
  have hupp : (R.E 0).ε i₀ ≤ B := by dsimp only [B]; linarith [abs_nonneg (GammaGround.zoneTrialCost L)]
  have ha := represented_absolute_moment R hG hlap.1 hB hr (fun j n => hlow.trans (hall j n)) fr.2.2.1
  have hi : (∫ x, ρ x ∂μcell) ≤ |M| := by
    calc
      _ ≤ ∫ _ : Cell, M ∂μcell := integral_mono hlap.1 (integrable_const M) (fun x => (hρ x).2)
      _ = M := by simp
      _ ≤ _ := le_abs_self M
  exact ⟨i₀,u,⟨hu,hn,hunit,heig,hmin,hall⟩,abs_le.mpr ⟨hlow,hupp⟩,fr.2.1,ha.1,
    ha.2.trans (add_le_add fr.2.2.2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hvol.le)
      (Real.rpow_nonneg hB _)))⟩

end ThermalCrystals.GridMinimizer
