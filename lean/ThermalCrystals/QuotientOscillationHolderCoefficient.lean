import ThermalCrystals.QuotientOscillationHolderGrid

/-! The selected Γ ground and its own divided orbitals in the thermal
Hölder coefficient. No regular quotient representatives are inputs. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient QuotientThermal GridMinimizer

/-- The only local input uses the actual sampled orbitals at their characteristic
radii; the same degree-five constant is uniform over all indices. -/
def GridOscillationReduction {L : Lattice} {β : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (g : Cell → ℝ) (i₀ : ℕ) (θ q F : ℝ) : Prop :=
  ∀ j n, GaugedOscillation L (gridPoint G j) (gridQuotient R g j n)
    (energy R j n-(R.E 0).ε i₀) θ q F

/-- Construct the entire continuous quotient family for one selected inverse,
with the polynomial bound uniform before the choice of mesh and potential. -/
theorem canonical_grid_holder_representatives (L : Lattice) {d b θ q F α : ℝ}
    (hd : 0 < d) (hb : 0 < b) (hθ : 0 < θ) (hθ1 : θ < 1) (hq : 0 ≤ q)
    (hF : 0 ≤ F) (ha : 0 < α) (ha1 : α ≤ 1) (hgap : q < θ^α) :
    ∃ H ≥ (0:ℝ), ∀ {β M : ℝ} {v ρ g : Cell → ℝ} {G i₀ : ℕ}
      (R : GridFDRep L β 0 v ρ G), 0 < G → (∀ᵐ x ∂μcell, ρ x ≤ M) →
      IsCanonicalGridGround R i₀ g → (∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) →
      GridOscillationReduction R g i₀ θ q F →
      ∃ χ : (Fin 3 → Fin G) → ℕ → Cell → ℂ,
        (∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n) ∧ (∀ j n, Continuous (χ j n)) ∧
        (∀ j n x, ‖χ j n x‖ ≤ H*(1+|energy R j n-(R.E 0).ε i₀|)^6) ∧
        (∀ j n x y, ‖χ j n x-χ j n y‖ ≤ H*(1+|energy R j n-(R.E 0).ε i₀|)^6*dist x y^α) := by
  let A := max 0 (orbitalBoundConst L d b)
  obtain ⟨H,hH,hrep⟩ := quotient_holder_from_oscillation L hθ hθ1 hq ha ha1 hgap (le_max_left 0 _) hF (A := A)
  refine ⟨H,hH,?_⟩
  intro β M v ρ g G i₀ R hG hcap hg hbox hosc
  have hall (j : Fin 3 → Fin G) (n : ℕ) : ∃ χ : Cell → ℂ, χ =ᵐ[μcell] gridQuotient R g j n ∧
      Continuous χ ∧ (∀ x, ‖χ x‖ ≤ H*(1+|energy R j n-(R.E 0).ε i₀|)^6) ∧
      ∀ x y, ‖χ x-χ y‖ ≤ H*(1+|energy R j n-(R.E 0).ε i₀|)^6*dist x y^α := by
    let e := energy R j n-(R.E 0).ε i₀
    have he : 0 ≤ e := sub_nonneg.mpr (hg.2.2.2.2.2 j n)
    have hsup : ∀ᵐ x ∂μcell, ‖gridQuotient R g j n x‖ ≤ A*(1+|e|)^5 := by
      rw [abs_of_nonneg he]
      exact (canonical_orbital_bound R hG hcap hg hd hb hbox j n).mono fun x hx =>
        hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : 0 ≤ (1+e)^5))
    have hgmeas : AEStronglyMeasurable (fun x => (g x:ℂ)) μcell := hg.2.2.2.1.1.1.1.aestronglyMeasurable
    have hm : AEStronglyMeasurable (gridQuotient R g j n) μcell :=
      ((R.E (gridPoint G j)).memL2 n).aestronglyMeasurable.div₀ hgmeas
    exact hrep (gridPoint_mem_BZ hG j) e (gridQuotient R g j n) hm hsup (hosc j n)
  choose χ hχ hc hs hh using hall
  exact ⟨χ,hχ,hc,hs,hh⟩

/-- One α and Hölder constant before all actual mesh witnesses; the FD
coefficient is L.vol*ρ/S and agrees a.e. with this very same ground squared. -/
theorem thermal_coefficient_of_oscillation_of_continuous (L : Lattice) {β m M K d b B Q θ q F : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hd : 0 < d) (hb : 0 < b) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hq : 0 ≤ q) (hq1 : q < 1) (hF : 0 ≤ F) :
    ∃ α > (0:ℝ), α ≤ 1/4 ∧ ∃ C ≥ (0:ℝ), ∀ {v ρ g lap : Cell → ℝ} {G i₀ : ℕ}
      (R : GridFDRep L β 0 v ρ G), 0 < G → Continuous ρ → IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      IsCanonicalGridGround R i₀ g → (∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) →
      |(R.E 0).ε i₀| ≤ B → (∀ j, Summable fun n => fd β 0 (energy R j n)^(3/4:ℝ)) →
      occupationPower R (3/4) ≤ Q → GridOscillationReduction R g i₀ θ q F →
      ∃ χ : (Fin 3 → Fin G) → ℕ → Cell → ℂ,
        (∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n) ∧ (∀ j n, Continuous (χ j n)) ∧
        let S := quotientDensity R χ
        let a := fun x => L.vol*ρ x/S x
        (∀ x, L.vol*m/b ≤ S x ∧ S x ≤ L.vol*M/d) ∧
          a =ᵐ[μcell] (fun x => g x^2) ∧ ∀ x y, |a x-a y| ≤ C*dist x y^α := by
  obtain ⟨α,ha,ha4,hgap⟩ := exists_oscillation_exponent hθ hq1
  obtain ⟨H,_,hreps⟩ := canonical_grid_holder_representatives L hd hb hθ hθ1 hq hF ha (by linarith) hgap
  obtain ⟨C,hC,hcoeff⟩ := thermal_coefficient_of_orbital_holder_of_continuous L (A := H) (M := M) (K := K)
    hβ (by norm_num : (3/4:ℝ)<1) hB hQ hm (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr hb) ha ha4 6
  refine ⟨α,ha,ha4,C,hC,?_⟩
  intro v ρ g lap G i₀ R hG hsm hΔ hρ hK hg hbox he hsum hmass hosc
  obtain ⟨χ,hr,hc,hs,hh⟩ := hreps R hG (.of_forall fun x => (hρ x).2) hg hbox hosc
  have hg' := hbox.mono fun x hx =>
    And.intro (Real.sqrt_le_iff.mpr ⟨hg.2.1 x,hx.1⟩) (Real.le_sqrt_of_sq_le hx.2)
  have he' : -B ≤ (R.E 0).ε i₀ := (abs_le.mp he).1
  have h := hcoeff R hsm hΔ hρ hK hg' he (fun j n => he'.trans (hg.2.2.2.2.2 j n))
    hsum hmass χ hr hs hh
  exact ⟨χ,hr,hc,by simpa only [Real.sq_sqrt hd.le,Real.sq_sqrt hb.le] using h⟩

end ThermalCrystals.Interior
