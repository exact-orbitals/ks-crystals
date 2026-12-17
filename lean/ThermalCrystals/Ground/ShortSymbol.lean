import ThermalCrystals.Ground.ShortTaylorTest
import ThermalCrystals.Ground.TheoremJBSourceCoeff

/-! A common family of first-tag Taylor symbols on the retained plateau. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Select the gates before choosing either member of the retained pair.
Only the orders used in the Taylor polynomial need nonzero gates. -/
theorem expansion_symbol (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ →
    ∃ r_m > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {ρ r : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ → 0 < r → r ≤ r₀ →
    ∀ K : ℝ, ∃ Cm ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ green : T.TestGreen,
    ∃ γ : (t : ℕ) → (Fin t → Fin 3) → SectorConfig N(j) → ℝ,
      (∀ t ι, BddSymbol (fun p : ColumnIndex' N(j) => γ t ι p.2.2.2)) ∧
      ∀ L : ℝ, L ≤ r_m →
        let m := T.q + 8
        let E := T.seq.ensemble j
        let X := cellPoint S(j) c
        let Y := cellPoint S(j) R
        let good : ColumnIndex' N(j) → Prop := fun p =>
          twoHoleSymbol X Y (16*s/(T.seq.size j : ℝ)) N(j) p = 1 ∧
          E.twoHoleCountSymbol c R p ≤ 3*K ∧
          E.twoHoleFieldSymbol η c R (centreCharge M c) (M.charge T.p.1) r p ≤ 3*K
        let u := fun (q : SectorConfig N(j)) (x : Phys) =>
          twoHoleOneTagIncrement M (T.seq.size j) (T.seq.size_pos j) (green j) X x q
        ∀ p, good p →
          ContDiffOn ℝ (m+1) (u p.2.2.2) (ball 0 L) ∧
          (∀ x ∈ ball (0 : Phys) L, ‖iteratedFDeriv ℝ (m+1) (u p.2.2.2) x‖ ≤ Cm) ∧
          (∀ t, 1 ≤ t → t ≤ m → ∀ ι : Fin t → Fin 3,
            iteratedFDeriv ℝ t (u p.2.2.2) 0 (unitVecs ι) = Cm * γ t ι p.2.2.2) := by
  obtain ⟨s₀,hs₀,tag⟩ := mult M c T.p T.r T.r T.pair (T.q + 8) 0
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨r_m,hm,ρ₀,hρ₀,r₀,hr₀,tag⟩ := tag s hs small
  refine ⟨r_m,hm,ρ₀,hρ₀,r₀,hr₀,?_⟩
  intro η ρ r hη hρ hr cut K
  obtain ⟨J,Cm,hCm,tag⟩ := tag η hη hρ r hr cut (3*K)
  refine ⟨Cm,hCm,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop J] with j hj
  intro green
  obtain ⟨smooth,gates,_⟩ := tag _ hj (T.seq.size_pos j) (T.seq.ensemble j) (green j)
  let good : ColumnIndex' N(j) → Prop := fun p =>
    twoHoleSymbol (cellPoint S(j) c) (cellPoint S(j) R) (16*s/(T.seq.size j : ℝ)) N(j) p = 1 ∧
    (T.seq.ensemble j).twoHoleCountSymbol c R p ≤ 3*K ∧
    (T.seq.ensemble j).twoHoleFieldSymbol η c R (centreCharge M c) (M.charge T.p.1) r p ≤ 3*K
  have pick (t : ℕ) (ι : Fin t → Fin 3) :
      ∃ g : Rep N(j), (∀ q, |g q| ≤ 1) ∧
        (1 ≤ t → t ≤ T.q + 8 → ∀ p, good p →
          T.lowerCoeff green j t ι p.2.2.2 = Cm * g p.2.2.2) := by
    by_cases ht : 1 ≤ t ∧ t ≤ T.q + 8
    · obtain ⟨g,_,bound,_,_,agree⟩ := gates t ht.1 ht.2 ι
      exact ⟨g,bound,fun _ _ => agree⟩
    · exact ⟨0,fun q => by simp,fun h₁ h₂ => (ht ⟨h₁,h₂⟩).elim⟩
  choose γ bound agree using pick
  refine ⟨fun t ι q => γ t ι q,?_,?_⟩
  · intro t ι
    exact ⟨(γ t ι).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)),1,fun p => bound t ι p.2.2.2⟩
  · intro L hL m E X Y active u p hp
    obtain ⟨sm,_,der,_⟩ := smooth p hp
    exact ⟨sm.mono (ball_subset_ball hL),
      fun x hx => der (m+1) le_rfl x (ball_subset_ball hL hx),
      fun t ht le ι => agree t ι ht le p hp⟩

end ThermalCrystals.Ground.CFinalGDRetained
