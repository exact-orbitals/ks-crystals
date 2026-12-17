import ThermalCrystals.Ground.ColdCountEndpoint
import ThermalCrystals.Ground.TwoHoleFirstLiftStatements
import ThermalCrystals.Ground.ColdJetContraction

/-! # Common physical charts for finitely many angular degrees -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GroundCell
attribute [local instance] InnerProductSpace.complexToReal

/-- Choose the observation offset before the smear. At each degree,
contract only the spectator values to the smallest offset. The common
spatial chart restricts the local identities without cutting any jet. -/
theorem firstLiftOfDegrees
    (degree : ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
      (q : (_ : M.Site) × (Fin 3 → ℤ)) (r₀ s₀ : ℝ), TwoHoleCentreData M c q r₀ s₀ →
      ∀ (d : ℕ) (ε : ℝ), 0 < ε → ε < 1/2 →
      let R := crystalNucleus M q
      let Z := centreCharge M c
      let ζ : ℝ := M.charge q.1
      ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ x > (0:ℝ), x ≤ r₀ ∧ ∃ y > (0:ℝ), y ≤ s₀ ∧
      ∃ ρ₀ > (0:ℝ), ∃ o > (0:ℝ), ∀ (μ : NeutralSmear) {ρ : ℝ},
        GreenSmear ρ μ.profile → ρ ≤ ρ₀ →
      ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ l ≥ N,
      ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (i : Fin (2*d+1)),
        ∀ wt : TwoHoleWeightW1, ∃ V, TopZeroChartJet (d := d) (d+3) C x y (fun z =>
          E.twoHolePhysicalSmoothMask c R (2*δ)
            (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) wt
              (E.twoHoleLiftedMode hn c R Z ζ d i z))) V) :
    twoHole_firstLiftLevel_statement := by
  intro Λ M c q r₀ s₀ hc m ε he gap R Z ζ
  let I := Fin (m+1)
  let small := fun f : I → ℝ =>
    Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) f
  have pos {f : I → ℝ} (h : ∀ j, 0 < f j) : 0 < small f :=
    (Finset.lt_inf'_iff _).mpr fun j _ => h j
  have le (f : I → ℝ) (j : I) : small f ≤ f j := Finset.inf'_le _ (Finset.mem_univ j)
  choose t ht charts using fun j : I => degree M c q r₀ s₀ hc j.val ε he gap
  refine ⟨small t, pos ht, ?_⟩
  intro δ hδ width
  choose x hx xr y hy ys a ha o ho cells using fun j : I =>
    charts j δ hδ (width.trans (le t j))
  refine ⟨small x, pos hx, (le x 0).trans (xr 0), small y, pos hy, (le y 0).trans (ys 0),
    small a, pos ha, small o, pos ho, ?_⟩
  intro μ ρ hμ hρ
  choose N C hC family using fun j : I => cells j μ hμ (hρ.trans (le a j))
  let cap := Finset.univ.sup' Finset.univ_nonempty C
  have cost (j : I) : C j ≤ cap := Finset.le_sup' _ (Finset.mem_univ j)
  refine ⟨Finset.univ.sup N, cap, (hC 0).trans (cost 0), ?_⟩
  intro l late hl E hn S K J d hd i wt W
  let j : I := ⟨d, Nat.lt_succ_of_le hd⟩
  have large := (Finset.le_sup (f := N) (Finset.mem_univ j)).trans late
  obtain ⟨V, kin, size, ⟨p, radial⟩, value⟩ := family j l large hl E hn i wt
  obtain ⟨T, hT, act⟩ := weightRadiusContraction E μ hμ c R Z ζ
    (show small o + ρ ≤ o j + ρ from add_le_add (le o j) le_rfl) wt
  refine ⟨fun u v z => T (V u v z), kin.map_clm T, ?_, ⟨fun z => T (p z), ?_⟩, ?_⟩
  · exact (kin.normSq_map_le T hT).trans (size.trans (pow_le_pow_left₀ (hC j) (cost j) 2))
  · filter_upwards [radial] with z hz
    exact congrArg (fun a => T a) hz
  · filter_upwards [value] with z hz ix iy
    exact (congrArg (fun a => T a)
      (hz (ball_subset_ball (le x j) ix) (ball_subset_ball (le y j) iy))).trans (act (2*δ) _)

/-- Use the two X gains at each degree with the same tail hypothesis. -/
theorem firstLiftFromTail (h2B : twoHole_conormal_tail_2B_statement) :
    twoHole_firstLiftLevel_statement :=
  firstLiftOfDegrees (uniformDegreeLift h2B)

end ThermalCrystals.Ground.ColdGain
