import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputRegularized

/-! One fixed pair of representatives for the entire regularization
sequence. Use the statement evaluation on the x plateau and the
ordinary joint kinetic representative outside it. This preserves
the full y row on almost every x slice. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

variable {K Q V : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The kinetic representative agrees on the whole fibre with the
column used for the x derivative. Both chart radii are explicit. -/
def PhysicalStatementSlot (ev : V →L[ℂ] K) (c : Lp (Lp K 2 μ) 2 μ)
    (r s a price : ℝ) : Prop :=
  ∃ (u : Phys × Phys → K) (v : Phys × Phys → V), MemLp u 2 ν ∧ MemLp v 2 ν ∧
    (∀ᵐ x ∂μ, ⇑(c x) =ᵐ[μ] fun y => u (x,y)) ∧
    (∀ᵐ z ∂ν, z.1 ∈ ball (0:Phys) r → z.2 ∈ ball (0:Phys) s → ev (v z) = u z) ∧
    ∀ n : ℕ, (∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) s, ENNReal.ofReal
      ((angularWeight a (1 / ((n:ℝ)+1)) ‖z.1‖)^2 *
        (‖u z‖^2 / ‖z.1‖^2 + ‖v z‖^2)) ∂ν) ≤ ENNReal.ofReal price

private theorem output_joint [TopologicalSpace.SeparableSpace K]
    (r : ℝ) (c : Lp (Lp K 2 μ) 2 μ) (f : Phys × Phys → K) (mf : MemLp f 2 ν)
    (onCore : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ ball (0:Phys) r → f (x,y) = c x y) :
    ∃ u : Phys × Phys → K, MemLp u 2 ν ∧
      (∀ᵐ x ∂μ, ⇑(c x) =ᵐ[μ] fun y => u (x,y)) ∧
      ∀ (z : Phys × Phys), z.1 ∈ ball (0:Phys) r → f z = u z := by
  classical
  obtain ⟨g, _, mg, hg⟩ := jointRepresentative_uncurry_holds K c
  let X : Set (Phys × Phys) := Prod.fst ⁻¹' ball (0:Phys) r
  have mX : MeasurableSet X := measurable_fst measurableSet_ball
  let u := fun z => X.indicator f z + Xᶜ.indicator g z
  have eq (z : Phys × Phys) (hz : z ∈ X) : f z = u z := by
    simp [u, Set.indicator, hz]
  refine ⟨u, (mf.indicator mX.nullMeasurableSet).add (mg.indicator mX.compl.nullMeasurableSet), ?_, eq⟩
  filter_upwards [hg, onCore] with x hx h
  filter_upwards [hx, h] with y hy core
  by_cases hz : (x,y) ∈ X
  · exact (core hz).symm.trans (eq (x,y) hz)
  · simpa [u, Set.indicator, hz] using hy

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

set_option maxHeartbeats 600000 in
theorem physical_output_slot [TopologicalSpace.SeparableSpace K]
    {Y : Set Phys} {mY : MeasurableSet Y} {k : ℕ} {a B C : ℝ}
    {A : AngularEnergyFibre (Lp K 2 μ) (supported Q mY) 3}
    (D : AngularEnergySection A k a 1) (hB : 0 ≤ B)
    (r s : ℝ) (flat : ∀ x ∈ ball (0:Phys) r, D.χ ‖x‖ = 1)
    (ev : V →L[ℂ] K) (v : Phys × Phys → V) (mv : MemLp v 2 ν)
    (read : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      (x ∈ ball (0:Phys) r → ev (v (x,y)) = D.J (angularTail k D.u x) y) ∧
      ‖v (x,y)‖^2 ≤ B * ‖(physicalBareForm D x).val y‖^2)
    (paid : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ d : AngularEnergySection A k a δ,
      d.u = D.u ∧ d.J = D.J ∧ d.χ = D.χ ∧ d.energy ≤ C) :
    PhysicalStatementSlot ev (D.J.compLp (angularTail k D.u)) r s a (max 1 B * C) := by
  obtain ⟨u, mu, joint, core⟩ := output_joint r (D.J.compLp (angularTail k D.u))
    (fun z => ev (v z)) (ev.comp_memLp' mv) (by
      filter_upwards [read, D.J.coeFn_compLp (angularTail k D.u)] with x hx hj
      filter_upwards [hx] with y hy inside
      rw [hj]
      exact hy.1 inside)
  refine ⟨u, v, mu, mv, joint, ae_of_all _ (fun z h _ => core z h), ?_⟩
  intro n
  let δ := 1 / ((n:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have small : δ ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  obtain ⟨d, hu, hj, hc, he⟩ := paid δ hd small
  have same := physical_bare_form_unique d D hd zero_lt_one hu hj hc
  refine physical_output_regularized d hd hB he r s (fun x h => by rw [hc]; exact flat x h)
    u v mu mv ?_
  filter_upwards [read, same] with x hx hs
  filter_upwards [hx] with y hy inside _inner
  rw [hs, hu, hj]
  exact ⟨(core (x,y) inside).symm.trans (hy.1 inside), hy.2⟩

end ThermalCrystals.Ground.ColumnEngine
