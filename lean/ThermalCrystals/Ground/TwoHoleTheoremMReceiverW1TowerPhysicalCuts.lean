import ThermalCrystals.Ground.FirstLiftDerivativeCuts

/-! # Nested supports for the field rectangle at every degree -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.LiftRegularity

/-- The inner product test uses χ and ω. The pair is read on the plateaus
of ξ and η. The ordered graph uses α and β on the original chart. -/
structure M1PhysicalCuts (d : ℕ) (r L : ℝ) where
  χ : Cutoff (2*d+3)
  ξ : Cutoff (2*d+3)
  ω : Cutoff 3
  η : Cutoff 3
  α : Cutoff (2*d+3)
  β : Cutoff 3
  ν : Cutoff 3
  sx : tsupport (⇑ξ) ⊆ ball 0 L
  sy : tsupport (⇑η) ⊆ ball 0 L
  sub : tsupport (⇑ω) ⊆ ball 0 (L/2)
  flat : ∀ y ∈ ball (0 : Space 3) (L/2), η y = 1
  px : ∀ x ∈ ball (0 : Space (2*d+3)) (L/2), ξ x = 1
  xs : tsupport (⇑χ) ⊆ ball 0 (L/2)
  ax : tsupport (⇑α) ⊆ ball 0 (r/2)
  ay : tsupport (⇑β) ⊆ ball 0 (r/4)
  pα : ∀ x ∈ ball (0 : Space (2*d+3)) (r/8), α x = 1
  pβ : ∀ y ∈ ball (0 : Space 3) (r/8), β y = 1
  ht : 0 < L/8
  χflat : ∀ x ∈ ball (0 : Space (2*d+3)) (L/8), χ x = 1
  ωflat : ∀ y ∈ tsupport (⇑ν), ω y = 1
  νflat : ∀ y ∈ ball (0 : Space 3) (L/8), ν y = 1

/-- No parameter of the cell or the smear enters the cutoffs. -/
theorem m1_physical_cuts (d : ℕ) {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    Nonempty (M1PhysicalCuts d r L) := by
  have ht : 0 < L/8 := by positivity
  obtain ⟨ξ,sx,_,px⟩ := firstLift_cut (2*d+3) (half_pos hL) (half_lt_self hL)
  obtain ⟨η,sy,_,py⟩ := firstLift_cut 3 (half_pos hL) (half_lt_self hL)
  obtain ⟨χ,xs,_,pχ⟩ := firstLift_cut (2*d+3) ht (show L/8 < L/2 by linarith)
  obtain ⟨ω,sub,_,pω⟩ := firstLift_cut 3 (show 0 < L/4 by positivity)
    (show L/4 < L/2 by linarith)
  obtain ⟨ν,sν,_,pν⟩ := firstLift_cut 3 ht (show L/8 < L/4 by linarith)
  obtain ⟨α,ax,_,pα⟩ := firstLift_cut (2*d+3) (show 0 < r/8 by positivity)
    (show r/8 < r/2 by linarith)
  obtain ⟨β,ay,_,pβ⟩ := firstLift_cut 3 (show 0 < r/8 by positivity)
    (show r/8 < r/4 by linarith)
  exact ⟨⟨χ,ξ,ω,η,α,β,ν,sx,sy,sub,fun y hy => (py y hy).eq_of_nhds,
    fun x hx => (px x hx).eq_of_nhds,xs,ax,ay,fun x hx => (pα x hx).eq_of_nhds,
    fun y hy => (pβ y hy).eq_of_nhds,ht,fun x hx => (pχ x hx).eq_of_nhds,
    fun y hy => (pω y (sν hy)).eq_of_nhds,fun y hy => (pν y hy).eq_of_nhds⟩⟩

end ThermalCrystals.Ground.LiftRegularity
