import ThermalCrystals.Ground.ShortScalarRow

/-! Simultaneous representatives of the finite family of tested scalars. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Each test can start its energy estimate on a separate tail. Further
extractions preserve both the centred bounds and the physical representatives. -/
theorem scalar_family {ι : Type} [Finite ι] {e : ι → ℕ} {L : ℝ} (hL : 0 < L)
    (f : ∀ t, ℕ → Chart (e t) → ℂ)
    (rad : ∀ t n, TagRadialOn (f t n) (ball 0 L))
    (energy : ∀ t, ∃ N : ℕ, ∀ ν : ℕ → ℕ, StrictMono ν → (∀ n, N ≤ ν n) →
      TestedForm L (fun n => f t (ν n))) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ v : ∀ t, Row (e t) L,
      ∀ t n, (v t).u n =ᵐ[volume.restrict (ball 0 L)] f t (ν n) := by
  let P := fun (t : ι) (θ : ℕ → ℕ) => ∃ v : Row (e t) L,
    ∀ n, v.u n =ᵐ[volume.restrict (ball 0 L)] f t (θ n)
  have pick (t : ι) (θ : ℕ → ℕ) (hθ : StrictMono θ) :
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ P t (fun n => θ (χ n)) := by
    obtain ⟨N,form⟩ := energy t
    obtain ⟨K,hK⟩ := eventually_atTop.1 (hθ.tendsto_atTop.eventually (eventually_ge_atTop N))
    let σ := fun n : ℕ => n + K
    have hσ : StrictMono σ := fun _ _ h => Nat.add_lt_add_right h K
    have tested := form (θ ∘ σ) (hθ.comp hσ) (fun n => hK (σ n) (Nat.le_add_left _ _))
    obtain ⟨φ,hφ,v,rep⟩ := tested.row hL (fun n => rad t (θ (σ n)))
    exact ⟨σ ∘ φ,hσ.comp hφ,v,rep⟩
  have keep (t : ι) (θ χ : ℕ → ℕ) (hχ : StrictMono χ) (h : P t θ) :
      P t (fun n => θ (χ n)) := by
    obtain ⟨v,rep⟩ := h
    let u := fun n => v.u (χ n)
    have equi : EquicontinuousOn u (closedBall (0 : Chart (e t)) L) :=
      (equicontinuous_restrict_iff u).mp (((equicontinuous_restrict_iff v.u).mpr v.equi).comp χ)
    refine ⟨⟨u,equi,v.B,v.nonneg,fun n => v.bound (χ n),fun n => v.radial (χ n),
      fun y hy => (v.axis y hy).comp hχ.tendsto_atTop,?_⟩,fun n => rep (χ n)⟩
    intro ε hε
    filter_upwards [v.centred ε hε] with z hz
    exact fun δ hδ => hχ.tendsto_atTop.eventually (hz δ hδ)
  obtain ⟨ν,hν,all⟩ := exists_subseq_forall P pick keep id strictMono_id
  exact ⟨ν,hν,fun t => (all t).choose,fun t => (all t).choose_spec⟩

end ThermalCrystals.Ground.JOrigin
