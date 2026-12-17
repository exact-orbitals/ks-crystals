import ThermalCrystals.Ground.GenericAngularTransverseDomain
import ThermalCrystals.Ground.TwoHoleTailWeakSection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Countable tests for the full physical transverse jet

The physical transverse graph is closed in the Hilbert space of one spectator
form coordinate and all three kinetic derivatives. Its individual projections
into a pair of kinetic coordinates are not used as closed graphs. The two
interfaces below let a weak-limit argument work with the full jet and project
back to the directional memberships used by an angular energy section.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volY" => (volume : Measure Phys)

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A transverse form coordinate and all three derivatives define a full jet.
The full graph condition is equivalent to the three projected conditions when
the kinetic vector is the image of that form coordinate. -/
theorem chart_jet_mem_iff (E : Q →L[ℂ] Lp K 2 volY) (inj : Function.Injective E)
    (q : Q) (d : Fin 3 → Lp K 2 volY) :
    WithLp.toLp 2 (q, WithLp.toLp 2 d) ∈ graph E ↔
      ∀ i, (E q, d i) ∈ (chart E inj).fibre.derivativeGraph i := by
  let w : Jet Q K := WithLp.toLp 2 (q, WithLp.toLp 2 d)
  change w ∈ graph E ↔ _
  constructor
  · intro hw i
    exact ⟨⟨w, hw⟩, rfl⟩
  · intro h
    let G := chart E inj
    obtain ⟨w₀, hw₀⟩ := h 0
    have hw₀q : G.spectator w₀ = q := by
      apply inj
      exact congrArg Prod.fst hw₀
    have hwd (i : Fin 3) : G.dy i w₀ = d i := by
      obtain ⟨wi, hwi⟩ := h i
      have hwiq : G.spectator wi = q := by
        apply inj
        exact congrArg Prod.fst hwi
      have e : wi = w₀ := G.spec_inj (hwiq.trans hw₀q.symm)
      exact e ▸ congrArg Prod.snd hwi
    apply (mem_graph_iff E w).mpr
    have hgrad := chart_weak E inj w₀
    change HasHilbertWeakGradient (fun y => (E (G.spectator w₀)) y) (fun i y => (G.dy i w₀) y) at hgrad
    have hqd : HasHilbertWeakGradient (fun y => (E q) y) (fun i y => d i y) := by
      simpa only [hw₀q, hwd] using hgrad
    simpa only [w, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, WithLp.ofLp_toLp] using hqd

/-- Countably many orthogonality tests characterize the closed full transverse
graph. These tests use the form coordinate and all derivative coordinates. -/
theorem graph_countable_tests [TopologicalSpace.SeparableSpace (Jet Q K)]
    (E : Q →L[ℂ] Lp K 2 volY) :
    ∃ c : ℕ → Jet Q K, ∀ w : Jet Q K, w ∈ graph E ↔ ∀ m, ⟪c m, w⟫_ℂ = 0 := by
  let S := graph E
  let d := TopologicalSpace.denseSeq Sᗮ
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Sᗮ
  refine ⟨fun m => (d m : Jet Q K), fun w => ?_⟩
  change w ∈ S ↔ _
  have closed : w ∈ S ↔ w ∈ (Sᗮ)ᗮ := by
    rw [S.orthogonal_orthogonal]
  refine closed.trans (((Sᗮ).mem_orthogonal w).trans ?_)
  constructor
  · intro hw m
    exact hw (d m) (d m).property
  · intro hw a ha
    exact hd.induction_on (p := fun v : Sᗮ => ⟪(v : Jet Q K), w⟫_ℂ = 0) ⟨a, ha⟩
      (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const) hw

/-- Weakly convergent form and derivative coordinates retain the full jet
condition. This uses the same two L² limits already selected by Route B. -/
theorem graph_jet_of_weakTo [TopologicalSpace.SeparableSpace (Jet Q K)]
    (E : Q →L[ℂ] Lp K 2 volY)
    {q : ℕ → Lp Q 2 volY} {q' : Lp Q 2 volY}
    {d : ℕ → Lp (PiLp 2 (fun _ : Fin 3 => Lp K 2 volY)) 2 volY}
    {d' : Lp (PiLp 2 (fun _ : Fin 3 => Lp K 2 volY)) 2 volY}
    (hq : WeakTo q q') (hd : WeakTo d d')
    (mem : ∀ n, ∀ᵐ x ∂volY, WithLp.toLp 2 (q n x, d n x) ∈ graph E) :
    ∀ᵐ x ∂volY, WithLp.toLp 2 (q' x, d' x) ∈ graph E := by
  obtain ⟨c, hc⟩ := graph_countable_tests E
  have each : ∀ m, ∀ᵐ x ∂volY, ⟪(c m).fst, q' x⟫_ℂ + ⟪(c m).snd, d' x⟫_ℂ = 0 := by
    intro m
    let T₁ := (innerSL ℂ (c m).fst).compLpL 2 volY
    let T₂ := (innerSL ℂ (c m).snd).compLpL 2 volY
    have zero : ∀ n, T₁ (q n) + T₂ (d n) = 0 := fun n => Lp.ext (by
      filter_upwards [(innerSL ℂ (c m).fst).coeFn_compLpL (q n),
        (innerSL ℂ (c m).snd).coeFn_compLpL (d n), Lp.coeFn_add (T₁ (q n)) (T₂ (d n)),
        Lp.coeFn_zero ℂ 2 volY, mem n] with x h1 h2 h3 h4 h5
      rw [h3, Pi.add_apply, h1, h2, h4, innerSL_apply_apply, innerSL_apply_apply]
      exact (WithLp.prod_inner_apply (c m) (WithLp.toLp 2 (q n x, d n x))).symm.trans
        ((hc _).mp h5 m))
    have lim := (hq.map T₁).add (hd.map T₂)
    simp only [zero] at lim
    have e : T₁ q' + T₂ d' = 0 := ((weakTo_const 0).unique lim).symm
    have h5 : ⇑(T₁ q' + T₂ d') =ᵐ[volY] ⇑(0 : Lp ℂ 2 volY) := by rw [e]
    filter_upwards [(innerSL ℂ (c m).fst).coeFn_compLpL q', (innerSL ℂ (c m).snd).coeFn_compLpL d',
      Lp.coeFn_add (T₁ q') (T₂ d'), Lp.coeFn_zero ℂ 2 volY, h5] with x h1 h2 h3 h4 h5
    rw [h3, Pi.add_apply, h1, h2, h4] at h5
    simpa [innerSL_apply_apply] using h5
  filter_upwards [ae_all_iff.mpr each] with x hx
  refine (hc _).mpr (fun m => ?_)
  rw [WithLp.prod_inner_apply]
  exact hx m

/-- Recover the directional memberships for a physical angular section after
the form and derivative components have passed to weak limits. -/
theorem chart_dy_of_weakTo [TopologicalSpace.SeparableSpace (Jet Q K)]
    (E : Q →L[ℂ] Lp K 2 volY) (inj : Function.Injective E)
    {q : ℕ → Lp Q 2 volY} {q' : Lp Q 2 volY}
    {d : ℕ → Lp (PiLp 2 (fun _ : Fin 3 => Lp K 2 volY)) 2 volY}
    {d' : Lp (PiLp 2 (fun _ : Fin 3 => Lp K 2 volY)) 2 volY}
    {v : ℕ → Phys → Lp K 2 volY} {v' : Phys → Lp K 2 volY}
    (hq : WeakTo q q') (hd : WeakTo d d')
    (coe : ∀ n, ∀ᵐ x ∂volY, E (q n x) = v n x) (coe' : ∀ᵐ x ∂volY, E (q' x) = v' x)
    (mem : ∀ n i, ∀ᵐ x ∂volY, (v n x, d n x i) ∈ (chart E inj).fibre.derivativeGraph i) :
    ∀ i, ∀ᵐ x ∂volY, (v' x, d' x i) ∈ (chart E inj).fibre.derivativeGraph i := by
  have whole (n : ℕ) : ∀ᵐ x ∂volY, WithLp.toLp 2 (q n x, d n x) ∈ graph E := by
    filter_upwards [coe n, ae_all_iff.mpr (mem n)] with x ex hx
    apply (chart_jet_mem_iff E inj (q n x) (fun i => d n x i)).mpr
    intro i
    simpa only [ex] using hx i
  have lim := graph_jet_of_weakTo E hq hd whole
  intro i
  filter_upwards [lim, coe'] with x hx ex
  have hi := (chart_jet_mem_iff E inj (q' x) (fun j => d' x j)).mp hx i
  simpa only [ex] using hi

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
