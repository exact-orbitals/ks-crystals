module

public import ThermalCrystals.ElectronCount
public import ThermalCrystals.LocalGibbsAcceptedMass
public import ThermalCrystals.LabelSplit

/-! The event that a ball contains many electrons, as a disjoint union over the set of labels that
lie in the ball. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace ThermalCrystals.Crowding
open Interacting

/-- A set of labels with at least two and at least `K` elements. -/
abbrev CrowdedLabels (N : ℕ) (K : ℝ) :=
  {I : Finset (Fin N) // 2 ≤ innerCount I ∧ K ≤ (innerCount I:ℝ)}

/-- An enumeration of the labels with those in `I` first. -/
def placementChart {N : ℕ} {K : ℝ} (I : CrowdedLabels N K) :
    Fin (innerCount I.val-2+2) ⊕ Fin (outerCount I.val) ≃ Fin N :=
  ((finCongr (Nat.sub_add_cancel I.property.1)).sumCongr (Equiv.refl _)).trans (maskChart I.val)

theorem placementChart_labels {N : ℕ} {K : ℝ} (I : CrowdedLabels N K) :
    insideLabels (placementChart I) = I.val := by
  classical
  let e := placementChart I
  ext j
  obtain ⟨a,rfl⟩ := e.surjective j
  cases a with
  | inl i =>
    exact iff_of_true (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      (((Fintype.equivFin {k : Fin N // k ∈ I.val}).symm (Fin.cast (Nat.sub_add_cancel I.property.1) i)).property)
  | inr i =>
    apply iff_of_false _ (((Fintype.equivFin {k : Fin N // k ∉ I.val}).symm i).property)
    rintro h
    obtain ⟨s,_,eq⟩ := Finset.mem_image.mp h
    have h := e.injective eq
    cases h

/-- The configurations for which exactly the labels in `I` lie in the set and the inside electrons
are in the event `E`. -/
def placementEvent {N : ℕ} {K : ℝ} (gate : Set Cell) (E : ∀ n, Set (SectorConfig n))
    (I : CrowdedLabels N K) : Set (SectorConfig N) :=
  acceptedChamber (placementChart I) gate (E _)

theorem placementEvent_iff {N : ℕ} {K : ℝ} (gate : Set Cell) (E : ∀ n, Set (SectorConfig n))
    (I : CrowdedLabels N K) (x : SectorConfig N) :
    x ∈ placementEvent gate E I ↔ x ∈ labelRegion I.val gate ∧
      (fun i => x (placementChart I (.inl i))) ∈ E _ := by
  let e := placementChart I
  let q := (chamberJoin e).symm x
  have chart := chamberJoin_mem_labelChamber e gate q
  rw [show chamberJoin e q=x from (chamberJoin e).apply_symm_apply x,placementChart_labels] at chart
  change (q.1 ∈ E _ ∧ q.1 ∈ chamberPositions gate) ∧ q.2 ∈ chamberPositions gateᶜ ↔ _
  have readback : q.1 = fun i => x (e (.inl i)) := rfl
  constructor
  · rintro ⟨⟨accept,ins⟩,out⟩
    exact ⟨chart.mpr ⟨ins,out⟩,readback ▸ accept⟩
  · rintro ⟨ch,accept⟩
    exact ⟨⟨readback.symm ▸ accept,(chart.mp ch).1⟩,(chart.mp ch).2⟩

/-- If every configuration in `H` has at least `K` electrons in the set and these satisfy the
condition `E`, then `H` is contained in the union of these events, and the measure of the union is
the sum of the measures. -/
theorem window_placement_mass_by_chart {N : ℕ} {K : ℝ} (hK : 2≤K) (gate : Set Cell) (mg : MeasurableSet gate)
    (E : ∀ n, Set (SectorConfig n)) (mE : ∀ n, MeasurableSet (E n)) (μ : Measure (SectorConfig N))
    {H : Set (SectorConfig N)}
    (cover : ∀ x ∈ H, K ≤ electronCount gate x ∧ ∀ I : CrowdedLabels N K,
      (∀ i, (x (placementChart I (.inl i))).1 ∈ gate) →
      (fun i => x (placementChart I (.inl i))) ∈ E _) :
    let Ω := ⋃ I : CrowdedLabels N K, placementEvent gate E I
    MeasurableSet Ω ∧ H ⊆ Ω ∧ μ Ω = ∑' I : CrowdedLabels N K, μ (placementEvent gate E I) := by
  classical
  intro Ω
  have meas (I : CrowdedLabels N K) : MeasurableSet (placementEvent gate E I) :=
    measurableSet_acceptedChamber _ mg (mE _)
  have dis : Pairwise fun I J : CrowdedLabels N K => Disjoint (placementEvent gate E I) (placementEvent gate E J) := by
    intro I J ne
    apply Set.disjoint_left.mpr
    intro x xi xj
    have hi := ((placementEvent_iff gate E I x).1 xi).1
    have hj := ((placementEvent_iff gate E J x).1 xj).1
    apply ne
    apply Subtype.ext
    ext i
    exact (hi i).symm.trans (hj i)
  refine ⟨MeasurableSet.iUnion meas,?_,measure_iUnion dis meas⟩
  intro x hx
  obtain ⟨many,pass⟩ := cover x hx
  let M := univ.filter fun i : Fin N => (x i).1 ∈ gate
  have card : (innerCount M:ℝ) = electronCount gate x := by
    change (Fintype.card (↥M):ℝ) = (M.card:ℝ)
    rw [Fintype.card_coe]
  have htwo : 2 ≤ innerCount M := by exact_mod_cast (show (2:ℝ) ≤ innerCount M by linarith)
  let I : CrowdedLabels N K := ⟨M,htwo,card.symm ▸ many⟩
  apply mem_iUnion.mpr
  refine ⟨I,(placementEvent_iff gate E I x).2 ⟨?_,?_⟩⟩
  · intro i; simp [I,M]
  · let e := placementChart I
    let pick : Fin (innerCount M-2+2) ↪ Fin N := ⟨fun i => e (.inl i),
      fun i j eq => Sum.inl.inj (e.injective eq)⟩
    apply pass I
    intro i
    have idx : pick i ∈ insideLabels e := Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [placementChart_labels] at idx
    exact (mem_filter.mp idx).2

/-- The same statement with the condition `E` assumed for every injective list of electrons in the
set. -/
theorem window_placement_mass_two {N : ℕ} {K : ℝ} (hK : 2≤K) (gate : Set Cell) (mg : MeasurableSet gate)
    (E : ∀ n, Set (SectorConfig n)) (mE : ∀ n, MeasurableSet (E n)) (μ : Measure (SectorConfig N))
    {H : Set (SectorConfig N)}
    (cover : ∀ x ∈ H, K ≤ electronCount gate x ∧ ∀ {n : ℕ} (e : Fin n ↪ Fin N),
      (∀ i, (x (e i)).1 ∈ gate) → (fun i => x (e i)) ∈ E n) :
    let Ω := ⋃ I : CrowdedLabels N K, placementEvent gate E I
    MeasurableSet Ω ∧ H ⊆ Ω ∧ μ Ω = ∑' I : CrowdedLabels N K, μ (placementEvent gate E I) :=
  window_placement_mass_by_chart hK gate mg E mE μ fun x hx =>
    ⟨(cover x hx).1,fun I hi => (cover x hx).2
      ⟨fun i => placementChart I (.inl i),fun _ _ eq => Sum.inl.inj ((placementChart I).injective eq)⟩ hi⟩

end ThermalCrystals.Crowding
