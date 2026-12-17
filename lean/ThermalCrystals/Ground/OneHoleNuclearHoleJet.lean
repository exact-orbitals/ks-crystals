import ThermalCrystals.Ground.OneHoleNuclearJetProp

/-! # Vanishing at a chart inside the one-hole mask -/

noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- If the promoted spectator is in the chart ball, the square of the remaining-spectator
multiplier is the count of *all* spectators in that ball. -/
theorem oneHoleNuclear_restWeight_sq_eq_count {S : Lattice} {n m : ℕ} (hn : n = m + 1)
    (c : Phys) (r : ℝ) {θ : Cell} (hθ : θ ∈ radialCoreBall S c r) (p : ColumnIndex' m) :
    nuclearRestCountSymbol S m c r p ^ 2 =
      taggedCount (radialCoreBall S c r) (singleSelectionMap hn (θ, p)).2.2 := by
  classical
  let U := radialCoreBall S c r
  let f : Cell → ℝ := U.indicator (fun _ => 1)
  have hf (x : Cell) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hcount {N : ℕ} (q : Fin N → Cell × Fin 2) :
      taggedCount U q = ∑ i : Fin N, f (q i).1 := by
    simp [taggedCount, regionTagCount, f, Set.indicator, Finset.sum_boole]
  have hfirst : f θ = 1 := Set.indicator_of_mem hθ _
  rw [nuclearRestCountSymbol, Real.sq_sqrt (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
    hf (p.2.2.2 i).1)), hcount]
  subst n
  rw [Fin.sum_univ_succ]
  simp only [singleSelectionMap, tagJoin_apply, Fin.cast_refl, id_eq, Fin.cons_zero,
    Fin.cons_succ, hfirst]

/-- The promoted slice vanishes almost everywhere on the projected hole. -/
theorem oneHoleNuclear_singleSelection_zero_on_hole {S : Lattice} {n m : ℕ}
    (hn : n = m + 1) {c : Phys} {r : ℝ} {v : ColumnSpace S n}
    (hv : ∀ᵐ p ∂columnMeasure S n, v p ≠ 0 → taggedCount (radialCoreBall S c r) p.2.2 = 0) :
    ∀ᵐ θ ∂cellMeasure S, θ ∈ radialCoreBall S c r → singleSelection S hn v θ = 0 := by
  have hmap := ae_singleSelectionMap (S := S) hn hv
  filter_upwards [hmap, ae_memLp_singleSelectionFun S hn v] with θ hmapθ hmem
  intro hθ
  apply Lp.ext
  filter_upwards [hmapθ, coeFn_curryL2 hmem, Lp.coeFn_zero ℂ 2 (columnMeasure' S m)] with p hp hs hz
  have hvz : v (singleSelectionMap hn (θ, p)) = 0 := by
    by_contra hne
    have hpzero := hp hne
    have hslot : ((singleSelectionMap hn (θ, p)).2.2 (tagSlot hn)).1 ∈ radialCoreBall S c r := by
      simpa only [singleSelectionMap, tagJoin_tagSlot] using hθ
    have hpos : 0 < taggedCount (radialCoreBall S c r) (singleSelectionMap hn (θ, p)).2.2 := by
      classical
      unfold taggedCount regionTagCount
      exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨tagSlot hn, by simpa using hslot⟩)
    exact hpos.ne' hpzero
  have hs' : singleSelection S hn v θ p = singleSelectionFun S hn v θ p := hs
  rw [hs', hz]
  simp [singleSelectionFun, hvz]

/-- A hole containing a neighbourhood of the chart gives a zero weighted order-one jet. -/
theorem oneHoleNuclear_zero_jet_of_open_hole {S : Lattice} {n m : ℕ}
    (hn : n = m + 1) {c : Phys} {r r₀ : ℝ} {v : ColumnSpace S n}
    (hr : 2 * r₀ < r) (hv : ∀ᵐ p ∂columnMeasure S n, v p ≠ 0 → taggedCount (radialCoreBall S c r) p.2.2 = 0) :
    OneHoleNuclearSliceJetBound S hn 1 c r₀ 0 v := by
  let J : List (Fin 3) → Phys → ColumnSpace' S m := fun _ _ => 0
  have hJ : IsHilbertSobolevJetOn (ball c r) 1 J := by
    constructor
    · intro w hw
      exact MemLp.zero
    · intros
      simp [J]
  refine oneHoleNuclearSliceJetBound_of_ae S hn 1 c r₀ 0 v isOpen_ball
    (closedBall_subset_ball hr) hJ ?_ ?_
  · filter_upwards [ae_restrict_of_ae (ae_cellPoint_of_ae_cellMeasure S
      (oneHoleNuclear_singleSelection_zero_on_hole hn hv)),
      ae_restrict_mem (μ := (volume : Measure Phys)) measurableSet_closedBall] with x hx hxc
    have hxe : Transport.cellPoint S x ∈ radialCoreBall S c r :=
      ⟨x, closedBall_subset_closedBall hr.le hxc, rfl⟩
    simp [J, hx hxe]
  · simp [J]

end ThermalCrystals.Ground
