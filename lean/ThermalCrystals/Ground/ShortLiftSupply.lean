import ThermalCrystals.Ground.ShortLiftScale

/-! Choose one chart before retaining any modes. The supplied bounds
and the volume threshold may depend on the degree. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport

private theorem common_radius {m : ℕ} (a : Fin (m+1) → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ r > (0 : ℝ), ∀ i, r ≤ a i := by
  obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  exact ⟨a j,ha j,fun i => least i (Finset.mem_univ i)⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)

/-- Intersect the two physical widths and the finite set of degrees
once. The retained sequence and its further refinements are arbitrary. -/
theorem common_lift (source : T.degreeSupply) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {t : ℝ}, GreenSmear t η.profile → t ≤ a →
      ∀ {L : ℝ}, L ≤ a → ∀ {φ : ℕ → ℕ}, StrictMono φ → T.liftEnergy s L φ := by
  let I := Fin (2*T.q+8+1)
  choose width pos run using fun e : I => T.lift_scale source e.val
  obtain ⟨s₀,hs₀,small⟩ := common_radius width pos
  refine ⟨s₀,hs₀,?_⟩
  intro s hs cut
  choose r hr outer using fun e : I => run e s hs (cut.trans (small e))
  choose u hu innerJet using fun e : I =>
    run e (s/4) (by positivity) ((by linarith : s/4 ≤ s).trans (cut.trans (small e)))
  obtain ⟨a,ha,tiny⟩ := common_radius (fun e => min (r e) (u e)) (fun e => lt_min (hr e) (hu e))
  refine ⟨a,ha,?_⟩
  intro η t hη ht L hL φ mono d hd i
  let e : I := ⟨d,Nat.lt_succ_of_le hd⟩
  obtain ⟨leR,leU⟩ := le_min_iff.mp (tiny e)
  obtain ⟨B,hB,after⟩ := outer e η hη (ht.trans leR)
  obtain ⟨D,hD,before⟩ := innerJet e η hη (ht.trans leU)
  refine ⟨max B D,?_⟩
  filter_upwards [mono.tendsto_atTop.eventually before,mono.tendsto_atTop.eventually after] with n hi ho
  obtain ⟨V,v⟩ := hi i (hL.trans leU)
  obtain ⟨W,w⟩ := ho i (hL.trans leR)
  rw [show 2 * (s / 4) = s / 2 by ring] at v
  exact ⟨⟨V,v.1,v.2.1.trans (pow_le_pow_left₀ hD (le_max_right B D) 2),v.2.2⟩,
    ⟨W,w.1,w.2.1.trans (pow_le_pow_left₀ hB (le_max_left B D) 2),w.2.2⟩⟩

end ThermalCrystals.Ground.CFinalGDRetained
