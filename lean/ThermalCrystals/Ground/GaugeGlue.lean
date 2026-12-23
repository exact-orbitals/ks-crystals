module

public import ThermalCrystals.Ground.Occupation

/-!
# Local constants on the primitive cell

A real function that is almost everywhere constant near every point of the cell is almost
everywhere one constant, because nonempty open sets have positive measure and the cell is
connected. It follows that `f` is almost everywhere constant if `(f(x) - f(y)) K(x, y) = 0` almost
everywhere for a continuous kernel `K` without zeros on the diagonal.
-/

open MeasureTheory Filter Set Topology

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

/-- A function that is almost everywhere constant near each point of the connected
compact cell is almost everywhere constant. -/
theorem ae_const_of_local {f : Cell → ℝ}
    (h : ∀ x : Cell, ∃ U : Set Cell, IsOpen U ∧ x ∈ U ∧
      ∃ c : ℝ, ∀ᵐ y ∂μcell.restrict U, f y = c) :
    ∃ c : ℝ, f =ᵐ[μcell] fun _ => c := by
  choose U hU hxU c hc using h
  have hloc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(hU x).mem_nhds (hxU x)] with y hy
    have hopen : IsOpen (U x ∩ U y) := (hU x).inter (hU y)
    have hpos : μcell (U x ∩ U y) ≠ 0 :=
      (hopen.measure_pos μcell ⟨y, hy, hxU y⟩).ne'
    have h1 : ∀ᵐ z ∂μcell.restrict (U x ∩ U y), f z = c x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hc x)
    have h2 : ∀ᵐ z ∂μcell.restrict (U x ∩ U y), f z = c y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hc y)
    have : (ae (μcell.restrict (U x ∩ U y))).NeBot := ae_restrict_neBot.mpr hpos
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    rw [← hz1, ← hz2]
  have hconst : ∀ x, c x = c 0 := fun x => hloc.apply_eq_of_preconnectedSpace x 0
  refine ⟨c 0, ?_⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  have hall : ∀ᵐ y ∂μcell.restrict (⋃ i ∈ t, U i), f y = c 0 := by
    rw [ae_restrict_biUnion_finset_iff]
    intro i _
    simpa only [hconst i] using hc i
  have huniv : (⋃ i ∈ t, U i) = univ := univ_subset_iff.mp ht
  rw [huniv, Measure.restrict_univ] at hall
  exact hall

/-- A real function whose differences commute with a continuous kernel that does not vanish on
the diagonal is almost everywhere constant. -/
theorem ae_const_of_kernel {f : Cell → ℝ} {K : Cell × Cell → ℂ} (hK : Continuous K)
    (h0 : ∀ x, K (x, x) ≠ 0)
    (hf : ∀ᵐ p ∂(μcell.prod μcell), ((f p.1 : ℂ) - f p.2) * K p = 0) :
    ∃ c : ℝ, f =ᵐ[μcell] fun _ => c := by
  refine ae_const_of_local fun x₀ => ?_
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    ((isOpen_ne_fun hK continuous_const).mem_nhds (h0 x₀))
  obtain ⟨T, hT, hTo, hx₀⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  have hswap : ∀ᵐ y ∂μcell, ∀ᵐ x ∂μcell, ((f x : ℂ) - f y) * K (x, y) = 0 :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf)
  have : (ae (μcell.restrict T)).NeBot :=
    ae_restrict_neBot.mpr (hTo.measure_pos μcell ⟨x₀, hx₀⟩).ne'
  obtain ⟨y, hy, hyT⟩ := ((ae_restrict_of_ae hswap).and
    (ae_restrict_mem hTo.measurableSet)).exists
  refine ⟨T, hTo, hx₀, f y, ?_⟩
  filter_upwards [ae_restrict_of_ae hy, ae_restrict_mem hTo.measurableSet] with x hx hxT
  have hne : K (x, y) ≠ 0 := hUV ⟨(hT hxT).1, (hT hyT).2⟩
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hne)

end ThermalCrystals.Ground
