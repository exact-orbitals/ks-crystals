import ThermalCrystals.Ground.Occupation

/-!
# Gluing local constants on the connected primitive torus

Two topological steps of the target-local gauge argument:

* `ae_const_of_local`: a real function that is almost everywhere constant near every
  point of the cell is almost everywhere one constant. The constants agree on overlaps
  because nonempty open sets have positive Haar measure, and the cell is connected.
* `local_const_of_matrix`: if finitely many continuous functions `φ i` satisfy
  `f · φ i = ∑ l, M i l · φ l` almost everywhere, then `f` is almost everywhere constant
  near every point where some `φ i` does not vanish. The local ratio is continuous and
  takes values among the eigenvalues of `M`.
-/

open MeasureTheory Filter Set Topology

noncomputable section
namespace ThermalCrystals.Ground

instance : (μcell).IsOpenPosMeasure := by
  unfold μcell
  infer_instance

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

/-- Two continuous functions that agree almost everywhere on an open set agree there. -/
theorem eqOn_of_ae_restrict {U : Set Cell} (hU : IsOpen U) {g h : Cell → ℂ}
    (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (he : ∀ᵐ x ∂μcell.restrict U, g x = h x) : EqOn g h U :=
  Measure.eqOn_open_of_ae_eq he hU hg hh

/-- A scalar that turns a nonzero vector into its image under a square matrix is a root
of the characteristic polynomial. -/
theorem isRoot_charpoly_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {e : ι → ℂ} (he : e ≠ 0) {b : ℂ} (hb : M.mulVec e = b • e) :
    (M.charpoly).IsRoot b := by
  have hz : (Matrix.scalar ι b - M).mulVec e = 0 := by
    rw [Matrix.sub_mulVec, hb]
    simp [Matrix.scalar_apply]
  have hdet : (Matrix.scalar ι b - M).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨e, he, hz⟩
  rw [Polynomial.IsRoot, ← hdet, Matrix.eval_charpoly]

/-- Local constancy from a finite matrix identity. Nothing about the matrix is assumed. -/
theorem local_const_of_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → Cell → ℂ) (hφ : ∀ i, Continuous (φ i)) (M : Matrix ι ι ℂ) (f : Cell → ℝ)
    (heq : ∀ i, ∀ᵐ x ∂μcell, (f x : ℂ) * φ i x = ∑ l, M i l * φ l x)
    {x₀ : Cell} {i₀ : ι} (hx₀ : φ i₀ x₀ ≠ 0) :
    ∃ U : Set Cell, IsOpen U ∧ x₀ ∈ U ∧ ∃ c : ℝ, ∀ᵐ y ∂μcell.restrict U, f y = c := by
  let U₀ : Set Cell := {x | φ i₀ x ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne_fun (hφ i₀) continuous_const
  let r : ι → Cell → ℂ := fun i x => ∑ l, M i l * φ l x
  have hr : ∀ i, Continuous (r i) := fun i =>
    continuous_finsetSum _ fun l _ => continuous_const.mul (hφ l)
  let b : Cell → ℂ := fun x => r i₀ x / φ i₀ x
  have hb : ContinuousOn b U₀ :=
    (hr i₀).continuousOn.div (hφ i₀).continuousOn fun x hx => hx
  have hfb : ∀ᵐ x ∂μcell.restrict U₀, (f x : ℂ) = b x := by
    rw [ae_restrict_iff' (hU₀.measurableSet)]
    filter_upwards [heq i₀] with x hx hxU
    change (f x : ℂ) = r i₀ x / φ i₀ x
    rw [eq_div_iff hxU]
    exact hx
  have heig : ∀ x ∈ U₀, M.mulVec (fun i => φ i x) = b x • fun i => φ i x := by
    intro x hx
    funext i
    have hE : EqOn (fun y => b y * φ i y) (r i) U₀ := by
      apply eqOn_of_ae_restrict hU₀ (hb.mul (hφ i).continuousOn) (hr i).continuousOn
      filter_upwards [hfb, ae_restrict_of_ae (heq i)] with y hy hy'
      change b y * φ i y = r i y
      rw [← hy]
      exact hy'
    have := hE hx
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact this.symm
  let F : Set ℂ := {z | (M.charpoly).IsRoot z}
  have hF : F.Finite := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic M).ne_zero
  have hbF : ∀ x ∈ U₀, b x ∈ F := by
    intro x hx
    refine isRoot_charpoly_of_mulVec M (e := fun i => φ i x) ?_ (heig x hx)
    intro h0
    exact hx (congrFun h0 i₀)
  let t : Set ℂ := (F \ {b x₀})ᶜ
  have ht : IsOpen t := ((hF.subset sdiff_subset).isClosed).isOpen_compl
  let U : Set Cell := U₀ ∩ b ⁻¹' t
  have hU : IsOpen U := hb.isOpen_inter_preimage hU₀ ht
  have hx₀U : x₀ ∈ U := ⟨hx₀, fun h => h.2 rfl⟩
  have hbU : ∀ x ∈ U, b x = b x₀ := by
    intro x hx
    by_contra hne
    exact hx.2 ⟨hbF x hx.1, hne⟩
  have hfU : ∀ᵐ x ∂μcell.restrict U, (f x : ℂ) = b x₀ := by
    rw [ae_restrict_iff' hU.measurableSet]
    have h' := (ae_restrict_iff' hU₀.measurableSet).mp hfb
    filter_upwards [h'] with x hx hxU
    rw [hx hxU.1, hbU x hxU]
  refine ⟨U, hU, hx₀U, (b x₀).re, ?_⟩
  filter_upwards [hfU] with x hx
  have := congrArg Complex.re hx
  simpa using this

end ThermalCrystals.Ground
