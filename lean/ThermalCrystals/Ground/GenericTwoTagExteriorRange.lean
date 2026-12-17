import ThermalCrystals.Ground.GenericTwoTagExteriorOperator

/-! # Exact range of the exterior Hilbert graph in the physical two-tag fibre -/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private integrable_of_twoHole_slice_majorant from ThermalCrystals.Ground.TwoHoleColumnSum
open private slice_eq_ae from ThermalCrystals.Ground.GenericTwoTagExteriorHilbert
open private mask_fixed_iff from ThermalCrystals.Ground.GenericTwoTagExteriorOperator
open private kin_by_first from ThermalCrystals.Ground.TwoHoleMultiplierIMS

private theorem exists_column_of_slices {S : Lattice} {n : ℕ} (f : ℕ → Fin 2 → Fin 2 → SpaceSpinL2 S n)
    (hs : Summable fun k => ∑ a,∑ b, ‖f k a b‖^2) :
    ∃ w : ColumnSpace' S n, ∀ k a b, twoHoleSlice w k a b = f k a b := by
  let F : ColumnIndex' n → ℂ := fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2
  have meas : Measurable F := measurable_from_prod_countable_right fun k =>
    measurable_from_prod_countable_right fun a => measurable_from_prod_countable_right fun b =>
      (Lp.stronglyMeasurable (f k a b)).measurable
  have normid (u : SpaceSpinL2 S n) : ‖u‖^2 = ∫ p, ‖u p‖^2 ∂fermionConfigMeasure S n := by
    simpa only [Lp.toLp_coeFn] using norm_sq_toLp (Lp.memLp u)
  have mem : MemLp F 2 (columnMeasure' S n) := by
    apply (memLp_two_iff_integrable_sq_norm meas.aestronglyMeasurable).mpr
    apply integrable_of_twoHole_slice_majorant _ (meas.norm.pow_const 2)
    · intro k a b
      exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (f k a b))
    · change Summable (fun k => ∑ a,∑ b, ∫ q, |‖f k a b q‖^2| ∂fermionConfigMeasure S n)
      simpa only [abs_sq,←normid] using hs
  refine ⟨mem.toLp F,fun k a b => Lp.ext (slice_eq_ae mem.coeFn_toLp k a b)⟩

/-- The value of the closed kinetic graph ranges over precisely the accepted two-hole
Dirichlet form domain. Every spectator gradient is reconstructed from its native Fourier
H¹ representative at each ensemble level and both frozen spins. -/
theorem range_twoHoleExteriorEmbed (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) :
    Set.range (twoHoleExteriorEmbed S n c R δ) = {v | TwoHoleFormDomain c R δ v} := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact twoHoleExteriorEmbed_domain w
  · intro hv
    change TwoHoleFormDomain c R δ v at hv
    let u := twoHoleSlice v
    let D (i : Fin n) (j : Fin 3) (k : ℕ) (a b : Fin 2) := hardySectorGradient S (u k a b) i j
    have each (i : Fin n) (j : Fin 3) (k : ℕ) (a b : Fin 2) :
        ‖D i j k a b‖^2 ≤ 2*(sectorKin S (u k a b) (u k a b)).re := by
      rw [kin_by_first (hv.memH1 k a b) (hv.memH1 k a b),
        show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]
      have re (f : SpaceSpinL2 S n) : (inner ℂ f f).re = ‖f‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
      simp only [Complex.re_sum,re]
      have a₁ := Finset.single_le_sum (f := fun j' => ‖D i j' k a b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have a₂ := Finset.single_le_sum (f := fun i' => ∑ j', ‖D i' j' k a b‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      simpa only [←mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul] using a₁.trans a₂
    have hs (i : Fin n) (j : Fin 3) : Summable fun k => ∑ a,∑ b, ‖D i j k a b‖^2 := by
      apply (hv.kin_summable.mul_left 2).of_nonneg_of_le
      · exact fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      intro k
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun a _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun b _ => each i j k a b
      simpa only [←Finset.mul_sum] using h
    choose W hW using fun i j => exists_column_of_slices (D i j) (hs i j)
    let jet : ExteriorTagJet S n := WithLp.toLp 2 fun o => match o with
      | none => v
      | some (i,j) => W i j
    have mem : jet ∈ twoHoleExteriorGraph S n c R δ := by
      apply (mem_twoHoleExteriorGraph_iff ..).mpr
      refine ⟨⟨hv.fermion,?_⟩,(mask_fixed_iff _).mpr hv.exterior⟩
      intro i j k a b s m
      change sectorCoeff S (twoHoleSlice (W i j) k a b) s m = _
      rw [hW]
      exact sectorCoeff_hardySectorGradient S _ (hv.memH1 k a b) i j s m
    exact ⟨⟨jet,mem⟩,rfl⟩

end ThermalCrystals.Ground
