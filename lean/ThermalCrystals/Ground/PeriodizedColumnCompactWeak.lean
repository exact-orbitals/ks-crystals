module

public import ThermalCrystals.Ground.ColumnChartGradient
public import ThermalCrystals.CountCalibratedNuclearField
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The product rule for a cutoff periodized column

The compact support of the cutoff is covered by finitely many charts, and the chart identities are
added by a partition of unity.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology Function
open scoped ENNReal InnerProductSpace ContDiff Manifold

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice}

private theorem explicitColumn_weakGradient_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f f' : Phys → H} {g g' : Fin 3 → Phys → H}
    (hw : HasHilbertWeakGradient f g) (hw' : HasHilbertWeakGradient f' g')
    (hf : LocallyIntegrable f volume) (hf' : LocallyIntegrable f' volume)
    (hg : ∀ a, LocallyIntegrable (g a) volume) (hg' : ∀ a, LocallyIntegrable (g' a) volume) :
    HasHilbertWeakGradient (fun x => f x + f' x) (fun a x => g a x + g' a x) := by
  intro φ hφ hc v
  have hA (u : Phys → H) (hu : LocallyIntegrable u volume) :
      Integrable (fun x => fderiv ℝ φ x v • u x) :=
    hu.integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have hB (G : Fin 3 → Phys → H) (hG : ∀ a, LocallyIntegrable (G a) volume) :
      Integrable (fun x => φ x • ∑ a, v a • G a x) := by
    apply LocallyIntegrable.integrable_smul_left_of_hasCompactSupport _ hφ.continuous hc
    apply locallyIntegrable_finsetSum
    exact fun a _ => (hG a).smul (v a)
  simp only [smul_add, Finset.sum_add_distrib, integral_add (hA f hf) (hA f' hf'),
    integral_add (hB g hg) (hB g' hg'), hw φ hφ hc v, hw' φ hφ hc v, neg_add]

private theorem explicitColumn_weakGradient_finsetSum {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : Finset ι)
    (u : ι → Phys → H) (g : ι → Fin 3 → Phys → H)
    (hu : ∀ q ∈ T, MemLp (u q) 2 volume) (hg : ∀ q ∈ T, ∀ a, MemLp (g q a) 2 volume)
    (hw : ∀ q ∈ T, HasHilbertWeakGradient (u q) (g q)) :
    HasHilbertWeakGradient (fun x => ∑ q ∈ T, u q x) (fun a x => ∑ q ∈ T, g q a x) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro φ hφ hc v; simp
  | @insert q T hq ih =>
    simp only [Finset.sum_insert hq]
    apply explicitColumn_weakGradient_add (hw q (Finset.mem_insert_self _ _))
      (ih (fun z hz => hu z (Finset.mem_insert_of_mem hz))
        (fun z hz => hg z (Finset.mem_insert_of_mem hz))
        (fun z hz => hw z (Finset.mem_insert_of_mem hz)))
    · exact (hu q (Finset.mem_insert_self _ _)).locallyIntegrable (by norm_num)
    · exact (memLp_finsetSum T fun z hz => hu z (Finset.mem_insert_of_mem hz)).locallyIntegrable
        (by norm_num)
    · exact fun a => (hg q (Finset.mem_insert_self _ _) a).locallyIntegrable (by norm_num)
    · exact fun a => (memLp_finsetSum T fun z hz =>
        hg z (Finset.mem_insert_of_mem hz) a).locallyIntegrable (by norm_num)

/-- A smooth compactly supported function times the periodized column has the weak gradient given by
the product rule. -/
theorem GroundCell.periodizedColumn_compact_weakGradient {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) :
    MemLp (fun y => χ y • (Λ.supercell l hl).lift E.column y) 2 volume ∧
      (∀ a, MemLp (fun y => gradient χ y a • (Λ.supercell l hl).lift E.column y +
        χ y • (Λ.supercell l hl).lift (E.columnGrad a) y) 2 volume) ∧
      HasHilbertWeakGradient (fun y => χ y • (Λ.supercell l hl).lift E.column y) (fun a y =>
        gradient χ y a • (Λ.supercell l hl).lift E.column y +
          χ y • (Λ.supercell l hl).lift (E.columnGrad a) y) := by
  classical
  obtain ⟨ρ, hρ, hchart⟩ := supercell_chart_radius Λ
  choose b hb using fun q : Phys => hchart l hl q
  have coverAll : (Set.univ : Set Phys) ⊆ ⋃ q : Phys, ball q ρ :=
    fun x _ => mem_iUnion.2 ⟨x, mem_ball_self hρ⟩
  obtain ⟨T, hT⟩ := compact.elim_finite_subcover (fun q : Phys => ball q ρ)
    (fun _ => isOpen_ball) ((subset_univ _).trans coverAll)
  have covers : tsupport χ ⊆ ⋃ q : T, ball (q : Phys) ρ := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hqT, hxq⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨⟨q, hqT⟩, hxq⟩
  obtain ⟨π, hπ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Phys))
    (isClosed_tsupport χ) (fun q : T => ball (q : Phys) ρ) (fun _ => isOpen_ball) covers
  let ψ : T → Phys → ℝ := fun q => (π q : Phys → ℝ) * χ
  have hψs (q : T) : ContDiff ℝ ∞ (ψ q) :=
    (contMDiff_iff_contDiff.mp (π q).contMDiff).mul smooth
  have hψc (q : T) : HasCompactSupport (ψ q) := compact.mul_left
  have hψin (q : T) : tsupport (ψ q) ⊆ hardyChartRegion (Λ.supercell l hl) (b q) :=
    tsupport_mul_subset_left.trans ((hπ q).trans (hb q))
  let u : T → Phys → ColumnSpace (Λ.supercell l hl) (spectators M l) := fun q y =>
    ψ q y • (Λ.supercell l hl).lift E.column y
  let gu : T → Fin 3 → Phys → ColumnSpace (Λ.supercell l hl) (spectators M l) := fun q a y =>
    gradient (ψ q) y a • (Λ.supercell l hl).lift E.column y +
      ψ q y • (Λ.supercell l hl).lift (E.columnGrad a) y
  have hu (q : T) : MemLp (u q) 2 volume := E.column_chart_memLp (b q) (ψ q) (hψs q) (hψc q)
      (hψin q)
  have hgu (q : T) (a : Fin 3) : MemLp (gu q a) 2 volume :=
    E.column_chartGradient_memLp (b q) (ψ q) (hψs q) (hψc q) (hψin q) a
  have hw (q : T) : HasHilbertWeakGradient (u q) (gu q) :=
    E.column_chart_weakGradient (b q) (ψ q) (hψs q) (hψc q) (hψin q)
  let U : Phys → ColumnSpace (Λ.supercell l hl) (spectators M l) := fun y => ∑ q, u q y
  let G : Fin 3 → Phys → ColumnSpace (Λ.supercell l hl) (spectators M l) := fun a y =>
    ∑ q, gu q a y
  have hU : MemLp U 2 volume := memLp_finsetSum Finset.univ fun q _ => hu q
  have hG (a : Fin 3) : MemLp (G a) 2 volume := memLp_finsetSum Finset.univ fun q _ => hgu q a
  have hW : HasHilbertWeakGradient U G :=
    explicitColumn_weakGradient_finsetSum Finset.univ u gu (fun q _ => hu q)
      (fun q _ => hgu q) (fun q _ => hw q)
  have hsum : (fun y => ∑ q : T, ψ q y) = χ := by
    funext y
    by_cases hy : y ∈ tsupport χ
    · have eqn := π.sum_finsupport' y hy (Finset.subset_univ _)
      simp only [ψ, Pi.mul_apply, ← Finset.sum_mul, eqn, one_mul]
    · have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [ψ, hχ0]
  have hUeq : U = fun y => χ y • (Λ.supercell l hl).lift E.column y := by
    funext y
    change (∑ q : T, ψ q y • (Λ.supercell l hl).lift E.column y) = _
    rw [← Finset.sum_smul, show (∑ q : T, ψ q y) = χ y from congrFun hsum y]
  have hGrad (y : Phys) (a : Fin 3) : (∑ q : T, gradient (ψ q) y a) = gradient χ y a := by
    have hder : (∑ q : T, fderiv ℝ (ψ q) y) = fderiv ℝ χ y := by
      rw [← fderiv_fun_sum (fun q (_ : q ∈ Finset.univ) =>
        (hψs q).differentiable (by simp) |>.differentiableAt), hsum]
    have hCoord (f : Phys → ℝ) :
        gradient f y a = fderiv ℝ f y (EuclideanSpace.single a 1) := by
      calc
        _ = ⟪gradient f y, (EuclideanSpace.single a 1 : Phys)⟫_ℝ := by
          rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
        _ = _ := inner_gradient_left
    simp_rw [hCoord]
    simpa only [sum_apply] using
      congrArg (fun L : Phys →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) hder
  have hGeq : G = fun a y => gradient χ y a • (Λ.supercell l hl).lift E.column y +
      χ y • (Λ.supercell l hl).lift (E.columnGrad a) y := by
    funext a y
    change (∑ q : T, (gradient (ψ q) y a • (Λ.supercell l hl).lift E.column y +
      ψ q y • (Λ.supercell l hl).lift (E.columnGrad a) y)) = _
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, hGrad, congrFun hsum y]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hUeq]
    exact hU
  · intro a
    have ha := hG a
    rw [congrFun hGeq a] at ha
    exact ha
  · rw [hUeq, hGeq] at hW
    exact hW

end ThermalCrystals.Ground
