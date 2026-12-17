import ThermalCrystals.Ground.GenericMultiplierGroundSlices
import ThermalCrystals.Ground.TransportChart

/-! # Nested physical tag cutoffs for the two-tag field budget -/

noncomputable section
open Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine

/-- A finite sequence of cutoffs for both absolute tags. Each cutoff is one on
the requested core and supported in the requested outer ball. All six first
derivative losses are paid on the next chart. -/
structure FieldTagLadder (S : Lattice) (depth : ℕ) (c R : Phys) (inner outer A : ℝ) where
  cut : Fin (depth+1) → FieldTagCutoffs S
  core : ∀ i, EqOn (cut i).χ 1 (closedBall c inner) ∧ EqOn (cut i).η 1 (closedBall R inner)
  support : ∀ i, tsupport (cut i).χ ⊆ closedBall c outer ∧ tsupport (cut i).η ⊆ closedBall R outer
  range : ∀ i x, (cut i).χ x ∈ Icc 0 1 ∧ (cut i).η x ∈ Icc 0 1
  fits : outer < greenInjectivityRadius S
  mass : ∀ (i : Fin depth) z, (jointTagCutoff (cut i.castSucc).χ (cut i.castSucc).η z)^2 ≤
    (jointTagCutoff (cut i.succ).χ (cut i.succ).η z)^2
  gradient : ∀ (i : Fin depth) z, (∑ j, ((cut i.castSucc).delta j z)^2) ≤
    A*(jointTagCutoff (cut i.succ).χ (cut i.succ).η z)^2

theorem FieldTagLadder.green {S : Lattice} {depth : ℕ} {c R : Phys} {inner outer A : ℝ}
    (p : FieldTagLadder S depth c R inner outer A) (i : Fin (depth+1)) :
    (∀ x ∈ tsupport (p.cut i).χ, x-c ∈ ball 0 (greenInjectivityRadius S)) ∧
    (∀ y ∈ tsupport (p.cut i).η, y-R ∈ ball 0 (greenInjectivityRadius S)) :=
  ⟨fun _ hx => mem_ball_zero_iff.mpr ((mem_closedBall_iff_norm.mp ((p.support i).1 hx)).trans_lt p.fits),
   fun _ hy => mem_ball_zero_iff.mpr ((mem_closedBall_iff_norm.mp ((p.support i).2 hy)).trans_lt p.fits)⟩

private theorem bump_padded {c x : Phys} (f g : ContDiffBump c) (nest : f.rOut ≤ g.rIn)
    {B : ℝ} (hB : 0 ≤ B) (bound : ‖fderiv ℝ (⇑f) x‖ ≤ B) :
    f x ≤ g x ∧ ∀ k : Fin 3, |gradient (⇑f) x k| ≤ B*g x := by
  by_cases inF : x ∈ closedBall c f.rOut
  · have e := g.one_of_mem_closedBall (closedBall_subset_closedBall nest inF)
    refine ⟨e ▸ f.le_one,fun k => ?_⟩
    rw [e,mul_one,←Real.norm_eq_abs]
    apply (PiLp.norm_apply_le (gradient (⇑f) x) k).trans
    rwa [←(InnerProductSpace.toDual ℝ Phys).norm_map,toDual_gradient]
  · have out : x ∉ tsupport (⇑f) := by rwa [f.tsupport_eq]
    have f0 := image_eq_zero_of_notMem_tsupport out
    have grad0 : gradient (⇑f) x=0 := by
      apply (InnerProductSpace.toDual ℝ Phys).injective
      rw [toDual_gradient, fderiv_of_notMem_tsupport ℝ out,map_zero]
    exact ⟨f0 ▸ g.nonneg,fun k => by simpa only [grad0,PiLp.zero_apply,abs_zero] using mul_nonneg hB (g.nonneg (x:=x))⟩

private theorem product_bump_padded {S : Lattice} (u v : FieldTagCutoffs S) {B : ℝ}
    (hB : 0 ≤ B)
    (pos : ∀ z, 0 ≤ u.χ z ∧ 0 ≤ u.η z)
    (pad : ∀ z, u.χ z ≤ v.χ z ∧ u.η z ≤ v.η z)
    (grad : ∀ z (k : Fin 3), |gradient u.χ z k| ≤ B*v.χ z ∧ |gradient u.η z k| ≤ B*v.η z) (z : ProductChartSpace 6) :
    (jointTagCutoff u.χ u.η z)^2 ≤ (jointTagCutoff v.χ v.η z)^2 ∧
    (∑ j, (u.delta j z)^2) ≤ (6*B^2)*(jointTagCutoff v.χ v.η z)^2 := by
  let x := (jointTagCoords z).1
  let y := (jointTagCoords z).2
  have hχ := (pos x).1
  have hη := (pos y).2
  have vχ := hχ.trans (pad x).1
  have vη := hη.trans (pad y).2
  refine ⟨pow_le_pow_left₀ (mul_nonneg hχ hη) (mul_le_mul (pad x).1 (pad y).2 hη vχ) 2,?_⟩
  have coord (j : Fin 6) : |u.delta j z| ≤ B*(v.χ x*v.η y) := by
    refine Fin.addCases (m:=3) (n:=3) (fun k => ?_) (fun k => ?_) j
    · simp only [FieldTagCutoffs.delta,Fin.addCases_left]
      change |gradient u.χ x k*u.η y| ≤ _
      rw [abs_mul, abs_of_nonneg hη, ←mul_assoc]
      exact mul_le_mul (grad x k).1 (pad y).2 hη (mul_nonneg hB vχ)
    · simp only [FieldTagCutoffs.delta,Fin.addCases_right]
      change |u.χ x*gradient u.η y k| ≤ _
      rw [abs_mul,abs_of_nonneg hχ,mul_left_comm]
      exact mul_le_mul (pad x).1 (grad y k).2 (abs_nonneg _) vχ
  calc
    _ ≤ ∑ _j : Fin 6, (B*(v.χ x*v.η y))^2 := Finset.sum_le_sum fun j _ =>
      (sq_abs (u.delta j z)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (coord j) 2)
    _ = _ := by simp [jointTagCutoff,x,y,mul_pow]; ring

/-- The same gradient budget works for all centres, all large supercells and all
steps of the requested sequence. Positive inner and outer radii may be arbitrarily
close. Depth zero supplies a single chart. -/
theorem exists_fieldTagLadder (Λ : Lattice) (depth : ℕ) {inner outer : ℝ}
    (hi : 0 < inner) (ho : inner < outer) :
    ∃ A ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (c R : Phys),
      Nonempty (FieldTagLadder (Λ.supercell l hl) depth c R inner outer A) := by
  let w := (outer-inner)/((depth:ℝ)+1)
  have hw : 0 < w := div_pos (sub_pos.mpr ho) (by positivity)
  let b (i : Fin (depth+1)) (c : Phys) : ContDiffBump c :=
    ⟨inner+(i:ℕ)*w, inner+((i:ℕ)+1)*w, by positivity, by linarith⟩
  have out (i : Fin (depth+1)) (c : Phys) : (b i c).rOut ≤ outer := by
    have hi' : (i:ℕ) ≤ depth := Nat.le_of_lt_succ i.isLt
    have bound := mul_le_mul_of_nonneg_right (show ((i:ℕ):ℝ)+1 ≤ (depth:ℝ)+1 by exact_mod_cast Nat.succ_le_succ hi') hw.le
    have total : ((depth:ℝ)+1)*w=outer-inner := by dsimp [w]; field_simp
    change inner+(((i:ℕ):ℝ)+1)*w ≤ outer
    linarith
  have nest (i : Fin depth) (c : Phys) : (b i.castSucc c).rOut ≤ (b i.succ c).rIn := by
    dsimp [b]
    push_cast
    rfl
  have gain (i : Fin (depth+1)) : ∃ C, ∀ x : Phys, ‖fderiv ℝ (⇑(b i 0)) x‖ ≤ C :=
    ((b i 0).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous ((show ContDiff ℝ ∞ (⇑(b i 0)) from (b i 0).contDiff).continuous_fderiv (by simp))
  choose constants hconst using gain
  let B := ∑ i, max 0 (constants i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left ..
  have db (i : Fin (depth+1)) (c x : Phys) : ‖fderiv ℝ (⇑(b i c)) x‖ ≤ B := by
    have translate : (⇑(b i c)) = fun t => (b i (0:Phys)) (t-c) := by
      funext t
      simp [ContDiffBump.apply,b]
    rw [translate,fderiv_comp_sub]
    exact (hconst i _).trans ((le_max_right ..).trans
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => le_max_left 0 (constants j)) (Finset.mem_univ i)))
  have allPad (i : Fin depth) (c x : Phys) := bump_padded (b i.castSucc c) (b i.succ c) (nest i c) hB (db _ c x)
  obtain ⟨L₁,chart⟩ := Transport.chartFits_supercell Λ outer
  obtain ⟨L₂,hL₂⟩ := exists_nat_gt (outer/greenInjectivityRadius Λ)
  refine ⟨6*B^2,by positivity,max L₁ L₂,?_⟩
  intro l hL hl c R
  let S := Λ.supercell l hl
  have hfit := chart l hl ((le_max_left ..).trans hL)
  have region (v : Phys) (i : Fin (depth+1)) : tsupport (⇑(b i v)) ⊆ hardyChartRegion S (Transport.centredChart S v) := by
    rw [(b i v).tsupport_eq]
    exact (closedBall_subset_closedBall ((out i v).trans (by linarith))).trans (Transport.closedBall_subset_chartRegion hfit v)
  let cut (i : Fin (depth+1)) : FieldTagCutoffs S :=
    ⟨Transport.centredChart S c,Transport.centredChart S R,b i c,b i R,(b i c).contDiff,(b i R).contDiff,
      (b i c).hasCompactSupport,(b i R).hasCompactSupport,region c i,region R i⟩
  have core (i : Fin (depth+1)) (v : Phys) : EqOn (⇑(b i v)) 1 (closedBall v inner) := by
    intro x hx
    apply (b i v).one_of_mem_closedBall
    apply closedBall_subset_closedBall _ hx
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hw.le)
  have pad (i : Fin depth) := product_bump_padded (cut i.castSucc) (cut i.succ) hB
    (fun _ => ⟨(b _ c).nonneg,(b _ R).nonneg⟩) (fun x => ⟨(allPad i c x).1,(allPad i R x).1⟩)
    (fun x k => ⟨(allPad i c x).2 k,(allPad i R x).2 k⟩)
  refine ⟨⟨cut,fun i => ⟨core i c, core i R⟩,fun i => ?_,fun i _ => ⟨⟨(b i c).nonneg,(b i c).le_one⟩,
    (b i R).nonneg,(b i R).le_one⟩,?_,fun i z => (pad i z).1,fun i z => (pad i z).2⟩⟩
  · change tsupport (⇑(b i c)) ⊆ _ ∧ tsupport (⇑(b i R)) ⊆ _
    rw [(b i c).tsupport_eq,(b i R).tsupport_eq]
    exact ⟨closedBall_subset_closedBall (out i c), closedBall_subset_closedBall (out i R)⟩
  · rw [BlobBudget.window_supercell_injectivity]
    exact (div_lt_iff₀ (greenInjectivityRadius_spec Λ).1).mp (hL₂.trans_le (Nat.cast_le.mpr ((le_max_right ..).trans hL)))

end ThermalCrystals.Ground
