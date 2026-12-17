import ThermalCrystals.Rellich

/-! A discrete Cauchy–Schwarz estimate for coherences of a tagged kinetic
density matrix. The reciprocal spatial weight is summed along primitive
Fourier translations on the supercell frequency lattice. -/
noncomputable section
open Filter Topology
namespace ThermalCrystals.SharedWard
variable {I A : Type*}

theorem cs_sum_sq {x y : I → ℝ} (hx : Summable fun i => x i^2)
    (hy : Summable fun i => y i^2) :
    Summable (fun i => x i*y i) ∧
    (∑' i, x i*y i)^2 ≤ (∑' i, x i^2)*(∑' i, y i^2) := by
  have hxy : Summable fun i => x i*y i := (hx.add hy).of_norm_bounded fun i => by
    rw [Real.norm_eq_abs,abs_mul]
    nlinarith [sq_nonneg (|x i|-|y i|), sq_abs (x i),sq_abs (y i)]
  refine ⟨hxy,?_⟩
  exact le_of_tendsto_of_tendsto' (hxy.hasSum.pow 2) (Filter.Tendsto.mul hx.hasSum hy.hasSum)
    (fun s => Finset.sum_mul_sq_le_sq_mul_sq s x y)

/-- Squared shifted correlations summed over all primitive modes. Every
permutation preserves the full occupation, including its spectator labels. -/
theorem shifted_correlations_sq (b : I → ℝ) (hb : Summable fun i => b i^2)
    (e : A → I ≃ I) (h : A → I → ℝ) {K : ℝ}
    (fiber : ∀ i, Summable (fun n => h n i ^ 2) ∧ (∑' n, h n i ^ 2) ≤ K) :
    let c n := ∑' i, b ((e n).symm i) * (b i * h n i)
    Summable (fun n => c n ^ 2) ∧
      (∑' n, c n ^ 2) ≤ K*(∑' i, b i^2)^2 := by
  intro c
  let u (p : I × A) := (b p.1*h p.2 p.1)^2
  have row i : Summable fun n => u (i,n) := by
    simpa only [u,mul_pow] using (fiber i).1.mul_left (b i^2)
  have rowLe i : (∑' n, u (i,n)) ≤ b i^2*K := by
    simp only [u,mul_pow,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (fiber i).2 (sq_nonneg _)
  have joint : Summable u := (summable_prod_of_nonneg (f:=u) fun _ => sq_nonneg _).mpr
    ⟨row,Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) rowLe (hb.mul_right K)⟩
  have cols := (summable_prod_of_nonneg (f:=fun p : A × I => u (p.2,p.1)) (fun _ => sq_nonneg _)).mp joint.prod_symm
  let E := ∑' i, b i^2
  have bound n : c n^2 ≤ E * ∑' i, u (i,n) := by
    have sh : Summable fun i => b ((e n).symm i)^2 := (e n).symm.summable_iff.mpr hb
    have z := (cs_sum_sq sh (cols.1 n)).2
    simpa only [E,(e n).symm.tsum_eq (fun i => b i^2), c,u] using z
  have sc := Summable.of_nonneg_of_le (fun n => sq_nonneg (c n)) bound (cols.2.mul_left E)
  refine ⟨sc,?_⟩
  have equ : (∑' n, ∑' i, u (i,n)) = ∑' i, ∑' n, u (i,n) :=
    (joint.prod_symm.tsum_prod' cols.1).symm.trans <|
      ((Equiv.prodComm A I).tsum_eq u).trans (joint.tsum_prod' row)
  calc
    _ ≤ ∑' n, E * ∑' i, u (i,n) := sc.tsum_le_tsum bound (cols.2.mul_left E)
    _ = E * (∑' i, ∑' n, u (i,n)) := by rw [tsum_mul_left,equ]
    _ ≤ E * (∑' i, b i^2*K) := mul_le_mul_of_nonneg_left
      ((Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) rowLe (hb.mul_right K)).tsum_le_tsum rowLe (hb.mul_right K)) (tsum_nonneg fun _ => sq_nonneg _)
    _ = _ := by rw [tsum_mul_right]; dsimp only [E]; ring

end ThermalCrystals.SharedWard
