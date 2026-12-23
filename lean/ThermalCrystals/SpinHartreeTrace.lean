module

public import ThermalCrystals.LocalizedSlaterSector

/-! # Sums over the spins for orbitals with disjoint supports -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Interacting
variable {N : ℕ} (S : Lattice) (f : Fin N → C(Cell,ℝ)) (s : SectorSpin N)

/-- The integral over position and spin of an orbital with one spin is the integral over the
position. -/
theorem integral_spinRow_weight (V : Cell → ℝ) (i : Fin N) :
    (∫ z, V z.1 * spinRow f s i z ^ 2 ∂spaceSpinMeasure S) =
      ∫ θ, V θ * f i θ ^ 2 ∂cellMeasure S := by
  let mask (k : Fin 2) : ℝ := if k=s i then 1 else 0
  have eqn (z : Cell × Fin 2) : V z.1 * spinRow f s i z ^ 2 =
      (V z.1 * f i z.1 ^ 2) * mask z.2 := by
    by_cases h : z.2=s i <;> simp [mask,spinRow,h]
  simp only [eqn,spaceSpinMeasure]
  rw [integral_prod_mul (fun θ => V θ * f i θ ^ 2) mask]
  simp [mask,integral_fintype]

theorem integrable_spinRow_weight {V : Cell → ℝ} (hV : Integrable V (cellMeasure S)) (i : Fin N) :
    Integrable (fun z => V z.1 * spinRow f s i z ^ 2) (spaceSpinMeasure S) := by
  let w : C(Cell × Fin 2,ℝ) := ⟨_, (spinRow_continuous f s i).pow 2⟩
  exact (hV.comp_fst (Measure.count : Measure (Fin 2))).mul_bdd w.continuous.aestronglyMeasurable
    (ae_of_all _ fun z => w.norm_coe_le_norm z)

theorem spin_density_test {V : Cell → ℝ} (hV : Integrable V (cellMeasure S)) :
    (∫ z, V z.1 * ∑ i, spinRow f s i z ^ 2 ∂spaceSpinMeasure S) =
      ∫ θ, V θ * ∑ i, f i θ ^ 2 ∂cellMeasure S := by
  have hi (i : Fin N) : Integrable (fun θ => V θ*f i θ^2) (cellMeasure S) :=
    hV.mul_bdd ((f i).continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun θ => ((f i)^2).norm_coe_le_norm θ)
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_spinRow_weight S f s hV i,
    integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ => integral_spinRow_weight S f s V i

private theorem exchange_diagonal
    (disj : ∀ i j, i ≠ j → ∀ θ, f i θ*f j θ = 0) (z y : Cell × Fin 2) :
    (∑ i, spinRow f s i z * spinRow f s i y)^2 =
      ∑ i, spinRow f s i z ^ 2 * spinRow f s i y ^ 2 := by
  classical
  let u := spinRow f s
  have orth (i j : Fin N) (hij : i ≠ j) : u i z * u j z = 0 := by
    by_cases h : z.2=s i <;> by_cases k : z.2=s j <;> simp [u,spinRow,h,k,disj i j hij]
  rw [sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_eq_single i]
  · ring
  · intro j _ h
    change (u i z * u i y) * (u j z * u j y) = 0
    rw [mul_mul_mul_comm,orth i j h.symm,zero_mul]
  · simp

/-- For orbitals with disjoint supports the exchange term is the sum of the self-interactions, so
the pair energy is the direct energy minus the self-interactions. -/
theorem spin_pair_test (W : Cell → Cell → ℝ) (P : Fin N → C(Cell,ℝ))
    (hW : ∀ a, Integrable (W a) (cellMeasure S))
    (eval : ∀ a i, (∫ θ, W a θ * f i θ ^ 2 ∂cellMeasure S) = P i a)
    (disj : ∀ i j, i ≠ j → ∀ θ, f i θ*f j θ = 0) :
    (∫ z, ∫ y, W z.1 y.1 *
      ((∑ i, spinRow f s i z ^ 2)*(∑ i, spinRow f s i y ^ 2) -
        (∑ i, spinRow f s i z * spinRow f s i y)^2)
      ∂spaceSpinMeasure S ∂spaceSpinMeasure S) =
      (∫ θ, (∑ i, P i θ) * (∑ i, f i θ ^ 2) ∂cellMeasure S) -
        ∑ i, ∫ θ, P i θ * f i θ ^ 2 ∂cellMeasure S := by
  let u := spinRow f s
  let d (z : Cell × Fin 2) := ∑ i, u i z ^ 2
  let p : C(Cell,ℝ) := ∑ i, P i
  have inner (z : Cell × Fin 2) : (∫ y, W z.1 y.1 *
      (d z*d y - (∑ i, u i z*u i y)^2) ∂spaceSpinMeasure S) =
      p z.1*d z - ∑ i, P i z.1*u i z^2 := by
    have w (i : Fin N) := integrable_spinRow_weight S f s (hW z.1) i
    have e (i : Fin N) : (∫ y, W z.1 y.1*spinRow f s i y^2 ∂spaceSpinMeasure S) = P i z.1 :=
      (integral_spinRow_weight S f s _ i).trans (eval _ _)
    have point (y : Cell × Fin 2) : W z.1 y.1*(d z*d y - (∑ i, u i z*u i y)^2) =
        d z*(∑ i, W z.1 y.1*u i y^2) - ∑ i, u i z^2*(W z.1 y.1*u i y^2) := by
      rw [exchange_diagonal f s disj]
      simp only [d,u,mul_sub,Finset.mul_sum]
      ring_nf
    simp only [point]
    rw [integral_sub ((integrable_finsetSum _ fun i _ => w i).const_mul _) (integrable_finsetSum _ fun i _ => (w i).const_mul _),
      integral_const_mul,integral_finsetSum _ fun i _ => w i,integral_finsetSum _ fun i _ => (w i).const_mul _]
    simp only [integral_const_mul,e,p,ContinuousMap.sum_apply]
    simp only [mul_comm]
  have ip (g : C(Cell,ℝ)) := g.continuous.integrable_of_hasCompactSupport (μ:=cellMeasure S) (.of_compactSpace _)
  have hd : Integrable (fun z => p z.1*d z) (spaceSpinMeasure S) := by
    simpa only [d,Finset.mul_sum] using (integrable_finsetSum Finset.univ fun i _ =>
      integrable_spinRow_weight S f s (ip p) i)
  change (∫ z, ∫ y, W z.1 y.1*(d z*d y - (∑ i, u i z*u i y)^2)
    ∂spaceSpinMeasure S ∂spaceSpinMeasure S) = _
  simp only [inner]
  rw [integral_sub hd (integrable_finsetSum _ fun i _ => integrable_spinRow_weight S f s (ip (P i)) i),
    integral_finsetSum _ fun i _ => integrable_spinRow_weight S f s (ip (P i)) i,
    spin_density_test S f s (ip p)]
  simp only [p,ContinuousMap.sum_apply,integral_spinRow_weight]

end ThermalCrystals.Interacting
