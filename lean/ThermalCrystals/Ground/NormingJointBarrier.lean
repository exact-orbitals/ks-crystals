import ThermalCrystals.Ground.NormingFieldGate

/-! # A single smooth barrier for the geometric collar and all field components -/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic

variable {n : ℕ} {S : Lattice}

private def combineBarrier (φ g : Rep n) (a : ℝ) : Rep n :=
  ⟨fun q => a*(φ q + (1 - g q)),
    continuous_const.mul (φ.continuous.add (continuous_const.sub g.continuous))⟩

private def combineFirst {φ g : Rep n} (D : FirstDerivatives S φ) (G : FirstDerivatives S g) (a : ℝ) :
    FirstDerivatives S (combineBarrier φ g a) where
  d i j := ⟨fun q => a*((D.d i j) q - G.d i j q),
    continuous_const.mul ((D.d i j).continuous.sub (G.d i j).continuous)⟩
  first i j q t := by
    have h := ((D.first i j q t).add ((hasDerivAt_const t (1:ℝ)).sub (G.first i j q t))).const_mul a
    convert h using 1 <;> first | rfl | simp [sub_eq_add_neg]

private theorem combine_cost {φ g : Rep n} (D : FirstDerivatives S φ) (G : FirstDerivatives S g)
    (a : ℝ) (q : SectorConfig n) :
    (∑ p : Fin n × Fin 3, ((combineFirst D G a).d p.1 p.2 q)^2) ≤
      a^2*(2*((∑ p : Fin n × Fin 3, (D.d p.1 p.2 q)^2)+(∑ p : Fin n × Fin 3, (G.d p.1 p.2 q)^2))) := by
  change (∑ p : Fin n × Fin 3, (a*(D.d p.1 p.2 q-G.d p.1 p.2 q))^2) ≤ _
  simp only [mul_pow,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  nlinarith only [sq_nonneg (D.d p.1 p.2 q + G.d p.1 p.2 q)]

/-- Choose a positive plateau width before the ensemble, supercell size or truncation
level. A single test then separates the source simultaneously from the inner hole
and the upper field/count region. The field tuple uses its physical slot derivatives. -/
theorem norming_joint_barrier (Λ : Lattice) (a L : ℝ) (ha : 0<a) (hL : 0≤L) :
    ∃ d > (0:ℝ), ∀ (l : ℕ) (hl : 1≤l) (n m : ℕ) (c R : Cell) (f : Fin m → Rep n)
      (F : ∀ k, FirstDerivatives (Λ.supercell l hl) (f k)) (count : Fin m) (K : ℝ), 1 ≤ K →
      (∀ k (π : Equiv.Perm (Fin n)) q, f k (q ∘ π) = f k q) →
      (∀ q, (∑ p : Fin n × Fin 3, ∑ k, ((F k).d p.1 p.2 q)^2) ≤ L*f count q) →
      ∃ (ψ : Rep n) (D : FirstDerivatives (Λ.supercell l hl) ψ),
        (∀ (π : Equiv.Perm (Fin n)) q, ψ (q ∘ π) = ψ q) ∧
        (∀ q, ∑ i, ∑ j, (D.d i j q)^2 ≤ 1) ∧
        (∀ p : ColumnIndex' n, twoHoleSymbol c R (2*(a/(l:ℝ))) n p = 1 →
          normingJointSquare f p.2.2.2 ≤ 2*K^2 → ψ p.2.2.2 = 0) ∧
        (∀ p : ColumnIndex' n, twoHoleSymbol c R (a/(l:ℝ)) n p = 0 ∨
          8*K^2 ≤ normingJointSquare f p.2.2.2 → d ≤ ψ p.2.2.2) := by
  obtain ⟨b,hb,geo⟩ := norming_exterior_barrier Λ a ha
  obtain ⟨B,hB,cap⟩ := normingFieldGate_cost
  let C := 2*(1+B*L)
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  let t := (1+C)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have unit : t^2*C ≤ 1 := by
    change (1+C)⁻¹^2*C ≤ 1
    rw [inv_pow,← div_eq_inv_mul]
    exact (div_le_one (by positivity)).mpr (by nlinarith only [cpos,sq_nonneg C])
  refine ⟨t*(min b 1),mul_pos ht (lt_min hb zero_lt_one),?_⟩
  intro l hl n m c R f F count K hK sym budget
  obtain ⟨φ,D,dsym,du,low,high,nonneg⟩ := geo l hl n c R
  let g := normingFieldGate f (2*K)
  let G := normingFieldDerivatives f F (2*K)
  have dK : 0 < 2*K := by linarith
  refine ⟨combineBarrier φ g t,combineFirst D G t,?_,?_,?_,?_⟩
  · intro π q
    change t*(φ (q ∘ π)+(1-upperCountGate _ (∑ k, (f k (q ∘ π))^2))) =
      t*(φ q+(1-upperCountGate _ (∑ k, (f k q)^2)))
    simp only [dsym,sym]
  · intro q
    have ge : (∑ p : Fin n × Fin 3, (D.d p.1 p.2 q)^2) ≤ 1 := by
      simpa only [Fintype.sum_prod_type] using du q
    have field := cap f F count hL dK q (budget q)
    have den : B*L/(2*K) ≤ B*L := div_le_self (mul_nonneg hB hL) (by linarith)
    have sum : (∑ p : Fin n × Fin 3, ((combineFirst D G t).d p.1 p.2 q)^2) ≤ 1 :=
      (combine_cost D G t q).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add ge (field.trans den)) (by norm_num : (0:ℝ) ≤ 2))
        (sq_nonneg t)).trans unit)
    simpa only [Fintype.sum_prod_type] using sum
  · intro p hgeo hq
    change t*(φ p.2.2.2+(1-upperCountGate ((2*K)^2) (normingJointSquare f p.2.2.2))) = 0
    rw [low p hgeo,upperCountGate_one (sq_pos_of_pos dK) (by nlinarith only [hq,sq_nonneg K])]
    ring
  · intro p bad
    change t*(min b 1) ≤ t*(φ p.2.2.2+(1-upperCountGate ((2*K)^2) (normingJointSquare f p.2.2.2)))
    apply mul_le_mul_of_nonneg_left _ ht.le
    rcases bad with near | large
    · rw [high p near]
      exact (min_le_left b 1).trans (le_add_of_nonneg_right (sub_nonneg.mpr (normingFieldGate_range f (2*K) _).2))
    · rw [upperCountGate_zero (sq_pos_of_pos dK) (by nlinarith only [large])]
      linarith only [min_le_right b (1:ℝ),nonneg p.2.2.2]

end ThermalCrystals.Ground
