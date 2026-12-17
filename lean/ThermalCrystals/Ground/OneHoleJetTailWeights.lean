import ThermalCrystals.Ground.OneHoleJetTailBase
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Weighted gates of the one-tag tower

A weighted gate is a one-hole mask times a spectator weight. Along a ladder of weights in
which each weight and its squared gradient are dominated by the next weight, the weighted gate
of each pad is dominated by the next pad's weighted gate: in value, and in its squared IMS
derivatives with a uniform constant.

* `FirstDerivatives.mul`: the product rule for physical first derivatives of gates.
* `oneHole_pad_pointwise`: the pointwise cost of a one-hole mask at width `2δ/l` against
  the mask at width `δ/l` (the argument of Sol #1's private `paddedCost`, restated publicly).
* `columnMult_sum_sq_le_of_pointwise`: pointwise square-sum domination of multipliers gives
  the same domination on columns (Sol #1's private `columnMult_sum_sq_le`, restated publicly).
* `oneHole_weighted_gate_pointwise`, `oneTag_weighted_gate_costs`: the value and IMS
  dominations of weighted gates on adjacent pads, pointwise and on the one-tag chart.
* `oneHole_weighted_tower_dominations`: the dominations along the tower's weighted pads.
-/

noncomputable section
open MeasureTheory

namespace ThermalCrystals.GateKinetic

/-- **The product rule** for physical first derivatives of spectator gates. -/
def FirstDerivatives.mul {N : ℕ} {S : Lattice} {a b : Rep N} (A : FirstDerivatives S a)
    (B : FirstDerivatives S b) : FirstDerivatives S (a * b) where
  d i j := A.d i j * b + a * B.d i j
  first i j q x := (A.first i j q x).mul (B.first i j q x)

@[simp] theorem FirstDerivatives.mul_d {N : ℕ} {S : Lattice} {a b : Rep N}
    (A : FirstDerivatives S a) (B : FirstDerivatives S b) (i : Fin N) (j : Fin 3) :
    (A.mul B).d i j = A.d i j * b + a * B.d i j := rfl

end ThermalCrystals.GateKinetic

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic ColumnEngine

/-- **Pointwise pad cost.** The one-hole mask of width `2δ/l` is at most the mask of width
`δ/l`, and its squared spectator gradient is at most `K ‖toCoordCLM Λ‖² / (2δ)²` times the
square of the mask of width `δ/l`. -/
theorem oneHole_pad_pointwise :
    ∃ K ≥ (0 : ℝ), ∀ (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (c : Cell) (δ : ℝ),
      0 < δ → ∀ (n : ℕ) (q : SectorConfig n),
        let S := Λ.supercell l hl
        let b := oneHoleSmoothRep c ((2 * δ) / (l : ℝ)) n
        let T := oneHoleSmoothRep c (δ / (l : ℝ)) n
        let D := oneHoleSmoothFirstDerivatives S n c ((2 * δ) / (l : ℝ))
        |b q| ≤ |T q| ∧
          (∑ i : Fin n, ∑ j : Fin 3, (D.d i j q) ^ 2) ≤
            (K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ) ^ 2) * (T q) ^ 2 := by
  obtain ⟨K, hK, hg⟩ := oneHoleSmoothFirstDerivatives_grad_sq_le
  refine ⟨K, hK, ?_⟩
  intro Λ l hl c δ hδ n q S b T D
  have hp : 0 < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 0 < δ / (l : ℝ) := div_pos hδ hp
  have hb0 (p : SectorConfig n) : 0 ≤ b p :=
    oneHoleSmoothSymbol_nonneg c ((2 * δ) / (l : ℝ)) n (0, 0, p)
  by_cases h0 : b q = 0
  · have dz (i : Fin n) (j : Fin 3) : D.d i j q = 0 := by
      let z := fun t : ℝ => sectorDisplace S (sectorAxis i j t) q
      have hz : z 0 = q := sectorDisplace_axis_zero S i j q
      have hmin : IsLocalMin (fun t => b (z t)) 0 :=
        Filter.Eventually.of_forall fun t => by
          change b (z 0) ≤ b (z t)
          rw [hz, h0]
          exact hb0 _
      have hd : HasDerivAt (fun t => b (z t)) (D.d i j (z 0)) 0 := D.first i j q 0
      simpa only [hz] using hmin.hasDerivAt_eq_zero hd
    simp only [h0, abs_zero, dz, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    exact ⟨abs_nonneg _, by positivity⟩
  · have hpad : T q * b q = b q := by
      change oneHoleSmoothSymbol c (δ / (l : ℝ)) n (0, 0, q) *
          oneHoleSmoothSymbol c ((2 * δ) / (l : ℝ)) n (0, 0, q) =
        oneHoleSmoothSymbol c ((2 * δ) / (l : ℝ)) n (0, 0, q)
      rw [mul_comm, mul_div_assoc]
      exact oneHoleSmoothSymbol_padded_mul c hr n (0, 0, q)
    have hT : T q = 1 := (mul_eq_right₀ h0).mp hpad
    rw [hT, abs_one, one_pow, mul_one, abs_of_nonneg (hb0 q)]
    exact ⟨oneHoleSmoothSymbol_le_one c ((2 * δ) / (l : ℝ)) n (0, 0, q),
      hg Λ l hl c (2 * δ) (by positivity) n q⟩

/-- Pointwise square-sum domination of spectator multipliers controls the square-sum
on the one-hole column, with no dependence on the number of multipliers. -/
theorem columnMult_sum_sq_le_of_pointwise {S : Lattice} {n : ℕ} {ι : Type*} [Fintype ι]
    (d : ι → Rep n) (T : Rep n) {C : ℝ}
    (dom : ∀ q, (∑ i, (d i q) ^ 2) ≤ C * (T q) ^ 2) (u : ColumnSpace S n) :
    (∑ i, ‖columnMult S (d i) u‖ ^ 2) ≤ C * ‖columnMult S T u‖ ^ 2 := by
  let μ := columnMeasure S n
  have mass (v : ColumnSpace S n) : ‖v‖ ^ 2 = ∫ p, ‖v p‖ ^ 2 ∂μ := by
    have h := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h
  have intg (v : ColumnSpace S n) : Integrable (fun p => ‖v p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  simp_rw [mass]
  rw [← integral_finsetSum _ (fun i _ => intg (columnMult S (d i) u)), ← integral_const_mul]
  apply integral_mono_ae
    (integrable_finsetSum _ (fun i _ => intg (columnMult S (d i) u)))
    ((intg (columnMult S T u)).const_mul C)
  filter_upwards [Filter.eventually_all.mpr fun i => columnMult_ae (d i) u,
    columnMult_ae T u] with p hd hT
  simp only [hd, hT, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.sum_mul]
  calc
    (∑ i, (d i p.2.2) ^ 2) * ‖u p‖ ^ 2 ≤ (C * (T p.2.2) ^ 2) * ‖u p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (dom _) (sq_nonneg _)
    _ = _ := by ring


/-- **Weighted pad costs, pointwise.** Let `|W₀| ≤ W₁` with `Σ |∇W₀|² ≤ C_W W₁²`. Then the
weighted gate `b₀ W₀` (mask width `2δ/l`) is at most the weighted gate `b₁ W₁` (mask width
`δ/l`), and its squared gradient is at most `2 (K ‖toCoordCLM Λ‖² / (2δ)² + C_W)` times
`(b₁ W₁)²`. -/
theorem oneHole_weighted_gate_pointwise :
    ∃ K ≥ (0 : ℝ), ∀ (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (c : Cell) (δ : ℝ),
      0 < δ → ∀ (n : ℕ) (W₀ W₁ : Rep n) (dW₀ : FirstDerivatives (Λ.supercell l hl) W₀) (CW : ℝ),
      (∀ q, |W₀ q| ≤ W₁ q) → (∀ q, (∑ i, ∑ j, (dW₀.d i j q) ^ 2) ≤ CW * (W₁ q) ^ 2) →
      ∀ q : SectorConfig n,
        |(oneHoleSmoothRep c ((2 * δ) / (l : ℝ)) n * W₀) q| ≤
            |(oneHoleSmoothRep c (δ / (l : ℝ)) n * W₁) q| ∧
          (∑ i, ∑ j, (((oneHoleSmoothFirstDerivatives (Λ.supercell l hl) n c
              ((2 * δ) / (l : ℝ))).mul dW₀).d i j q) ^ 2) ≤
            (2 * (K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ) ^ 2 + CW)) *
              ((oneHoleSmoothRep c (δ / (l : ℝ)) n * W₁) q) ^ 2 := by
  obtain ⟨K, hK, pad⟩ := oneHole_pad_pointwise
  refine ⟨K, hK, ?_⟩
  intro Λ l hl c δ hδ n W₀ W₁ dW₀ CW hW hdW q
  have hp := pad Λ l hl c δ hδ n q
  obtain ⟨hv, hd⟩ := hp
  obtain ⟨D, hD⟩ : ∃ D, D = oneHoleSmoothFirstDerivatives (Λ.supercell l hl) n c
      ((2 * δ) / (l : ℝ)) := ⟨_, rfl⟩
  rw [← hD] at hd ⊢
  obtain ⟨b, hb⟩ : ∃ b, b = oneHoleSmoothRep c ((2 * δ) / (l : ℝ)) n q := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = oneHoleSmoothRep c (δ / (l : ℝ)) n q := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ) ^ 2 := ⟨_, rfl⟩
  rw [← hb, ← hT] at hv
  rw [← hT, ← hc₀] at hd
  rw [← hc₀]
  have e1 : (oneHoleSmoothRep c ((2 * δ) / (l : ℝ)) n * W₀) q = b * W₀ q := by
    rw [hb]; rfl
  have e2 : (oneHoleSmoothRep c (δ / (l : ℝ)) n * W₁) q = T * W₁ q := by
    rw [hT]; rfl
  have e3 (i : Fin n) (j : Fin 3) : (D.mul dW₀).d i j q = D.d i j q * W₀ q + b * dW₀.d i j q := by
    rw [hb, hD]; rfl
  rw [e1, e2]
  simp only [e3]
  have hW1 : 0 ≤ W₁ q := (abs_nonneg _).trans (hW q)
  have hW2 : (W₀ q) ^ 2 ≤ (W₁ q) ^ 2 := by
    rw [← sq_abs (W₀ q)]; exact pow_le_pow_left₀ (abs_nonneg _) (hW q) 2
  have hb2 : b ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs b, ← sq_abs T]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_of_nonneg hW1]
    exact mul_le_mul hv (hW q) (abs_nonneg _) (abs_nonneg _)
  · have step : (∑ i, ∑ j, (D.d i j q * W₀ q + b * dW₀.d i j q) ^ 2) ≤
        ∑ i, ∑ j, (2 * (W₀ q) ^ 2 * (D.d i j q) ^ 2 + 2 * b ^ 2 * (dW₀.d i j q) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (D.d i j q * W₀ q - b * dW₀.d i j q)]
    have split : (∑ i, ∑ j, (2 * (W₀ q) ^ 2 * (D.d i j q) ^ 2 + 2 * b ^ 2 * (dW₀.d i j q) ^ 2)) =
        2 * (W₀ q) ^ 2 * (∑ i, ∑ j, (D.d i j q) ^ 2) +
          2 * b ^ 2 * (∑ i, ∑ j, (dW₀.d i j q) ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [split] at step
    have t1 : 2 * (W₀ q) ^ 2 * (∑ i, ∑ j, (D.d i j q) ^ 2) ≤ 2 * (W₁ q) ^ 2 * (c₀ * T ^ 2) :=
      mul_le_mul (by linarith) hd (by positivity) (by positivity)
    have t2 : 2 * b ^ 2 * (∑ i, ∑ j, (dW₀.d i j q) ^ 2) ≤ 2 * T ^ 2 * (CW * (W₁ q) ^ 2) := by
      have hs : (0 : ℝ) ≤ ∑ i, ∑ j, (dW₀.d i j q) ^ 2 := by positivity
      calc 2 * b ^ 2 * (∑ i, ∑ j, (dW₀.d i j q) ^ 2)
          ≤ 2 * T ^ 2 * (∑ i, ∑ j, (dW₀.d i j q) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hs
        _ ≤ 2 * T ^ 2 * (CW * (W₁ q) ^ 2) :=
            mul_le_mul_of_nonneg_left (hdW q) (by positivity)
    nlinarith [step, t1, t2]


/-- A product of symmetric gates is symmetric. -/
theorem rep_mul_perm {n : ℕ} {a W : Rep n} (ha : ∀ (π : Equiv.Perm (Fin n)) q, a (q ∘ π) = a q)
    (hW : ∀ (π : Equiv.Perm (Fin n)) q, W (q ∘ π) = W q) (π : Equiv.Perm (Fin n))
    (q : SectorConfig n) : (a * W) (q ∘ π) = (a * W) q := by
  change a (q ∘ π) * W (q ∘ π) = a q * W q
  rw [ha, hW]

/-- **Weighted gate costs on the one-tag chart.** For mask widths `w₀ = 2δ'/l` and
`w₁ = δ'/l` and weights `|W₀| ≤ W₁` with `Σ |∇W₀|² ≤ C_W W₁²`, the weighted gate mask at `w₁`
dominates the weighted gate mask at `w₀` in value, and pays its squared IMS derivatives against
the chart embedding with constant `2 (K ‖toCoordCLM Λ‖² / (2δ')² + C_W)`. -/
theorem oneTag_weighted_gate_costs :
    ∃ K ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
      {z : Cell} {width shift : ℝ} (Q : E.OneHoleShiftedExteriorForm g z width shift)
      (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)) (receiver : Cell)
      (δ' w₀ w₁ : ℝ), 0 < δ' → w₀ = (2 * δ') / (l : ℝ) → w₁ = δ' / (l : ℝ) →
      ∀ (W₀ W₁ : Rep (spectators M l)) (dW₀ : FirstDerivatives (Λ.supercell l hl) W₀)
        (dW₁ : FirstDerivatives (Λ.supercell l hl) W₁) (CW : ℝ)
        (s₀ : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, W₀ (q ∘ π) = W₀ q)
        (s₁ : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, W₁ (q ∘ π) = W₁ q),
      (∀ q, |W₀ q| ≤ W₁ q) → (∀ q, (∑ i, ∑ j, (dW₀.d i j q) ^ 2) ≤ CW * (W₁ q) ^ 2) →
      (∀ h, ‖(gateMask Q inj ((oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l)
          receiver w₀).mul dW₀) (rep_mul_perm (oneHoleSmoothRep_perm receiver w₀ _) s₀)).value h‖ ^ 2
        ≤ ‖(gateMask Q inj ((oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l)
          receiver w₁).mul dW₁) (rep_mul_perm (oneHoleSmoothRep_perm receiver w₁ _) s₁)).value h‖ ^ 2) ∧
      ∀ f, 2 * (∑ i, ∑ k, ‖columnMult (Λ.supercell l hl)
          (((oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l) receiver w₀).mul
            dW₀).d i k) (Q.evaluation f)‖ ^ 2) ≤
        (2 * (K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ') ^ 2 + CW)) *
          ‖(gateMask Q inj ((oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l)
            receiver w₁).mul dW₁) (rep_mul_perm (oneHoleSmoothRep_perm receiver w₁ _) s₁)).value
            ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).embed f)‖ ^ 2 := by
  obtain ⟨K, hK, pt⟩ := oneHole_weighted_gate_pointwise
  refine ⟨K, hK, ?_⟩
  intro Λ M l hl E g z width shift Q inj receiver δ' w₀ w₁ hδ' h₀ h₁ W₀ W₁ dW₀ dW₁ CW s₀ s₁ hW hdW
  subst h₀ h₁
  have hp := pt Λ l hl receiver δ' hδ' (spectators M l) W₀ W₁ dW₀ CW hW hdW
  refine ⟨fun h => ?_, fun f => ?_⟩
  · rw [gateMask_value, gateMask_value]
    have := columnMult_sum_sq_le_of_pointwise (S := Λ.supercell l hl) (ι := Unit)
      (fun _ => oneHoleSmoothRep receiver ((2 * δ') / (l : ℝ)) (spectators M l) * W₀)
      (oneHoleSmoothRep receiver (δ' / (l : ℝ)) (spectators M l) * W₁) (C := 1)
      (fun q => by
        simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
        rw [← sq_abs, ← sq_abs ((oneHoleSmoothRep receiver (δ' / (l : ℝ)) (spectators M l) * W₁) q)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hp q).1 2) h
    simpa using this
  · rw [gateMask_value]
    have e2 : ‖columnMult (Λ.supercell l hl)
        (oneHoleSmoothRep receiver (δ' / (l : ℝ)) (spectators M l) * W₁)
        ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).embed f)‖ ^ 2 =
        2 * ‖columnMult (Λ.supercell l hl)
          (oneHoleSmoothRep receiver (δ' / (l : ℝ)) (spectators M l) * W₁) (Q.evaluation f)‖ ^ 2 := by
      change ‖columnMult (Λ.supercell l hl) _ ((Real.sqrt 2 : ℂ) • Q.evaluation f)‖ ^ 2 = _
      rw [← gateCLM_apply _ ((Real.sqrt 2 : ℂ) • Q.evaluation f), map_smul, gateCLM_apply,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (by norm_num)]
    rw [e2]
    have hsum := columnMult_sum_sq_le_of_pointwise (S := Λ.supercell l hl)
      (ι := Fin (spectators M l) × Fin 3)
      (fun ik => ((oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l) receiver
        ((2 * δ') / (l : ℝ))).mul dW₀).d ik.1 ik.2)
      (oneHoleSmoothRep receiver (δ' / (l : ℝ)) (spectators M l) * W₁)
      (C := 2 * (K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ') ^ 2 + CW))
      (fun q => by
        rw [Fintype.sum_prod_type]
        exact (hp q).2) (Q.evaluation f)
    rw [Fintype.sum_prod_type] at hsum
    nlinarith only [hsum]


/-- A weighted gate at width `w'` lies in the plateau of the one-hole mask at width `w` once
`2 w ≤ w'`. -/
theorem weighted_gate_plateau (c : Cell) {w w' : ℝ} (hw : 0 < w) (hww : 2 * w ≤ w') (n : ℕ)
    (W : Rep n) (q : SectorConfig n) :
    oneHoleSmoothRep c w n q * (oneHoleSmoothRep c w' n * W) q = (oneHoleSmoothRep c w' n * W) q := by
  change oneHoleSmoothRep c w n q * (oneHoleSmoothRep c w' n q * W q) =
    oneHoleSmoothRep c w' n q * W q
  rw [← mul_assoc, oneHoleSmoothRep_mul_of_scale c hw hww n q]

/-- **Weighted tower dominations.** Let pad `j` carry the weighted gate with mask width
`2^(N+2+(P-j)) δ / l` and weight `W j`, where `|W j| ≤ W (j+1)` and
`Σ |∇ W j|² ≤ C_W (W (j+1))²`. Then each pad `j < P` is dominated by pad `j+1`: the mask value
with constant one, and the squared IMS derivatives with the uniform constant
`2 (K ‖toCoordCLM Λ‖² / (2δ)² + C_W)`. -/
theorem oneHole_weighted_tower_dominations :
    ∃ K ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
      {z : Cell} {width shift : ℝ} (Q : E.OneHoleShiftedExteriorForm g z width shift)
      (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)) (receiver : Cell)
      {δ : ℝ}, 0 < δ → ∀ (N P kTop : ℕ) {U : Set Phys} {openU : IsOpen U} {Z κ σ C₁ C₂ : ℝ}
      {u : Lp Q.Carrier 2 (volume : Measure Phys)}
      (W : ℕ → Rep (spectators M l)) (dW : ∀ j, FirstDerivatives (Λ.supercell l hl) (W j))
      (sW : ∀ j (π : Equiv.Perm (Fin (spectators M l))) q, W j (q ∘ π) = W j q) (CW : ℝ),
      (∀ j < P, ∀ q, |W j q| ≤ W (j+1) q) →
      (∀ j < P, ∀ q, (∑ i, ∑ k, ((dW j).d i k q) ^ 2) ≤ CW * (W (j+1) q) ^ 2) →
      ∀ (R : ℕ → OneTagPhysicalRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj)
        kTop openU Z κ σ C₁ C₂ u),
      (∀ j, (R j).J = gateMask Q inj ((oneHoleSmoothFirstDerivatives (Λ.supercell l hl)
          (spectators M l) receiver (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ)))).mul (dW j))
          (rep_mul_perm (oneHoleSmoothRep_perm receiver (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ))) _)
            (sW j))) →
      (∀ j f, ∑ i, ‖(R j).A.derivative i f‖ ^ 2 = 2 * ∑ i, ∑ k,
          ‖columnMult (Λ.supercell l hl) (((oneHoleSmoothFirstDerivatives (Λ.supercell l hl)
            (spectators M l) receiver (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ)))).mul (dW j)).d i k)
            (Q.evaluation f)‖ ^ 2) →
      ∀ j < P, (∀ h, ‖(R j).J.value h‖ ^ 2 ≤ ‖(R (j+1)).J.value h‖ ^ 2) ∧
        ∀ f, ∑ i, ‖(R j).A.derivative i f‖ ^ 2 ≤
          (2 * (K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ) ^ 2 + CW)) *
          ‖(R (j+1)).J.value
            ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).embed f)‖ ^ 2 := by
  obtain ⟨K, hK, cost⟩ := oneTag_weighted_gate_costs
  refine ⟨K, hK, ?_⟩
  intro Λ M l hl E g z width shift Q inj receiver δ hδ N P kTop U openU Z κ σ C₁ C₂ u W dW sW CW
    hW hdW R hJ hIMS j hj
  have hδ' : 0 < 2 ^ (N + 1 + (P - j)) * δ := mul_pos (pow_pos two_pos _) hδ
  have e₀ : 2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ)) = (2 * (2 ^ (N + 1 + (P - j)) * δ)) / (l : ℝ) := by
    rw [show N + 2 + (P - j) = (N + 1 + (P - j)) + 1 by omega, pow_succ]
    ring
  have e₁ : 2 ^ (N + 2 + (P - (j+1))) * (δ / (l : ℝ)) = (2 ^ (N + 1 + (P - j)) * δ) / (l : ℝ) := by
    rw [show N + 2 + (P - (j+1)) = N + 1 + (P - j) by omega]
    ring
  have hc := cost Q inj receiver _ _ _ hδ' e₀ e₁ (W j) (W (j+1)) (dW j) (dW (j+1)) CW (sW j)
    (sW (j+1)) (hW j hj) (hdW j hj)
  obtain ⟨vm, deriv⟩ := hc
  have coef : 2 * (K * ‖toCoordCLM Λ‖ ^ 2 / (2 * (2 ^ (N + 1 + (P - j)) * δ)) ^ 2 + CW) ≤
      2 * (K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ) ^ 2 + CW) := by
    have : K * ‖toCoordCLM Λ‖ ^ 2 / (2 * (2 ^ (N + 1 + (P - j)) * δ)) ^ 2 ≤
        K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have : (1 : ℝ) ≤ 2 ^ (N + 1 + (P - j)) := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  refine ⟨fun h => ?_, fun f => ?_⟩
  · rw [hJ j, hJ (j+1)]
    exact vm h
  · rw [hIMS j f, hJ (j+1)]
    exact (deriv f).trans (mul_le_mul_of_nonneg_right coef (sq_nonneg _))

end ThermalCrystals.Ground
