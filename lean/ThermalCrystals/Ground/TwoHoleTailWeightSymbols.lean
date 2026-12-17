import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.NormingPhysicalPair
import ThermalCrystals.Ground.TwoHoleTailGateSymbols

/-!
# 2B.1′: symbol bounds for the weighted gate ladder

The IMS step of the 2B induction needs, for the weighted depth mask
`J_i ∘ 𝔐^p 𝔖^q`, the pointwise symbol bound
`Σ |∂(J_i 𝔐^p 𝔖^q)|² ≤ C (J_{i+1} 𝔐^p 𝔖^{q+1/2})²`.

* `rpow_mul_first_sq_le`: generic product-of-powers bound. If two symbols `f, g ≥ 1` have
  slot gradients bounded by `K g`, then `f^p g^q` has slot gradients bounded by
  `2K(p²+q²)(f^p g^{q+1/2})²`, for all real exponents.
* `GroundCell.twoHoleWeight_first_sq_le`: the physical weight `𝔐^p 𝔖^q`, with one constant
  for all large cells, all centres and all spectator configurations.
* `GroundCell.twoHoleGate_first_sq_le`: the weighted depth mask, dominated by the next
  depth mask times the half-step heavier weight.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GateKinetic SpectatorSymbol
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

namespace SpectatorSymbol

variable {S : Lattice} {n : ℕ}

/-- Pointwise derivative of `f^p g^q` in one slot direction. -/
theorem rpow_mul_first_eq {f g : (Fin n → Cell) → ℝ} {p r : ℝ}
    (hf : ContDiff ℝ 1 (lift S f)) (hg : ContDiff ℝ 1 (lift S g))
    (hW : ContDiff ℝ 1 (lift S fun y => f y ^ p * g y ^ r))
    (f1 : ∀ y, 1 ≤ f y) (g1 : ∀ y, 1 ≤ g y) (i : Fin n) (j : Fin 3) (q : SectorConfig n) :
    (first hW).d i j q =
      f (fun k => (q k).1) ^ p * (r * g (fun k => (q k).1) ^ (r - 1) * (first hg).d i j q) +
        g (fun k => (q k).1) ^ r * (p * f (fun k => (q k).1) ^ (p - 1) * (first hf).d i j q) := by
  choose x hx using fun k => (greenProjection_openQuotient S).surjective (q k).1
  have hp : (fun k => greenProjection S (x k)) = fun k => (q k).1 := funext hx
  rw [first_eq_slot hW i j q x hx, first_eq_slot hf i j q x hx, first_eq_slot hg i j q x hx]
  let F := fun y => lift S f (Function.update x i y)
  let G := fun y => lift S g (Function.update x i y)
  have dF : HasFDerivAt F (fderiv ℝ F (x i)) (x i) :=
    ((hf.comp (contDiff_update (𝕜:=ℝ) 1 x i)).differentiable (by simp) _).hasFDerivAt
  have dG : HasFDerivAt G (fderiv ℝ G (x i)) (x i) :=
    ((hg.comp (contDiff_update (𝕜:=ℝ) 1 x i)).differentiable (by simp) _).hasFDerivAt
  have Fx : F (x i) = f (fun k => (q k).1) := by
    simp only [F, lift, Function.update_eq_self]; exact congrArg f hp
  have Gx : G (x i) = g (fun k => (q k).1) := by
    simp only [G, lift, Function.update_eq_self]; exact congrArg g hp
  have Fpos : F (x i) ≠ 0 := by rw [Fx]; exact (zero_lt_one.trans_le (f1 _)).ne'
  have Gpos : G (x i) ≠ 0 := by rw [Gx]; exact (zero_lt_one.trans_le (g1 _)).ne'
  have d : HasFDerivAt (fun y => F y ^ p * G y ^ r) _ (x i) :=
    (dF.rpow_const (p := p) (Or.inl Fpos)).mul (dG.rpow_const (p := r) (Or.inl Gpos))
  change fderiv ℝ (fun y => F y ^ p * G y ^ r) (x i) _ = _
  rw [d.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Fx, Gx]
  ring

/-- Generic weight-symbol bound for products of real powers of two symbols `≥ 1`. -/
theorem rpow_mul_first_sq_le {f g : (Fin n → Cell) → ℝ} {p r K : ℝ}
    (hf : ContDiff ℝ 1 (lift S f)) (hg : ContDiff ℝ 1 (lift S g))
    (hW : ContDiff ℝ 1 (lift S fun y => f y ^ p * g y ^ r))
    (f1 : ∀ y, 1 ≤ f y) (g1 : ∀ y, 1 ≤ g y) (hK : 0 ≤ K) (q : SectorConfig n)
    (bf : (∑ i, ∑ j, ((first hf).d i j q)^2) ≤ K * g (fun k => (q k).1))
    (bg : (∑ i, ∑ j, ((first hg).d i j q)^2) ≤ K * g (fun k => (q k).1)) :
    (∑ i, ∑ j, ((first hW).d i j q)^2) ≤
      2 * K * (p^2 + r^2) * (f (fun k => (q k).1) ^ p * g (fun k => (q k).1) ^ (r + 1/2))^2 := by
  set F := f (fun k => (q k).1)
  set G := g (fun k => (q k).1)
  have F1 : 1 ≤ F := f1 _
  have G1 : 1 ≤ G := g1 _
  have F0 : 0 < F := zero_lt_one.trans_le F1
  have G0 : 0 < G := zero_lt_one.trans_le G1
  set a := F ^ p
  set b := G ^ r
  have a0 : 0 < a := Real.rpow_pos_of_pos F0 p
  have b0 : 0 < b := Real.rpow_pos_of_pos G0 r
  have Fm : F ^ (p - 1) = a / F := Real.rpow_sub_one F0.ne' p
  have Gm : G ^ (r - 1) = b / G := Real.rpow_sub_one G0.ne' r
  have target : (F ^ p * G ^ (r + 1/2))^2 = a^2 * b^2 * G := by
    rw [Real.rpow_add G0, mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt G0.le]
    ring
  rw [target]
  let dF := fun i j => (first hf).d i j q
  let dG := fun i j => (first hg).d i j q
  have each (i : Fin n) (j : Fin 3) : ((first hW).d i j q)^2 ≤
      2 * (a^2 * b^2 * r^2 / G^2) * (dG i j)^2 + 2 * (a^2 * b^2 * p^2 / F^2) * (dF i j)^2 := by
    rw [rpow_mul_first_eq hf hg hW f1 g1 i j q, Fm, Gm]
    have e : ∀ u v : ℝ, (u + v)^2 ≤ 2*u^2 + 2*v^2 := fun u v => by nlinarith [sq_nonneg (u - v)]
    refine (e _ _).trans (le_of_eq ?_)
    field_simp
    ring
  have sumle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sumle
  refine sumle.trans ?_
  have c₁ : 0 ≤ 2 * (a^2 * b^2 * r^2 / G^2) := by positivity
  have c₂ : 0 ≤ 2 * (a^2 * b^2 * p^2 / F^2) := by positivity
  have t₁ := mul_le_mul_of_nonneg_left bg c₁
  have t₂ := mul_le_mul_of_nonneg_left bf c₂
  refine (add_le_add t₁ t₂).trans ?_
  have G2 : 1 ≤ G^2 := one_le_pow₀ G1
  have F2 : 1 ≤ F^2 := one_le_pow₀ F1
  have i₁ : a^2 * b^2 * r^2 / G^2 ≤ a^2 * b^2 * r^2 := div_le_self (by positivity) G2
  have i₂ : a^2 * b^2 * p^2 / F^2 ≤ a^2 * b^2 * p^2 := div_le_self (by positivity) F2
  have KG : 0 ≤ K * G := mul_nonneg hK G0.le
  calc 2 * (a^2 * b^2 * r^2 / G^2) * (K * G) + 2 * (a^2 * b^2 * p^2 / F^2) * (K * G)
      ≤ 2 * (a^2 * b^2 * r^2) * (K * G) + 2 * (a^2 * b^2 * p^2) * (K * G) := by gcongr
    _ = _ := by ring

theorem pair_sum_eq {S : Lattice} {s m : Rep n}
    (D : FirstDerivatives S s) (F : FirstDerivatives S m) (q : SectorConfig n) :
    (∑ p : Fin n × Fin 3, ∑ k, ((normingPairDerivatives D F k).d p.1 p.2 q)^2) =
      (∑ i, ∑ j, (D.d i j q)^2) + ∑ i, ∑ j, (F.d i j q)^2 := by
  simp only [Fin.sum_univ_two, Fintype.sum_prod_type]
  change (∑ i, ∑ j, ((D.d i j q)^2 + (F.d i j q)^2)) = _
  simp only [Finset.sum_add_distrib]

/-- Each part of a joint pair gradient sum is bounded by the joint sum. -/
theorem pair_parts_le {S : Lattice} {s m : Rep n}
    (D : FirstDerivatives S s) (F : FirstDerivatives S m) (q : SectorConfig n) :
    (∑ i, ∑ j, (D.d i j q)^2) ≤
        ∑ p : Fin n × Fin 3, ∑ k, ((normingPairDerivatives D F k).d p.1 p.2 q)^2 ∧
      (∑ i, ∑ j, (F.d i j q)^2) ≤
        ∑ p : Fin n × Fin 3, ∑ k, ((normingPairDerivatives D F k).d p.1 p.2 q)^2 := by
  rw [pair_sum_eq]
  have h₁ : 0 ≤ ∑ i, ∑ j, (D.d i j q)^2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ ∑ i, ∑ j, (F.d i j q)^2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨le_add_of_nonneg_right h₂, le_add_of_nonneg_left h₁⟩

end SpectatorSymbol

namespace GroundCell

/-- **Weight symbol bound.** One constant `B`, fixed before the exponents, the cell size, the
hole centres, the restored charges and the spectator configuration, bounds the slot gradients of
`𝔐^p 𝔖^q` by `2 B (p² + q²)` times the half-step heavier weight `𝔐^p 𝔖^{q+1/2}`. -/
theorem twoHoleWeight_first_sq_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (r_obs : ℝ) :
    ∃ B ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (c R : Phys)
      (Z ζ p_exp q_exp : ℝ) (q : SectorConfig (M.q * l ^ 3 - 2)),
      (∑ i, ∑ j, ((first (E.twoHoleWeightFn_smooth η hη c R Z ζ r_obs p_exp q_exp)).d i j q)^2) ≤
        2 * B * (p_exp^2 + q_exp^2) * (E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) q)^2 := by
  obtain ⟨B, hB, L, cost⟩ := norming_physical_pair_cost Λ η hη r_obs r_obs
  refine ⟨B, hB, L, ?_⟩
  intro l hlL hl E c R Z ζ p_exp q_exp q
  let S := Λ.supercell l hl
  have hI := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c Z).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall c r_obs)
  have hJ := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη R ζ).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall R r_obs)
  have hM : ContDiff ℝ 1 (lift S (E.twoHoleFieldFn η c R Z ζ r_obs)) :=
    patchAmplitude_smooth E.cell.green_eq η hI hJ (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  have hS : ContDiff ℝ 1 (lift S (twoHoleCountFn (hl := hl) c R)) :=
    countSmooth S l (cellPoint S c) (cellPoint S R) (M.q * l ^ 3 - 2)
  have pair := cost l hlL hl E.cell.green_eq c R (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    Subset.rfl Subset.rfl hI hJ q
  have bm : (∑ i, ∑ j, ((first hM).d i j q)^2) ≤ B * twoHoleCountFn (hl := hl) c R (fun k => (q k).1) :=
    (pair_parts_le _ _ q).2.trans pair
  have bs : (∑ i, ∑ j, ((first hS).d i j q)^2) ≤ B * twoHoleCountFn (hl := hl) c R (fun k => (q k).1) :=
    (pair_parts_le _ _ q).1.trans pair
  exact rpow_mul_first_sq_le (p := p_exp) (r := q_exp) hM hS (E.twoHoleWeightFn_smooth η hη c R Z ζ r_obs p_exp q_exp)
    (E.one_le_twoHoleFieldFn η c R Z ζ r_obs) (fun y => one_le_twoHoleCountMajorant ..) hB q bm bs

/-- The half-step heavier weight dominates the weight. -/
theorem twoHoleWeightRep_le_half {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp : ℝ) (q : SectorConfig (M.q * l ^ 3 - 2)) :
    0 ≤ E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp q ∧
      E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp q ≤
        E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) q := by
  change 0 ≤ E.twoHoleWeightFn η c R Z ζ r_obs p_exp q_exp (fun k => (q k).1) ∧
    E.twoHoleWeightFn η c R Z ζ r_obs p_exp q_exp (fun k => (q k).1) ≤
      E.twoHoleWeightFn η c R Z ζ r_obs p_exp (q_exp + 1/2) (fun k => (q k).1)
  unfold twoHoleWeightFn
  have F1 := E.one_le_twoHoleFieldFn η c R Z ζ r_obs (fun k => (q k).1)
  have G1 := one_le_twoHoleCountMajorant l (cellPoint (Λ.supercell l hl) c)
    (cellPoint (Λ.supercell l hl) R) (fun k => (q k).1)
  have a0 := Real.rpow_nonneg (zero_le_one.trans F1) p_exp
  have b0 := Real.rpow_nonneg (zero_le_one.trans G1) q_exp
  refine ⟨mul_nonneg a0 b0, mul_le_mul_of_nonneg_left ?_ a0⟩
  exact Real.rpow_le_rpow_of_exponent_le G1 (by linarith)

/-- **Gate symbol bound (IMS weight step), uniform in the exponents.** The slot gradients of
the weighted depth mask `J_i ∘ 𝔐^p 𝔖^q` are dominated by the next depth mask times the half-step
heavier weight,
`Σ |∂(J_i 𝔐^p 𝔖^q)|² ≤ (4 B (p² + q²) + K/δ_i²) (J_{i+1} 𝔐^p 𝔖^{q+1/2})²` with `δ_i = 8δ/2^i`.
The constants `B, K` are fixed before the exponents, the cell size, the hole centres, the depth
and `δ`. -/
theorem twoHoleGate_first_sq_le_uniform {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (r_obs : ℝ) :
    ∃ B ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (c R : Phys) (Z ζ p_exp q_exp δ : ℝ), 0 < δ → ∀ (i : ℕ) (q : SectorConfig (M.q * l ^ 3 - 2)),
      (∑ a, ∑ j, ((E.twoHoleGateFirst η hη c R Z ζ r_obs p_exp q_exp δ i).d a j q)^2) ≤
        (2 * (2 * B * (p_exp^2 + q_exp^2)) + K / ((8 * δ) / (2:ℝ) ^ i)^2) *
          (twoHoleMaskRep (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + 1)) q *
            E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) q)^2 := by
  obtain ⟨B, hB, L, wt⟩ := twoHoleWeight_first_sq_le M η hη r_obs
  obtain ⟨K₀, hK₀, mk⟩ := twoHoleSmoothFirstDerivatives_bound
  refine ⟨B, hB, 2 * (K₀ * ‖toCoordCLM Λ‖^2), by positivity, L, ?_⟩
  intro l hlL hl E c R Z ζ p_exp q_exp δ hδ i q
  set Cw := 2 * B * (p_exp^2 + q_exp^2)
  let S := Λ.supercell l hl
  let n := M.q * l ^ 3 - 2
  have lpos : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  set δi := (8 * δ) / (2:ℝ) ^ i
  have δi0 : 0 < δi := by positivity
  set δs := δi / (l:ℝ)
  have δs0 : 0 < δs := div_pos δi0 lpos
  let Dm := twoHoleSmoothFirstDerivatives S n (cellPoint S c) (cellPoint S R) δs
  let Dw := first (E.twoHoleWeightFn_smooth η hη c R Z ζ r_obs p_exp q_exp)
  let m := twoHoleSmoothRep n (cellPoint S c) (cellPoint S R) δs q
  let m' := twoHoleSmoothRep n (cellPoint S c) (cellPoint S R) (δs/2) q
  let w := E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp q
  let w' := E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) q
  have hδ' : ((8 * δ) / (2:ℝ) ^ (i + 1)) / (l:ℝ) = δs / 2 := by
    simp only [δs, δi, pow_succ]
    field_simp
  have next : twoHoleMaskRep (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + 1)) q = m' := by
    rw [twoHoleMaskRep, hδ']
  rw [next]
  have m0 : 0 ≤ m := twoHoleSmoothRep_nonneg n _ _ δs q
  have mm : m ≤ m' := twoHoleSmoothRep_le_half n _ _ δs0 q
  obtain ⟨w0, ww⟩ := twoHoleWeightRep_le_half E η hη c R Z ζ r_obs p_exp q_exp q
  have Bm0 : 0 ≤ K₀ * ‖toCoordCLM Λ‖^2 / ((l:ℝ) * δs)^2 := by positivity
  have hBm : (K₀ * ‖toCoordCLM Λ‖^2 / ((l:ℝ) * δs)^2) = K₀ * ‖toCoordCLM Λ‖^2 / δi^2 := by
    simp only [δs]; field_simp
  have bm := twoHoleSmoothFirst_dom S n (cellPoint S c) (cellPoint S R) δs0 Bm0
    (fun q => mk Λ l hl n _ _ δs δs0 q) q
  have bw := wt l hlL hl E c R Z ζ p_exp q_exp q
  have each (a : Fin n) (j : Fin 3) :
      ((E.twoHoleGateFirst η hη c R Z ζ r_obs p_exp q_exp δ i).d a j q)^2 ≤
        2 * w^2 * (Dm.d a j q)^2 + 2 * m^2 * (Dw.d a j q)^2 := by
    change ((Dm.d a j q) * w + m * (Dw.d a j q))^2 ≤ _
    nlinarith [sq_nonneg (Dm.d a j q * w - m * Dw.d a j q)]
  have sumle := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each a j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sumle
  refine sumle.trans ?_
  rw [hBm] at bm
  have m2 : m^2 ≤ m'^2 := pow_le_pow_left₀ m0 mm 2
  have w2 : w^2 ≤ w'^2 := pow_le_pow_left₀ w0 ww 2
  have t₁ : 2 * w^2 * (∑ a, ∑ j, (Dm.d a j q)^2) ≤ 2 * (K₀ * ‖toCoordCLM Λ‖^2) / δi^2 * (m' * w')^2 := by
    calc 2 * w^2 * (∑ a, ∑ j, (Dm.d a j q)^2) ≤ 2 * w^2 * (K₀ * ‖toCoordCLM Λ‖^2 / δi^2 * m'^2) :=
          mul_le_mul_of_nonneg_left bm (by positivity)
      _ ≤ 2 * w'^2 * (K₀ * ‖toCoordCLM Λ‖^2 / δi^2 * m'^2) := by gcongr
      _ = _ := by ring
  have t₂ : 2 * m^2 * (∑ a, ∑ j, (Dw.d a j q)^2) ≤ 2 * Cw * (m' * w')^2 := by
    calc 2 * m^2 * (∑ a, ∑ j, (Dw.d a j q)^2) ≤ 2 * m^2 * (Cw * w'^2) :=
          mul_le_mul_of_nonneg_left bw (by positivity)
      _ ≤ 2 * m'^2 * (Cw * w'^2) := by gcongr
      _ = _ := by ring
  calc _ ≤ 2 * (K₀ * ‖toCoordCLM Λ‖^2) / δi^2 * (m' * w')^2 + 2 * Cw * (m' * w')^2 := add_le_add t₁ t₂
    _ = _ := by ring

/-- **Gate symbol bound (IMS weight step)** at fixed exponents: `twoHoleGate_first_sq_le_uniform`
with `C = 4 B (p² + q²)`. -/
theorem twoHoleGate_first_sq_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (r_obs p_exp q_exp : ℝ) :
    ∃ C ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (c R : Phys) (Z ζ δ : ℝ), 0 < δ → ∀ (i : ℕ) (q : SectorConfig (M.q * l ^ 3 - 2)),
      (∑ a, ∑ j, ((E.twoHoleGateFirst η hη c R Z ζ r_obs p_exp q_exp δ i).d a j q)^2) ≤
        (C + K / ((8 * δ) / (2:ℝ) ^ i)^2) *
          (twoHoleMaskRep (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + 1)) q *
            E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) q)^2 := by
  obtain ⟨B, hB, K, hK, L, h⟩ := twoHoleGate_first_sq_le_uniform M η hη r_obs
  exact ⟨2 * (2 * B * (p_exp^2 + q_exp^2)), by positivity, K, hK, L,
    fun l hlL hl E c R Z ζ δ hδ i q => h l hlL hl E c R Z ζ p_exp q_exp δ hδ i q⟩

end GroundCell

end ThermalCrystals.Ground
