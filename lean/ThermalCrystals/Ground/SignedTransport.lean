import ThermalCrystals.Ground.SignedTransportCore
import ThermalCrystals.Ground.TransportEndpoint

/-!
# Signed transport

The charge-weighted sum `ballNuclearSum` and `signed_transport`: at every large scale `D`,
for a normalized form-domain column with a hole, the one-hole lower bound, the budgets (P1) and
the (C2) modulus at the nuclei, `Σ_{R ∈ B_{3D}(c)} Z_R ρ(R) ≥ c_* D³`.

Route. Fix a coefficient law `ζ`, `ℓ = √D` and a small time `t`. For almost every coefficient
`a` the transported column `w = φ_{a,-t}^* v` keeps a hole of radius `b/2`, so the one-hole
lower bound at `w` and the upper bound `⟨H⟩_v ≤ CH`, with the kinetic and pair budget
(`column_transport`) and the tag budget (`tag_transport`), bound the nuclear energy at the
transported points (`SignedTransportCore`). The endpoint comparison (`endpoint_comparison`)
moves the transported points to the reference endpoints, whose coefficient average gains
`(2π/3) ρ_ion m₂ (t χ_D)²` over the nuclear potential, up to the contact kernel at the nuclei
(`radial_nuclear_increment`). The contact kernel against the density is the nuclear sum plus a
Hölder error (`contact_density`), and the mass of `χ_D² ρ` is of order `D³`
(`column_local_neutrality`). All other errors are `O(ℓ⁵) = O(D^{5/2})`.

1. `ballNuclearSum` as a finite sum over the supercell nuclei.
2. Real arithmetic.
3. The transport bound for almost every coefficient, and the gain inequality.
4. `signed_transport`, and the consumer shape.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator GateKinetic

namespace Transport

variable {Λ : Lattice}

/-- The charge-weighted sum `Σ_{R ∈ B_r(c)} Z_R f(R)` over the crystal nuclei in the closed ball.
The summand vanishes off a finite set, so the `tsum` is a finite sum. -/
def ballNuclearSum (M : NeutralMotif Λ) (c : Phys) (r : ℝ) (f : Phys → ℝ) : ℝ :=
  ∑' p : (_ : M.Site) × (Fin 3 → ℤ),
    if ‖crystalNucleus M p - c‖ ≤ r then M.charge p.1 * f (crystalNucleus M p) else 0

/-! ## 1. `ballNuclearSum` as a finite sum -/

section Nuclei

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

open Classical in
/-- **`ballNuclearSum` as a sum over the supercell nuclei.** When the ball fits in the chart,
the crystal nuclei in the closed ball correspond one to one to the supercell nuclei in the
projected ball. -/
private theorem signedTransport_ballNuclearSum_eq {ρ₀ r : ℝ}
    (hfit : ChartFits (Λ.supercell l hl) ρ₀) (hr : r ≤ ρ₀) (c : Phys) (F : Cell → ℝ) :
    letI := M.fintypeSite
    ballNuclearSum M c r (fun R => F (cellPoint (Λ.supercell l hl) R)) =
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c r then
          M.charge s * F (nucleusCell M l hl j s) else 0 := by
  let _ := M.fintypeSite
  classical
  let A : Set ((_ : M.Site) × (Fin 3 → ℤ)) := {p | ‖crystalNucleus M p - c‖ ≤ r}
  let J : ((_ : M.Site) × (Fin 3 → ℤ)) → (Fin 3 → Fin l) × M.Site :=
    fun p => (signedTransport_cellIndex l hl p.2, p.1)
  have hJ : ∀ p, cellPoint (Λ.supercell l hl) (crystalNucleus M p) =
      nucleusCell M l hl (J p).1 (J p).2 := signedTransport_cellPoint_crystalNucleus
  have hinj : InjOn J A := by
    intro p hp p' hp' he
    have h1 : cellPoint (Λ.supercell l hl) (crystalNucleus M p) =
        cellPoint (Λ.supercell l hl) (crystalNucleus M p') := by
      rw [hJ, hJ, he]
    have h2 := chartPoint_cellPoint (Λ.supercell l hl) c ρ₀ hfit _ (le_trans hp hr)
    have h3 := chartPoint_cellPoint (Λ.supercell l hl) c ρ₀ hfit _ (le_trans hp' hr)
    exact crystalNucleus_injective M (by rw [← h2, ← h3, h1])
  have hA : A.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
  have hmemA : ∀ p, p ∈ hA.toFinset ↔ ‖crystalNucleus M p - c‖ ≤ r := fun p => by
    rw [Set.Finite.mem_toFinset]
    exact Iff.rfl
  rw [ballNuclearSum, tsum_eq_sum (s := hA.toFinset)
      (fun p hp => ite_eq_right (by rwa [hmemA] at hp)),
    Finset.sum_congr rfl fun p hp => ite_eq_left ((hmemA p).1 hp),
    ← Fintype.sum_prod_type' (fun j s => if nucleusCell M l hl j s ∈
      radialCoreBall (Λ.supercell l hl) c r then M.charge s * F (nucleusCell M l hl j s) else 0),
    ← Finset.sum_filter]
  refine Finset.sum_nbij J ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, crystalNucleus M p, ?_, hJ p⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hmemA p).1 hp
  · rw [Set.Finite.coe_toFinset]
    exact hinj
  · intro x hx
    rw [Finset.coe_filter] at hx
    obtain ⟨-, y, hy, hyN⟩ := hx
    obtain ⟨m, hm⟩ := (signedTransport_cellPoint_eq_nucleusCell y x.1 x.2).1 hyN
    refine ⟨⟨x.2, fun i => ((x.1 i : ℕ) : ℤ) - (l : ℤ) * m i⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, hmemA, hm, ← dist_eq_norm, ← mem_closedBall]
      exact hy
    · change (signedTransport_cellIndex l hl _, x.2) = x
      rw [signedTransport_cellIndex_eq]
  · intro p _
    change M.charge p.1 * F (cellPoint (Λ.supercell l hl) (crystalNucleus M p)) = _
    rw [hJ]

end Nuclei

/-! ## 2. Real arithmetic -/

private theorem signedTransport_budget_le {ℓ P₀ : ℝ} (hℓ : 1 ≤ ℓ) (hP : 0 ≤ P₀) :
    P₀ * (1 + (ℓ ^ 2) ^ 3) ≤ 2 * P₀ * ℓ ^ 6 := by
  have hp6 : 1 ≤ ℓ ^ 6 := one_le_pow₀ hℓ
  have : 1 + (ℓ ^ 2) ^ 3 ≤ 2 * ℓ ^ 6 := by
    have : (ℓ ^ 2) ^ 3 = ℓ ^ 6 := by ring
    linarith
  have := mul_le_mul_of_nonneg_left this hP
  linarith

private theorem signedTransport_sqrt_le {x P₀ y : ℝ} (hP : 0 ≤ P₀) (hy : 0 ≤ y)
    (h : x ≤ 2 * P₀ * y ^ 2) : Real.sqrt x ≤ Real.sqrt (2 * P₀) * y := by
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
  exact h

private theorem signedTransport_neutral_error_le {ℓ P₀ : ℝ} (hℓ : 1 ≤ ℓ) (hP : 0 ≤ P₀) :
    Real.sqrt (P₀ * (1 + (ℓ ^ 2) ^ 3) * ℓ ^ 2) + P₀ * (1 + (ℓ ^ 2) ^ 3) / ℓ ^ 2 +
        (ℓ ^ 2) ^ 2 + 1 ≤ (Real.sqrt (2 * P₀) + 2 * P₀ + 2) * ℓ ^ 5 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hF := signedTransport_budget_le hℓ hP
  have hp5 : 1 ≤ ℓ ^ 5 := one_le_pow₀ hℓ
  have hp45 : ℓ ^ 4 ≤ ℓ ^ 5 := pow_le_pow_right₀ hℓ (by norm_num)
  have hp67 : ℓ ^ 6 ≤ ℓ ^ 7 := pow_le_pow_right₀ hℓ (by norm_num)
  have hp810 : ℓ ^ 8 ≤ ℓ ^ 10 := pow_le_pow_right₀ hℓ (by norm_num)
  have ha : Real.sqrt (P₀ * (1 + (ℓ ^ 2) ^ 3) * ℓ ^ 2) ≤ Real.sqrt (2 * P₀) * ℓ ^ 5 := by
    refine signedTransport_sqrt_le hP (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_right hF (by positivity : (0 : ℝ) ≤ ℓ ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hp810 (by positivity : (0 : ℝ) ≤ 2 * P₀)
    have e1 : 2 * P₀ * ℓ ^ 6 * ℓ ^ 2 = 2 * P₀ * ℓ ^ 8 := by ring
    have e2 : 2 * P₀ * (ℓ ^ 5) ^ 2 = 2 * P₀ * ℓ ^ 10 := by ring
    linarith
  have hb : P₀ * (1 + (ℓ ^ 2) ^ 3) / ℓ ^ 2 ≤ 2 * P₀ * ℓ ^ 5 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left hp67 (by positivity : (0 : ℝ) ≤ 2 * P₀)
    have e1 : 2 * P₀ * ℓ ^ 5 * ℓ ^ 2 = 2 * P₀ * ℓ ^ 7 := by ring
    linarith
  have hc : (ℓ ^ 2) ^ 2 + 1 ≤ 2 * ℓ ^ 5 := by
    have e1 : (ℓ ^ 2) ^ 2 = ℓ ^ 4 := by ring
    linarith
  have e : (Real.sqrt (2 * P₀) + 2 * P₀ + 2) * ℓ ^ 5 =
      Real.sqrt (2 * P₀) * ℓ ^ 5 + 2 * P₀ * ℓ ^ 5 + 2 * ℓ ^ 5 := by ring
  linarith

private theorem signedTransport_kinetic_error_le {ℓ P₀ t Cct : ℝ} (hℓ : 1 ≤ ℓ) (hP : 0 ≤ P₀)
    (ht : 0 ≤ t) (hCct : 0 ≤ Cct) :
    Cct * t / ℓ * (P₀ * (1 + (ℓ ^ 2) ^ 3) + P₀ * (1 + (ℓ ^ 2) ^ 3)) ≤
      Cct * t * (4 * P₀) * ℓ ^ 5 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hF := signedTransport_budget_le hℓ hP
  have h1 : (P₀ * (1 + (ℓ ^ 2) ^ 3) + P₀ * (1 + (ℓ ^ 2) ^ 3)) / ℓ ≤ 4 * P₀ * ℓ ^ 5 := by
    rw [div_le_iff₀ hℓ0]
    have e1 : 4 * P₀ * ℓ ^ 5 * ℓ = 2 * (2 * P₀ * ℓ ^ 6) := by ring
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCct ht)
  calc Cct * t / ℓ * (P₀ * (1 + (ℓ ^ 2) ^ 3) + P₀ * (1 + (ℓ ^ 2) ^ 3)) =
        Cct * t * ((P₀ * (1 + (ℓ ^ 2) ^ 3) + P₀ * (1 + (ℓ ^ 2) ^ 3)) / ℓ) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

private theorem signedTransport_tag_error_le {ℓ P₀ κ l : ℝ} (hℓ : 1 ≤ ℓ) (hP : 0 ≤ P₀) (hκ : 0 < κ)
    (hl : κ * (4 * ℓ ^ 2) ≤ l) :
    Real.sqrt (P₀ * (1 + (ℓ ^ 2) ^ 3)) + P₀ * (1 + (ℓ ^ 2) ^ 3) / l ^ 2 ≤
      (Real.sqrt (2 * P₀) + P₀ / (8 * κ ^ 2)) * ℓ ^ 5 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hF := signedTransport_budget_le hℓ hP
  have hp69 : ℓ ^ 6 ≤ ℓ ^ 9 := pow_le_pow_right₀ hℓ (by norm_num)
  have hp610 : ℓ ^ 6 ≤ ℓ ^ 10 := pow_le_pow_right₀ hℓ (by norm_num)
  have he : Real.sqrt (P₀ * (1 + (ℓ ^ 2) ^ 3)) ≤ Real.sqrt (2 * P₀) * ℓ ^ 5 := by
    refine signedTransport_sqrt_le hP (by positivity) ?_
    have h2 := mul_le_mul_of_nonneg_left hp610 (by positivity : (0 : ℝ) ≤ 2 * P₀)
    have e2 : 2 * P₀ * (ℓ ^ 5) ^ 2 = 2 * P₀ * ℓ ^ 10 := by ring
    linarith
  have hf : P₀ * (1 + (ℓ ^ 2) ^ 3) / l ^ 2 ≤ P₀ / (8 * κ ^ 2) * ℓ ^ 5 := by
    have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
    have hl2 : 16 * κ ^ 2 * ℓ ^ 4 ≤ l ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hl 2
      have e : (κ * (4 * ℓ ^ 2)) ^ 2 = 16 * κ ^ 2 * ℓ ^ 4 := by ring
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 : P₀ / (8 * κ ^ 2) * ℓ ^ 5 * (16 * κ ^ 2 * ℓ ^ 4) = 2 * P₀ * ℓ ^ 9 := by
      field_simp
      ring
    have h2 := mul_le_mul_of_nonneg_left hl2
      (by positivity : (0 : ℝ) ≤ P₀ / (8 * κ ^ 2) * ℓ ^ 5)
    have h3 := mul_le_mul_of_nonneg_left hp69 (by positivity : (0 : ℝ) ≤ 2 * P₀)
    linarith
  have e : (Real.sqrt (2 * P₀) + P₀ / (8 * κ ^ 2)) * ℓ ^ 5 =
      Real.sqrt (2 * P₀) * ℓ ^ 5 + P₀ / (8 * κ ^ 2) * ℓ ^ 5 := by ring
  linarith

private theorem signedTransport_endpoint_error_le {ℓ t : ℝ} (hℓ : 1 ≤ ℓ) (ht : 0 ≤ t) :
    (t * ℓ / ℓ ^ 2 + t ^ 2 / ℓ) * (1 + (ℓ ^ 2) ^ 3) ≤ 2 * (t + t ^ 2) * ℓ ^ 5 := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : t * ℓ / ℓ ^ 2 + t ^ 2 / ℓ = (t + t ^ 2) / ℓ := by
    field_simp
  have hp6 : 1 ≤ ℓ ^ 6 := one_le_pow₀ hℓ
  have h2 : 1 + (ℓ ^ 2) ^ 3 ≤ 2 * ℓ ^ 6 := by
    have : (ℓ ^ 2) ^ 3 = ℓ ^ 6 := by ring
    linarith
  rw [h1]
  calc (t + t ^ 2) / ℓ * (1 + (ℓ ^ 2) ^ 3) ≤ (t + t ^ 2) / ℓ * (2 * ℓ ^ 6) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * (t + t ^ 2) * ℓ ^ 5 := by
        field_simp

private theorem signedTransport_error_le {ℓ P₀ κ l t Cn R Cb CH Cct Ctg Cen : ℝ}
    (hℓ : 1 ≤ ℓ) (hP : 0 ≤ P₀) (hκ : 0 < κ) (hl : κ * (4 * ℓ ^ 2) ≤ l) (ht : 0 ≤ t)
    (hR : 0 ≤ R) (hCn : 0 ≤ Cn) (hCct : 0 ≤ Cct) (hCtg : 0 ≤ Ctg) (hCen : 0 ≤ Cen) :
    2 * Real.pi / 3 * t ^ 2 * (R * (Cn * (Real.sqrt (P₀ * (1 + (ℓ ^ 2) ^ 3) * ℓ ^ 2) +
        P₀ * (1 + (ℓ ^ 2) ^ 3) / ℓ ^ 2 + (ℓ ^ 2) ^ 2 + 1))) +
      max (Cb + CH + Cct * t / ℓ * (P₀ * (1 + (ℓ ^ 2) ^ 3) + P₀ * (1 + (ℓ ^ 2) ^ 3)) +
        Ctg * t * (Real.sqrt (P₀ * (1 + (ℓ ^ 2) ^ 3)) + P₀ * (1 + (ℓ ^ 2) ^ 3) / l ^ 2)) 0 +
      Cen * (t * ℓ / ℓ ^ 2 + t ^ 2 / ℓ) * (1 + (ℓ ^ 2) ^ 3) ≤
    (2 * Real.pi / 3 * t ^ 2 * (R * (Cn * (Real.sqrt (2 * P₀) + 2 * P₀ + 2))) + (|Cb| + |CH|) +
      Cct * t * (4 * P₀) + Ctg * t * (Real.sqrt (2 * P₀) + P₀ / (8 * κ ^ 2)) +
      2 * Cen * (t + t ^ 2)) * ℓ ^ 5 := by
  have hp5 : 1 ≤ ℓ ^ 5 := one_le_pow₀ hℓ
  have hE1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (signedTransport_neutral_error_le hℓ hP) hCn) hR)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi / 3 * t ^ 2)
  have hd := signedTransport_kinetic_error_le hℓ hP ht hCct
  have hg := mul_le_mul_of_nonneg_left (signedTransport_tag_error_le hℓ hP hκ hl)
    (mul_nonneg hCtg ht)
  have hEP := mul_le_mul_of_nonneg_left (signedTransport_endpoint_error_le hℓ ht) hCen
  have hab : 0 ≤ |Cb| + |CH| := by positivity
  have h1 : Cb + CH ≤ (|Cb| + |CH|) * ℓ ^ 5 := by
    have := le_abs_self Cb
    have := le_abs_self CH
    have := mul_le_mul_of_nonneg_left hp5 hab
    linarith
  have h3 : 0 ≤ Cct * t * (4 * P₀) * ℓ ^ 5 := by
    have := mul_nonneg hCct ht
    positivity
  have h4 : 0 ≤ Ctg * t * ((Real.sqrt (2 * P₀) + P₀ / (8 * κ ^ 2)) * ℓ ^ 5) := by
    have := mul_nonneg hCtg ht
    positivity
  have hK : max (Cb + CH + Cct * t / ℓ * (P₀ * (1 + (ℓ ^ 2) ^ 3) + P₀ * (1 + (ℓ ^ 2) ^ 3)) +
        Ctg * t * (Real.sqrt (P₀ * (1 + (ℓ ^ 2) ^ 3)) + P₀ * (1 + (ℓ ^ 2) ^ 3) / l ^ 2)) 0 ≤
      (|Cb| + |CH|) * ℓ ^ 5 + Cct * t * (4 * P₀) * ℓ ^ 5 +
        Ctg * t * ((Real.sqrt (2 * P₀) + P₀ / (8 * κ ^ 2)) * ℓ ^ 5) :=
    max_le (by linarith) (by linarith [mul_nonneg hab (by linarith : (0 : ℝ) ≤ ℓ ^ 5)])
  have e : (2 * Real.pi / 3 * t ^ 2 * (R * (Cn * (Real.sqrt (2 * P₀) + 2 * P₀ + 2))) +
      (|Cb| + |CH|) + Cct * t * (4 * P₀) + Ctg * t * (Real.sqrt (2 * P₀) + P₀ / (8 * κ ^ 2)) +
      2 * Cen * (t + t ^ 2)) * ℓ ^ 5 =
      2 * Real.pi / 3 * t ^ 2 * (R * (Cn * ((Real.sqrt (2 * P₀) + 2 * P₀ + 2) * ℓ ^ 5))) +
      ((|Cb| + |CH|) * ℓ ^ 5 + Cct * t * (4 * P₀) * ℓ ^ 5 +
        Ctg * t * ((Real.sqrt (2 * P₀) + P₀ / (8 * κ ^ 2)) * ℓ ^ 5)) +
      Cen * (2 * (t + t ^ 2) * ℓ ^ 5) := by ring
  rw [e]
  have e2 : Cen * (t * ℓ / ℓ ^ 2 + t ^ 2 / ℓ) * (1 + (ℓ ^ 2) ^ 3) =
      Cen * ((t * ℓ / ℓ ^ 2 + t ^ 2 / ℓ) * (1 + (ℓ ^ 2) ^ 3)) := by ring
  rw [e2]
  exact add_le_add (add_le_add hE1 hK) hEP

private theorem signedTransport_final {L t ℓ D Bsum Y Kp EP Wc tβ E₁ A : ℝ}
    (ht : 0 < t) (hℓ : 0 ≤ ℓ) (hD : D = ℓ ^ 2)
    (hgain : 2 * Real.pi / 3 * t ^ 2 * Y ≤
      Kp + EP + (2 * Real.pi / 3 * t ^ 2 * Bsum + Wc * tβ * t ^ 2 * D ^ 3))
    (hneut : L * D ^ 3 - E₁ ≤ Y) (hW : Wc * tβ ≤ Real.pi / 6 * L)
    (herr : 2 * Real.pi / 3 * t ^ 2 * E₁ + Kp + EP ≤ A * ℓ ^ 5)
    (hA : A ≤ Real.pi / 6 * L * t ^ 2 * ℓ) :
    L / 2 * D ^ 3 ≤ Bsum := by
  have hπ := Real.pi_pos
  have ht2 : 0 < t ^ 2 := by positivity
  have hD3 : D ^ 3 = ℓ ^ 5 * ℓ := by rw [hD]; ring
  have hD0 : 0 ≤ D ^ 3 := by rw [hD]; positivity
  have h1 : A * ℓ ^ 5 ≤ Real.pi / 6 * L * t ^ 2 * D ^ 3 := by
    have := mul_le_mul_of_nonneg_right hA (pow_nonneg hℓ 5)
    rw [hD3]
    linarith
  have h2 : Wc * tβ * t ^ 2 * D ^ 3 ≤ Real.pi / 6 * L * t ^ 2 * D ^ 3 := by
    have := mul_le_mul_of_nonneg_right hW (mul_nonneg ht2.le hD0)
    linarith
  have h3 : 2 * Real.pi / 3 * t ^ 2 * (L * D ^ 3 - E₁) ≤ 2 * Real.pi / 3 * t ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hneut (by positivity)
  have key : 2 * Real.pi / 3 * t ^ 2 * (L / 2 * D ^ 3) ≤ 2 * Real.pi / 3 * t ^ 2 * Bsum := by
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

/-! ## 3. The transport bound for almost every coefficient -/

section Assembly

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The one-coefficient bound for almost every coefficient.** For `‖a‖ < 1` the transported
column `w = φ_{a,-t}^* v` lies in the form domain, keeps a hole of radius `b/2`, and the
one-hole lower bound at `w` together with the kinetic, pair and tag budgets bounds the nuclear
energy at the transported points (`signedTransport_coeff_bound`). -/
private theorem signedTransport_coeff_ae {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ)
    (E : GroundCell M l hl) (c : Phys) {D ℓ t b Cb CH X₁ X₂ : ℝ} (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hfit : ChartFits (Λ.supercell l hl) (2 * D))
    (hMP : ∀ coef : Coeff, ‖coef‖ ≤ 1 → ∀ s : ℝ,
      MeasurePreserving (columnPush (Λ.supercell l hl) c (flow c D ℓ coef s)
        (n := spectators M l)) (columnMeasure (Λ.supercell l hl) (spectators M l))
        (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (hdisp : ∀ coef : Coeff, ‖coef‖ ≤ 1 → ∀ x, ‖flow c D ℓ coef (-t) x - x‖ ≤ b / 2)
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) v) (hv1 : ‖v‖ = 1)
    (hhole : HasHole (Λ.supercell l hl) c b v)
    (hup : holeForm E (cellPoint (Λ.supercell l hl) c) v ≤ CH)
    (hlow : OneHoleLowerAt E c (b / 2) Cb)
    (hvpair : Integrable (fun p => pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (hCT : ∀ coef : Coeff, ‖coef‖ ≤ 1 →
      ∀ h : MeasurePreserving (columnPush (Λ.supercell l hl) c (flow c D ℓ coef (-t))
        (n := spectators M l)) (columnMeasure (Λ.supercell l hl) (spectators M l))
        (columnMeasure (Λ.supercell l hl) (spectators M l)),
      SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c)
          (columnPull (Λ.supercell l hl) c (flow c D ℓ coef (-t)) h v) ∧
        Integrable (fun p => pairEnergy E.cell.green p.2.2 *
          ‖columnPull (Λ.supercell l hl) c (flow c D ℓ coef (-t)) h v p‖ ^ 2)
          (columnMeasure (Λ.supercell l hl) (spectators M l)) ∧
        (columnKinForm (columnPull (Λ.supercell l hl) c (flow c D ℓ coef (-t)) h v) +
            ∫ p, pairEnergy E.cell.green p.2.2 *
              ‖columnPull (Λ.supercell l hl) c (flow c D ℓ coef (-t)) h v p‖ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
          (columnKinForm v + ∫ p, pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l)) ≤ X₁)
    (hTG : ∀ coef : Coeff, ‖coef‖ ≤ 1 →
      Integrable (fun p => (∑ k, (E.cell.green (cellPush (Λ.supercell l hl) c
          (flow c D ℓ coef t) (p.2.2 k).1 - cellPoint (Λ.supercell l hl) c) -
          E.cell.green ((p.2.2 k).1 - cellPoint (Λ.supercell l hl) c))) * ‖v p‖ ^ 2)
        (columnMeasure (Λ.supercell l hl) (spectators M l)) ∧
      ∫ p, (∑ k, (E.cell.green (cellPush (Λ.supercell l hl) c (flow c D ℓ coef t)
          (p.2.2 k).1 - cellPoint (Λ.supercell l hl) c) -
          E.cell.green ((p.2.2 k).1 - cellPoint (Λ.supercell l hl) c))) * ‖v p‖ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤ X₂)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (hĜ : Ĝ.value = E.greenRep)
    {B : ℝ} (hB : ∀ θ : Cell, (∀ j s, θ ≠ nucleusCell M l hl j s) →
      0 ≤ nuclearPotential M l hl Ĝ.value θ + B)
    {ρ : Cell → ℝ} (hρ : IsColumnDensity (Λ.supercell l hl) v ρ)
    (hA : Integrable (fun p => (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
      ‖v p‖ ^ 2) (columnMeasure (Λ.supercell l hl) (spectators M l))) :
    ∀ᵐ coef ∂coeffMeasure ζ,
      ∫⁻ θ, ENNReal.ofReal (nuclearPotential M l hl Ĝ.value
          (cellPush (Λ.supercell l hl) c (flow c D ℓ coef t) θ) + B) *
        ENNReal.ofReal (ρ θ) ∂cellMeasure (Λ.supercell l hl) ≤
      ENNReal.ofReal ((∫ p, (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
        ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) + (Cb + CH + X₁ + X₂)) := by
  filter_upwards [coeffMeasure_ae_norm_lt hζ] with coef hcoef
  have hc : ‖coef‖ ≤ 1 := hcoef.le
  have hf := hMP coef hc (-t)
  have hg := hMP coef hc t
  have hfg : ∀ p : ColumnIndex (spectators M l),
      columnPush (Λ.supercell l hl) c (flow c D ℓ coef (-t))
        (columnPush (Λ.supercell l hl) c (flow c D ℓ coef t) p) = p :=
    signedTransport_columnPush_inv hfit (flow_neg_apply c coef hℓ hℓD t)
      (fun x hx => by
        have h := flow_mapsTo_closedBall c coef hℓ hℓD t
          (mem_closedBall.mpr (by rwa [dist_eq_norm]))
        rwa [mem_closedBall, dist_eq_norm] at h)
      (fun x hx => flow_eq_self coef hℓ hℓD hx t) (fun x hx => flow_eq_self coef hℓ hℓD hx (-t))
  have hflow : Continuous (flow c D ℓ coef t) :=
    (flow_continuous_uncurry c coef hℓ hℓD).comp (continuous_const.prodMk continuous_id)
  have hgm : Measurable (cellPush (Λ.supercell l hl) c (flow c D ℓ coef t)) :=
    (measurable_cellPoint _).comp (hflow.measurable.comp (measurable_chartPoint _ c))
  obtain ⟨hw, hwpair, hkp⟩ := hCT coef hc hf
  obtain ⟨htag, htb⟩ := hTG coef hc
  have hwlow := hlow _ hw (signedTransport_hasHole_pull hf (hdisp coef hc) hhole)
  rw [LinearIsometry.norm_map, hv1, one_pow, mul_one] at hwlow
  exact signedTransport_coeff_bound E c hf hg hfg hgm hv hw hvpair hwpair htag hwlow hup hkp htb
    Ĝ hĜ hB hρ hA

/-- `ofReal ∫ f ≤ ∫⁻ ofReal f` for every real function (the integral of a non-integrable
function is zero). -/
private theorem signedTransport_ofReal_integral_le' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · exact signedTransport_ofReal_integral_le hf
  · rw [integral_undef hf, ENNReal.ofReal_zero]
    exact zero_le

open Classical in
/-- **The gain inequality.** The extended-real core with the radial increment, the
one-coefficient bound and the endpoint comparison, the contact sum at the nuclei of `B_{3D}(c)`
and the ion density give, in real terms,
`(2π/3) t² ρ_ion m₂ ∫ χ_D² ρ ≤ K⁺ + EP + (2π/3) t² Σ_{R ∈ B_{3D}} Z_R ρ(R)
  + C₂ (4π t^{2+β} / ((β+2)(β+3))) · (charge in B_{3D})`. -/
private theorem signedTransport_gain {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ)
    (E : GroundCell M l hl) (c : Phys) {D ℓ t C₂ β r₀ K EP : ℝ} (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (ht : 0 < t) (htD : t ≤ D) (htr : t ≤ r₀) (hβ : 0 < β) (hEP0 : 0 ≤ EP)
    (hfit : ChartFits (Λ.supercell l hl) (4 * D))
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (hĜ : Ĝ.value = E.greenRep)
    {B : ℝ} (hB : ∀ θ : Cell, (∀ j s, θ ≠ nucleusCell M l hl j s) →
      0 ≤ nuclearPotential M l hl Ĝ.value θ + B)
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)} {ρ : Cell → ℝ}
    (hρ : IsColumnDensity (Λ.supercell l hl) v ρ)
    (hH : NuclearHolder M (Λ.supercell l hl) c (3 * D) ρ C₂ β r₀)
    (hA : Integrable (fun p => (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
      ‖v p‖ ^ 2) (columnMeasure (Λ.supercell l hl) (spectators M l)))
    (hcoef : ∀ᵐ coef ∂coeffMeasure ζ,
      ∫⁻ θ, ENNReal.ofReal (nuclearPotential M l hl Ĝ.value
          (cellPush (Λ.supercell l hl) c (flow c D ℓ coef t) θ) + B) *
        ENNReal.ofReal (ρ θ) ∂cellMeasure (Λ.supercell l hl) ≤
      ENNReal.ofReal ((∫ p, (∑ k, (nuclearPotential M l hl Ĝ.value (p.2.2 k).1 + B)) *
        ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) + K))
    (hEP : (∫⁻ a, ∫⁻ θ, ENNReal.ofReal (ρ θ) *
        ‖nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c (flow c D ℓ a t) θ) -
          nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
            (referenceMap c D ℓ t a (chartPoint (Λ.supercell l hl) c θ)))‖ₑ
        ∂cellMeasure (Λ.supercell l hl) ∂coeffMeasure ζ) ≤ ENNReal.ofReal EP) :
    2 * Real.pi / 3 * t ^ 2 * (M.q / Λ.vol * smearSecondMoment (radialLaw ζ) *
        ∫ θ, cutoffAt c D (chartPoint (Λ.supercell l hl) c θ) ^ 2 * ρ θ
          ∂cellMeasure (Λ.supercell l hl)) ≤
      max K 0 + EP + (2 * Real.pi / 3 * t ^ 2 *
        ballNuclearSum M c (3 * D) (fun R => ρ (cellPoint (Λ.supercell l hl) R)) +
        C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3))) *
          chargeCount (Λ.supercell l hl) c (3 * D) (clampedCharges M l hl)) := by
  let _ := M.fintypeSite
  have hρm : AEMeasurable ρ (cellMeasure (Λ.supercell l hl)) := hρ.1.aemeasurable
  have hVm := signedTransport_measurable_nuclearPotential (M := M) (hl := hl)
    (Ground.Transport.radialAverage_measurable_value Ĝ)
  have hD : 0 < D := hℓ.trans_le hℓD
  have hr : 2 * D + t ≤ 3 * D := by linarith
  have hgm : ∀ coef : Coeff, Measurable (cellPush (Λ.supercell l hl) c (flow c D ℓ coef t)) :=
    fun coef => (measurable_cellPoint _).comp
      (((flow_continuous_uncurry c coef hℓ hℓD).comp
        (continuous_const.prodMk continuous_id)).measurable.comp (measurable_chartPoint _ c))
  have hg₁m : AEMeasurable (fun θ => ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
      if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c (3 * D) then
        M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
          (θ - nucleusCell M l hl j s) else 0) (cellMeasure (Λ.supercell l hl)) := by
    refine Finset.aemeasurable_fun_sum _ fun j _ => Finset.aemeasurable_fun_sum _ fun s _ => ?_
    by_cases hN : nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c (3 * D)
    · simp only [hN, ite_true]
      exact (signedTransport_integrable_periodic_contact (Λ := Λ) (hl := hl) ht
        _).aemeasurable.const_mul _
    · simp only [hN, ite_false]
      exact aemeasurable_const
  have hq : 0 ≤ supercellCharge M l / (Λ.supercell l hl).vol := by
    rw [signedTransport_ionDensity]
    exact div_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hm₂ := (signedTransport_secondMoment_pos hζ).le
  have hg₂ : ∀ θ, 0 ≤ supercellCharge M l / (Λ.supercell l hl).vol * (2 * Real.pi / 3) *
      smearSecondMoment (radialLaw ζ) *
        (t * cutoffAt c D (chartPoint (Λ.supercell l hl) c θ)) ^ 2 := fun θ =>
    mul_nonneg (mul_nonneg (mul_nonneg hq (by positivity)) hm₂) (sq_nonneg _)
  have hcore := signedTransport_lintegral_core hζ
    (V := nuclearPotential M l hl Ĝ.value)
    (g₁ := fun θ => ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
      if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c (3 * D) then
        M.charge s * greenPeriodize (Λ.supercell l hl) (contactKernel t)
          (θ - nucleusCell M l hl j s) else 0)
    (g₂ := fun θ => supercellCharge M l / (Λ.supercell l hl).vol * (2 * Real.pi / 3) *
      smearSecondMoment (radialLaw ζ) *
        (t * cutoffAt c D (chartPoint (Λ.supercell l hl) c θ)) ^ 2)
    (W := fun coef θ => nuclearPotential M l hl Ĝ.value
      (cellPush (Λ.supercell l hl) c (flow c D ℓ coef t) θ))
    (T := fun coef θ => nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
      (referenceMap c D ℓ t coef (chartPoint (Λ.supercell l hl) c θ))))
    hVm (fun coef => hVm.comp (hgm coef)) (signedTransport_measurable_reference Ĝ c D ℓ t B) hρm
    (hg₁m.ennreal_ofReal.mul hρm.ennreal_ofReal)
    ((signedTransport_ae_not_nucleus M l hl).mono fun θ hθ => hB θ hθ) hg₂
    ((signedTransport_ae_not_nucleus M l hl).mono fun θ hθ =>
      signedTransport_radial_point hζ E Ĝ c B hD ht hr hθ)
    (signedTransport_nuclear_density E Ĝ hĜ hB hρ hA) hcoef hEP
  have hcon := signedTransport_contact_sum (M := M) ht htr hβ hρ hH
  -- the contact sum is nonnegative
  have hsum0 : 0 ≤ ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
      if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c (3 * D) then
        M.charge s * (2 * Real.pi / 3 * t ^ 2 * ρ (nucleusCell M l hl j s) +
          C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3)))) else 0 := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ => ?_
    split_ifs with hN
    · exact (signedTransport_contact_term ht htr hβ hρ hH hN).1
    · exact le_rfl
  -- the real inequality
  have hreal := (hcore.trans (add_le_add le_rfl hcon))
  rw [← signedTransport_ofReal_max K, ← ENNReal.ofReal_add (le_max_right _ _) hEP0,
    ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) hEP0) hsum0] at hreal
  have hlhs := (signedTransport_ofReal_integral_le' (μ := cellMeasure (Λ.supercell l hl))
    fun θ => supercellCharge M l / (Λ.supercell l hl).vol * (2 * Real.pi / 3) *
      smearSecondMoment (radialLaw ζ) *
        (t * cutoffAt c D (chartPoint (Λ.supercell l hl) c θ)) ^ 2 * ρ θ).trans_eq
    (lintegral_congr fun θ => ENNReal.ofReal_mul (hg₂ θ))
  have hmain := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (le_max_right _ _) hEP0)
    hsum0)).mp (hlhs.trans hreal)
  have hint : ∫ θ, supercellCharge M l / (Λ.supercell l hl).vol * (2 * Real.pi / 3) *
      smearSecondMoment (radialLaw ζ) *
        (t * cutoffAt c D (chartPoint (Λ.supercell l hl) c θ)) ^ 2 * ρ θ
        ∂cellMeasure (Λ.supercell l hl) =
      2 * Real.pi / 3 * t ^ 2 * (M.q / Λ.vol * smearSecondMoment (radialLaw ζ) *
        ∫ θ, cutoffAt c D (chartPoint (Λ.supercell l hl) c θ) ^ 2 * ρ θ
          ∂cellMeasure (Λ.supercell l hl)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [signedTransport_ionDensity]
    ring
  have hsum : (∑ j : Fin 3 → Fin l, ∑ s : M.Site,
      if nucleusCell M l hl j s ∈ radialCoreBall (Λ.supercell l hl) c (3 * D) then
        M.charge s * (2 * Real.pi / 3 * t ^ 2 * ρ (nucleusCell M l hl j s) +
          C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3)))) else 0) =
      2 * Real.pi / 3 * t ^ 2 *
        ballNuclearSum M c (3 * D) (fun R => ρ (cellPoint (Λ.supercell l hl) R)) +
        C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3))) *
          chargeCount (Λ.supercell l hl) c (3 * D) (clampedCharges M l hl) := by
    rw [signedTransport_ballNuclearSum_eq hfit (by linarith) c ρ,
      signedTransport_chargeCount_eq c (3 * D), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [hint, hsum] at hmain
  exact hmain

end Assembly

/-! ## 4. `signed_transport` -/

/-- **`signed_transport` (assembly), with the endpoint comparison as input.** The hypothesis `hend` is the body
of `endpoint_comparison_statement`; the conclusion is the body of `signed_transport_statement`.
The constants: `P₀ = max CP 0` (so every budget passed on is nonnegative), the scale
`ℓ = √D`, a fixed small time `t`, and `c_* = L / 2` with `L = ρ_ion² m₂ ∫ χ²`. -/
theorem signed_transport_of_inputs
    (hend : ∀ {Λ : Lattice} (M : NeutralMotif Λ) (ζ : Coeff → ℝ), CoeffSmear ζ →
      ∀ (C₂ r₀ Cm : ℝ), 0 < r₀ →
      ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ), IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G,
      ∀ (c : Phys) (D ℓ t : ℝ), 1 ≤ ℓ → ℓ ≤ D → 0 ≤ t → t ≤ t₀ →
        ChartFits (Λ.supercell l hl) (3 * D) →
      ∀ ρ : Cell → ℝ, AEMeasurable ρ (cellMeasure (Λ.supercell l hl)) →
        NuclearSup M (Λ.supercell l hl) c (2 * D + r₀) ρ C₂ r₀ →
        (∫⁻ θ in radialCoreBall (Λ.supercell l hl) c (2 * D), ENNReal.ofReal (ρ θ)
            ∂cellMeasure (Λ.supercell l hl)) ≤ ENNReal.ofReal (Cm * (1 + D ^ 3)) →
        (∫⁻ a, ∫⁻ θ, ENNReal.ofReal (ρ θ) *
            ‖nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c (flow c D ℓ a t) θ) -
              nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
                (referenceMap c D ℓ t a (chartPoint (Λ.supercell l hl) c θ)))‖ₑ
            ∂cellMeasure (Λ.supercell l hl) ∂coeffMeasure ζ) ≤
          ENNReal.ofReal (C * (t * ℓ / D + t ^ 2 / ℓ) * (1 + D ^ 3))) :
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
  ∀ (b CH Cb CP C₂ β r₀ : ℝ), 0 < b → 0 < β → 0 < r₀ →
  ∃ cstar > (0 : ℝ), ∃ D₀ : ℝ, ∀ D ≥ D₀,
  ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) (ρ : Cell → ℝ),
    ChartFits (Λ.supercell l hl) (4 * D) →
    SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) v → ‖v‖ = 1 →
    HasHole (Λ.supercell l hl) c b v →
    holeForm E (cellPoint (Λ.supercell l hl) c) v ≤ CH →
    OneHoleLowerAt E c (b / 2) Cb →
    TransportBudgets M η a E c D CP v →
    IsColumnDensity (Λ.supercell l hl) v ρ →
    NuclearHolder M (Λ.supercell l hl) c (3 * D) ρ C₂ β r₀ →
    cstar * D ^ 3 ≤ ballNuclearSum M c (3 * D) fun R => ρ (cellPoint (Λ.supercell l hl) R) := by
  intro Λ M η a hη b CH Cb CP C₂ β r₀ hb hβ hr₀
  have ha : 0 < a := hη.radius_pos
  have hπ := Real.pi_pos
  obtain ⟨ζ, hζ⟩ := exists_coeffSmear
  -- the budget constant, made nonnegative
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ℝ, P₀ = max CP 0 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P₀ := hP₀ ▸ le_max_right _ _
  have hCPP : CP ≤ P₀ := hP₀ ▸ le_max_left _ _
  -- the constants of the inputs
  obtain ⟨Cct, tct, hCct, htct, hCT⟩ := column_transport M η a hη
  obtain ⟨Ctg, ttg, hCtg, httg, hTG⟩ := tag_transport M b (5 * a) hb (by positivity)
  obtain ⟨Cn, hCn, hCLN⟩ := column_local_neutrality M η a hη
  obtain ⟨Cen, ten, hCen, hten, hEnd⟩ := hend M ζ hζ C₂ r₀ P₀ hr₀
  obtain ⟨Cfl, hCfl, hfl⟩ := flow_bounds
  obtain ⟨-, -, hMP⟩ := exists_columnPush_flow_measurePreserving
  obtain ⟨Ccnt, hCcnt, hcnt⟩ := nuclear_chargeCount_le M
  obtain ⟨κ, hκ, hsize⟩ := signedTransport_supercell_size Λ
  have hm₂ := signedTransport_secondMoment_pos hζ
  have hIχ := signedTransport_cutoff_sq_pos
  have hρq : 0 < (M.q : ℝ) / Λ.vol :=
    div_pos (by exact_mod_cast M.q_pos) (abs_pos.mpr Λ.det_ne_zero)
  have hR0 : 0 ≤ (M.q : ℝ) / Λ.vol * smearSecondMoment (radialLaw ζ) := (mul_pos hρq hm₂).le
  -- the gain constant and the time
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (M.q : ℝ) / Λ.vol * smearSecondMoment (radialLaw ζ) *
      ((M.q : ℝ) / Λ.vol * ∫ u : Phys, cutoff u ^ 2) := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ mul_pos (mul_pos hρq hm₂) (mul_pos hρq hIχ)
  have hβ2 : 0 < (β + 2) * (β + 3) := mul_pos (by linarith) (by linarith)
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℝ,
      Wc = max C₂ 0 * (4 * Real.pi / ((β + 2) * (β + 3))) * (27 * Ccnt) := ⟨_, rfl⟩
  have hWc0 : 0 ≤ Wc := hWc ▸ mul_nonneg (mul_nonneg (le_max_right _ _)
    (div_nonneg (by positivity) hβ2.le)) (by positivity)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.pi / 6 * L / (Wc + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ div_pos (mul_pos (by positivity) hL0) (by linarith)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min (min (min tct ttg) (min ten r₀))
      (min (b / (2 * (Cfl + 1))) (ε ^ β⁻¹)) := ⟨_, rfl⟩
  have ht0 : 0 < t := htdef ▸ lt_min (lt_min (lt_min htct httg) (lt_min hten hr₀))
    (lt_min (div_pos hb (by linarith)) (Real.rpow_pos_of_pos hε0 _))
  have ht1 : t ≤ min (min tct ttg) (min ten r₀) := htdef ▸ min_le_left _ _
  have ht2 : t ≤ min (b / (2 * (Cfl + 1))) (ε ^ β⁻¹) := htdef ▸ min_le_right _ _
  have htct' : t ≤ tct := ht1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have httg' : t ≤ ttg := ht1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hten' : t ≤ ten := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htr : t ≤ r₀ := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htb : t ≤ b / (2 * (Cfl + 1)) := ht2.trans (min_le_left _ _)
  have htε : t ≤ ε ^ β⁻¹ := ht2.trans (min_le_right _ _)
  have hfl' : Cfl * t ≤ b / 2 := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (Cfl + 1))).mp htb
    rw [le_div_iff₀ two_pos]
    linarith only [h, ht0]
  have htβ : Wc * t ^ β ≤ Real.pi / 6 * L := by
    have h1 : t ^ β ≤ ε :=
      calc t ^ β ≤ (ε ^ β⁻¹) ^ β := Real.rpow_le_rpow ht0.le htε hβ.le
        _ = ε := Real.rpow_inv_rpow hε0.le hβ.ne'
    have h2 : Wc * ε ≤ Real.pi / 6 * L := by
      rw [hε, mul_div_assoc', div_le_iff₀ (by linarith)]
      have : 0 ≤ Real.pi / 6 * L := by positivity
      linarith only [this]
    exact (mul_le_mul_of_nonneg_left h1 hWc0).trans h2
  -- the error constant and the threshold
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * Real.pi / 3 * t ^ 2 * ((M.q : ℝ) / Λ.vol *
      smearSecondMoment (radialLaw ζ) * (Cn * (Real.sqrt (2 * P₀) + 2 * P₀ + 2))) +
      (|Cb| + |CH|) + Cct * t * (4 * P₀) + Ctg * t * (Real.sqrt (2 * P₀) + P₀ / (8 * κ ^ 2)) +
      2 * Cen * (t + t ^ 2) := ⟨_, rfl⟩
  have hden : 0 < Real.pi / 6 * L * t ^ 2 := mul_pos (mul_pos (by positivity) hL0) (by positivity)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = A / (Real.pi / 6 * L * t ^ 2) := ⟨_, rfl⟩
  refine ⟨L / 2, by positivity, max (max (max 1 r₀) (max (5 * a / 2) t)) (max (a / 6) (L₀ ^ 2)),
    ?_⟩
  intro D hD l hl E c v ρ hfit hv hv1 hhole hCH hlow hbud hρ hH
  simp only [ge_iff_le, max_le_iff] at hD
  obtain ⟨⟨⟨hD1, hDr⟩, hDa, htD⟩, hDa', hDL₀⟩ := hD
  -- the scale `ℓ = √D`
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.sqrt D := ⟨_, rfl⟩
  have hD0 : 0 < D := by linarith only [hD1]
  have hℓ2 : ℓ ^ 2 = D := hℓdef ▸ Real.sq_sqrt hD0.le
  have hℓ1 : 1 ≤ ℓ := by
    have h := Real.abs_le_sqrt (x := 1) (y := D) (by linarith only [hD1])
    rw [abs_one, ← hℓdef] at h
    exact h
  have hℓ0 : 0 < ℓ := by linarith only [hℓ1]
  have hℓD : ℓ ≤ D := by
    have h := mul_le_mul_of_nonneg_left hℓ1 hℓ0.le
    rw [← hℓ2]
    linarith only [h]
  have hℓL₀ : L₀ ≤ ℓ := by
    have h := Real.abs_le_sqrt hDL₀
    rw [← hℓdef] at h
    exact (le_abs_self _).trans h
  have hAℓ : A ≤ Real.pi / 6 * L * t ^ 2 * ℓ := by
    rw [hL₀, div_le_iff₀ hden] at hℓL₀
    linarith only [hℓL₀]
  -- the charts
  have hfit2 : ChartFits (Λ.supercell l hl) (2 * D) :=
    chartFits_mono hfit (by linarith only [hD0])
  have hfit3 : ChartFits (Λ.supercell l hl) (3 * D) :=
    chartFits_mono hfit (by linarith only [hD0])
  have hfitCT : ChartFits (Λ.supercell l hl) (2 * D + 5 * a) :=
    chartFits_mono hfit (by linarith only [hDa])
  have hfitN : ChartFits (Λ.supercell l hl) (D + a / 2) :=
    chartFits_mono hfit (by linarith only [hDa'])
  have hlκ : κ * (4 * D) ≤ l := hsize l hl (4 * D) (by linarith only [hD0]) hfit
  -- the budgets at the nonnegative constant `P₀`
  obtain ⟨hbT, hbL, hbF, hbN⟩ := hbud
  have hPD : 0 ≤ P₀ * (1 + D ^ 3) := mul_nonneg hP0 (by positivity)
  have hmono : ENNReal.ofReal (CP * (1 + D ^ 3)) ≤ ENNReal.ofReal (P₀ * (1 + D ^ 3)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCPP (by positivity))
  have hTB := hbT.trans hmono
  have hLB := hbL.trans hmono
  have hFB := hbF.trans hmono
  have hNB := hbN.trans hmono
  have hUU : radialCoreBall (Λ.supercell l hl) c (2 * D) ⊆
      radialCoreBall (Λ.supercell l hl) c (2 * D + a) :=
    image_mono (closedBall_subset_closedBall (by linarith only [ha]))
  have hcount := (signedTransport_columnLaw_count_le (particles_succ M hl)
    (cellPoint (Λ.supercell l hl) c) v (measurableSet_radialCoreBall _ _ _)
    (measurableSet_radialCoreBall _ _ _) hUU).trans hNB
  have hQ : (∫⁻ q, ENNReal.ofReal (countBudget (Λ.supercell l hl) c (closedBall 0 (2 * D))
      (5 * a) q) ∂columnLaw (Λ.supercell l hl) v) ≤ ENNReal.ofReal (P₀ * (1 + D ^ 3)) :=
    (lintegral_mono fun q => ENNReal.ofReal_le_ofReal
      (signedTransport_countBudget_le_localBudget E.cell.green η c D ha.le q)).trans hLB
  have hmass : (∫⁻ θ in radialCoreBall (Λ.supercell l hl) c (2 * D), ENNReal.ofReal (ρ θ)
      ∂cellMeasure (Λ.supercell l hl)) ≤ ENNReal.ofReal (P₀ * (1 + D ^ 3)) := by
    rw [signedTransport_ball_mass hρ c (2 * D)]
    exact hcount
  -- the canonical kernel and the nuclear energy
  obtain ⟨Ĝ, hĜ⟩ := E.exists_greenLocalRepresentative
  obtain ⟨B, hB⟩ := signedTransport_nuclearPotential_lower (M := M) Ĝ
  have hMP0 := hMP (Λ.supercell l hl) (spectators M l) c D ℓ 0 hℓ0 hℓD (by simp) hfit2 (-0)
  have hvpair : Integrable (fun p => pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
    obtain ⟨-, hw0, -⟩ := hCT l hl E c D ℓ 0 _ _ 0 hℓ1 hℓD (by simp) le_rfl htct.le hPD hPD
      hfitCT hMP0 v hv hTB hLB
    have hid : ∀ x, flow c D ℓ 0 (-0) x = x := fun x => by
      rw [neg_zero]
      exact flow_zero c 0 hℓ0 hℓD x
    refine hw0.congr ((signedTransport_columnPull_ae hMP0 v).mono fun p hp => ?_)
    exact congrArg (fun z => pairEnergy E.cell.green p.2.2 * ‖z‖ ^ 2)
      (hp.trans (congrArg (fun q => v q) (signedTransport_columnPush_id _ c hid p)))
  have hAint := signedTransport_integrable_nuclear E c Ĝ hĜ B hb hv hhole hvpair
  -- the transport bound for almost every coefficient
  have hcoef := signedTransport_coeff_ae hζ E c (D := D) (ℓ := ℓ) (t := t) (b := b) (Cb := Cb)
    (CH := CH) (X₁ := Cct * t / ℓ * (P₀ * (1 + D ^ 3) + P₀ * (1 + D ^ 3)))
    (X₂ := Ctg * t * (Real.sqrt (‖v‖ ^ 2 * (P₀ * (1 + D ^ 3))) +
      P₀ * (1 + D ^ 3) / (l : ℝ) ^ 2)) hℓ0 hℓD hfit2
    (fun coef hc s => hMP (Λ.supercell l hl) (spectators M l) c D ℓ coef hℓ0 hℓD hc hfit2 s)
    (fun coef hc x => by
      have h := (hfl c D ℓ coef hℓ0 hℓD hc (-t) x).1
      rw [abs_neg, abs_of_pos ht0] at h
      linarith only [h, hfl'])
    hv hv1 hhole hCH hlow hvpair
    (fun coef hc h => hCT l hl E c D ℓ t _ _ coef hℓ1 hℓD hc ht0.le htct' hPD hPD hfitCT h v hv
      hTB hLB)
    (fun coef hc => hTG l hl E.cell.green E.cell.green_eq c D ℓ t _ _ coef hℓ1 hℓD hc ht0.le
      httg' hPD hfit3 v hhole hQ hcount)
    Ĝ hĜ hB hρ hAint
  -- the endpoint comparison
  have hEP := hEnd l hl E.cell.green E.cell.green_eq Ĝ c D ℓ t hℓ1 hℓD ht0.le hten' hfit3 ρ
    hρ.1.aemeasurable (fun p hp y hy => hH.1 p (hp.trans (by linarith only [hDr])) y hy) hmass
  have hEP0 : 0 ≤ Cen * (t * ℓ / D + t ^ 2 / ℓ) * (1 + D ^ 3) := by positivity
  -- the gain inequality
  have hgain := signedTransport_gain hζ E c hℓ0 hℓD ht0 htD htr hβ hEP0 hfit Ĝ hĜ hB hρ hH hAint
    hcoef hEP
  rw [hv1, one_pow, one_mul] at hgain
  -- the contact error at the nuclei
  have hN0 : 0 ≤ chargeCount (Λ.supercell l hl) c (3 * D) (clampedCharges M l hl) := by
    unfold chargeCount
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hNle := hcnt l hl c (3 * D) (by linarith only [hD1])
  have hq0 : 0 ≤ 4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3)) :=
    div_nonneg (by positivity) hβ2.le
  have hcont : C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3))) *
      chargeCount (Λ.supercell l hl) c (3 * D) (clampedCharges M l hl) ≤
      Wc * t ^ β * t ^ 2 * D ^ 3 :=
    calc C₂ * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3))) *
          chargeCount (Λ.supercell l hl) c (3 * D) (clampedCharges M l hl) ≤
          max C₂ 0 * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3))) *
            chargeCount (Λ.supercell l hl) c (3 * D) (clampedCharges M l hl) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hq0) hN0
      _ ≤ max C₂ 0 * (4 * Real.pi * t ^ (2 + β) / ((β + 2) * (β + 3))) * (Ccnt * (3 * D) ^ 3) :=
          mul_le_mul_of_nonneg_left hNle (mul_nonneg (le_max_right _ _) hq0)
      _ = Wc * t ^ β * t ^ 2 * D ^ 3 := by
          rw [hWc, Real.rpow_add ht0, Real.rpow_two]
          ring
  -- local neutrality of the column
  have hneut := hCLN l hl E.cell.green E.cell.green_eq c D (P₀ * (1 + D ^ 3)) (P₀ * (1 + D ^ 3))
    v ρ hD1 hfitN hPD hPD hv1 hρ hFB hNB
  have hneut' := mul_le_mul_of_nonneg_left hneut hR0
  -- the errors
  have herr := signedTransport_error_le (ℓ := ℓ) (P₀ := P₀) (κ := κ) (l := (l : ℝ)) (t := t)
    (Cn := Cn) (R := (M.q : ℝ) / Λ.vol * smearSecondMoment (radialLaw ζ)) (Cb := Cb) (CH := CH)
    (Cct := Cct) (Ctg := Ctg) (Cen := Cen) hℓ1 hP0 hκ (by rw [hℓ2]; exact hlκ) ht0.le hR0 hCn
    hCct hCtg hCen
  rw [hℓ2, ← hA] at herr
  exact signedTransport_final (Y := (M.q : ℝ) / Λ.vol * smearSecondMoment (radialLaw ζ) *
      ∫ θ, cutoffAt c D (chartPoint (Λ.supercell l hl) c θ) ^ 2 * ρ θ
        ∂cellMeasure (Λ.supercell l hl)) ht0 hℓ0.le hℓ2.symm (by linarith only [hgain, hcont])
    (by rw [hL]; linarith only [hneut']) htβ herr hAℓ

/-- **`signed_transport`.** The body of `signed_transport_statement`, with the endpoint comparison
of `endpoint_comparison`. -/
theorem signed_transport :
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
  ∀ (b CH Cb CP C₂ β r₀ : ℝ), 0 < b → 0 < β → 0 < r₀ →
  ∃ cstar > (0 : ℝ), ∃ D₀ : ℝ, ∀ D ≥ D₀,
  ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) (ρ : Cell → ℝ),
    ChartFits (Λ.supercell l hl) (4 * D) →
    SpectatorFormDomain E (cellPoint (Λ.supercell l hl) c) v → ‖v‖ = 1 →
    HasHole (Λ.supercell l hl) c b v →
    holeForm E (cellPoint (Λ.supercell l hl) c) v ≤ CH →
    OneHoleLowerAt E c (b / 2) Cb →
    TransportBudgets M η a E c D CP v →
    IsColumnDensity (Λ.supercell l hl) v ρ →
    NuclearHolder M (Λ.supercell l hl) c (3 * D) ρ C₂ β r₀ →
    cstar * D ^ 3 ≤ ballNuclearSum M c (3 * D) fun R => ρ (cellPoint (Λ.supercell l hl) R) :=
  signed_transport_of_inputs fun M ζ hζ C₂ r₀ Cm hr₀ =>
    endpoint_comparison M ζ hζ C₂ r₀ Cm hr₀

end Transport

end ThermalCrystals.Ground
