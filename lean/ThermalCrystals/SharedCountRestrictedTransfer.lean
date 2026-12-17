import ThermalCrystals.SharedCountTransfer

/-!
# The upper count transition for a restricted gate

`SharedCountTransfer` absorbs the transfer inequality of the physical
three-factor gate `g`. The calibrated trial
(`physical_calibrated_count_trial`) is built for the restricted gate
`f = g · 1[n(B_t) ≥ 2]` at one selected collar radius `t`. Its own retention
and localization budget carry the low-count leak `exp(-K^{5/4}/2)`:

* retention `(3/4) ν(H) ≤ p + leak` of the capped crowd event `H`;
* the localization cost
  `kin ≤ 4 (K^{1/2}(D/r²)(2b) + 4A D/ℓ²)(p + leak) + 3 (A D/(r² b)) ν(tail)`;
* the crowded-core gain of `f` is paid on `p - leak` (the core gain of
  `physical_calibrated_count_trial` is in this form).

`RestrictedTransfer` collects these with the transfer inequality of `f`.
`upper_transition_of_restricted` absorbs it: the leak terms are
paid by the superlinear exponential. This resolves the gate mismatch by
restating the transfer chain for the restricted gate.
-/

noncomputable section
open MeasureTheory Set Metric Finset

namespace ThermalCrystals.RadialCountGate
open PhysicalBoundary

variable {N : ℕ}

/-- The restricted-gate transfer data at one selected collar radius of the
window: some gate `f` with derivative data `J`, its accepted mass `p` and its
localization cost `kin`, satisfying the retention, kinetic and transfer
inequalities. The crowded-core gain is on `p - leak`. The kinetic
constants `Ak, Dk` are those of the gate construction. -/
def RestrictedTransfer (S : Lattice) (ν : Measure (SectorConfig N)) (z : Phys)
    (W r K b τ c₂ C₁ C₂ Ak Dk : ℝ) : Prop :=
  ∃ (f : GateKinetic.Rep N) (J : GateKinetic.Derivatives S f),
    let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
    let a := (2*W+2)*r+3*r
    let p := ∫ x, (f x)^2 ∂ν
    let kin := ∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν
    let leak := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))
    let H := {x : SectorConfig N | K ≤ taggedCount (radialCoreBall S z r) x ∧
      taggedCount (radialCoreBall S z (2*a)) x ≤ b}
    let tail := {x : SectorConfig N | b ≤ taggedCount (radialCoreBall S z (2*a)) x}
    (3/4)*ν.real H ≤ p + leak ∧
    kin ≤ 4*(((K^(1/4:ℝ))^2*(Dk/r^2)*(2*b)+4*Ak*(Dk/ℓ^2))*(p+leak))+3*(Ak*(Dk/r^2)/b)*ν.real tail ∧
    c₂*K^2*(p - leak)/r - p*(C₁*K^2/r^2 + C₂*K^(3/2:ℝ)) ≤ τ*Real.negMulLog p + kin/2

set_option maxHeartbeats 1000000 in
/-- The scalar absorption step for the restricted gate. -/
private theorem absorb_restricted {c₂ r K s p lw lk kinS νH Ak Dk A P C₁ C₂ τ ℓ b nml : ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hK1 : 1 ≤ K) (s0 : 0 ≤ s) (ss : s*s = K) (hp : 0 ≤ p) (hlk : 0 ≤ lk)
    (hb : b = A*K) (hA : 0 < A) (hP : 0 ≤ P) (hAk : 0 ≤ Ak) (hDk : 0 ≤ Dk)
    (hℓ : ℓ = r/(32*(1+b)*(1+P)))
    (kin : kinS ≤ 4*((s*(Dk/r^2)*(2*b) + 4*Ak*(Dk/ℓ^2))*(p+lk)) + 3*(Ak*(Dk/r^2)/b)*νH)
    (hQ : (C₁ + 8192*Ak*Dk*(1+A)^2*(1+P)^2)/r^2 ≤ c₂/(4*r))
    (sBig : 4*r*(C₂ + 4*A*Dk/r^2)/c₂ ≤ s)
    (lowm : lw ≤ lk)
    (tr : c₂*K^2*(p - lw)/r - p*(C₁*K^2/r^2 + C₂*(K*s)) ≤ τ*nml + kinS/2) :
    c₂/(2*r)*K^2*p ≤ τ*nml + (3*Ak*Dk/(2*r^2*A))/K*νH +
      (c₂/r + 2*(2*A*Dk + 4096*Ak*Dk*(1+A)^2*(1+P)^2)/r^2)*K^2*lk := by
  have hK0 : 0 < K := by linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have s1 : 1 ≤ s := by nlinarith
  have sK : K*s ≤ K^2 := by nlinarith
  set L := C₂ + 4*A*Dk/r^2 with hL
  set Q := C₁ + 8192*Ak*Dk*(1+A)^2*(1+P)^2 with hQd
  set Z := 1024*(1+A)^2*(1+P)^2 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have lowerOrder : L*(K*s) ≤ c₂/(4*r)*K^2 := by
    have h1 : 4*r*L ≤ c₂*s := by rw [div_le_iff₀ hc₂] at sBig; linarith
    have h2 : L ≤ c₂/(4*r)*s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    calc L*(K*s) ≤ (c₂/(4*r)*s)*(K*s) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = c₂/(4*r)*K^2 := by rw [← ss]; ring
  have Dℓ : Dk/ℓ^2 ≤ Dk*(Z*K^2)/r^2 := by
    have e : Dk/ℓ^2 = Dk*(32*(1+b)*(1+P))^2/r^2 := by
      rw [hℓ]; field_simp
    rw [e]
    have hb' : 1+b ≤ (1+A)*K := by rw [hb]; nlinarith
    have : (32*(1+b)*(1+P))^2 ≤ Z*K^2 := by
      have h0 : 0 ≤ 32*(1+b)*(1+P) := by positivity
      have h1 : 32*(1+b)*(1+P) ≤ 32*((1+A)*K)*(1+P) := by gcongr
      rw [hZ]; nlinarith
    gcongr
  set Kc := s*(Dk/r^2)*(2*b) + 4*Ak*(Dk/ℓ^2) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have Kcb : Kc ≤ 2*A*Dk*(K*s)/r^2 + 4*Ak*(Dk*(Z*K^2)/r^2) := by
    have e : s*(Dk/r^2)*(2*b) = 2*A*Dk*(K*s)/r^2 := by rw [hb]; ring
    rw [hKc, e]
    gcongr
  have kinHalf : kinS/2 ≤ 2*(Kc*p) + 2*(Kc*lk) + (3*Ak*Dk/(2*r^2*A))/K*νH := by
    have e : (3:ℝ)/2*(Ak*(Dk/r^2)/b) = (3*Ak*Dk/(2*r^2*A))/K := by
      rw [hb]; field_simp
    have h3 : kinS/2 ≤ 2*(Kc*(p+lk)) + (3:ℝ)/2*(Ak*(Dk/r^2)/b)*νH := by linarith
    rw [e] at h3
    linarith
  have hlow : c₂*K^2*(p - lk)/r ≤ c₂*K^2*(p - lw)/r := by gcongr
  have e1 : 2*(Kc*p) ≤ (2*A*Dk*(K*s)/r^2 + 4*Ak*(Dk*(Z*K^2)/r^2))*(2*p) :=
    (mul_le_mul_of_nonneg_right Kcb (show 0 ≤ 2*p by linarith)).trans_eq' (by ring)
  have hr2 : 0 < r^2 := by positivity
  have h2 : (2*A*Dk*(K*s)/r^2 + 4*Ak*(Dk*(Z*K^2)/r^2)) ≤
      (2*A*Dk + 4096*Ak*Dk*(1+A)^2*(1+P)^2)/r^2*K^2 := by
    have key : 2*A*Dk*(K*s) + 4*Ak*(Dk*(Z*K^2)) ≤ (2*A*Dk + 4096*Ak*Dk*(1+A)^2*(1+P)^2)*K^2 := by
      have : 2*A*Dk*(K*s) ≤ 2*A*Dk*K^2 := mul_le_mul_of_nonneg_left sK (by positivity)
      have e : 4*Ak*(Dk*(Z*K^2)) = 4096*Ak*Dk*(1+A)^2*(1+P)^2*K^2 := by rw [hZ]; ring
      rw [e]; linarith
    calc (2*A*Dk*(K*s)/r^2 + 4*Ak*(Dk*(Z*K^2)/r^2))
        = (2*A*Dk*(K*s) + 4*Ak*(Dk*(Z*K^2)))/r^2 := by ring
      _ ≤ (2*A*Dk + 4096*Ak*Dk*(1+A)^2*(1+P)^2)*K^2/r^2 := div_le_div_of_nonneg_right key hr2.le
      _ = _ := by ring
  have e1' : 2*(Kc*lk) ≤ 2*(2*A*Dk + 4096*Ak*Dk*(1+A)^2*(1+P)^2)/r^2*K^2*lk := by
    have h := mul_le_mul_of_nonneg_right (Kcb.trans h2) (show 0 ≤ 2*lk by linarith)
    calc 2*(Kc*lk) = Kc*(2*lk) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have e2 : c₂*K^2*(p - lk)/r = c₂/r*K^2*p - c₂/r*K^2*lk := by ring
  have e3 : (2*A*Dk*(K*s)/r^2 + 4*Ak*(Dk*(Z*K^2)/r^2))*(2*p) +
      p*(C₁*K^2/r^2 + C₂*(K*s)) = (Q/r^2)*K^2*p + L*(K*s)*p := by
    rw [hQd, hL, hZ]; ring
  have e4 : (Q/r^2)*K^2*p ≤ c₂/(4*r)*K^2*p :=
    mul_le_mul_of_nonneg_right hQ (show 0 ≤ K^2*p by positivity) |>.trans_eq' (by ring) |>.trans_eq (by ring)
  have e5 : L*(K*s)*p ≤ c₂/(4*r)*K^2*p := mul_le_mul_of_nonneg_right lowerOrder hp
  have e6 : c₂/(2*r)*K^2*p = c₂/r*K^2*p - c₂/(4*r)*K^2*p - c₂/(4*r)*K^2*p := by
    field_simp; ring
  have e7 : (c₂/r + 2*(2*A*Dk + 4096*Ak*Dk*(1+A)^2*(1+P)^2)/r^2)*K^2*lk =
      c₂/r*K^2*lk + 2*(2*A*Dk + 4096*Ak*Dk*(1+A)^2*(1+P)^2)/r^2*K^2*lk := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **Absorption of the restricted transfer data**, for any kinetic constants `Ak, Dk ≥ 0` of the
gate construction, fixed before the core radius. -/
theorem upper_transition_of_restricted {W c₂ A C₁ τ Ak Dk : ℝ} (hW : 0 < W) (hc₂ : 0 < c₂) (hA : 0 < A)
    (hC₁ : 0 ≤ C₁) (hτ : 0 < τ) (hAk : 0 ≤ Ak) (hDk : 0 ≤ Dk) :
    ∃ r₀ > (0:ℝ), ∀ r ≥ r₀, ∀ C₂ ≥ (0:ℝ), ∃ Cu ≥ (0:ℝ), ∃ Bu ≥ (0:ℝ), ∃ cu > (0:ℝ), ∃ K₁ ≥ (4:ℝ),
      ∀ (S : Lattice) {N : ℕ} (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν] (z : Phys) (K : ℝ),
        K₁ ≤ K →
        RestrictedTransfer S ν z W r K (A*K) τ c₂ C₁ C₂ Ak Dk →
        ν.real {x | K ≤ taggedCount (radialCoreBall S z r) x ∧
            taggedCount (radialCoreBall S z (2*((2*W+2)*r+3*r))) x ≤ A*K} ≤
          Cu / K^3 * ν.real {x | A*K ≤ taggedCount (radialCoreBall S z (2*((2*W+2)*r+3*r))) x} +
            Bu * Real.exp (-cu * K^(5/4:ℝ)) := by
  let P := ∫ s, collarProfile s
  have hP : 0 ≤ P := integral_nonneg fun s => (collarProfile_range s).1.le
  let Q := C₁ + 8192*Ak*Dk*(1+A)^2*(1+P)^2
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨max 1 (4*Q/c₂), by positivity, ?_⟩
  intro r hr0 C₂ hC₂
  have hr : 0 < r := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hr0)
  have hQ : Q/r^2 ≤ c₂/(4*r) := by
    have h1 : 4*Q/c₂ ≤ r := (le_max_right _ _).trans hr0
    have h2 : 4*Q ≤ c₂*r := by rw [div_le_iff₀ hc₂] at h1; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let g := c₂/(2*r)
  have hg : 0 < g := by positivity
  let L := C₂ + 4*A*Dk/r^2
  have hL : 0 ≤ L := by positivity
  let Cp := 3*Ak*Dk/(2*r^2*A)
  have hCp : 0 ≤ Cp := by positivity
  let E := c₂/r + 2*(2*A*Dk + 4096*Ak*Dk*(1+A)^2*(1+P)^2)/r^2
  have hE : 0 ≤ E := by positivity
  let K₁ := max 4 ((4*r*L/c₂)^2)
  let cu := min (1/2) ((1/τ)*g/2)
  have hcu : 0 < cu := lt_min (by norm_num) (by positivity)
  refine ⟨8*Cp/(3*g), by positivity, 8/(3*g)*(1/(1/τ) + E) + 4/3, by positivity,
    cu, hcu, K₁, le_max_left _ _, ?_⟩
  intro S N ν _ z K hK transfer
  have hK4 : 4 ≤ K := (le_max_left _ _).trans hK
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨f, J, cap, kin, tr⟩ := transfer
  set p := ∫ x, (f x)^2 ∂ν with hpdef
  set leak := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ)) with hleak
  have hleak5 : leak = Real.exp (-(1/2:ℝ)*K^(5/4:ℝ)) := by rw [hleak]; norm_num
  have hp : 0 ≤ p := integral_nonneg fun x => sq_nonneg _
  have hlk : 0 ≤ leak := (Real.exp_pos _).le
  have s0 : 0 ≤ K^(1/2:ℝ) := Real.rpow_nonneg hK0.le _
  have ss : K^(1/2:ℝ)*K^(1/2:ℝ) = K := by
    rw [← Real.rpow_add hK0]; norm_num
  have quarter : (K^(1/4:ℝ))^2 = K^(1/2:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]; norm_num
  have threeHalves : K^(3/2:ℝ) = K*K^(1/2:ℝ) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hK0, Real.rpow_one]
  have sBig : 4*r*L/c₂ ≤ K^(1/2:ℝ) := by
    have h := Real.sqrt_le_sqrt ((le_max_right _ _).trans hK : (4*r*L/c₂)^2 ≤ K)
    rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at h
    exact h
  rw [quarter] at kin
  rw [threeHalves] at tr
  have main := absorb_restricted hr hc₂ hK1 s0 ss hp hlk rfl hA hP hAk hDk rfl kin hQ sBig le_rfl tr
  have hβ : 0 < 1/τ := by positivity
  let capped := ν.real {x | K ≤ taggedCount (radialCoreBall S z r) x ∧
      taggedCount (radialCoreBall S z (2*((2*W+2)*r+3*r))) x ≤ A*K}
  let upper := ν.real {x : SectorConfig N | A*K ≤ taggedCount (radialCoreBall S z (2*((2*W+2)*r+3*r))) x}
  have post := PhysicalBoundary.upper_transition_postselection (Measure.dirac ())
    (p := fun _ : Unit => p) (integrable_const _) (integrable_const _) (ae_of_all _ fun _ => hp)
    (K := K) (g := g) (β := 1/τ) (C := Cp) (E := E) (c := 1/2) (s := 5/4)
    (capped := capped - 4/3*leak) (upper := upper)
    hK1 hg hβ hE (by norm_num) (by simp; linarith) (by
      simp only [integral_const, probReal_univ, one_smul]
      have e : Real.negMulLog p / (1/τ) = τ * Real.negMulLog p := by field_simp
      rw [e, ← hleak5]
      exact main)
  have decay : leak ≤ Real.exp (-cu * K^(5/4:ℝ)) := by
    rw [hleak5]
    apply Real.exp_le_exp.mpr
    have : cu ≤ 1/2 := min_le_left _ _
    have : 0 ≤ K^(5/4:ℝ) := Real.rpow_nonneg hK0.le _
    nlinarith
  change capped ≤ _
  have e1 : (8*Cp/(3*g)) / K^3 * upper = 8*Cp/(3*g) / K^3 * upper := rfl
  calc capped ≤ (8*Cp/(3*g)) / K^3 * upper +
        (8/(3*g) * (1/(1/τ) + E)) * Real.exp (-cu * K^(5/4:ℝ)) + 4/3*leak := by linarith
    _ ≤ _ := by nlinarith

end ThermalCrystals.RadialCountGate
