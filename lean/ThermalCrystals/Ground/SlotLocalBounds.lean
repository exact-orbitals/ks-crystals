import ThermalCrystals.Ground.FrequencyBounds
import ThermalCrystals.Ground.SlotHarmonicBase
import ThermalCrystals.Ground.SlotBallMass

/-!
# Local kinetic, pole and count bounds along a ground sequence (C1, C2, C4)

Throughout, `M` is a neutral motif with the three uniform premises, `c` a centre
chart-separated at scale `a > 0`, and `G` a ground sequence anchored in `B_{a/96}(c)`.
`n_j = rellichDensity`, `T_j = rellichKinetic`, `S_j = rellichStress` of the `j`-th ensemble at
`greenProjection (c + x)`, `C_j = chartCount`, `k_t = gaussKernel t`, `M_j(t) = G.mass c j t`.

* `slotLocal_gauss_bounds`: there are `C ≥ 0` and `r₁ > 0` with, eventually in `j`, for
  `0 < t ≤ r₁`, `t² ∫ k_t T_j ≤ C M_j(t)` and `t² ∫ k_t n_j/|x|² ≤ C M_j(t)`.
  Proof: the Gaussian Rellich identity `∫ k_t (T + 2S) = M N/t²` and the Gaussian energy identity
  (`GroundCell.freqEnergy_identities`), the energy bound (5) (`freqEnergy_energy_upper`), the Hardy
  step (6) at the chart scale (`freqAsm_pole_hardy`), the stress tail (`frequency_stress_tail`),
  the frequency ceiling (F1) (`frequency_ceiling`), the pole moment (F5) (`pole_moment`), the
  Gaussian count average and the anchor mass bound (`freqAsm_seq_bounds`).
* `scaled_kinetic` (C1): `t² ∫_{B_{Bt}} T_j ≤ C M_j(t)`, with integrability.
* `pole_square` (C2): `t² ∫_{B_{Bt}} n_j/|x|² ≤ C M_j(t)`, with integrability.
  C1 and C2 follow from the Gaussian bounds since `k_t ≥ e^{-B²/2}` on `B_{Bt}`.
* `diagonal_count_vanish` (C4): along a tangent diagonal,
  `r_i²/M ∫_{B_{B r_i}} C → 0`, from (F4) (`count_ball`):
  `r²/M ∫_{B_{Br}} C ≤ C r² (1 + |log r|)^{8/5}`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private freqAsm_seq_bounds from ThermalCrystals.Ground.FrequencyCeilingAssembly
open private slotBallMass_core from ThermalCrystals.Ground.SlotBallMass

/-! ## Algebra and the ball step -/

/-- The algebra of the Gaussian bounds. With the Gaussian energy `En`, the stress integral `Sg`,
the kinetic integral `Kin` and the pole integral `P`, the energy bound (5), the two identities,
the Hardy step, `N ≤ N_*`, `t J ≤ C₅ m`, `Q/m ≤ C_q L`, `e₉ τ/m ≤ Y`, `t L ≤ B_l` and the tail
`T_l ≤ C₁ e₇ τ ≤ C₁ e₉ τ` give `t² Kin ≤ (N_* + X) m` and
`t² P ≤ (2N_* + 3 + 4X + 4r₁² C_H Y) m`, where `X = 2 Z r₁ C₅ + 2 K C_q r₁ B_l + 2 r₁² C₁ Y`. -/
private theorem slotLocal_algebra
    {m t N Ns Z J K Q Tl τ e₇ e₉ Sg Kin En P C₅ Cq L Bl C₁ CH Yb r₁ : ℝ}
    (hm : 0 < m) (ht : 0 < t) (htr : t ≤ r₁) (hZ : 0 ≤ Z) (hK : 0 ≤ K)
    (hC₅ : 0 ≤ C₅) (hCq : 0 ≤ Cq) (hBl : 0 ≤ Bl) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hYb : 0 ≤ Yb)
    (hN : N ≤ Ns) (hJ : t * J ≤ C₅ * m) (hQ : Q / m ≤ Cq * L) (hY : e₉ * τ / m ≤ Yb)
    (hlog : t * L ≤ Bl) (hTl : Tl ≤ C₁ * e₇ * τ) (he : e₇ ≤ e₉) (hτ : 0 ≤ τ)
    (hEn : En ≤ m * (N + 3 / 2) / (2 * t ^ 2) + 2 * Z * J + 2 * K * Q + 2 * Tl)
    (hEid : En = m * (N + 3 / 2) / (2 * t ^ 2) - 2 * Sg)
    (hKin : Kin = m * N / t ^ 2 - 2 * Sg)
    (hP : P ≤ 4 * (En + CH * e₉ * τ)) :
    t ^ 2 * Kin ≤ (Ns + (2 * Z * r₁ * C₅ + 2 * K * Cq * r₁ * Bl + 2 * r₁ ^ 2 * C₁ * Yb)) * m ∧
      t ^ 2 * P ≤ (2 * Ns + 3 + 4 * (2 * Z * r₁ * C₅ + 2 * K * Cq * r₁ * Bl +
        2 * r₁ ^ 2 * C₁ * Yb) + 4 * r₁ ^ 2 * CH * Yb) * m := by
  set X := 2 * Z * r₁ * C₅ + 2 * K * Cq * r₁ * Bl + 2 * r₁ ^ 2 * C₁ * Yb with hX
  have ht2 : t ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ ht.le htr 2
  have a1 : t ^ 2 * J ≤ r₁ * C₅ * m := by
    calc t ^ 2 * J = t * (t * J) := by ring
      _ ≤ t * (C₅ * m) := mul_le_mul_of_nonneg_left hJ ht.le
      _ ≤ r₁ * (C₅ * m) := mul_le_mul_of_nonneg_right htr (by positivity)
      _ = r₁ * C₅ * m := by ring
  have hQ' : Q ≤ Cq * L * m := by rwa [div_le_iff₀ hm] at hQ
  have a2 : t ^ 2 * Q ≤ Cq * r₁ * Bl * m := by
    calc t ^ 2 * Q ≤ t ^ 2 * (Cq * L * m) := mul_le_mul_of_nonneg_left hQ' (by positivity)
      _ = Cq * (t * L) * (t * m) := by ring
      _ ≤ Cq * Bl * (r₁ * m) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlog hCq)
            (mul_le_mul_of_nonneg_right htr hm.le) (by positivity) (by positivity)
      _ = Cq * r₁ * Bl * m := by ring
  have hY' : e₉ * τ ≤ Yb * m := by rwa [div_le_iff₀ hm] at hY
  have hTl' : Tl ≤ C₁ * (Yb * m) := by
    calc Tl ≤ C₁ * e₇ * τ := hTl
      _ ≤ C₁ * e₉ * τ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC₁) hτ
      _ = C₁ * (e₉ * τ) := by ring
      _ ≤ C₁ * (Yb * m) := mul_le_mul_of_nonneg_left hY' hC₁
  have a3 : t ^ 2 * Tl ≤ r₁ ^ 2 * C₁ * Yb * m := by
    calc t ^ 2 * Tl ≤ t ^ 2 * (C₁ * (Yb * m)) := mul_le_mul_of_nonneg_left hTl' (by positivity)
      _ ≤ r₁ ^ 2 * (C₁ * (Yb * m)) := mul_le_mul_of_nonneg_right ht2 (by positivity)
      _ = r₁ ^ 2 * C₁ * Yb * m := by ring
  have a4 : t ^ 2 * (CH * e₉ * τ) ≤ r₁ ^ 2 * CH * Yb * m := by
    calc t ^ 2 * (CH * e₉ * τ) = t ^ 2 * (CH * (e₉ * τ)) := by ring
      _ ≤ t ^ 2 * (CH * (Yb * m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY' hCH) (by positivity)
      _ ≤ r₁ ^ 2 * (CH * (Yb * m)) := mul_le_mul_of_nonneg_right ht2 (by positivity)
      _ = r₁ ^ 2 * CH * Yb * m := by ring
  have hS : -2 * Sg ≤ 2 * Z * J + 2 * K * Q + 2 * Tl := by linarith
  have hW : t ^ 2 * (-2 * Sg) ≤ X * m := by
    have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 2 * Z)
    have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ 2 * K)
    calc t ^ 2 * (-2 * Sg) ≤ t ^ 2 * (2 * Z * J + 2 * K * Q + 2 * Tl) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 2 * Z * (t ^ 2 * J) + 2 * K * (t ^ 2 * Q) + 2 * (t ^ 2 * Tl) := by ring
      _ ≤ X * m := by rw [hX]; linarith
  have ht0 : t ^ 2 ≠ 0 := by positivity
  have e1 : t ^ 2 * (m * N / t ^ 2) = m * N := by field_simp
  have e2 : t ^ 2 * (m * (N + 3 / 2) / (2 * t ^ 2)) = m * (N + 3 / 2) / 2 := by
    field_simp
  have hNm := mul_le_mul_of_nonneg_left hN hm.le
  refine ⟨?_, ?_⟩
  · calc t ^ 2 * Kin = t ^ 2 * (m * N / t ^ 2) + t ^ 2 * (-2 * Sg) := by rw [hKin]; ring
      _ ≤ m * Ns + X * m := by rw [e1]; linarith
      _ = (Ns + X) * m := by ring
  · have hEn' : t ^ 2 * En ≤ m * (Ns + 3 / 2) / 2 + X * m := by
      calc t ^ 2 * En = t ^ 2 * (m * (N + 3 / 2) / (2 * t ^ 2)) + t ^ 2 * (-2 * Sg) := by
            rw [hEid]; ring
        _ ≤ m * (Ns + 3 / 2) / 2 + X * m := by rw [e2]; linarith
    calc t ^ 2 * P ≤ t ^ 2 * (4 * (En + CH * e₉ * τ)) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = 4 * (t ^ 2 * En) + 4 * (t ^ 2 * (CH * e₉ * τ)) := by ring
      _ ≤ (2 * Ns + 3 + 4 * X + 4 * r₁ ^ 2 * CH * Yb) * m := by linarith

/-- From a Gaussian bound to a ball bound: if `f ≥ 0`, `k_t f` is integrable and
`t² ∫ k_t f ≤ C m`, then `f` is integrable on `B_{Bt}` and `t² ∫_{B_{Bt}} f ≤ e^{B²/2} C m`. -/
private theorem slotLocal_ball_step {f : Phys → ℝ} {B t C m : ℝ} (ht : 0 < t)
    (hf0 : ∀ x, 0 ≤ f x) (hw : Integrable fun x => gaussKernel t x * f x)
    (hb : t ^ 2 * ∫ x, gaussKernel t x * f x ≤ C * m) :
    IntegrableOn f (ball (0 : Phys) (B * t)) ∧
      t ^ 2 * ∫ x in ball (0 : Phys) (B * t), f x ≤ Real.exp (B ^ 2 / 2) * C * m := by
  obtain ⟨hi, hle⟩ := slotBallMass_core (B := B) ht hf0 hw
  refine ⟨hi, ?_⟩
  calc t ^ 2 * ∫ x in ball (0 : Phys) (B * t), f x
      ≤ t ^ 2 * (Real.exp (B ^ 2 / 2) * ∫ x, gaussKernel t x * f x) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg t)
    _ = Real.exp (B ^ 2 / 2) * (t ^ 2 * ∫ x, gaussKernel t x * f x) := by ring
    _ ≤ Real.exp (B ^ 2 / 2) * (C * m) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp (B ^ 2 / 2) * C * m := by ring

/-! ## One ensemble: the Gaussian kinetic integral -/

/-- `k_t T` is integrable and `∫ k_t T = M N/t² - 2 ∫ k_t S` (the Gaussian Rellich identity). -/
private theorem GroundCell.slotLocal_kinetic_eq {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Phys => gaussKernel t x *
      E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x))) ∧
    ∫ x : Phys, gaussKernel t x * E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) =
      (E.gaussMass c t).toReal * frequency (fun s => (E.gaussMass c s).toReal) t / t ^ 2 -
        2 * ∫ x : Phys, gaussKernel t x *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) := by
  have hkc : Continuous fun x : Phys => gaussKernel t x := by unfold gaussKernel; fun_prop
  have hb : ∀ x, |gaussKernel t x| ≤ 1 * gaussKernel t x := fun x => by
    rw [abs_of_pos (gaussKernel_pos t x), one_mul]
  have hlT : ∀ x, (Λ.supercell l hl).lift E.rellichKinetic (c + x) =
      E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) := fun x => rfl
  have hlS : ∀ x, (Λ.supercell l hl).lift E.rellichStress (c + x) =
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) := fun x => rfl
  have iT := integrable_gauss_mul_lift (Λ.supercell l hl) c ht zero_le_one (φ := gaussKernel t)
    hkc hb E.integrable_rellichKinetic_μcell
  have iS := integrable_gauss_mul_lift (Λ.supercell l hl) c ht zero_le_one (φ := gaussKernel t)
    hkc hb E.integrable_rellichStress_μcell
  simp only [hlT, hlS] at iT iS
  refine ⟨iT, ?_⟩
  have h1 := (E.freqEnergy_identities c ht).1
  have e : ∫ x : Phys, gaussKernel t x *
      (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) +
        2 * E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) =
      (∫ x : Phys, gaussKernel t x *
        E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x))) +
        2 * ∫ x : Phys, gaussKernel t x *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) := by
    rw [← integral_const_mul, ← integral_add iT (iS.const_mul 2)]
    congr 1
    funext x
    ring
  linarith

/-! ## Along the sequence: the Gaussian bounds -/

/-- **Gaussian kinetic and pole bounds along the sequence.** There are `C ≥ 0` and `r₁ > 0` with,
eventually in `j`, for `0 < t ≤ r₁`: `t² ∫ k_t T_j ≤ C M_j(t)` and
`t² ∫ k_t n_j/|x|² ≤ C M_j(t)` ((F1), (F5), the count average and the
anchor mass bound). -/
theorem slotLocal_gauss_bounds {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∃ C ≥ (0 : ℝ), ∃ r₁ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₁ →
      t ^ 2 * (∫ x : Phys, gaussKernel t x * (G.ensemble j).rellichKinetic
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x))) ≤
        C * G.mass c j t ∧
      t ^ 2 * (∫ x : Phys, gaussKernel t x * (G.ensemble j).rellichDensity
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖ ^ 2) ≤
        C * G.mass c j t := by
  obtain ⟨χ₀, hχ₀⟩ := exists_chartCutoff 1 one_pos
  have hχc : Continuous χ₀ := hχ₀.smooth.continuous
  have hχ0 : ∀ x, 0 ≤ χ₀ x := hχ₀.freqTail_nonneg
  have hχ1 : ∀ x, χ₀ x ≤ 1 := hχ₀.freqTail_le_one zero_le_one
  obtain ⟨D, hD, h5⟩ := freqEnergy_energy_upper
  obtain ⟨L₅, hL₅⟩ := h5 (Λ := Λ) ha
  obtain ⟨CH, hCH, L₃, hL₃⟩ := freqAsm_pole_hardy Λ ha
  obtain ⟨C₁, hC₁, L₄, hL₄⟩ := frequency_stress_tail χ₀ hχ₀ (Λ := Λ) ha
  obtain ⟨Nstar, hNstar, r₀, hr₀, m, hm, hev⟩ :=
    frequency_ceiling M hmom hH hT c a ha hsep G hanc
  obtain ⟨C₅, hC₅, r₅, hr₅, hev5⟩ := pole_moment M hmom hH hT c a ha hsep G hanc
  obtain ⟨Cq, hCq, Yb, hYb, hbd⟩ := freqAsm_seq_bounds hmom hT c ha G hanc hNstar hm
    (hev.mono fun j h => ⟨h.1, h.2.2⟩)
  set r₁ := min (min r₀ r₅) (a / 48) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (lt_min hr₀ hr₅) (by positivity)
  obtain ⟨Bl, hBl, hlog⟩ := freqAsm_mul_log_le r₁
  have hZ := centreCharge_nonneg M c
  have hK : 0 ≤ D / a ^ 2 := by positivity
  set X := 2 * centreCharge M c * r₁ * C₅ + 2 * (D / a ^ 2) * Cq * r₁ * Bl +
    2 * r₁ ^ 2 * C₁ * Yb with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨(Nstar + X) + (2 * Nstar + 3 + 4 * X + 4 * r₁ ^ 2 * CH * Yb), by positivity, r₁, hr₁0,
    ?_⟩
  filter_upwards [hbd, hev5, G.size_tendsto.eventually_ge_atTop (max L₅ (max L₃ L₄))]
    with j hb hJ hsz t ht htr
  have hle5 : L₅ ≤ G.size j := le_trans (le_max_left _ _) hsz
  have hle3 : L₃ ≤ G.size j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsz
  have hle4 : L₄ ≤ G.size j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsz
  have htr0 : t ≤ r₀ := htr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htr5 : t ≤ r₅ := htr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htra : t ≤ a / 48 := htr.trans (min_le_right _ _)
  have hmt := G.mass_pos c j ht
  set E := G.ensemble j with hEdef
  obtain ⟨hfr, hQ, hY⟩ := hb t ht htr0
  have hJt := hJ t ht htr5
  have hE5 := (hL₅ (G.size j) (G.size_pos j) hle5 E c hsep χ₀ hχc hχ0 hχ1 hχ₀.zero t ht).1
  have hid := (E.freqEnergy_identities c ht).2
  have hkin := (E.slotLocal_kinetic_eq c ht).2
  have hHardy := hL₃ (G.size j) (G.size_pos j) hle3 E c t ht htra
  have hTl := hL₄ (G.size j) (G.size_pos j) hle4 E c hsep t ht (by linarith)
  dsimp only at hTl
  have he : Real.exp (-(a / 48) ^ 2 / 4 / t ^ 2) ≤ Real.exp (-((a / 96) ^ 2 / 2) / t ^ 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) (by positivity))
  have hτ : (0 : ℝ) ≤ M.q + E.cellKinetic := by have := E.cellKinetic_nonneg; positivity
  obtain ⟨k1, k2⟩ := slotLocal_algebra hmt ht htr hZ hK hC₅ hCq hBl hC₁ hCH hYb hfr hJt hQ hY
    (hlog t ht htr) hTl he hτ hE5 hid hkin hHardy
  have hT0 : 0 ≤ (2 * Nstar + 3 + 4 * X + 4 * r₁ ^ 2 * CH * Yb) * G.mass c j t := by
    positivity
  have hK0 : 0 ≤ (Nstar + X) * G.mass c j t := by positivity
  constructor
  · rw [add_mul]
    linarith
  · rw [add_mul]
    linarith

/-! ## C1, C2: the bounds on balls -/

/-- **C1, the scaled kinetic bound**: for every aperture
`B > 0` there are `C ≥ 0` and `r₁ > 0` with, eventually in `j`, for `0 < t ≤ r₁`, the tag kinetic
density is integrable on `B_{Bt}` and `t² ∫_{B_{Bt}} T_j ≤ C M_j(t)`. -/
theorem scaled_kinetic {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∀ B > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r₁ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₁ →
      IntegrableOn (fun x => (G.ensemble j).rellichKinetic
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)))
        (ball (0 : Phys) (B * t)) ∧
      t ^ 2 * ∫ x in ball (0 : Phys) (B * t), (G.ensemble j).rellichKinetic
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) ≤
        C * G.mass c j t := by
  intro B _
  obtain ⟨C, hC, r₁, hr₁, hev⟩ := slotLocal_gauss_bounds M hmom hH hT c a ha hsep G hanc
  refine ⟨Real.exp (B ^ 2 / 2) * C, by positivity, r₁, hr₁, ?_⟩
  filter_upwards [hev] with j hj t ht htr
  exact slotLocal_ball_step ht (fun x => (G.ensemble j).rellichKinetic_nonneg _)
    ((G.ensemble j).slotLocal_kinetic_eq c ht).1 (hj t ht htr).1

/-- **C2, the Hardy pole bound**: for every aperture `B > 0`
there are `C ≥ 0` and `r₁ > 0` with, eventually in `j`, for `0 < t ≤ r₁`, `n_j/|x|²` is
integrable on `B_{Bt}` and `t² ∫_{B_{Bt}} n_j/|x|² ≤ C M_j(t)`. -/
theorem pole_square {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∀ B > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r₁ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₁ →
      IntegrableOn (fun x => (G.ensemble j).rellichDensity
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖ ^ 2)
        (ball (0 : Phys) (B * t)) ∧
      t ^ 2 * ∫ x in ball (0 : Phys) (B * t), (G.ensemble j).rellichDensity
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖ ^ 2 ≤
        C * G.mass c j t := by
  intro B _
  obtain ⟨C, hC, r₁, hr₁, hev⟩ := slotLocal_gauss_bounds M hmom hH hT c a ha hsep G hanc
  refine ⟨Real.exp (B ^ 2 / 2) * C, by positivity, r₁, hr₁, ?_⟩
  filter_upwards [hev] with j hj t ht htr
  set S := Λ.supercell (G.size j) (G.size_pos j)
  have e : ∀ x : Phys, gaussKernel t x * (G.ensemble j).rellichDensity (greenProjection S (c + x))
      / ‖x‖ ^ 2 =
      gaussKernel t x * ((G.ensemble j).rellichDensity (greenProjection S (c + x)) / ‖x‖ ^ 2) :=
    fun x => mul_div_assoc _ _ _
  have hw : Integrable fun x : Phys => gaussKernel t x *
      ((G.ensemble j).rellichDensity (greenProjection S (c + x)) / ‖x‖ ^ 2) :=
    ((G.ensemble j).freqEnergy_integrable_pole c ht).2.1.congr (ae_of_all _ e)
  have hb := (hj t ht htr).2
  simp only [e] at hb
  exact slotLocal_ball_step ht
    (fun x => div_nonneg ((G.ensemble j).rellichDensity_nonneg _) (sq_nonneg _)) hw hb

/-! ## C4: the count term along a tangent diagonal -/

/-- **C4, the diagonal count limit**: along a tangent
diagonal, for every aperture `B > 0`, `r_i²/M_{j_i}(r_i) ∫_{B_{B r_i}} C_{j_i} → 0`. From (F4):
the quantity lies in `[0, C r_i² (1 + |log r_i|)^{8/5}]` and `r (1 + |log r|)^{8/5}` is bounded
for small `r`. -/
theorem diagonal_count_vanish {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∀ (ℓ : ℝ) (r : ℕ → ℝ) (j : ℕ → ℕ), G.TangentDiagonal c ℓ r j → ∀ B > (0 : ℝ),
      Tendsto (fun i => r i ^ 2 / G.mass c (j i) (r i) *
          ∫ x in ball (0 : Phys) (B * r i), (G.ensemble (j i)).chartCount c a (c + x))
        atTop (𝓝 0) := by
  intro ℓ r j hd B hB
  obtain ⟨C, hC, r₀, hr₀, hev⟩ := count_ball M hmom hH hT c a ha hsep G hanc B hB
  obtain ⟨Bl, hBl, hlog⟩ := freqAsm_mul_log_le r₀
  have hj := hd.index_tendsto.eventually hev
  have hr : ∀ᶠ i in atTop, r i ≤ r₀ := hd.radius_tendsto.eventually (eventually_le_nhds hr₀)
  have hlim : Tendsto (fun i => C * Bl * r i) atTop (𝓝 0) := by
    simpa using hd.radius_tendsto.const_mul (C * Bl)
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ hlim
  · have hm := G.mass_pos c (j i) (hd.radius_pos i)
    exact mul_nonneg (div_nonneg (sq_nonneg _) hm.le)
      (setIntegral_nonneg measurableSet_ball fun x _ => countForm_nonneg _ _)
  · filter_upwards [hj, hr] with i hji hri
    have hri0 := hd.radius_pos i
    have hm := G.mass_pos c (j i) hri0
    have h1 := hji (r i) hri0 hri
    have h2 := hlog (r i) hri0 hri
    calc r i ^ 2 / G.mass c (j i) (r i) *
          ∫ x in ball (0 : Phys) (B * r i), (G.ensemble (j i)).chartCount c a (c + x)
        ≤ r i ^ 2 / G.mass c (j i) (r i) *
          (C * (1 + |Real.log (r i)|) ^ (8 / 5 : ℝ) * G.mass c (j i) (r i)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg _) hm.le)
      _ = C * (r i * (1 + |Real.log (r i)|) ^ (8 / 5 : ℝ)) * r i := by
          field_simp
      _ ≤ C * Bl * r i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) hri0.le

end ThermalCrystals.Ground
