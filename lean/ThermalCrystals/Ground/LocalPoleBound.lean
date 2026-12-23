module

public import ThermalCrystals.Ground.FrequencyBounds
public import ThermalCrystals.Ground.ColumnChartCoordinates
public import ThermalCrystals.Ground.ColumnBallMass

/-!
# The local pole bound along a ground sequence

Throughout, `c` is a centre chart-separated at scale `a > 0`, and `G` a ground sequence anchored in
`B_{a/96}(c)`.
`n_j = rellichDensity`, `T_j = rellichKinetic`, `S_j = rellichStress` of the `j`-th ensemble at
`greenProjection (c + x)`, `C_j = chartCount`, `k_t = gaussKernel t`, `M_j(t) = G.mass c j t`.

* `gauss_kinetic_pole_bounds`: there are `C ≥ 0` and `r₁ > 0` with, eventually in `j`, for
  `0 < t ≤ r₁`, `t² ∫ k_t T_j ≤ C M_j(t)` and `t² ∫ k_t n_j/|x|² ≤ C M_j(t)`.
  Proof: the Gaussian Rellich identity `∫ k_t (T + 2S) = M N/t²` and the Gaussian energy identity
  (`GroundCell.gauss_rellich_identities`), the energy bound (`gaussEnergy_le_frequency`), the Hardy
  inequality at the chart scale (`pole_hardy`), the stress tail (`frequency_stress_tail`),
  the bound of the frequency (`frequency_bounded`), the pole moment (`pole_moment`), the
  Gaussian count average and the anchor mass bound (`freqAsm_seq_bounds`).
* `pole_square`: `t² ∫_{B_{Bt}} n_j/|x|² ≤ C M_j(t)`, with integrability, from the Gaussian bound
  since `k_t ≥ e^{-B²/2}` on `B_{Bt}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open Interacting


/-! ## Algebra and the ball step -/

/-- The algebra of the Gaussian bounds. With the Gaussian energy `En`, the stress integral `Sg`,
the kinetic integral `Kin` and the pole integral `P`, the energy bound, the two identities,
the Hardy step, `N ≤ N_*`, `t J ≤ C₅ m`, `Q/m ≤ C_q L`, `e₉ τ/m ≤ Y`, `t L ≤ B_l` and the tail
`T_l ≤ C₁ e₇ τ ≤ C₁ e₉ τ` give `t² Kin ≤ (N_* + X) m` and
`t² P ≤ (2N_* + 3 + 4X + 4r₁² C_H Y) m`, where `X = 2 Z r₁ C₅ + 2 K C_q r₁ B_l + 2 r₁² C₁ Y`. -/
private theorem gauss_bounds_algebra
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
private theorem ball_bound_of_gauss {f : Phys → ℝ} {B t C m : ℝ} (ht : 0 < t)
    (hf0 : ∀ x, 0 ≤ f x) (hw : Integrable fun x => gaussKernel t x * f x)
    (hb : t ^ 2 * ∫ x, gaussKernel t x * f x ≤ C * m) :
    IntegrableOn f (ball (0 : Phys) (B * t)) ∧
      t ^ 2 * ∫ x in ball (0 : Phys) (B * t), f x ≤ Real.exp (B ^ 2 / 2) * C * m := by
  obtain ⟨hi, hle⟩ := ballMass_le_gaussian_integral (B := B) ht hf0 hw
  refine ⟨hi, ?_⟩
  calc t ^ 2 * ∫ x in ball (0 : Phys) (B * t), f x
      ≤ t ^ 2 * (Real.exp (B ^ 2 / 2) * ∫ x, gaussKernel t x * f x) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg t)
    _ = Real.exp (B ^ 2 / 2) * (t ^ 2 * ∫ x, gaussKernel t x * f x) := by ring
    _ ≤ Real.exp (B ^ 2 / 2) * (C * m) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp (B ^ 2 / 2) * C * m := by ring

/-! ## One ensemble: the Gaussian kinetic integral -/

/-- `k_t T` is integrable and `∫ k_t T = M N/t² - 2 ∫ k_t S` (the Gaussian Rellich identity). -/
private theorem GroundCell.gauss_kinetic_eq {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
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
  have h1 := (E.gauss_rellich_identities c ht).1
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
`t² ∫ k_t n_j/|x|² ≤ C M_j(t)`. -/
theorem gauss_kinetic_pole_bounds {Λ : Lattice}
    (M : NeutralMotif Λ)
    (c : Phys) (a : ℝ) (ha : 0 < a)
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
  have hχ0 : ∀ x, 0 ≤ χ₀ x := hχ₀.nonneg
  have hχ1 : ∀ x, χ₀ x ≤ 1 := hχ₀.le_one zero_le_one
  obtain ⟨D, hD, h5⟩ := gaussEnergy_le_frequency
  obtain ⟨L₅, hL₅⟩ := h5 (Λ := Λ) ha
  obtain ⟨CH, hCH, L₃, hL₃⟩ := pole_hardy Λ ha
  obtain ⟨C₁, hC₁, L₄, hL₄⟩ := frequency_stress_tail χ₀ hχ₀ (Λ := Λ) ha
  obtain ⟨Nstar, hNstar, r₀, hr₀, m, hm, hev⟩ :=
    frequency_bounded M c a ha hsep G hanc
  obtain ⟨C₅, hC₅, r₅, hr₅, hev5⟩ := pole_moment M c a ha hsep G hanc
  obtain ⟨Cq, hCq, Yb, hYb, hbd⟩ := exists_sequence_bounds c ha G hanc hNstar hm
    (hev.mono fun j h => ⟨h.1, h.2.2⟩)
  set r₁ := min (min r₀ r₅) (a / 48) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (lt_min hr₀ hr₅) (by positivity)
  obtain ⟨Bl, hBl, hlog⟩ := mul_log_rpow_le r₁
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
  have hE5 := hL₅ (G.size j) (G.size_pos j) hle5 E c hsep χ₀ hχc hχ0 hχ1 hχ₀.zero t ht
  have hid := (E.gauss_rellich_identities c ht).2
  have hkin := (E.gauss_kinetic_eq c ht).2
  have hHardy := hL₃ (G.size j) (G.size_pos j) hle3 E c t ht htra
  have hTl := hL₄ (G.size j) (G.size_pos j) hle4 E c t ht (by linarith)
  dsimp only at hTl
  have he : Real.exp (-(a / 48) ^ 2 / 4 / t ^ 2) ≤ Real.exp (-((a / 96) ^ 2 / 2) / t ^ 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) (by positivity))
  have hτ : (0 : ℝ) ≤ M.q + E.cellKinetic := by have := E.cellKinetic_nonneg; positivity
  obtain ⟨k1, k2⟩ := gauss_bounds_algebra hmt ht htr hZ hK hC₅ hCq hBl hC₁ hCH hYb hfr hJt hQ hY
    (hlog t ht htr) hTl he hτ hE5 hid hkin hHardy
  have hT0 : 0 ≤ (2 * Nstar + 3 + 4 * X + 4 * r₁ ^ 2 * CH * Yb) * G.mass c j t := by
    positivity
  have hK0 : 0 ≤ (Nstar + X) * G.mass c j t := by positivity
  constructor
  · rw [add_mul]
    linarith
  · rw [add_mul]
    linarith

/-! ## The bound on balls -/

/-- **The Hardy pole bound**: for every `B`
there are `C ≥ 0` and `r₁ > 0` with, eventually in `j`, for `0 < t ≤ r₁`, `n_j/|x|²` is
integrable on `B_{Bt}` and `t² ∫_{B_{Bt}} n_j/|x|² ≤ C M_j(t)`. -/
theorem pole_square {Λ : Lattice}
    (M : NeutralMotif Λ)
    (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∀ B : ℝ, ∃ C ≥ (0 : ℝ), ∃ r₁ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₁ →
      IntegrableOn (fun x => (G.ensemble j).rellichDensity
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖ ^ 2)
        (ball (0 : Phys) (B * t)) ∧
      t ^ 2 * ∫ x in ball (0 : Phys) (B * t), (G.ensemble j).rellichDensity
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖ ^ 2 ≤
        C * G.mass c j t := by
  intro B
  obtain ⟨C, hC, r₁, hr₁, hev⟩ := gauss_kinetic_pole_bounds M c a ha hsep G hanc
  refine ⟨Real.exp (B ^ 2 / 2) * C, by positivity, r₁, hr₁, ?_⟩
  filter_upwards [hev] with j hj t ht htr
  set S := Λ.supercell (G.size j) (G.size_pos j)
  have e : ∀ x : Phys, gaussKernel t x * (G.ensemble j).rellichDensity (greenProjection S (c + x))
      / ‖x‖ ^ 2 =
      gaussKernel t x * ((G.ensemble j).rellichDensity (greenProjection S (c + x)) / ‖x‖ ^ 2) :=
    fun x => mul_div_assoc _ _ _
  have hw : Integrable fun x : Phys => gaussKernel t x *
      ((G.ensemble j).rellichDensity (greenProjection S (c + x)) / ‖x‖ ^ 2) :=
    ((G.ensemble j).integrable_pole c ht).2.1.congr (ae_of_all _ e)
  have hb := (hj t ht htr).2
  simp only [e] at hb
  exact ball_bound_of_gauss ht
    (fun x => div_nonneg ((G.ensemble j).rellichDensity_nonneg _) (sq_nonneg _)) hw hb

end ThermalCrystals.Ground
