import ThermalCrystals.Ground.DyadicAssembly

/-! # Shell rates: radial contraction of the Cartesian jet of an Euler tower -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground.ShellRates
open DyadicAssembly

variable {n : ℕ}

/-- Euler's identity for a homogeneous coefficient of degree `-k`. -/
theorem symbol_euler {k : ℕ} (A : Symbol n k) {x : Space n} (hx : x ≠ 0) :
    ∑ i, x i * (A.coordinateDerivative i).val x = -(k:ℝ) * A.val x := by
  have hdiff : DifferentiableAt ℝ A.val x :=
    (A.smooth.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
  -- derivative of t ↦ A.val (t • x) at t = 1
  have h1 : HasDerivAt (fun t : ℝ => A.val (t • x)) (fderiv ℝ A.val x x) 1 := by
    have hs : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).smul_const x
    have hd1 : HasFDerivAt A.val (fderiv ℝ A.val x) ((1:ℝ) • x) := by
      rw [one_smul]; exact hdiff.hasFDerivAt
    exact hd1.comp_hasDerivAt (1:ℝ) hs
  have h2 : HasDerivAt (fun t : ℝ => (t⁻¹)^k * A.val x) (-(k:ℝ) * A.val x) 1 := by
    have := ((hasDerivAt_inv (one_ne_zero)).pow k).mul_const (A.val x)
    convert this using 1
    simp
  have heq : (fun t : ℝ => A.val (t • x)) =ᶠ[𝓝 1] fun t => (t⁻¹)^k * A.val x := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact A.scale ht x
  have := (h1.congr_of_eventuallyEq heq.symm).unique h2
  rw [← this]
  have hx' : x = ∑ i, x i • (EuclideanSpace.single i (1:ℝ) : Space n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [congrArg (fderiv ℝ A.val x) hx', map_sum]
  simp [Symbol.coordinateDerivative, map_smul, smul_eq_mul]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The shifted profile family. -/
def shift (F : ℕ → ℝ → H) : ℕ → ℝ → H := fun m => F (m+1)

theorem term_spatial_contract {k : ℕ} (a : Term n k) (F : ℕ → ℝ → H) {x : Space n} (hx : x ≠ 0) :
    ∑ i, x i • (a.spatial i).val F x = (-(k:ℝ)) • a.val F x := by
  simp only [Term.val, Term.spatial, smul_smul, ← Finset.sum_smul]
  rw [symbol_euler a.factor hx]

theorem term_euler_contract {k : ℕ} (a : Term n k) (F : ℕ → ℝ → H) {x : Space n} (hx : x ≠ 0) :
    ∑ i, x i • (a.euler i).val F x = a.val (shift F) x := by
  simp only [Term.val, Term.euler, Symbol.radial, smul_smul, ← Finset.sum_smul, shift]
  congr 1
  have hr : ‖x‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hs : ∑ i, x i * x i = ‖x‖^2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [pow_two]
  calc ∑ i, x i * (a.factor.val x * (x i / ‖x‖^2))
        = a.factor.val x * ((∑ i, x i * x i) / ‖x‖^2) := by
          rw [Finset.sum_div, Finset.mul_sum]; congr 1; funext i; ring
    _ = a.factor.val x := by rw [hs, div_self hr, mul_one]

theorem termSum_contract {k : ℕ} (L : List (Term n k)) (F : ℕ → ℝ → H) {x : Space n} (hx : x ≠ 0) :
    ∑ i, x i • termSum F (L.flatMap fun a => [a.spatial i, a.euler i]) x =
      (-(k:ℝ)) • termSum F L x + termSum (shift F) L x := by
  induction L with
  | nil => simp [termSum]
  | cons a L ih =>
    have hsplit : ∀ i, termSum F ((a :: L).flatMap fun a => [a.spatial i, a.euler i]) x =
        (a.spatial i).val F x + (a.euler i).val F x +
          termSum F (L.flatMap fun a => [a.spatial i, a.euler i]) x := by
      intro i
      simp [termSum, List.flatMap_cons, add_assoc]
    simp only [hsplit, smul_add, Finset.sum_add_distrib, ih, term_spatial_contract a F hx,
      term_euler_contract a F hx]
    simp only [termSum, List.map_cons, List.sum_cons, Pi.add_apply, smul_add]
    abel

/-- One Cartesian step contracted with the position. -/
theorem jet_contract (F : ℕ → ℝ → H) (w : List (Fin n)) {x : Space n} (hx : x ≠ 0) :
    ∑ i, x i • jet F n (i :: w) x = (-(w.length:ℝ)) • jet F n w x + jet (shift F) n w x := by
  simpa [jet, terms] using termSum_contract (terms n w) F hx

/-- Signed Stirling numbers of the first kind, as the coefficients of `∏_{l<j} (Λ - l)`. -/
def stirling1 : ℕ → ℕ → ℤ
  | 0, m => if m = 0 then 1 else 0
  | j+1, 0 => -(j:ℤ) * stirling1 j 0
  | j+1, m+1 => -(j:ℤ) * stirling1 j (m+1) + stirling1 j m

/-- Radial contraction of a family of words: `Σ_{|v| = j} X^v • G v`. -/
def radialContract (x : Space n) : (List (Fin n) → H) → ℕ → H
  | G, 0 => G []
  | G, j+1 => radialContract x (fun v => ∑ i, x i • G (i :: v)) j

theorem radialContract_congr (x : Space n) (j : ℕ) :
    ∀ G G' : List (Fin n) → H, (∀ v : List (Fin n), v.length = j → G v = G' v) →
      radialContract x G j = radialContract x G' j := by
  induction j with
  | zero => intro G G' h; exact h [] rfl
  | succ j ih =>
    intro G G' h
    apply ih
    intro v hv
    exact Finset.sum_congr rfl fun i _ => by rw [h (i :: v) (by simp [hv])]

theorem radialContract_add_smul (x : Space n) (j : ℕ) :
    ∀ (G G' : List (Fin n) → H) (c : ℝ),
      radialContract x (fun v => c • G v + G' v) j = c • radialContract x G j + radialContract x G' j := by
  induction j with
  | zero => intro G G' c; rfl
  | succ j ih =>
    intro G G' c
    simp only [radialContract]
    rw [← ih]
    congr 1
    funext v
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm c]

theorem stirling1_eq_zero_of_lt : ∀ {j m : ℕ}, j < m → stirling1 j m = 0
  | 0, m+1, _ => by simp [stirling1]
  | j+1, m+1, h => by
      simp only [stirling1]
      rw [stirling1_eq_zero_of_lt (by omega : j < m+1), stirling1_eq_zero_of_lt (by omega : j < m)]
      ring

theorem stirling1_self : ∀ j : ℕ, stirling1 j j = 1
  | 0 => by simp [stirling1]
  | j+1 => by
      simp only [stirling1]
      rw [stirling1_eq_zero_of_lt (by omega : j < j+1), stirling1_self j]
      ring

/-- The contraction of the Cartesian jet of a profile family is a fixed integer combination of
the profiles, with the signed Stirling numbers of the first kind as coefficients. -/
theorem radialContract_jet {x : Space n} (hx : x ≠ 0) (j : ℕ) :
    ∀ F : ℕ → ℝ → H, radialContract x (fun v => jet F n v x) j =
      ∑ m ∈ Finset.range (j+1), ((stirling1 j m : ℤ) : ℝ) • F m (Real.log ‖x‖) := by
  induction j with
  | zero => intro F; simp [radialContract, jet_nil, stirling1]
  | succ j ih =>
    intro F
    have step : radialContract x (fun v => jet F n v x) (j+1) =
        radialContract x (fun v => (-(j:ℝ)) • jet F n v x + jet (shift F) n v x) j := by
      simp only [radialContract]
      apply radialContract_congr
      intro v hv
      rw [jet_contract F v hx, hv]
    rw [step, radialContract_add_smul, ih F, ih (shift F)]
    simp only [shift, Finset.smul_sum, smul_smul]
    rw [Finset.sum_range_succ' (fun m => ((stirling1 (j+1) m : ℤ) : ℝ) • F m (Real.log ‖x‖)),
      Finset.sum_range_succ' (fun m => (-(j:ℝ) * ((stirling1 j m : ℤ) : ℝ)) • F m (Real.log ‖x‖))]
    have hz : ((stirling1 j (j+1) : ℤ) : ℝ) = 0 := by
      rw [stirling1_eq_zero_of_lt (by omega)]; simp
    simp only [stirling1, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, add_smul,
      Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun m => (-(j:ℝ) * ((stirling1 j (m+1) : ℤ) : ℝ)) • F (m+1) (Real.log ‖x‖)),
      hz, mul_zero, zero_smul, add_zero]
    abel

/-- Sum of a real function over all words of length `j`. -/
def wordSum : (List (Fin n) → ℝ) → ℕ → ℝ
  | G, 0 => G []
  | G, j+1 => wordSum (fun v => ∑ i, G (i :: v)) j

theorem wordSum_mono (j : ℕ) : ∀ {G G' : List (Fin n) → ℝ}, (∀ v, G v ≤ G' v) →
    wordSum G j ≤ wordSum G' j := by
  induction j with
  | zero => intro G G' h; exact h []
  | succ j ih => intro G G' h; exact ih fun v => Finset.sum_le_sum fun i _ => h (i :: v)

theorem wordSum_nonneg (j : ℕ) : ∀ {G : List (Fin n) → ℝ}, (∀ v, 0 ≤ G v) → 0 ≤ wordSum G j := by
  induction j with
  | zero => intro G h; exact h []
  | succ j ih => intro G h; exact ih fun v => Finset.sum_nonneg fun i _ => h (i :: v)

theorem wordSum_smul (j : ℕ) : ∀ (G : List (Fin n) → ℝ) (c : ℝ),
    wordSum (fun v => c * G v) j = c * wordSum G j := by
  induction j with
  | zero => intro G c; rfl
  | succ j ih =>
    intro G c
    simp only [wordSum, ← Finset.mul_sum]
    exact ih _ c

theorem wordSum_le_of_length (j : ℕ) : ∀ {G : List (Fin n) → ℝ} {c : ℝ},
    (∀ v : List (Fin n), v.length = j → G v ≤ c) → wordSum G j ≤ (n:ℝ)^j * c := by
  induction j with
  | zero => intro G c h; simpa [wordSum] using h [] rfl
  | succ j ih =>
    intro G c h
    have := ih (G := fun v => ∑ i, G (i :: v)) (c := n * c) (fun v hv => by
      calc ∑ i, G (i :: v) ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => h (i :: v) (by simp [hv])
        _ = n * c := by simp)
    simpa [wordSum, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz for the radial contraction. -/
theorem norm_radialContract_sq_le (x : Space n) (j : ℕ) : ∀ G : List (Fin n) → E,
    ‖radialContract x G j‖^2 ≤ ‖x‖^(2*j) * wordSum (fun v => ‖G v‖^2) j := by
  induction j with
  | zero => intro G; simp [radialContract, wordSum]
  | succ j ih =>
    intro G
    simp only [radialContract, wordSum]
    refine (ih _).trans ?_
    have cs : ∀ v, ‖∑ i, x i • G (i :: v)‖^2 ≤ ‖x‖^2 * ∑ i, ‖G (i :: v)‖^2 := by
      intro v
      have h1 : ‖∑ i, x i • G (i :: v)‖ ≤ ∑ i, |x i| * ‖G (i :: v)‖ :=
        (norm_sum_le _ _).trans (by simp [norm_smul])
      have h2 : (∑ i, |x i| * ‖G (i :: v)‖)^2 ≤ (∑ i, |x i|^2) * ∑ i, ‖G (i :: v)‖^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hx : ∑ i, |x i|^2 = ‖x‖^2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp
      calc ‖∑ i, x i • G (i :: v)‖^2 ≤ (∑ i, |x i| * ‖G (i :: v)‖)^2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := hx ▸ h2
    calc ‖x‖^(2*j) * wordSum (fun v => ‖∑ i, x i • G (i :: v)‖^2) j
        ≤ ‖x‖^(2*j) * wordSum (fun v => ‖x‖^2 * ∑ i, ‖G (i :: v)‖^2) j :=
          mul_le_mul_of_nonneg_left (wordSum_mono j cs) (by positivity)
      _ = ‖x‖^(2*(j+1)) * wordSum (fun v => ∑ i, ‖G (i :: v)‖^2) j := by
          rw [wordSum_smul]; ring

end ThermalCrystals.Ground.ShellRates
