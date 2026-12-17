import ThermalCrystals.Ground.LiftPhysicalEnergyStep
import ThermalCrystals.Ground.LiftEnergySuccessor

/-! # Two successive global resolvent equations give the fourth source jet

The two equations will be obtained by projecting the physical column and
its shifted Laplacian. No derivative of the twice-shifted column is used.
All constants are independent of the transverse Hilbert space.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem mode_zero_gradient :
    HasHilbertWeakGradientN (0 : Column n H) (fun _ : Fin n => ⇑(0 : Column n H)) := by
  apply (weakGradient_iff_tests (0 : Column n H) (fun _ => 0)).mpr
  intro φ hd hc v
  simp

private theorem mode_gain_step (I : F →L[ℝ] H) (w : energyGraph n I) (G : Column n H)
    (law : ∀ θ, inner ℝ w θ = inner ℝ G (energyValue I θ)) (i : Fin n) :
    ∃ z : energyGraph n I, energyValue I z = energyGradient I i w ∧ ‖z‖ ≤ 2*‖G‖ := by
  obtain ⟨z,read,cap⟩ := mixed_energy_successor I (0 : F →L[ℝ] H) w G 0
    (fun _ => 0) mode_zero_gradient
    (fun θ => by rw [← energy_inner,law θ,inner_zero_left,add_zero]) i
  simp only [norm_zero,mul_zero,add_zero] at cap
  exact ⟨z,read,cap.trans (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num : Real.sqrt 2 ≤ 2)
    (norm_nonneg _))⟩

private theorem mode_gain_law (I : F →L[ℝ] H) (inj : Function.Injective I)
    (w : energyGraph n I) (dw : Fin n → energyGraph n I)
    (read : ∀ i, energyValue I (dw i) = energyGradient I i w)
    (G : Column n H) (dG : Fin n → Column n H) (g : HasHilbertWeakGradientN G (fun j => dG j))
    (law : ∀ θ, inner ℝ w θ = inner ℝ G (energyValue I θ)) (i : Fin n) (θ : energyGraph n I) :
    inner ℝ (dw i) θ = inner ℝ (dG i) (energyValue I θ) := by
  obtain ⟨tr,kin⟩ := physical_derivative_rows I inj w dw read
  have e := differentiate_energy_equation I (0 : F →L[ℝ] H) w dw tr kin G dG g 0
    (fun _ => 0) mode_zero_gradient
    (fun t => by rw [law t,inner_zero_left,add_zero]) i θ
  simpa only [inner_zero_left,add_zero] using e

private theorem mode_gain_value (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖)
    (w : energyGraph n I) : ‖energyValue I w‖ ≤ ‖w‖ := by
  have c : ‖energyValue I w‖ ≤ ‖energyTransverse I w‖ := by
    change ‖I.compLpL 2 volume (energyTransverse I w)‖ ≤ _
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [I.coeFn_compLpL (energyTransverse I w)] with x hx
    rw [hx]
    exact hI _
  exact c.trans (((energyTransverse I).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (energyTransverse_norm_le I)))

private theorem mode_gain_norm (I : F →L[ℝ] H) (hI : ∀ y, ‖I y‖ ≤ ‖y‖)
    (w : energyGraph n I) (G : Column n H)
    (law : ∀ θ, inner ℝ w θ = inner ℝ G (energyValue I θ)) : ‖w‖ ≤ ‖G‖ := by
  by_cases z : ‖w‖ = 0
  · rw [z]; exact norm_nonneg _
  apply le_of_mul_le_mul_right (a := ‖w‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  rw [← sq,← real_inner_self_eq_norm_sq,law w]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (mode_gain_value I hI w) (norm_nonneg _))

private theorem mode_gain_grad (I : F →L[ℝ] H) (w : energyGraph n I) (i : Fin n) :
    ‖energyGradient I i w‖ ≤ 2*‖w‖ :=
  ((energyGradient I i).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((energyGradient_norm_le I i).trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num : Real.sqrt 2 ≤ 2)) (norm_nonneg _))

/-- Apply the global equation twice. In the identity carrier these are
the two powers of 1 − Δ/2. The last graph derivative uses only the first
graph derivative of the intermediate resolvent. -/
theorem oneHole_mode_gain_four (I : F →L[ℝ] H) (inj : Function.Injective I)
    (hI : ∀ y, ‖I y‖ ≤ ‖y‖) (w v : energyGraph n I) (G : Column n H)
    (base : ∀ θ, inner ℝ w θ = inner ℝ (energyValue I v) (energyValue I θ))
    (nextLaw : ∀ θ, inner ℝ v θ = inner ℝ G (energyValue I θ))
    {B : ℝ} (cap : ‖G‖ ≤ B) :
    ∃ J : List (Fin n) → Space n → H, IsHilbertSobolevJet 4 J ∧
      jetColumn (J []) = energyValue I w ∧
      ∀ a : List (Fin n), a.length ≤ 4 → ‖jetColumn (J a)‖ ≤ 16*B := by
  have pos := (norm_nonneg _).trans cap
  have vb := (mode_gain_norm I hI v G nextLaw).trans cap
  have eb := (mode_gain_value I hI v).trans vb
  have wb := (mode_gain_norm I hI w _ base).trans eb
  choose dv rv bv using mode_gain_step I v G nextLaw
  choose dw rw₁ bw using mode_gain_step I w _ base
  have law₁ := mode_gain_law I inj w dw rw₁ _ (fun i => energyGradient I i v)
    (energyValue_gradient I v) base
  choose d₂ r₂ b₂ using fun i => mode_gain_step I (dw i) _ (law₁ i)
  have law₂ (i : Fin n) := mode_gain_law I inj (dw i) (d₂ i) (r₂ i)
    (energyGradient I i v) (fun j => energyGradient I j (dv i))
    (by rw [← rv i]; exact energyValue_gradient I (dv i)) (law₁ i)
  choose d₃ r₃ b₃ using fun i j => mode_gain_step I (d₂ i j) _ (law₂ i j)
  let u : List (Fin n) → energyGraph n I
    | [] => w
    | [i] => dw i
    | [j,i] => d₂ i j
    | k::j::i::_ => d₃ i j k
  have phys : ∀ a, a.length < 3 → ∀ i, energyValue I (u (i::a)) = energyGradient I i (u a) := by
    intro a len
    rcases a with _ | ⟨i,a⟩
    · exact rw₁
    rcases a with _ | ⟨j,a⟩
    · exact r₂ i
    rcases a with _ | ⟨k,a⟩
    · exact r₃ j i
    · simp only [List.length_cons] at len; omega
  have pay (a : List (Fin n)) : ‖u a‖ ≤ 8*B := by
    rcases a with _ | ⟨i,a⟩
    · change ‖w‖ ≤ _; linarith
    rcases a with _ | ⟨j,a⟩
    · change ‖dw i‖ ≤ _; linarith [bw i]
    rcases a with _ | ⟨k,a⟩
    · change ‖d₂ j i‖ ≤ _; linarith [b₂ j i,mode_gain_grad I v j]
    · change ‖d₃ k j i‖ ≤ _; linarith [b₃ k j i,mode_gain_grad I (dv k) j,bv k]
  have e (z : Column n H) : jetColumn (⇑z) = z := by simp [jetColumn,Lp.memLp]
  refine ⟨physicalEnergyJet I u,physicalEnergyJet_sobolev I 3 u phys,e _,?_⟩
  intro a _
  cases a with
  | nil =>
    change ‖jetColumn (⇑(energyValue I w))‖ ≤ _
    rw [e]
    linarith [mode_gain_value I hI w]
  | cons i a =>
    change ‖jetColumn (⇑(energyGradient I i (u a)))‖ ≤ _
    rw [e]
    linarith [mode_gain_grad I (u a) i,pay a]

end ThermalCrystals.Ground.LiftRegularity
