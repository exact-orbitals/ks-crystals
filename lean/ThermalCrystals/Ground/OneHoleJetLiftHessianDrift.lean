import ThermalCrystals.Ground.OneHoleJetLiftHessian
import ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-! # Second derivatives of the gauged drift on the padded mode

In dimension above four the twice differentiated drift is subcritical.
The only inputs are the second mixed rows and the scalar shift bound.
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private source_nil from ThermalCrystals.Ground.LiftPhysicalEnergyStep

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem short_factor (n : ℕ) (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List (Fin n), w.length ≤ 2 → physicalDriftFactor κ w ≤ C := by
  obtain ⟨U,hu⟩ := (Set.finite_range (fun i : Fin n => physicalDriftFactor κ [i])).bddAbove
  obtain ⟨V,hv⟩ := (Set.finite_range
    (fun ij : Fin n × Fin n => physicalDriftFactor κ [ij.1,ij.2])).bddAbove
  refine ⟨max (max 0 (physicalDriftFactor κ ([] : List (Fin n)))) (max U V),
    (le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro w hw
  cases w with
  | nil => exact (le_max_right _ _).trans (le_max_left _ _)
  | cons i w =>
    cases w with
    | nil => exact (hu ⟨i,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    | cons j w =>
      cases w with
      | nil => exact (hv ⟨(i,j),rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
      | cons k w =>
        simp only [List.length_cons] at hw
        omega

private theorem scaled_jet (t : ℝ) {f : Space n → H} (hf : MemLp f 2 volume) :
    jetColumn (fun x => t • f x) = t • jetColumn f := by
  apply Lp.ext
  have ht : MemLp (fun x => t • f x) 2 volume := hf.const_smul t
  filter_upwards [jetColumn_ae ht,Lp.coeFn_smul t (jetColumn f),jetColumn_ae hf] with x a b e
  simp only [a,b,Pi.smul_apply,e]

private theorem read_mixed_jet (I : F →L[ℝ] H) (hI : ∀ v, ‖I v‖ ≤ ‖v‖)
    (b : energyGraph n I) (v : Fin n → energyGraph n I) (z : Fin n → Fin n → energyGraph n I)
    (dv : ∀ i, energyValue I (v i) = energyGradient I i b)
    (dz : ∀ i j, energyValue I (z i j) = energyGradient I j (v i))
    {B : ℝ} (hb : ‖b‖ ≤ B) (hv : ∀ i, ‖v i‖ ≤ B) (hz : ∀ i j, ‖z i j‖ ≤ B) :
    ∃ w : List (Fin n) → energyGraph n I, w [] = b ∧
      IsHilbertSobolevJet 3 (physicalEnergyJet I w) ∧
      ∀ a : List (Fin n), ‖jetColumn (physicalEnergyJet I w a)‖ ≤ B + Real.sqrt 2 * B := by
  have pos := (norm_nonneg _).trans hb
  let w : List (Fin n) → energyGraph n I
    | [] => b
    | [i] => v i
    | j::i::_ => z i j
  have spent (a : List (Fin n)) : ‖w a‖ ≤ B := by
    cases a with
    | nil => exact hb
    | cons j a =>
      cases a with
      | nil => exact hv j
      | cons i a => exact hz i j
  refine ⟨w,rfl,physicalEnergyJet_sobolev I 2 w ?_,?_⟩
  · intro a ha j
    cases a with
    | nil => exact dv j
    | cons i a =>
      cases a with
      | nil => exact dz i j
      | cons k a =>
        simp only [List.length_cons] at ha
        omega
  intro a
  have coe (u : Column n H) : jetColumn (⇑u) = u := by simp [jetColumn,Lp.memLp]
  cases a with
  | nil =>
    change ‖jetColumn (⇑(energyValue I b))‖ ≤ _
    rw [coe]
    have val : ‖energyValue I b‖ ≤ ‖energyTransverse I b‖ := by
      change ‖I.compLpL 2 volume (energyTransverse I b)‖ ≤ _
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [I.coeFn_compLpL (energyTransverse I b)] with x hx
      rw [hx]
      exact hI _
    exact val.trans (((energyTransverse I).le_opNorm b).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (energyTransverse_norm_le I)).trans
        (hb.trans (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) pos)))))
  | cons j a =>
    change ‖jetColumn (⇑(energyGradient I j (w a)))‖ ≤ _
    rw [coe]
    exact ((energyGradient I j).le_opNorm _).trans
      ((mul_le_mul (energyGradient_norm_le I j) (spent a) (norm_nonneg _) (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_left pos))

/-- The bound has no dependence on either Hilbert space. -/
def oneHoleDriftTwoCost (n : ℕ) (κ B T D : ℝ) : ℝ :=
  let R := B + Real.sqrt 2 * B
  4*D*(T*R + (short_factor n κ).choose*R + |κ^2/2| * R)

/-- The scalar and drift part on the padded mode pays all cutoff
derivatives. The constant precedes the choice of form, cutoff and cell. -/
theorem oneHole_hessian_drift (hn : 4 < n) (κ B T D : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∀ (I : F →L[ℝ] H), (∀ v, ‖I v‖ ≤ ‖v‖) →
      ∀ (b : energyGraph n I) (v : Fin n → energyGraph n I) (z : Fin n → Fin n → energyGraph n I),
      (∀ i, energyValue I (v i) = energyGradient I i b) →
      (∀ i j, energyValue I (z i j) = energyGradient I j (v i)) →
      ‖b‖ ≤ B → (∀ i, ‖v i‖ ≤ B) → (∀ i j, ‖z i j‖ ≤ B) →
      ∀ (φ : Cutoff n), OneHoleCutBudget φ D → ∀ t : ℝ, |t| ≤ T →
        OneHoleHessian (cutColumn φ (originalDriftForcing I κ
          (fun x => t • energyValue I b x) b)) (oneHoleDriftTwoCost n κ B T D) := by
  let U := (short_factor n κ).choose
  have cap := (short_factor n κ).choose_spec.2
  let R := B + Real.sqrt 2 * B
  have hR : 0 ≤ R := by unfold R; positivity
  let V := T*R + U*R + |κ^2/2| * R
  intro I hI b v z dv dz hb hv hz φ hφ t ht
  obtain ⟨w,hw,jet,spent⟩ := read_mixed_jet I hI b v z dv dz hb hv hz
  let J := physicalEnergyJet I w
  let G := fun a x => t • J a x
  have sub : IsHilbertSobolevJet 2 J :=
    ⟨fun a ha => jet.memLp a (by omega),fun a ha => jet.weak a (by omega)⟩
  have src : IsHilbertSobolevJet 2 G := sub.smul t
  have budget (a : List (Fin n)) (ha : a.length ≤ 3) : (∫ x, ‖J a x‖^2) ≤ R^2 := by
    have m : MemLp (J a) 2 volume := jet.memLp a ha
    rw [← column_norm_sq m]
    exact pow_le_pow_left₀ (norm_nonneg _) (spent a) 2
  let f := physicalDriftSource κ G J
  have weak (a : List (Fin n)) (ha : a.length < 2) :
      HasHilbertWeakGradientN (f a) (fun i => f (i::a)) :=
    physicalDriftSource_subcritical src jet (by omega) (by omega) a ha
  have cost (a : List (Fin n)) (ha : a.length ≤ 2) : ‖f a‖ ≤ V := by
    refine (physicalDriftSource_subcritical_bound (p := 2) κ R hR G J jet budget hn a ha).trans ?_
    have mass : ‖jetColumn (G a)‖ ≤ T*R := by
      dsimp only [G]
      rw [scaled_jet t (sub.memLp a ha),norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ht (spent a) (norm_nonneg _) hT
    exact add_le_add (add_le_add mass (mul_le_mul_of_nonneg_right (cap a ha) hR))
      (mul_le_mul_of_nonneg_left (spent a) (abs_nonneg _))
  have eq : f [] = originalDriftForcing I κ (fun x => t • energyValue I b x) b := by
    change physicalDriftSource κ G (physicalEnergyJet I w) [] = _
    rw [source_nil]
    change originalDriftForcing I κ (fun x => t • energyValue I (w []) x) (w []) = _
    rw [hw]
  rw [← eq]
  exact oneHole_hessian_cut φ hφ (B := V) (f []) (fun i => f [i]) (fun i j => f [j,i])
    (weak [] (by simp)) (fun i => weak [i] (by simp)) (cost [] (by simp))
    (fun i => cost [i] (by simp)) (fun i j => cost [j,i] (by simp))

end ThermalCrystals.Ground.LiftRegularity
