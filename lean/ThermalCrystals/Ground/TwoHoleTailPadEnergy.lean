import ThermalCrystals.Ground.GenericConormalPhysicalXBudget

/-!
# Per-pad energies as infima over sections

The energy of an `AngularEnergySection` is not a function of its column, mask and cutoff in
general: the transverse derivative graphs are submodules of `H × H`, not graphs of maps, so the
transverse derivatives of a section need not be unique. The engine's per-pad energy is therefore
the infimum of the energies of all sections with a given column, mask, cutoff and form
representative (`secEnergy`). Step bounds pass to infima: a bound on the
target's section energy valid for every choice of lower sections bounds the target's infimum by
the lower infima.

`xSourceBudget` is the energy plus terms that depend only on the column, mask and cutoff
(`xSourceBudget_eq`), so its infimum is `secEnergy` plus those terms (`secBudget`).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ}

/-- The energies of the sections with a given column, mask, cutoff and form representative. -/
def secEnergySet (A : AngularEnergyFibre H Q ny) (k : ℕ) (a δ : ℝ) (u : Lp H 2 μ) (J : H →L[ℂ] H)
    (χ : ℝ → ℝ) (form : Phys → Q) : Set ℝ :=
  {E | ∃ D : AngularEnergySection A k a δ, D.u = u ∧ D.J = J ∧ D.χ = χ ∧ D.formRep =ᵐ[μ] form ∧ D.energy = E}

/-- The per-pad section energy: the infimum over sections. -/
def secEnergy (A : AngularEnergyFibre H Q ny) (k : ℕ) (a δ : ℝ) (u : Lp H 2 μ) (J : H →L[ℂ] H)
    (χ : ℝ → ℝ) (form : Phys → Q) : ℝ :=
  sInf (secEnergySet A k a δ u J χ form)

variable {A : AngularEnergyFibre H Q ny} {k : ℕ} {a δ : ℝ} {u : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ}
  {form : Phys → Q}

theorem section_energy_nonneg (D : AngularEnergySection A k a δ) : 0 ≤ D.energy := by
  have h1 : 0 ≤ D.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ D.formEnergy := integral_nonneg fun _ => sq_nonneg _
  unfold AngularEnergySection.energy; linarith

theorem secEnergySet_bddBelow : BddBelow (secEnergySet A k a δ u J χ form) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨D, -, -, -, -, rfl⟩
  exact section_energy_nonneg D

/-- Every section bounds the per-pad energy. -/
theorem secEnergy_le (D : AngularEnergySection A k a δ) (hu : D.u = u) (hJ : D.J = J) (hχ : D.χ = χ)
    (hf : D.formRep =ᵐ[μ] form) : secEnergy A k a δ u J χ form ≤ D.energy :=
  csInf_le secEnergySet_bddBelow ⟨D, hu, hJ, hχ, hf, rfl⟩

/-- The terms of `xSourceBudget` beyond the energy depend only on the column, mask and cutoff. -/
def budgetExtra (k : ℕ) (a δ : ℝ) (u : Lp H 2 μ) (J : H →L[ℂ] H) (χ : ℝ → ℝ) : ℝ :=
  (∫ x : Phys in {x | 1 ≤ ‖x‖}, ‖localizedTail k u J χ x‖^2) +
    radialTransitionCost (fun x => J (angularTail k u x)) a δ χ

theorem xSourceBudget_eq (D : AngularEnergySection A k a δ) (hu : D.u = u) (hJ : D.J = J) (hχ : D.χ = χ) :
    D.xSourceBudget = D.energy + budgetExtra k a δ u J χ := by
  subst hu hJ hχ
  simp only [AngularEnergySection.xSourceBudget, budgetExtra, AngularEnergySection.outerMass,
    AngularEnergySection.bare]
  ring

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ}

theorem formEnergy_le_energy' {k : ℕ} {a δ : ℝ} {A : AngularEnergyFibre H Q ny} (D : AngularEnergySection A k a δ) :
    D.formEnergy ≤ D.energy := by
  have h1 : 0 ≤ D.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold AngularEnergySection.energy; linarith

theorem list_sum_map_add_const {α : Type*} (l : List α) (g : α → ℝ) (t : ℝ) :
    (l.map fun c => g c + t).sum = (l.map g).sum + l.length * t := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

/-- A section close to the infimum. -/
theorem exists_secEnergy_lt {A : AngularEnergyFibre H Q ny} {k : ℕ} {a δ : ℝ} {u : Lp H 2 μ}
    {J : H →L[ℂ] H} {χ : ℝ → ℝ} {form : Phys → Q} (ne : (secEnergySet A k a δ u J χ form).Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ D : AngularEnergySection A k a δ, D.u = u ∧ D.J = J ∧ D.χ = χ ∧ D.formRep =ᵐ[μ] form ∧
      D.energy < secEnergy A k a δ u J χ form + η := by
  obtain ⟨_, ⟨D, hu, hJ, hχ, hf, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ hη)
  exact ⟨D, hu, hJ, hχ, hf, hlt⟩

/-- **The word step on infima.** A word step valid for every choice of lower-slot sections of the
target and of slot and lower-slot sections of the source columns bounds the target's per-pad
energy by the per-pad energies of those sections (plus the column-only budget terms). -/
theorem inf_word_step {A : AngularEnergyFibre H Q ny} {k : ℕ} {a ε δ : ℝ} {G : Type*}
    (J : H →L[ℂ] H) (χ : ℝ → ℝ) (u : Lp H 2 μ) (uc : G → Lp H 2 μ) (formT : Phys → Q)
    (formL : Fin k → Phys → Q) (formP : G → Phys → Q) (formPl : G → Fin k → Phys → Q) (srcs : List G)
    {K X₀ : ℝ} (hK : 0 ≤ K)
    (neT : (secEnergySet A k a δ u J χ formT).Nonempty)
    (neL : ∀ d : Fin k, (secEnergySet A d (angularExponent d ε) δ u J χ (formL d)).Nonempty)
    (neP : ∀ c ∈ srcs, (secEnergySet A k a δ (uc c) J χ (formP c)).Nonempty)
    (nePl : ∀ c ∈ srcs, ∀ d : Fin k, (secEnergySet A d (angularExponent d ε) δ (uc c) J χ (formPl c d)).Nonempty)
    (step : ∀ (Dl : ∀ d : Fin k, AngularEnergySection A d (angularExponent d ε) δ),
      (∀ d, (Dl d).formRep =ᵐ[μ] formL d) →
      ∀ (P : G → AngularEnergySection A k a δ) (Pl : G → ∀ d : Fin k, AngularEnergySection A d (angularExponent d ε) δ),
      (∀ c ∈ srcs, (P c).χ = χ ∧ (P c).J = J ∧ (P c).u = uc c ∧ (P c).formRep =ᵐ[μ] formP c ∧
        ∀ d, (Pl c d).χ = χ ∧ (Pl c d).J = J ∧ (Pl c d).u = uc c ∧ (Pl c d).formRep =ᵐ[μ] formPl c d) →
      ∃ D : AngularEnergySection A k a δ, D.u = u ∧ D.χ = χ ∧ D.J = J ∧ D.formRep =ᵐ[μ] formT ∧
        D.energy ≤ K*(X₀+∑ d : Fin k, (Dl d).formEnergy+
          (srcs.map fun c => (P c).xSourceBudget+∑ d : Fin k, (Pl c d).xSourceBudget).sum)) :
    secEnergy A k a δ u J χ formT ≤ K*(X₀+∑ d : Fin k, secEnergy A d (angularExponent d ε) δ u J χ (formL d)+
      (srcs.map fun c => (secEnergy A k a δ (uc c) J χ (formP c)+budgetExtra k a δ (uc c) J χ)+
        ∑ d : Fin k, (secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d)+
          budgetExtra d (angularExponent d ε) δ (uc c) J χ)).sum) := by
  set R := K*(X₀+∑ d : Fin k, secEnergy A d (angularExponent d ε) δ u J χ (formL d)+
      (srcs.map fun c => (secEnergy A k a δ (uc c) J χ (formP c)+budgetExtra k a δ (uc c) J χ)+
        ∑ d : Fin k, (secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d)+
          budgetExtra d (angularExponent d ε) δ (uc c) J χ)).sum) with hR
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  set m : ℝ := (k : ℝ)+(srcs.length : ℝ)*(1+(k : ℝ))
  have hm : 0 ≤ m := by positivity
  set η := ε'/(K*m+1)
  have hη : 0 < η := by positivity
  have hKη : K*(m*η) ≤ ε' := by
    have e1 : K*(m*η) = (K*m)/(K*m+1)*ε' := by simp only [η]; field_simp
    rw [e1]
    have : (K*m)/(K*m+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith [mul_nonneg hK hm]
  obtain ⟨_, D₀, -⟩ := neT
  have nearL (d : Fin k) := exists_secEnergy_lt (neL d) hη
  choose Dl hDlu hDlJ hDlχ hDlf hDle using nearL
  have nearP : ∀ c ∈ srcs, ∃ D : AngularEnergySection A k a δ, D.u = uc c ∧ D.J = J ∧ D.χ = χ ∧
      D.formRep =ᵐ[μ] formP c ∧ D.energy < secEnergy A k a δ (uc c) J χ (formP c) + η :=
    fun c hc => exists_secEnergy_lt (neP c hc) hη
  have nearPl : ∀ c ∈ srcs, ∃ f : (∀ d : Fin k, AngularEnergySection A d (angularExponent d ε) δ), ∀ d,
      (f d).u = uc c ∧ (f d).J = J ∧ (f d).χ = χ ∧ (f d).formRep =ᵐ[μ] formPl c d ∧
      (f d).energy < secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d) + η :=
    fun c hc => ⟨fun d => (exists_secEnergy_lt (nePl c hc d) hη).choose,
      fun d => (exists_secEnergy_lt (nePl c hc d) hη).choose_spec⟩
  have : Nonempty (AngularEnergySection A k a δ) := ⟨D₀⟩
  have : Nonempty (∀ d : Fin k, AngularEnergySection A d (angularExponent d ε) δ) := ⟨Dl⟩
  choose! P hP using nearP
  choose! Pl hPl using nearPl
  obtain ⟨D, hDu, hDχ, hDJ, hDf, hDe⟩ := step Dl hDlf P Pl fun c hc =>
    ⟨(hP c hc).2.2.1, (hP c hc).2.1, (hP c hc).1, (hP c hc).2.2.2.1, fun d =>
      ⟨(hPl c hc d).2.2.1, (hPl c hc d).2.1, (hPl c hc d).1, (hPl c hc d).2.2.2.1⟩⟩
  have b1 : ∑ d : Fin k, (Dl d).formEnergy ≤ ∑ d : Fin k, secEnergy A d (angularExponent d ε) δ u J χ (formL d) + k*η := by
    have := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => ((formEnergy_le_energy' (Dl d)).trans (hDle d).le)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have b2 : (srcs.map fun c => (P c).xSourceBudget+∑ d : Fin k, (Pl c d).xSourceBudget).sum ≤
      (srcs.map fun c => ((secEnergy A k a δ (uc c) J χ (formP c)+budgetExtra k a δ (uc c) J χ)+
        ∑ d : Fin k, (secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d)+
          budgetExtra d (angularExponent d ε) δ (uc c) J χ)) + (1+(k:ℝ))*η).sum := by
    refine List.sum_le_sum fun c hc => ?_
    have e1 := xSourceBudget_eq (P c) (hP c hc).1 (hP c hc).2.1 (hP c hc).2.2.1
    have e2 : ∀ d, (Pl c d).xSourceBudget = (Pl c d).energy + budgetExtra d (angularExponent d ε) δ (uc c) J χ :=
      fun d => xSourceBudget_eq (Pl c d) (hPl c hc d).1 (hPl c hc d).2.1 (hPl c hc d).2.2.1
    simp only [e1, e2]
    have s2 := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => (hPl c hc d).2.2.2.2.le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s2
    have s3 : ∑ d : Fin k, ((Pl c d).energy + budgetExtra d (angularExponent d ε) δ (uc c) J χ) =
        ∑ d : Fin k, (Pl c d).energy + ∑ d : Fin k, budgetExtra d (angularExponent d ε) δ (uc c) J χ := Finset.sum_add_distrib
    have s4 : ∑ d : Fin k, (secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d) +
        budgetExtra d (angularExponent d ε) δ (uc c) J χ) =
        ∑ d : Fin k, secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d) +
        ∑ d : Fin k, budgetExtra d (angularExponent d ε) δ (uc c) J χ := Finset.sum_add_distrib
    rw [s3, s4]
    linarith [(hP c hc).2.2.2.2]
  rw [list_sum_map_add_const] at b2
  have hDsec := secEnergy_le D hDu hDJ hDχ hDf
  calc secEnergy A k a δ u J χ formT ≤ D.energy := hDsec
    _ ≤ _ := hDe
    _ ≤ K*(X₀+(∑ d : Fin k, secEnergy A d (angularExponent d ε) δ u J χ (formL d) + k*η)+
        ((srcs.map fun c => (secEnergy A k a δ (uc c) J χ (formP c)+budgetExtra k a δ (uc c) J χ)+
          ∑ d : Fin k, (secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d)+
            budgetExtra d (angularExponent d ε) δ (uc c) J χ)).sum + srcs.length*((1+(k:ℝ))*η))) := by
        gcongr
    _ = R + K*(m*η) := by simp only [hR, m]; ring
    _ ≤ R + ε' := by linarith

end ThermalCrystals.Ground.ColumnEngine
