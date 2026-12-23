module

public import ThermalCrystals.GibbsFieldProfile

/-! Bounds on the field energy and the kinetic energy of the Gibbs state, by comparison with the
heat trace of free fermions. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Interacting

private theorem trace_fermion {S : Lattice} {N : ℕ} {f : SpaceSpinL2 S N}
    (t : SpinTrace N) (h : f ∈ t.space S) : f ∈ FermionSpace S N := by
  cases t with
  | full => exact h
  | fixed k => exact ((mem_spinSector _ _).mp h).1

/-- Let the spin-orbitals `(sᵢ, nᵢ)` be distinct. By Bessel's inequality for their antisymmetrized
product, the squared coefficients of the eigenstates at this ordered tuple sum to at most `1/N!`.
-/
theorem GibbsCell.fermionic_mode_bessel {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (s : SectorSpin (M.q*l^3))
    (n : SectorFreq (M.q*l^3)) (hinj : Function.Injective (fun i => (s i,n i))) :
    let S := Λ.supercell l hl
    (∑' j, ‖sectorCoeff S (B.ψ j) s n‖^2) ≤ (Nat.factorial (M.q*l^3) : ℝ)⁻¹ := by
  classical
  intro S
  let N := M.q*l^3
  let P := Equiv.Perm (Fin N)
  let c (σ : P) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let u := sectorMode S s n
  let v (σ : P) := fermionPerm S σ u
  let w := ∑ σ : P, c σ • v σ
  let m := (Nat.factorial N : ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  have card : Fintype.card P = Nat.factorial N := by simp [P, Fintype.card_perm]
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro σ τ
    change inner ℂ (fermionPerm S σ (sectorMode S s n)) (fermionPerm S τ (sectorMode S s n)) = _
    rw [sectorMode_perm, sectorMode_perm]
    change sectorCoeff S (sectorMode S (sectorRelabel τ s) (sectorRelabel τ n))
      (sectorRelabel σ s) (sectorRelabel σ n) = _
    rw [sectorCoeff_mode]
    by_cases h : σ = τ
    · subst τ; simp
    · have ne : sectorRelabel σ s ≠ sectorRelabel τ s ∨ sectorRelabel σ n ≠ sectorRelabel τ n := by
        by_contra! he
        apply h
        have e : σ.symm = τ.symm := by
          apply Equiv.ext
          intro i
          exact hinj (Prod.ext (congrFun he.1 i) (congrFun he.2 i))
        exact congrArg Equiv.symm e
      rcases ne with hs | hn <;> simp [*]
  have hw : ‖w‖^2 = m := by
    have h := congrArg Complex.re (orth.inner_sum c c Finset.univ)
    have sign (σ : P) : starRingEnd ℂ (c σ) * c σ = 1 := by
      obtain he|he := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [c,he]
    simp only [sign, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, mul_one] at h
    rw [inner_self_eq_norm_sq_to_K] at h
    simpa [w, m, ← Complex.ofReal_pow] using h
  have ip (j : ℕ) : inner ℂ w (B.ψ j) = (m : ℂ)*sectorCoeff S (B.ψ j) s n := by
    have alt := (mem_fermionSpace _).mp (trace_fermion B.trace (B.member j))
    have each (σ : P) : inner ℂ (c σ • v σ) (B.ψ j) = sectorCoeff S (B.ψ j) s n := by
      have h := fermionPerm_unitary (S := S) σ u (B.ψ j)
      rw [alt σ, inner_smul_right] at h
      rw [inner_smul_left]
      simpa only [v, c, map_intCast, u, sectorCoeff] using h
    simp only [w, sum_inner, each, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, m, Complex.ofReal_natCast]
  have bes := B.ortho.tsum_inner_products_le w
  have eqn j : ‖inner ℂ (B.ψ j) w‖^2 = m^2 * ‖sectorCoeff S (B.ψ j) s n‖^2 := by
    rw [norm_inner_symm, ip, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, mul_pow]
  simp_rw [eqn] at bes
  rw [tsum_mul_left, hw] at bes
  change _ ≤ m⁻¹
  rw [inv_eq_one_div, le_div_iff₀ hm]
  by_contra! h
  nlinarith only [mul_lt_mul_of_pos_left h hm, bes]

/-- The same bound holds for every ordered tuple, since antisymmetry makes the coefficients vanish
when a spin-orbital is repeated. -/
theorem GibbsCell.ordered_mode_bessel {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (s : SectorSpin (M.q*l^3))
    (n : SectorFreq (M.q*l^3)) :
    (∑' j, ‖sectorCoeff (Λ.supercell l hl) (B.ψ j) s n‖^2) ≤ (Nat.factorial (M.q*l^3) : ℝ)⁻¹ := by
  classical
  by_cases h : Function.Injective (fun i => (s i,n i))
  · exact B.fermionic_mode_bessel s n h
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨i,k,e,ne⟩ := h
  let σ := Equiv.swap i k
  have same {α : Type} (f : Fin (M.q*l^3) → α) (hf : f i = f k) : sectorRelabel σ f = f := by
    funext t
    change f ((Equiv.swap i k).symm t) = f t
    by_cases ht : t = i
    · subst t; simpa using hf.symm
    by_cases ht' : t = k
    · subst t; simpa using hf
    simp [Equiv.swap_apply_of_ne_of_ne ht ht']
  let S := Λ.supercell l hl
  have zero (j : ℕ) : sectorCoeff S (B.ψ j) s n = 0 := by
    have alt := (mem_fermionSpace _).mp (trace_fermion B.trace (B.member j)) σ
    have ip := fermionPerm_unitary (S := S) σ (sectorMode S s n) (B.ψ j)
    rw [sectorMode_perm, same s (congrArg Prod.fst e), same n (congrArg Prod.snd e),
      alt, inner_smul_right] at ip
    change _ * sectorCoeff S (B.ψ j) s n = sectorCoeff S (B.ψ j) s n at ip
    simp [σ, Equiv.Perm.sign_swap ne] at ip
    linear_combination -(1/2:ℂ) * ip
  change (∑' j, ‖sectorCoeff S (B.ψ j) s n‖^2) ≤ _
  simp [zero, Nat.cast_nonneg]

private theorem diagonal_heat_bound (G : CanonicalGibbsData ℕ) (T d : ℕ → ℝ)
    (a A₀ A₁ A₂ m : ℝ)
    (hm : HasSum (fun n => canonicalGibbs G n * d n) m)
    (hs : ∀ n, a*T n + d n - A₀ ≤ G.energy n)
    (hz : Real.exp (-G.β*A₁) ≤ canonicalPartition G)
    (ht : Summable (fun n => Real.exp (-G.β*a*T n)))
    (ht' : (∑' n, Real.exp (-G.β*a*T n)) ≤ Real.exp (G.β*A₂)) :
    m ≤ A₀ + A₁ + A₂ := by
  let β := G.β
  let p := canonicalGibbs G
  let A := A₀+A₁+A₂
  let q (n : ℕ) := Real.exp (-β*A₂) * Real.exp (-β*a*T n)
  have hb : 0 < β := G.beta_pos
  have bound (n) : p n * (1 + β*(d n-A)) ≤ q n := by
    calc
      _ ≤ p n * Real.exp (β*(d n-A)) :=
        mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (β*(d n-A)))
          (canonicalGibbs_pos G n).le
      _ = (Real.exp (-β*G.energy n)*Real.exp (β*(d n-A))) / canonicalPartition G := by
        dsimp [p,canonicalGibbs,β]; ring
      _ ≤ _ := (div_le_iff₀ (canonicalPartition_pos G)).2 (by
        calc
          _ ≤ q n * Real.exp (-β*A₁) := by
            dsimp only [q]
            simp only [← Real.exp_add, Real.exp_le_exp]
            dsimp only [A]
            nlinarith [mul_le_mul_of_nonneg_left (hs n) hb.le]
          _ ≤ _ := mul_le_mul_of_nonneg_left hz (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hq : Summable q := ht.mul_left _
  have total : (∑' n, q n) ≤ 1 := by
    change (∑' n, Real.exp (-β*A₂)*Real.exp (-β*a*T n)) ≤ 1
    rw [tsum_mul_left]
    calc
      _ ≤ Real.exp (-β*A₂) * Real.exp (β*A₂) := mul_le_mul_of_nonneg_left ht' (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hp : HasSum p 1 := (canonicalGibbs_summable G).hasSum_iff.mpr (canonicalGibbs_sum_one G)
  have sum : HasSum (fun n => p n*(1+β*(d n-A))) (1+β*(m-A)) := by
    have sum' := hp.add ((hm.sub (hp.mul_left A)).mul_left β)
    convert sum' using 1
    · funext n
      change p n*(1+β*(d n-A)) = p n + β*(p n*d n - A*p n)
      ring
    · ring
  have h := sum.tsum_eq ▸ sum.summable.tsum_le_tsum bound hq
  have endp : 1+β*(m-A) ≤ 1 := le_trans h total
  exact le_of_not_gt fun hn => (not_lt_of_ge endp) (by nlinarith [mul_pos hb (sub_pos.mpr hn)])

/-- The field energy `(8π)⁻¹ ∫ |E|²` of a configuration. -/
def GibbsCell.dirichletEnergy {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig (M.q*l^3)) : ℝ :=
  (∫ θ, ‖neutralField (Λ.supercell l hl) B.green η (chargeList M hl x) θ‖^2
    ∂cellMeasure (Λ.supercell l hl)) / (8*Real.pi)

theorem GibbsCell.continuous_dirichletEnergy {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear) :
    Continuous (B.dirichletEnergy η) := by
  let S := Λ.supercell l hl
  let f (x : SectorConfig (M.q*l^3)) (θ : Cell) :=
    ‖neutralField S B.green η (chargeList M hl x) θ‖^2
  have hc : Continuous f.uncurry := ((B.continuous_configurationField η).comp
    (continuous_snd.prodMk continuous_fst)).norm.pow 2
  apply Continuous.div_const
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := cellMeasure S) hc isCompact_univ)

theorem StateMixture.total_expectedFieldSquare_div {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : StateMixture M β l hl) (η : NeutralSmear) :
    (∫ θ, B.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl)) / (8*Real.pi) =
      ∫ x, B.dirichletEnergy η x ∂B.configurationLaw := by
  rw [B.total_expectedFieldSquare η]
  simp only [GibbsCell.dirichletEnergy, div_eq_mul_inv, integral_mul_const]

/-- The expected field energy in the eigenstate `ψₙ`. -/
def GibbsCell.levelDirichletEnergy {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear) (n : ℕ) : ℝ :=
  ∫ x, B.dirichletEnergy η x ∂(fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)).withDensity
    (fun x => ENNReal.ofReal (‖B.ψ n x‖^2))

/-- The expected field energy of a mixture is the weighted sum of the expected field energies in its
eigenstates. -/
theorem StateMixture.hasSum_levelDirichletEnergy {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : StateMixture M β l hl) (η : NeutralSmear) :
    HasSum (fun n => B.weight n * B.levelDirichletEnergy η n)
      (∫ x, B.dirichletEnergy η x ∂B.configurationLaw) := by
  have hi := (B.continuous_dirichletEnergy η).integrable_of_hasCompactSupport
    (μ := B.configurationLaw) (.of_compactSpace _)
  have sum := hasSum_integral_measure (f := B.dirichletEnergy η)
    (μ := fun n => ENNReal.ofReal (B.weight n) •
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)).withDensity
        (fun x => ENNReal.ofReal (‖B.ψ n x‖^2))) hi
  simpa only [StateMixture.configurationLaw, GibbsCell.levelDirichletEnergy, integral_smul_measure,
    ENNReal.toReal_ofReal (B.weight_nonneg _), smul_eq_mul] using sum

/-- The kinetic energy of the eigenstate `ψₙ`. -/
def GibbsCell.levelKineticEnergy {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (n : ℕ) : ℝ :=
  (sectorKin (Λ.supercell l hl) (B.ψ n) (B.ψ n)).re

/-- The expected field energy is bounded by a stability inequality in each eigenstate, a lower
bound for the partition function and a bound for the kinetic heat trace. -/
theorem GibbsCell.field_bound_of_heat {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (a A₀ A₁ A₂ : ℝ)
    (hs : ∀ n, a*B.levelKineticEnergy n+B.levelDirichletEnergy η n-A₀ ≤ B.levels.energy n)
    (hz : Real.exp (-β*A₁) ≤ canonicalPartition B.levels)
    (ht : Summable (fun n => Real.exp (-β*a*B.levelKineticEnergy n)))
    (ht' : (∑' n, Real.exp (-β*a*B.levelKineticEnergy n)) ≤ Real.exp (β*A₂)) :
    (∫ x, B.dirichletEnergy η x ∂B.configurationLaw) ≤ A₀+A₁+A₂ := by
  apply diagonal_heat_bound B.levels B.levelKineticEnergy (B.levelDirichletEnergy η) a A₀ A₁ A₂ _
    (B.toMixture.hasSum_levelDirichletEnergy η) hs
  · simpa only [B.temperature] using hz
  · simpa only [B.temperature] using ht
  · simpa only [B.temperature] using ht'

/-- Keeping half of the kinetic energy in the stability inequality also bounds the expected
kinetic energy. -/
theorem GibbsCell.kinetic_bound_of_heat {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear)
    {a : ℝ} (ha : 0 < a) (A₀ A₁ A₂ : ℝ)
    (hs : ∀ j, 2*a*B.levelKineticEnergy j+B.levelDirichletEnergy η j-A₀ ≤ B.levels.energy j)
    (hz : Real.exp (-β*A₁) ≤ canonicalPartition B.levels)
    (ht : Summable (fun j => Real.exp (-β*a*B.levelKineticEnergy j)))
    (htrace : (∑' j, Real.exp (-β*a*B.levelKineticEnergy j)) ≤ Real.exp (β*A₂)) :
    let w := fun j => canonicalGibbs B.levels j * B.levelKineticEnergy j
    Summable w ∧ (∑' j, w j) ≤ (A₀+A₁+A₂)/a := by
  classical
  intro w
  have kine j : 0 ≤ B.levelKineticEnergy j := (sectorKin_self_nonneg _ _).2
  have dir j : 0 ≤ B.levelDirichletEnergy η j := by
    apply integral_nonneg
    intro x
    exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)
  have nonneg j : 0 ≤ w j := mul_nonneg (canonicalGibbs_pos _ _).le (kine j)
  have bound (s : Finset ℕ) : ∑ j ∈ s, w j ≤ (A₀+A₁+A₂)/a := by
    let d (j : ℕ) := if j ∈ s then a*B.levelKineticEnergy j else 0
    let p (j : ℕ) := canonicalGibbs B.levels j * d j
    have hp : HasSum p (∑ j ∈ s, p j) := hasSum_sum_of_ne_finset_zero
      (fun j hj => by simp [p,d,hj])
    have he : ∑ j ∈ s, p j = (∑ j ∈ s, w j)*a := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [p,d,ite_eq_left hj,w]
      ring
    have stable j : a*B.levelKineticEnergy j+d j-A₀ ≤ B.levels.energy j := by
      have hd : d j ≤ a*B.levelKineticEnergy j := by
        by_cases hj : j ∈ s <;> simp [d,hj,mul_nonneg ha.le (kine j)]
      linarith [hs j,dir j]
    apply (le_div_iff₀ ha).mpr
    rw [← he]
    apply diagonal_heat_bound B.levels B.levelKineticEnergy d a A₀ A₁ A₂ _ hp stable
    · simpa only [B.temperature] using hz
    · simpa only [B.temperature] using ht
    · simpa only [B.temperature] using htrace
  exact ⟨summable_of_sum_le nonneg bound,Real.tsum_le_of_sum_le nonneg bound⟩

end ThermalCrystals.Interacting
