import ThermalCrystals.PrescribedDensityHolder
import ThermalCrystals.InteriorOrbitalBound
import ThermalCrystals.QuotientGridKinetic
import ThermalCrystals.QuotientThermalBootstrap
import ThermalCrystals.QuotientThermalCoefficient
import ThermalCrystals.QuotientThermalDerivative
import ThermalCrystals.QuotientGroundGradient

/-! Prescribed-density bounds and thermal derivatives for the same divided orbitals. -/
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.QuotientThermal
open ThermalCrystals.Quotient GridMinimizer
variable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
local notation "J" => Fin 3 → Fin G

private theorem same_orbitals (R : GridFDRep L β μ v ρ G) {g : Cell → ℝ} {d : ℝ}
    (hd : 0 < d) (hfloor : ∀ᵐ x ∂μcell, d ≤ g x) {χ : J → ℕ → Cell → ℂ}
    (hr : ∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n) (j n) :
    (R.E (gridPoint G j)).φ n =ᵐ[μcell] fun x => (g x:ℂ)*χ j n x := by
  filter_upwards [hr j n,hfloor] with x hx hg
  have hn : (g x:ℂ) ≠ 0 := by exact_mod_cast (hd.trans_le hg).ne'
  rw [hx,gridQuotient]
  field_simp

/-- The FD identity alone bounds the actual spin-summed quotient density a.e.
The two constants involve only the target bounds and the common ground bounds. -/
theorem quotient_density_box_ae (R : GridFDRep L β μ v ρ G) {g : Cell → ℝ} {m M d U : ℝ}
    (hm : 0 < m) (hd : 0 < d)
    (hg : ∀ᵐ x ∂μcell, d ≤ g x ∧ g x ≤ U) (hb : ∀ᵐ x ∂μcell, m ≤ ρ x ∧ ρ x ≤ M)
    {χ : J → ℕ → Cell → ℂ} (hr : ∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n) :
    ∀ᵐ x ∂μcell, L.vol*m/U^2 ≤ quotientDensity R χ x ∧ quotientDensity R χ x ≤ L.vol*M/d^2 := by
  have hf := hg.mono fun _ h => h.1
  have he := quotientDensity_eq_div R g χ (hf.mono fun _ h => hd.trans_le h) (same_orbitals R hd hf hr)
  filter_upwards [he,hg,hb] with x heq hgx hbx
  rw [heq]
  have hv := (vol_pos L).le
  have hgp := hd.trans_le hgx.1
  exact ⟨div_le_div₀ (mul_nonneg hv (hm.le.trans hbx.1)) (mul_le_mul_of_nonneg_left hbx.1 hv)
    (sq_pos_of_pos hgp) (pow_le_pow_left₀ hgp.le hgx.2 2),
    div_le_div₀ (mul_nonneg hv (hm.le.trans (hbx.2.trans' hbx.1))) (mul_le_mul_of_nonneg_left hbx.2 hv)
    (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hgx.1 2)⟩

/-- The same two-sided estimate is pointwise for continuous thermal density,
including when the individual regular orbitals agree with raw quotients only a.e. -/
theorem quotient_density_box (R : GridFDRep L β μ v ρ G) {g : Cell → ℝ} {m M d U : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hU : 0 < U)
    (hg : ∀ᵐ x ∂μcell, d ≤ g x ∧ g x ≤ U) (hb : ∀ᵐ x ∂μcell, m ≤ ρ x ∧ ρ x ≤ M)
    {χ : J → ℕ → Cell → ℂ} (hr : ∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n)
    (hc : Continuous (quotientDensity R χ)) (x : Cell) :
    L.vol*m/U^2 ≤ quotientDensity R χ x ∧ quotientDensity R χ x ≤ L.vol*M/d^2 := by
  have ha := quotient_density_box_ae R hm hd hg hb hr
  let : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  let T := (quotientDensity R χ) ⁻¹' Icc (L.vol*m/U^2) (L.vol*M/d^2)
  have hclosed : IsClosed T := isClosed_Icc.preimage hc
  have hdense : Dense T := μcell.dense_of_ae ha
  have hx : x ∈ closure T := hdense.closure_eq ▸ mem_univ x
  rwa [hclosed.closure_eq] at hx

theorem smaller_holder {f : Cell → ℝ} {α H M : ℝ} (hH : 0 ≤ H)
    (hα : 0 < α) (ha : α ≤ 1/4) (hb : ∀ x, |f x| ≤ M)
    (h : ∀ x y, |f x-f y| ≤ H*dist x y^(1/4:ℝ)) (x y : Cell) :
    |f x-f y| ≤ (H+2*max M 0)*dist x y^α := by
  let t := dist x y
  have ht : 0 ≤ t := dist_nonneg
  by_cases h1 : t ≤ 1
  · apply (h x y).trans
    exact mul_le_mul (by linarith [le_max_right M 0])
      (Real.rpow_le_rpow_of_exponent_ge' ht h1 hα.le ha) (Real.rpow_nonneg ht _) (by positivity)
  · have h' : |f x-f y| ≤ 2*max M 0 := by
      linarith [abs_sub (f x) (f y),hb x,hb y,le_max_left M 0]
    have Hpos : 0 ≤ H+2*max M 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (Real.one_le_rpow (le_of_not_ge h1) hα.le) Hpos
    exact h'.trans ((show 2*max M 0 ≤ H+2*max M 0 by linarith).trans (by simpa only [mul_one] using hmul))

/-- For any positive Hölder exponent up to 1/4, pointwise orbital estimates and
the actual mesh occupation bound give a common Hölder coefficient. The target's
Hölder constant is obtained from its physical Laplacian. -/
theorem thermal_coefficient_of_orbital_holder_of_continuous (L : Lattice) {β q b A Q M K m d U α : ℝ}
    (hβ : 0 < β) (hq : q < 1) (hb : 0 ≤ b) (hQ : 0 ≤ Q) (hm : 0 < m)
    (hd : 0 < d) (hU : 0 < U) (hα : 0 < α) (ha : α ≤ 1/4) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (R : GridFDRep L β 0 v ρ G)
      {g : Cell → ℝ} {e : ℝ}, Continuous ρ → IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      (∀ᵐ x ∂μcell, d ≤ g x ∧ g x ≤ U) → |e| ≤ b →
      (∀ j n, -b ≤ energy R j n) → (∀ j, Summable fun n => fd β 0 (energy R j n)^q) →
      occupationPower R q ≤ Q →
      ∀ χ : (Fin 3 → Fin G) → ℕ → Cell → ℂ,
        (∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n) →
        (∀ j n x, ‖χ j n x‖ ≤ A*(1+|energy R j n-e|)^k) →
        (∀ j n x y, ‖χ j n x-χ j n y‖ ≤ A*(1+|energy R j n-e|)^k*dist x y^α) →
        let S := quotientDensity R χ
        let a := fun x => L.vol*ρ x/S x
        (∀ x, L.vol*m/U^2 ≤ S x ∧ S x ≤ L.vol*M/d^2) ∧
        a =ᵐ[μcell] (fun x => (g x)^2) ∧ ∀ x y, |a x-a y| ≤ C*dist x y^α := by
  obtain ⟨H,hH,hρh⟩ := prescribedDensity_holder_of_mesh_bounds_of_continuous L M K
  obtain ⟨T,hT,hTh⟩ := quotientDensity_grid_bootstrap (A := A) hβ hq hb hQ k
  let s := L.vol*m/U^2
  have hs : 0 < s := div_pos (mul_pos (vol_pos L) hm) (sq_pos_of_pos hU)
  refine ⟨L.vol*((H+2*max M 0)/s + max M 0*(2*T)/s^2),by positivity [vol_pos L],?_⟩
  intro v ρ lap G R g e hsm hΔ hρ hK hg he hbot hsum hocc χ hr hsup hhold
  have hρa (x) : |ρ x| ≤ max M 0 := by
    rw [abs_of_pos (hm.trans_le (hρ x).1)]; exact (hρ x).2.trans (le_max_left _ _)
  have hρ' := hρh (p := 2) le_rfl hm.le hsm hΔ hρ (by simpa using hK)
  have hSh := (hTh R he hbot hsum hocc χ hsup hhold).2
  have hH' : 0 ≤ H+2*max M 0 := by positivity
  have hρ'' (x y) : |ρ x-ρ y| ≤ (H+2*max M 0)*dist x y^α :=
    smaller_holder hH hα ha (fun x => by rw [abs_of_pos (hm.trans_le (hρ x).1)]; exact (hρ x).2) hρ' x y
  have ha' := coefficient_of_quotient_density R g χ hm hU hα
    (hg.mono fun _ hx => ⟨hd.trans_le hx.1,hx.2⟩) (same_orbitals R hd (hg.mono fun _ hx => hx.1) hr)
    (fun x => (hρ x).1) hρa hH' (by positivity : 0 ≤ 2*T) hρ'' hSh
  have hc : Continuous (quotientDensity R χ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Continuous (fun y : Cell => 2*T*dist y x^α) :=
      continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (continuous_id.dist continuous_const))
    apply squeeze_zero (fun _ => dist_nonneg) (fun y => hSh y x)
    simpa [Real.zero_rpow hα.ne'] using ht.tendsto x
  exact ⟨quotient_density_box R hm hd hU hg (.of_forall hρ) hr hc,ha'.2⟩

/-- The physical H² target and the derivative of the FD sum of the same
representatives control every component of the Γ gradient in L⁶. The
right-hand side retains the actual occupation-weighted squared envelope. -/
theorem thermal_ground_gradient_L6 :
    ∃ C > (0:ℝ), ∀ {L : Lattice} {β μ : ℝ} {v ρ lap : Cell → ℝ} {G : ℕ}
      (R : GridFDRep L β μ v ρ G) {g : Cell → ℝ} {m M d U : ℝ}
      (_hm : 0 < m) (_hd : 0 < d) (_hU : 0 < U)
      (hg : MemH1 (fun x => (g x:ℂ))) (_hbox : ∀ᵐ x ∂μcell, d ≤ g x ∧ g x ≤ U)
      (_hρ : ∀ᵐ x ∂μcell, m ≤ ρ x ∧ ρ x ≤ M)
      (_hΔ : IsLaplacian L ρ lap) (_hρ2 : MemLp ρ 2 μcell) (_hΔ2 : MemLp lap 2 μcell)
      (χ : (Fin 3 → Fin G) → ℕ → Cell → ℂ) (_hr : ∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n)
      (hχ : ∀ j n, MemH1 (χ j n)) (P : (Fin 3 → Fin G) → ℕ → ℝ)
      (_hs : ∀ j, Summable fun n => fd β μ (energy R j n)*(P j n)^2)
      (_hb : ∀ j n, ∀ᵐ x ∂μcell, ‖χ j n x‖ ≤ P j n)
      (_hder : ∀ j n i, ∀ᵐ x ∂μcell, ‖covGrad L (gridPoint G j) (hχ j n) i x‖ ≤ P j n) (i : Fin 3),
      MemLp (covGrad L 0 hg i : Cell → ℂ) 6 μcell ∧
      lpNorm (covGrad L 0 hg i : Cell → ℂ) 6 μcell ≤
        (L.vol*(C*Real.sqrt (densityGradFactor L)*(lpNorm ρ 2 μcell+lpNorm lap 2 μcell))
          + U^2*(2*moment R (fun j n => (P j n)^2)))/(2*d*(L.vol*m/U^2)) := by
  obtain ⟨C,hC,hgr⟩ := ground_gradient_L6
  refine ⟨C,hC,?_⟩
  intro L β μ v ρ lap G R g m M d U hm hd hU hg hbox hρ hΔ hρ2 hΔ2 χ hr hχ P hs hb hder i
  obtain ⟨hS,hD⟩ := quotientDensity_weak_derivative R χ hχ P hs hb hder
  have hSB := quotient_density_box_ae R hm hd hbox hρ hr
  have hsp : 0 < L.vol*m/U^2 := div_pos (mul_pos (vol_pos L) hm) (sq_pos_of_pos hU)
  have ht : MemLp (fun x => (quotientDensity R χ x:ℂ)) ∞ μcell := by
    apply memLp_top_of_bound hS.1.aestronglyMeasurable (L.vol*M/d^2)
    filter_upwards [hSB] with x hx
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hsp.trans_le hx.1)] using hx.2
  have hf := hbox.mono fun _ hx => hx.1
  exact hgr L g _ ρ lap hg hS ht hΔ hρ2 hΔ2 d _ U _ hd hsp hf (hbox.mono fun _ hx => hx.2)
    (hSB.mono fun _ hx => hx.1) (fun a => (hD a).mono fun _ hx => hx.1.trans hx.2)
    (quotientDensity_identity R g χ (same_orbitals R hd hf hr)) i

/-- The squared envelope used in the derivative estimate is controlled by the
actual FD q-moment before the choice of mesh and spectral enumeration. -/
theorem squared_envelope_of_occupation {β q b A Q : ℝ} (hβ : 0 < β)
    (hq : q < 1) (hb : 0 ≤ b) (hQ : 0 ≤ Q) (k : ℕ) :
    ∃ N ≥ (0:ℝ), ∀ {L : Lattice} {v ρ : Cell → ℝ} {G : ℕ} (R : GridFDRep L β 0 v ρ G)
      {e : ℝ}, |e| ≤ b → (∀ j n, -b ≤ energy R j n) →
      (∀ j, Summable fun n => fd β 0 (energy R j n)^q) → occupationPower R q ≤ Q →
      let P := fun j n => A*(1+|energy R j n-e|)^k
      (∀ j, Summable fun n => fd β 0 (energy R j n)*(P j n)^2) ∧
      moment R (fun j n => (P j n)^2) ≤ N := by
  obtain ⟨C,hC,h⟩ := shifted_moment_of_grid_occupation hβ hq hb (k*2)
  refine ⟨A^2*(C*Q),by positivity,?_⟩
  intro L v ρ G R e he hbot hsum hocc
  obtain ⟨hs,hM⟩ := h R he hbot hsum hocc
  simp only [pow_mul] at hs hM
  constructor
  · intro j
    simpa only [mul_pow,mul_left_comm,mul_assoc] using (hs j).mul_left (A^2)
  · apply le_trans _ (mul_le_mul_of_nonneg_left hM (sq_nonneg A))
    apply le_of_eq
    unfold moment
    simp only [mul_pow,mul_left_comm (fd _ _ _) (A^2),tsum_mul_left,← Finset.mul_sum]
    ring

/-- The remaining local input for the physical H² gradient step is the
orbitalwise polynomial bound on the covariant derivative. The certified
constant precedes the mesh, target, potential, and choice of representatives. -/
theorem uniform_ground_gradient_of_orbital_derivatives (L : Lattice)
    {β q b Q A m M K d U : ℝ} (hβ : 0 < β) (hq : q < 1) (hb : 0 ≤ b)
    (hQ : 0 ≤ Q) (hm : 0 < m) (hd : 0 < d) (hU : 0 < U) (k : ℕ) :
    ∃ W ≥ (0:ℝ), ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (R : GridFDRep L β 0 v ρ G)
      {g : Cell → ℝ} (hg : MemH1 (fun x => (g x:ℂ))) {e : ℝ},
      IsLaplacian L ρ lap → (∀ᵐ x ∂μcell, m ≤ ρ x ∧ ρ x ≤ M) →
      eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      (∀ᵐ x ∂μcell, d ≤ g x ∧ g x ≤ U) → |e| ≤ b →
      (∀ j n, -b ≤ energy R j n) → (∀ j, Summable fun n => fd β 0 (energy R j n)^q) →
      occupationPower R q ≤ Q →
      ∀ χ : (Fin 3 → Fin G) → ℕ → Cell → ℂ, (∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n) →
      ∀ hχ : ∀ j n, MemH1 (χ j n),
      (∀ j n, ∀ᵐ x ∂μcell, ‖χ j n x‖ ≤ A*(1+|energy R j n-e|)^k) →
      (∀ j n i, ∀ᵐ x ∂μcell, ‖covGrad L (gridPoint G j) (hχ j n) i x‖ ≤ A*(1+|energy R j n-e|)^k) →
      ∀ i, MemLp (covGrad L 0 hg i : Cell → ℂ) 6 μcell ∧
        eLpNorm (covGrad L 0 hg i : Cell → ℂ) 6 μcell ≤ ENNReal.ofReal W := by
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  obtain ⟨C,hC,hgr⟩ := thermal_ground_gradient_L6
  obtain ⟨N,hN,hbound⟩ := squared_envelope_of_occupation (A := A) hβ hq hb hQ k
  let D := 2*d*(L.vol*m/U^2)
  have hD : 0 < D := by dsimp [D]; positivity [vol_pos L]
  let W := (L.vol*(C*Real.sqrt (densityGradFactor L)*(max M 0 + max K 0)) + U^2*(2*N))/D
  refine ⟨W,by dsimp [W]; positivity [vol_pos L],?_⟩
  intro v ρ lap G R g hg e hΔ hρ hK hbox he hbot hsum hocc χ hr hχ hs hdχ i
  let P (j : Fin 3 → Fin G) (n : ℕ) := A*(1+|energy R j n-e|)^k
  obtain ⟨hsumP,hNP⟩ := hbound R he hbot hsum hocc
  have hρM := hρ.mono fun x hx => show ‖ρ x‖ ≤ max M 0 by
    rw [Real.norm_eq_abs,abs_of_pos (hm.trans_le hx.1)]; exact hx.2.trans (le_max_left _ _)
  have hρE : eLpNorm ρ 2 μcell ≤ ENNReal.ofReal (max M 0) := by
    simpa using eLpNorm_le_of_ae_bound (p := 2) hΔ.1.aestronglyMeasurable hρM
  have hKL := hK.trans (ENNReal.ofReal_le_ofReal (le_max_left K 0))
  have hρN : lpNorm ρ 2 μcell ≤ max M 0 := by
    simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal (le_max_right M 0)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hρE
  have hlapN : lpNorm lap 2 μcell ≤ max K 0 := by
    simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal (le_max_right K 0)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL
  obtain ⟨hmem,hest⟩ := hgr R hm hd hU hg hbox hρ hΔ (hρE.trans_lt ENNReal.ofReal_lt_top)
    (hK.trans_lt ENNReal.ofReal_lt_top) χ hr hχ P hsumP hs hdχ i
  have hW' : lpNorm (covGrad L 0 hg i : Cell → ℂ) 6 μcell ≤ W := hest.trans (by
    dsimp only [W,D]
    gcongr
    positivity [vol_pos L])
  exact ⟨hmem, (ENNReal.ofReal_toReal hmem.eLpNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal hW')⟩

end ThermalCrystals.QuotientThermal
